"""Tests for geometry batch kernels (Sec 6), geometric predicates (Sec 14),
certify.enclosure (Sec 8), Interval64.sign/rad, IntervalArray, and no-numpy import."""
from __future__ import annotations

import array
import math
import os
import random
import subprocess
import sys
from fractions import Fraction

import numpy as np
import pytest

import realfp
from realfp import (
    PLANE_IN, PLANE_OUT, PLANE_UNCERTAIN, Interval64, IntervalArray, batch,
    batch_cross3, batch_dot3, batch_plane, batch_plane_classify,
    batch_triangle_area, batch_triangle_volume, certify, predicates,
)
from realfp import interval as ivmod


def _f64(xs):
    return array.array("d", xs)


def _bits(x: float) -> int:
    import struct
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def _same_f64(a: float, b: float) -> bool:
    if math.isnan(a) and math.isnan(b):
        return True
    return _bits(a) == _bits(b)


# ================================================================== sign, rad, IntervalArray

class TestSignRadAndArray:
    @pytest.mark.parametrize("bname", ivmod.available_backends())
    def test_sign_and_rad_backends(self, bname):
        impl = ivmod.load_backend(bname)
        I = impl.Interval64
        assert I(1.0, 2.0).sign() == 1
        assert I(-2.0, -1.0).sign() == -1
        assert I(0.0, 0.0).sign() == 0
        assert I(-0.0, 0.0).sign() == 0
        assert I(-1.0, 1.0).sign() is None
        assert I(0.0, 1.0).sign() is None
        assert I(-1.0, 0.0).sign() is None
        assert I.invalid().sign() is None
        assert I.whole().sign() is None

        assert I(1.0, 3.0).rad() == 1.0
        assert I(2.0).rad() == 0.0
        assert math.isnan(I.invalid().rad())
        assert math.isinf(I.whole().rad())
        # No overflow on [-1e308, 1e308]
        big = I(-1e308, 1e308)
        assert math.isfinite(big.rad()) and big.rad() >= 1e308
        # Enclosure property: mid - rad <= lo and hi <= mid + rad
        x = I("0.1", "0.3")
        assert x.mid() - x.rad() <= x.lo and x.hi <= x.mid() + x.rad()

    def test_interval_array_numpy_and_array(self):
        a = IntervalArray(np.array([1.0, -2.0, 0.0]), np.array([2.0, -1.0, 4.0]))
        b = IntervalArray(np.array([0.5, 3.0, 1.0]), np.array([1.5, 4.0, 2.0]))
        assert len(a) == 3 and a.shape == (3,)
        assert a[0] == Interval64(1.0, 2.0)
        assert a[1:3] == IntervalArray([-2.0, 0.0], [-1.0, 4.0])
        for fn, op in [(lambda x, y: x + y, lambda x, y: x + y),
                       (lambda x, y: x - y, lambda x, y: x - y),
                       (lambda x, y: x * y, lambda x, y: x * y),
                       (lambda x, y: x / y, lambda x, y: x / y),
                       (lambda x, y: x.div_whole(y), lambda x, y: x.div_whole(y)),
                       (lambda x, y: x.hull(y), lambda x, y: x.hull(y)),
                       (lambda x, y: x.intersect(y), lambda x, y: x.intersect(y))]:
            res = fn(a, b)
            for i in range(3):
                assert res[i].same_bits(op(a[i], b[i]))
        # Scalar broadcasting + unary ops
        s = a + Interval64("0.1")
        assert all(s[i].same_bits(a[i] + Interval64("0.1")) for i in range(3))
        r = 2.0 - a
        assert all(r[i].same_bits(Interval64(2.0) - a[i]) for i in range(3))
        assert (-a)[0].same_bits(-a[0])
        assert abs(a)[1].same_bits(abs(a[1]))
        assert a.sqr()[1].same_bits(a[1].sqr())
        pos = IntervalArray.from_intervals([Interval64(4.0), Interval64("0.25", "9.0")])
        assert pos.sqrt()[0].same_bits(Interval64(2.0))
        z = IntervalArray.zeros(4)
        assert len(z) == 4 and all(x == Interval64(0.0) for x in z)


# ================================================================== Sec 6 geometry batch kernels

class TestGeometryBatch:
    def _rand_iv_vecs(self, rng, n):
        def mk():
            lo = [rng.uniform(-10, 10) for _ in range(n)]
            hi = [v + rng.uniform(0, 0.5) for v in lo]
            return np.array(lo, dtype=np.float64), np.array(hi, dtype=np.float64)
        return mk(), mk(), mk()

    def test_dot3_cross3_parity(self):
        rng = random.Random(101)
        n = 300  # >= 256 exercises GIL release
        (axl, axh), (ayl, ayh), (azl, azh) = self._rand_iv_vecs(rng, n)
        (bxl, bxh), (byl, byh), (bzl, bzh) = self._rand_iv_vecs(rng, n)
        dlo, dhi = batch.dot3(axl, axh, ayl, ayh, azl, azh, bxl, bxh, byl, byh, bzl, bzh)
        rxl, rxh, ryl, ryh, rzl, rzh = batch.cross3(axl, axh, ayl, ayh, azl, azh, bxl, bxh, byl, byh, bzl, bzh)
        assert isinstance(dlo, np.ndarray) and dlo.shape == (n,)
        I = Interval64
        for i in range(n):
            ax, ay, az = I(axl[i], axh[i]), I(ayl[i], ayh[i]), I(azl[i], azh[i])
            bx, by, bz = I(bxl[i], bxh[i]), I(byl[i], byh[i]), I(bzl[i], bzh[i])
            dot_s = ((ax * bx) + (ay * by)) + (az * bz)
            assert I(dlo[i], dhi[i]).same_bits(dot_s)
            assert I(rxl[i], rxh[i]).same_bits((ay * bz) - (az * by))
            assert I(ryl[i], ryh[i]).same_bits((az * bx) - (ax * bz))
            assert I(rzl[i], rzh[i]).same_bits((ax * by) - (ay * bx))

    def test_plane_and_classify(self):
        # Single plane x + 2y + 3z - 6 >= 0 broadcast against 6 points
        al, ah = _f64([1.0]), _f64([1.0])
        bl, bh = _f64([2.0]), _f64([2.0])
        cl, ch = _f64([3.0]), _f64([3.0])
        dl, dh = _f64([-6.0]), _f64([-6.0])
        xl = _f64([1.0, 2.0, 0.0, 0.5, 0.0, math.nan])
        xh = _f64([1.0, 2.0, 0.0, 1.5, 1.0, math.nan])
        yl = _f64([1.0, 2.0, 0.0, 1.0, 1.0, 1.0])
        yh = _f64([1.0, 2.0, 0.0, 1.0, 1.0, 1.0])
        zl = _f64([1.0, 2.0, 0.0, 1.0, 1.0, 1.0])
        zh = _f64([1.0, 2.0, 0.0, 1.0, 1.0, 1.0])

        plo, phi = batch_plane(al, ah, bl, bh, cl, ch, dl, dh, xl, xh, yl, yh, zl, zh)
        assert list(plo[:5]) == [0.0, 6.0, -6.0, -0.5, -1.0]
        assert list(phi[:5]) == [0.0, 6.0, -6.0, 0.5, 0.0]
        assert math.isnan(plo[5]) and math.isnan(phi[5])

        labs, frac = batch_plane_classify(al, ah, bl, bh, cl, ch, dl, dh,
                                          xl, xh, yl, yh, zl, zh, return_fraction=True)
        # idx 0: [0,0] -> IN (+1); idx 1: [6,6] -> IN (+1); idx 2: [-6,-6] -> OUT (-1)
        # idx 3: [-0.5,0.5] -> UNCERTAIN (0), frac=0.5; idx 4: [-1,0] -> UNCERTAIN (0), frac=0.0
        # idx 5: NaN -> UNCERTAIN (0), frac=NaN
        assert list(labs) == [PLANE_IN, PLANE_IN, PLANE_OUT, PLANE_UNCERTAIN, PLANE_UNCERTAIN, PLANE_UNCERTAIN]
        assert list(frac[:5]) == [1.0, 1.0, 0.0, 0.5, 0.0]
        assert math.isnan(frac[5])

    def test_triangle_volume_and_area(self):
        # Unit right tetrahedron vertices: (1,0,0), (0,1,0), (0,0,1) -> vol = 1/6, area = sqrt(3)/2
        ones = _f64([1.0, 2.0])
        zeros = _f64([0.0, 0.0])
        vlo, vhi = batch_triangle_volume(ones, ones, zeros, zeros, zeros, zeros,
                                         zeros, zeros, ones, ones, zeros, zeros,
                                         zeros, zeros, zeros, zeros, ones, ones)
        alo, ahi = batch_triangle_area(ones, ones, zeros, zeros, zeros, zeros,
                                       zeros, zeros, ones, ones, zeros, zeros,
                                       zeros, zeros, zeros, zeros, ones, ones)
        assert vlo[0] <= 1 / 6 <= vhi[0]
        assert vlo[1] <= 8 / 6 <= vhi[1]
        assert alo[0] <= math.sqrt(3) / 2 <= ahi[0]
        assert alo[1] <= 2 * math.sqrt(3) <= ahi[1]

    def test_c_vs_python_backend_geometry_parity(self):
        if "c" not in ivmod.available_backends():
            pytest.skip("C extension not built")
        c_impl = ivmod.load_backend("c")
        p_impl = ivmod.load_backend("python")
        rng = random.Random(202)
        n = 50
        vecs = [np.array([rng.uniform(-5, 5) for _ in range(n)], dtype=np.float64) for _ in range(18)]
        # Ensure lo <= hi
        for k in range(0, 18, 2):
            lo = np.minimum(vecs[k], vecs[k + 1])
            hi = np.maximum(vecs[k], vecs[k + 1])
            vecs[k], vecs[k + 1] = lo, hi
        for fn_name, nin, nout in [
            ("_batch_dot3", 12, 2),
            ("_batch_cross3", 12, 6),
            ("_batch_plane", 14, 2),
            ("_batch_triangle_volume", 18, 2),
            ("_batch_triangle_area", 18, 2),
        ]:
            oc = [np.empty(n, dtype=np.float64) for _ in range(nout)]
            op = [np.empty(n, dtype=np.float64) for _ in range(nout)]
            bc = getattr(c_impl, fn_name)(*vecs[:nin], *oc)
            bp = getattr(p_impl, fn_name)(*vecs[:nin], *op)
            assert bc == bp
            for xc, xp in zip(oc, op):
                for a, b in zip(xc, xp):
                    assert _same_f64(float(a), float(b))


# ================================================================== Sec 14 geometric predicates

class TestPredicates:
    def test_basic_signs_and_conventions(self):
        assert predicates.orient2d((0, 0), (1, 0), (0, 1)) == 1
        assert predicates.orient2d((0, 0), (0, 1), (1, 0)) == -1
        assert predicates.orient2d((0, 0), (1, 1), (2, 2)) == 0

        a3, b3, c3, d3 = (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0)
        assert predicates.orient3d(a3, b3, c3, d3) == 1
        assert predicates.orient3d(a3, c3, b3, d3) == -1
        assert predicates.orient3d((0, 0, 0), (1, 0, 0), (0, 1, 0), (2, 3, 0)) == 0

        # CCW circle through (1,0), (0,1), (-1,0)
        assert predicates.incircle((1, 0), (0, 1), (-1, 0), (0, 0)) == 1
        assert predicates.incircle((1, 0), (0, 1), (-1, 0), (0, -1)) == 0
        assert predicates.incircle((1, 0), (0, 1), (-1, 0), (0, 2)) == -1

        # Positive tetrahedron a3,b3,c3,d3: sphere center (0.5,0.5,0.5) passes through (1,1,1)
        assert predicates.insphere(a3, b3, c3, d3, (0.5, 0.5, 0.5)) == 1
        assert predicates.insphere(a3, b3, c3, d3, (1.0, 1.0, 1.0)) == 0
        assert predicates.insphere(a3, b3, c3, d3, (2.0, 2.0, 2.0)) == -1

        assert predicates.plane_side((1, 2, 3, -6), (1, 1, 1)) == 0
        assert predicates.plane_side((1, 2, 3, -6), (1, 1, 2)) == 1
        assert predicates.plane_side((1, 2, 3, -6), (0, 0, 0)) == -1

    def test_degenerate_1ulp_and_extreme_exponents(self):
        rng = random.Random(303)
        # Collinear / coplanar / cocircular / cospherical + 1-ulp perturbations
        for _ in range(200):
            # orient2d collinear + 1-ulp
            ax, ay = rng.randint(-10, 10), rng.randint(-10, 10)
            bx, by = rng.randint(-10, 10), rng.randint(-10, 10)
            k = rng.randint(-5, 5)
            cx, cy = float(ax + k * (bx - ax)), float(ay + k * (by - ay))
            assert predicates.orient2d((ax, ay), (bx, by), (cx, cy)) == 0
            cx2 = math.nextafter(cx, math.inf)
            assert predicates.orient2d((ax, ay), (bx, by), (cx2, cy)) == predicates._orient2d_exact((ax, ay), (bx, by), (cx2, cy))

            # orient3d coplanar on x + y + z = 3 + 1-ulp
            pts = []
            for _p in range(4):
                x, y = rng.randint(-8, 8), rng.randint(-8, 8)
                pts.append((float(x), float(y), float(3 - x - y)))
            assert predicates.orient3d(*pts) == 0
            p3 = (pts[3][0], pts[3][1], math.nextafter(pts[3][2], math.inf))
            assert predicates.orient3d(pts[0], pts[1], pts[2], p3) == predicates._orient3d_exact(pts[0], pts[1], pts[2], p3)

        # Extreme exponents (overflow/underflow in filter -> exact fallback)
        for _ in range(100):
            e1 = rng.randint(-500, 500)
            a = (math.ldexp(rng.uniform(-2, 2), e1), rng.uniform(-1, 1), rng.uniform(-1, 1))
            b = (rng.uniform(-1, 1), rng.uniform(-1, 1), rng.uniform(-1, 1))
            c = (rng.uniform(-1, 1), rng.uniform(-1, 1), rng.uniform(-1, 1))
            d = (rng.uniform(-1, 1), rng.uniform(-1, 1), rng.uniform(-1, 1))
            assert predicates.orient3d(a, b, c, d) == predicates._orient3d_exact(a, b, c, d)

            e2 = rng.randint(-300, 300)
            pa = (math.ldexp(rng.uniform(-2, 2), e2), rng.uniform(-1, 1), rng.uniform(-1, 1))
            pe = (rng.uniform(-1, 1), rng.uniform(-1, 1), rng.uniform(-1, 1))
            assert predicates.insphere(pa, b, c, d, pe) == predicates._insphere_exact(pa, b, c, d, pe)

        # Subnormals and extreme cancellation in plane_side
        sub = math.ldexp(1.0, -1074)
        assert predicates.orient2d((0.0, 0.0), (sub, 0.0), (0.0, sub)) == 1
        assert predicates.plane_side((1e300, -1e300, 0.0, sub), (1e300, 1e300, 0.0)) == 1
        assert predicates.plane_side((1e300, -1e300, 0.0, -sub), (1e300, 1e300, 0.0)) == -1
        assert predicates.plane_side((1e300, -1e300, 0.0, 0.0), (1e300, 1e300, 0.0)) == 0

    def test_nan_inf_rejected_in_point_predicates(self):
        for bad in (math.nan, math.inf, -math.inf):
            with pytest.raises(ValueError):
                predicates.orient2d((bad, 0), (1, 0), (0, 1))
            with pytest.raises(ValueError):
                predicates.orient3d((bad, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0))
            with pytest.raises(ValueError):
                predicates.incircle((bad, 0), (0, 1), (-1, 0), (0, 0))
            with pytest.raises(ValueError):
                predicates.insphere((bad, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0), (0.5, 0.5, 0.5))
            with pytest.raises(ValueError):
                predicates.plane_side((bad, 0, 0, 0), (0, 0, 0))

    def test_interval_predicates_soundness(self):
        rng = random.Random(404)
        for _ in range(100):
            boxes = []
            for _p in range(4):
                pt = []
                for _c in range(3):
                    v = rng.uniform(-2, 2)
                    w = rng.uniform(0, 1e-3)
                    pt.append(Interval64(v - w, v + w))
                boxes.append(tuple(pt))
            s = predicates.orient3d_iv(*boxes)
            if s in (-1, 1):
                # Sample corners and midpoints: every exact sign must agree
                for _k in range(10):
                    sample = tuple(tuple(rng.choice((c.lo, c.hi, c.mid())) for c in b) for b in boxes)
                    assert predicates.orient3d(*sample) == s
        # Widened coplanar points must be uncertain
        eps = Interval64(-1e-6, 1e-6)
        assert predicates.orient3d_iv((eps, eps, eps), (1, 0, 0), (0, 1, 0), (1, 1, 0)) == "uncertain"
        # NaN interval -> uncertain
        assert predicates.orient2d_iv((Interval64.invalid(), 0), (1, 0), (0, 1)) == "uncertain"

    def test_batch_predicates_and_broadcast(self):
        rng = random.Random(505)
        n = 300
        a = np.array([[rng.uniform(-2, 2) for _ in range(3)] for _ in range(n)], dtype=np.float64)
        b = np.array([[rng.uniform(-2, 2) for _ in range(3)] for _ in range(n)], dtype=np.float64)
        c = np.array([[rng.uniform(-2, 2) for _ in range(3)] for _ in range(n)], dtype=np.float64)
        d = np.array([0.0, 0.0, 0.0], dtype=np.float64)  # broadcast single point
        out = predicates.orient3d_batch(a, b, c, d)
        assert isinstance(out, np.ndarray) and out.dtype == np.int8 and out.shape == (n,)
        for i in range(n):
            assert int(out[i]) == predicates.orient3d(a[i], b[i], c[i], d)

        # Interval batch
        eps = 1e-6
        iv_out = predicates.orient3d_iv_batch(a - eps, a + eps, b - eps, b + eps,
                                              c - eps, c + eps, d, d)
        assert isinstance(iv_out, np.ndarray) and iv_out.dtype == np.int8 and iv_out.shape == (n,)
        for i in range(n):
            r = predicates.orient3d_iv(
                tuple(Interval64(a[i, k] - eps, a[i, k] + eps) for k in range(3)),
                tuple(Interval64(b[i, k] - eps, b[i, k] + eps) for k in range(3)),
                tuple(Interval64(c[i, k] - eps, c[i, k] + eps) for k in range(3)),
                tuple(Interval64(d[k], d[k]) for k in range(3)),
            )
            assert int(iv_out[i]) == (predicates.UNCERTAIN if r == "uncertain" else r)


# ================================================================== Sec 8 certify.enclosure

class TestCertify:
    def test_enclosure_generation_and_write(self, tmp_path):
        I = Interval64
        X, Y, Z = I(1 / 3), I(1 / 3), I(1 / 3)
        R = X + Y + Z - 1
        for mode in ("kernel", "native"):
            cert = certify.enclosure(
                expr="x + y + z - 1",
                inputs={"x": X, "y": Y, "z": Z},
                result=R,
                claim="contains 0",
                mode=mode,
                name="ThirdsCert",
            )
            p = cert.write(tmp_path / f"Thirds_{mode}.lean")
            assert p.is_file()
            text = p.read_text(encoding="utf-8")
            assert "ThirdsCert" in text
            assert ("decide +kernel" if mode == "kernel" else "native_decide") in text
            assert cert.native == (mode == "native")

        with pytest.raises(ValueError):
            certify.enclosure("x + 1", {"x": I(1.0)}, mode="bogus")
        with pytest.raises(ValueError):
            certify.enclosure("x + 1", {"x": I(1.0)}, claim="bogus")

    @pytest.mark.lean
    def test_enclosure_lean_kernel_and_native(self):
        repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
        try:
            proj = realfp.Project(repo_root)
        except Exception as e:
            pytest.skip(f"Lean project unavailable: {e}")
        I = Interval64
        X, Y = I("0.1"), I("0.2")
        R = (X + Y).sqr() - I(0.05)
        ck = certify.enclosure("sqr(x + y) - 0.05", {"x": X, "y": Y}, R,
                               claim="lo > 0", mode="kernel", name="PyCertKernel")
        rk = ck.check(project=proj)
        assert rk.proved and rk.trust == "kernel", f"kernel check failed: {rk.reason}"

        cn = certify.enclosure("sqr(x + y) - 0.05", {"x": X, "y": Y}, R,
                               claim="lo > 0", mode="native", name="PyCertNative")
        rn = cn.check(project=proj)
        assert rn.proved and rn.trust == "native", f"native check failed: {rn.reason}"


# ================================================================== No-NumPy import test

def test_no_numpy_import_and_apis():
    src_dir = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "src"))
    code = (
        "import array, sys; sys.modules['numpy'] = None; "
        "import realfp; from realfp import Interval64 as I, IntervalArray, batch, certify, predicates; "
        "a = IntervalArray([1.0, 2.0], [2.0, 3.0]); b = a + I('0.1'); assert len(b) == 2; "
        "d = batch.dot3(array.array('d', [1.0]), array.array('d', [1.0]), "
        "array.array('d', [2.0]), array.array('d', [2.0]), "
        "array.array('d', [3.0]), array.array('d', [3.0]), "
        "array.array('d', [4.0]), array.array('d', [4.0]), "
        "array.array('d', [5.0]), array.array('d', [5.0]), "
        "array.array('d', [6.0]), array.array('d', [6.0])); "
        "assert d[0][0] == 32.0 and d[1][0] == 32.0; "
        "assert predicates.orient2d((0,0),(1,0),(0,1)) == 1; "
        "assert predicates.orient3d((1,0,0),(0,1,0),(0,0,1),(0,0,0)) == 1; "
        "c = certify.enclosure('x + y', {'x': I(1.0), 'y': I(2.0)}, claim='lo > 0'); "
        "assert 'decide +kernel' in c.source"
    )
    env = dict(os.environ, PYTHONPATH=src_dir)
    proc = subprocess.run([sys.executable, "-c", code], env=env, capture_output=True, text=True)
    assert proc.returncode == 0, f"no-numpy subprocess failed:\n{proc.stderr}"


# ================================================================== tight IEEE 1788 div in certify.enclosure

TIGHT_DIV_CASES = [
    ((1.0, 2.0), (0.0, 4.0)),
    ((1.0, 2.0), (-4.0, 0.0)),
    ((-2.0, -1.0), (0.0, 4.0)),
    ((-2.0, -1.0), (-4.0, 0.0)),
    ((0.0, 2.0), (0.0, 4.0)),
    ((-1.0, 2.0), (0.0, 4.0)),
    ((1.0, 2.0), (0.0, 0.0)),
    ((0.0, 0.0), (0.0, 4.0)),
    ((1.0, 2.0), (-1.0, 1.0)),
    ((1.0, 2.0), (2.0, 4.0)),
]


def test_certify_tight_div_source_and_eval():
    """certify.enclosure emits KI.div / Interval64.div and evaluates Python's tight `/`."""
    for a, b in TIGHT_DIV_CASES:
        A, B = Interval64(*a), Interval64(*b)
        ck = certify.enclosure("a / b", {"a": A, "b": B}, result=A / B, mode="kernel")
        cn = certify.enclosure("a / b", {"a": A, "b": B}, result=A / B, mode="native")
        assert "KI.div" in ck.source and "KI.inv" not in ck.source
        assert "Interval64.div" in cn.source
        assert ck.meta["computed_bits"] == (A / B).to_bits()
        assert cn.meta["computed_bits"] == (A / B).to_bits()
    q = Interval64(1.0, 2.0) / Interval64(0.0, 4.0)
    assert (q.lo, q.hi) == (0.25, math.inf)


@pytest.mark.lean
@pytest.mark.parametrize("mode", ["kernel", "native"])
def test_certify_tight_div_lean(mode):
    repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
    try:
        proj = realfp.Project(repo_root)
    except Exception as e:
        pytest.skip(f"Lean project unavailable: {e}")
    for i, (a, b) in enumerate(TIGHT_DIV_CASES):
        A, B = Interval64(*a), Interval64(*b)
        c = certify.enclosure("a / b", {"a": A, "b": B}, result=A / B, mode=mode,
                              name=f"TightDiv_{mode}_{i}")
        r = c.check(project=proj)
        assert r.proved, f"{mode} {a}/{b}: {r.reason}"
