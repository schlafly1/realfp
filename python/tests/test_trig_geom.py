"""Tests for outward-rounded trig/arc primitives, exact export helpers,
and 3D geometry scalar/batch kernels across C and pure-Python backends."""
from __future__ import annotations

import array
import math
import random
from fractions import Fraction

import mpmath as mp
import numpy as np
import pytest

import realfp
from realfp import (
    DISJOINT, INDETERMINATE, INTERSECTS, Interval64, IntervalArray,
    acos, atan2, batch, batch_acos, batch_atan2, batch_cos, batch_det3x3,
    batch_hypot, batch_hypot3, batch_norm2, batch_point_segment_dist2,
    batch_point_triangle_dist2, batch_ray_triangle_intersect,
    batch_segment_triangle_intersect, batch_sin, batch_sum,
    batch_triple_product, cos, errstate, hypot, point_segment_dist2,
    point_triangle_dist2, ray_triangle_intersect, segment_triangle_intersect,
    sin,
)
from realfp import interval as ivmod

mp.mp.dps = 50


def _f64(xs):
    return array.array("d", xs)


def _exact_pt_seg_dist2(p, a, b):
    ab = (b[0] - a[0], b[1] - a[1], b[2] - a[2])
    ap = (p[0] - a[0], p[1] - a[1], p[2] - a[2])
    len2 = ab[0] * ab[0] + ab[1] * ab[1] + ab[2] * ab[2]
    if len2 == 0.0:
        return ap[0] * ap[0] + ap[1] * ap[1] + ap[2] * ap[2]
    t = (ap[0] * ab[0] + ap[1] * ab[1] + ap[2] * ab[2]) / len2
    t = max(0.0, min(1.0, t))
    dx = ap[0] - t * ab[0]
    dy = ap[1] - t * ab[1]
    dz = ap[2] - t * ab[2]
    return dx * dx + dy * dy + dz * dz


def _exact_pt_tri_dist2(p, a, b, c):
    best = min(
        _exact_pt_seg_dist2(p, a, b),
        _exact_pt_seg_dist2(p, b, c),
        _exact_pt_seg_dist2(p, c, a),
    )
    ab = (b[0] - a[0], b[1] - a[1], b[2] - a[2])
    ac = (c[0] - a[0], c[1] - a[1], c[2] - a[2])
    ap = (p[0] - a[0], p[1] - a[1], p[2] - a[2])
    n = (ab[1] * ac[2] - ab[2] * ac[1],
         ab[2] * ac[0] - ab[0] * ac[2],
         ab[0] * ac[1] - ab[1] * ac[0])
    n2 = n[0] * n[0] + n[1] * n[1] + n[2] * n[2]
    if n2 > 0.0:
        # Barycentric coordinates of orthogonal projection
        v_x = (ap[1] * ac[2] - ap[2] * ac[1],
               ap[2] * ac[0] - ap[0] * ac[2],
               ap[0] * ac[1] - ap[1] * ac[0])
        w_x = (ab[1] * ap[2] - ab[2] * ap[1],
               ab[2] * ap[0] - ab[0] * ap[2],
               ab[0] * ap[1] - ab[1] * ap[0])
        v = (v_x[0] * n[0] + v_x[1] * n[1] + v_x[2] * n[2]) / n2
        w = (w_x[0] * n[0] + w_x[1] * n[1] + w_x[2] * n[2]) / n2
        u = 1.0 - v - w
        if u >= 0.0 and v >= 0.0 and w >= 0.0:
            h = ap[0] * n[0] + ap[1] * n[1] + ap[2] * n[2]
            best = min(best, (h * h) / n2)
    return best


def _exact_ray_tri(o, d, a, b, c, is_ray):
    """Exact Fraction Moller-Trumbore for a point realization.
    Returns (hit: bool, t: Fraction | None)."""
    O = tuple(Fraction(v) for v in o)
    D = tuple(Fraction(v) for v in d)
    A = tuple(Fraction(v) for v in a)
    B = tuple(Fraction(v) for v in b)
    C = tuple(Fraction(v) for v in c)
    e1 = (B[0] - A[0], B[1] - A[1], B[2] - A[2])
    e2 = (C[0] - A[0], C[1] - A[1], C[2] - A[2])
    pv = (D[1] * e2[2] - D[2] * e2[1],
          D[2] * e2[0] - D[0] * e2[2],
          D[0] * e2[1] - D[1] * e2[0])
    det = e1[0] * pv[0] + e1[1] * pv[1] + e1[2] * pv[2]
    if det == 0:
        return None, None  # coplanar / degenerate
    tv = (O[0] - A[0], O[1] - A[1], O[2] - A[2])
    u = (tv[0] * pv[0] + tv[1] * pv[1] + tv[2] * pv[2]) / det
    if u < 0 or u > 1:
        return False, None
    qv = (tv[1] * e1[2] - tv[2] * e1[1],
          tv[2] * e1[0] - tv[0] * e1[2],
          tv[0] * e1[1] - tv[1] * e1[0])
    v = (D[0] * qv[0] + D[1] * qv[1] + D[2] * qv[2]) / det
    if v < 0 or u + v > 1:
        return False, None
    t = (e2[0] * qv[0] + e2[1] * qv[1] + e2[2] * qv[2]) / det
    if t < 0 or (not is_ray and t > 1):
        return False, None
    return True, t


# ================================================================== 1. Trig & Arc Primitives

class TestTrigArc:
    @pytest.mark.parametrize("bname", ivmod.available_backends())
    def test_special_values_and_extrema(self, bname):
        impl = ivmod.load_backend(bname)
        I = impl.Interval64
        assert I(0.0).sin() == I(0.0)
        assert I(0.0).cos() == I(1.0)
        assert I(1.0).acos() == I(0.0)
        assert math.pi in I(-1.0).acos()

        # Spanning extrema
        s1 = I(0.0, 2.0).sin()
        assert s1.lo == 0.0 and s1.hi == 1.0
        s2 = I(4.0, 6.0).sin()
        assert s2.lo == -1.0
        s3 = I(-10.0, 10.0).sin()
        assert s3 == I(-1.0, 1.0)
        c1 = I(-1.0, 1.0).cos()
        assert c1.hi == 1.0
        c2 = I(2.0, 4.0).cos()
        assert c2.lo == -1.0
        c3 = I(-math.inf, 0.0).cos()
        assert c3 == I(-1.0, 1.0)
        assert I(1e20, 1e20 + 1.0).sin() == I(-1.0, 1.0)
        assert I.invalid().sin().is_invalid
        assert I.invalid().cos().is_invalid
        assert I.invalid().acos().is_invalid

    @pytest.mark.parametrize("bname", ivmod.available_backends())
    def test_acos_domain_convention(self, bname):
        impl = ivmod.load_backend(bname)
        I = impl.Interval64
        # Partial overshoot: intersects with [-1, 1] without raising
        with errstate(invalid="raise"):
            a1 = I(0.99, 1.0001).acos()
            assert a1.lo == 0.0 and a1.hi >= math.acos(0.99)
            a2 = I(-1.0001, -0.99).acos()
            assert a2.lo <= math.acos(-0.99) and a2.hi >= math.pi
            a3 = I(-2.0, 2.0).acos()
            assert a3.lo == 0.0 and a3.hi >= math.pi
        # Strictly outside [-1, 1]: invalid + errstate
        assert I(1.001, 2.0).acos().is_invalid
        assert I(-2.0, -1.001).acos().is_invalid
        with errstate(invalid="raise"):
            with pytest.raises(FloatingPointError):
                I(1.001, 2.0).acos()
            with pytest.raises(FloatingPointError):
                I(-2.0, -1.001).acos()

    @pytest.mark.parametrize("bname", ivmod.available_backends())
    def test_atan2_branch_cut_and_quadrants(self, bname):
        impl = ivmod.load_backend(bname)
        I = impl.Interval64
        # Branch cut: x.hi <= 0 and y straddles 0 -> [-pi_up, pi_up]
        r = impl._atan2(I(-1e-6, 1e-6), I(-2.0, -1.0))
        assert r.lo < -math.pi and r.hi > math.pi
        # Origin contained
        r0 = impl._atan2(I(-1.0, 1.0), I(-1.0, 1.0))
        assert r0.lo < -math.pi and r0.hi > math.pi
        # On negative x-axis
        rx = impl._atan2(I(0.0, 0.0), I(-2.0, -1.0))
        assert rx.lo < -math.pi and rx.hi > math.pi
        # Positive x-axis exact 0
        rp = impl._atan2(I(0.0, 0.0), I(1.0, 2.0))
        assert rp == I(0.0, 0.0)
        # Quadrant II: x < 0, y > 0 -> (pi/2, pi)
        q2 = impl._atan2(I(1.0, 2.0), I(-2.0, -1.0))
        assert math.pi / 2 < q2.lo <= math.atan2(2.0, -1.0)
        assert math.atan2(1.0, -2.0) <= q2.hi < math.pi
        # Quadrant III: x < 0, y < 0 -> (-pi, -pi/2)
        q3 = impl._atan2(I(-2.0, -1.0), I(-2.0, -1.0))
        assert -math.pi < q3.lo <= math.atan2(-1.0, -2.0)
        assert math.atan2(-2.0, -1.0) <= q3.hi < -math.pi / 2
        # Straddling +y axis (x straddles 0, y > 0)
        py = impl._atan2(I(1.0, 2.0), I(-1.0, 1.0))
        assert py.lo <= math.pi / 4 and py.hi >= 3 * math.pi / 4

    @pytest.mark.parametrize("bname", ivmod.available_backends())
    def test_hypot_overflow_underflow(self, bname):
        impl = ivmod.load_backend(bname)
        I = impl.Interval64
        assert impl._hypot(I(0.0), I(0.0)) == I(0.0)
        assert impl._hypot(I(-3.0, 3.0), I(-4.0, 4.0)) == I(0.0, 5.0)
        assert impl._hypot(I(3.0), I(4.0)) == I(5.0)
        # Overflow-safe
        big = impl._hypot(I(1e300), I(1e300))
        assert math.isfinite(big.lo) and math.isfinite(big.hi)
        exact_big = mp.hypot(mp.mpf(1e300), mp.mpf(1e300))
        assert mp.mpf(big.lo) <= exact_big <= mp.mpf(big.hi)
        # Overflow past DBL_MAX
        huge = impl._hypot(I(1.5e308), I(1.5e308))
        assert huge.lo == 1.7976931348623157e308 and math.isinf(huge.hi)
        # Underflow-safe (including subnormals)
        tiny = impl._hypot(I(1e-300), I(1e-300))
        assert tiny.lo > 0.0
        exact_tiny = mp.hypot(mp.mpf(1e-300), mp.mpf(1e-300))
        assert mp.mpf(tiny.lo) <= exact_tiny <= mp.mpf(tiny.hi)
        sub = impl._hypot(I(1e-320), I(1e-320))
        assert sub.lo > 0.0 and sub.hi >= sub.lo
        exact_sub = mp.hypot(mp.mpf(1e-320), mp.mpf(1e-320))
        assert mp.mpf(sub.lo) <= exact_sub <= mp.mpf(sub.hi)

    def test_mpmath_soundness_random(self):
        rng = random.Random(2026)
        # sin & cos across narrow, wide, and extremum-straddling intervals
        for _ in range(400):
            lo = rng.uniform(-50.0, 50.0)
            w = rng.choice([0.0, 1e-12, 1e-4, 0.5, 2.5, 7.0])
            hi = lo + w
            iv = Interval64(lo, hi)
            s = sin(iv)
            c = cos(iv)
            pts = [lo, hi] + [lo + w * k / 10.0 for k in range(1, 10)]
            for x in pts:
                sx = mp.sin(mp.mpf(x))
                cx = mp.cos(mp.mpf(x))
                assert mp.mpf(s.lo) <= sx <= mp.mpf(s.hi), f"sin unsound for {iv} at {x}"
                assert mp.mpf(c.lo) <= cx <= mp.mpf(c.hi), f"cos unsound for {iv} at {x}"

        # acos across [-1.1, 1.1]
        for _ in range(300):
            lo = rng.uniform(-1.1, 1.1)
            hi = lo + rng.uniform(0.0, 0.3)
            iv = Interval64(lo, hi)
            r = acos(iv)
            if hi < -1.0 or lo > 1.0:
                assert r.is_invalid
            else:
                assert r.is_valid
                cl_lo, cl_hi = max(-1.0, lo), min(1.0, hi)
                for k in range(6):
                    x = cl_lo + (cl_hi - cl_lo) * k / 5.0
                    ax = mp.acos(mp.mpf(x))
                    assert mp.mpf(r.lo) <= ax <= mp.mpf(r.hi), f"acos unsound for {iv} at {x}"

        # atan2 across all quadrants + branch cut
        for _ in range(400):
            xlo = rng.uniform(-5.0, 5.0)
            ylo = rng.uniform(-5.0, 5.0)
            xw = rng.choice([0.0, 0.01, 0.5, 3.0])
            yw = rng.choice([0.0, 0.01, 0.5, 3.0])
            xi = Interval64(xlo, xlo + xw)
            yi = Interval64(ylo, ylo + yw)
            r = atan2(yi, xi)
            for kx in range(4):
                for ky in range(4):
                    x = xlo + xw * kx / 3.0
                    y = ylo + yw * ky / 3.0
                    if x == 0.0 and y == 0.0:
                        continue
                    v = mp.atan2(mp.mpf(y), mp.mpf(x))
                    assert mp.mpf(r.lo) <= v <= mp.mpf(r.hi), f"atan2 unsound for {yi},{xi} at {y},{x}"

        # hypot
        for _ in range(200):
            xlo = rng.uniform(-100.0, 100.0)
            ylo = rng.uniform(-100.0, 100.0)
            xi = Interval64(xlo, xlo + rng.uniform(0.0, 5.0))
            yi = Interval64(ylo, ylo + rng.uniform(0.0, 5.0))
            r = hypot(xi, yi)
            assert r.lo >= 0.0
            for x in (xi.lo, xi.mid(), xi.hi):
                for y in (yi.lo, yi.mid(), yi.hi):
                    v = mp.hypot(mp.mpf(x), mp.mpf(y))
                    assert mp.mpf(r.lo) <= v <= mp.mpf(r.hi)

    def test_batch_trig_parity_and_buffers(self):
        rng = random.Random(77)
        n = 300  # >= 256 exercises GIL release
        alo = np.array([rng.uniform(-10.0, 10.0) for _ in range(n)], dtype=np.float64)
        ahi = alo + np.array([rng.uniform(0.0, 0.5) for _ in range(n)], dtype=np.float64)
        blo = np.array([rng.uniform(-10.0, 10.0) for _ in range(n)], dtype=np.float64)
        bhi = blo + np.array([rng.uniform(0.0, 0.5) for _ in range(n)], dtype=np.float64)
        clo = np.array([rng.uniform(-1.05, 0.95) for _ in range(n)], dtype=np.float64)
        chi = clo + np.array([rng.uniform(0.0, 0.1) for _ in range(n)], dtype=np.float64)

        slo, shi = batch_sin(alo, ahi)
        clo2, chi2 = batch_cos(alo, ahi)
        alo2, ahi2 = batch_acos(clo, chi)
        tlo, thi = batch_atan2(alo, ahi, blo, bhi)
        hlo, hhi = batch_hypot(alo, ahi, blo, bhi)

        py = ivmod.load_backend("python")
        I_py = py.Interval64
        for i in range(n):
            a = Interval64(alo[i], ahi[i])
            b = Interval64(blo[i], bhi[i])
            c = Interval64(clo[i], chi[i])
            assert Interval64(slo[i], shi[i]).same_bits(a.sin())
            assert Interval64(clo2[i], chi2[i]).same_bits(a.cos())
            assert Interval64(alo2[i], ahi2[i]).same_bits(c.acos())
            assert Interval64(tlo[i], thi[i]).same_bits(atan2(a, b))
            assert Interval64(hlo[i], hhi[i]).same_bits(hypot(a, b))
            # C vs pure-Python bit-identity
            ap, bp, cp = I_py(alo[i], ahi[i]), I_py(blo[i], bhi[i]), I_py(clo[i], chi[i])
            assert a.sin().to_bits() == ap.sin().to_bits()
            assert a.cos().to_bits() == ap.cos().to_bits()
            assert c.acos().to_bits() == cp.acos().to_bits()
            assert atan2(a, b).to_bits() == py._atan2(ap, bp).to_bits()
            assert hypot(a, b).to_bits() == py._hypot(ap, bp).to_bits()

        # IntervalArray methods + array.array / memoryview
        arr = IntervalArray(_f64(alo[:10]), _f64(ahi[:10]))
        arr_c = IntervalArray(_f64(clo[:10]), _f64(chi[:10]))
        arr_b = IntervalArray(_f64(blo[:10]), _f64(bhi[:10]))
        assert all(arr.sin()[i].same_bits(arr[i].sin()) for i in range(10))
        assert all(arr.cos()[i].same_bits(arr[i].cos()) for i in range(10))
        assert all(arr_c.acos()[i].same_bits(arr_c[i].acos()) for i in range(10))
        assert all(arr.atan2(arr_b)[i].same_bits(atan2(arr[i], arr_b[i])) for i in range(10))
        assert all(arr.hypot(arr_b)[i].same_bits(hypot(arr[i], arr_b[i])) for i in range(10))

        # batch_acos errstate
        with errstate(invalid="raise"):
            with pytest.raises(FloatingPointError):
                batch_acos(_f64([0.5, 1.5]), _f64([0.6, 2.0]))


# ================================================================== 2. Export Helpers

class TestExportHelpers:
    @pytest.mark.parametrize("bname", ivmod.available_backends())
    def test_to_scaled_int_and_rat_bounds(self, bname):
        impl = ivmod.load_backend(bname)
        I = impl.Interval64
        cases = [
            I(0.0, 0.0),
            I(-0.0, 0.0),
            I(0.5, 1.25),
            I("0.1"),
            I("-0.1", "0.1"),
            I(1, 3) / I(3),
            I(-100.125, -0.0001),
            I(5e-324, 1e-300),
            I(1e50, 1e50),
        ]
        for iv in cases:
            (ln, ld), (hn, hd) = iv.to_rat_bounds()
            assert ld > 0 and hd > 0
            assert math.gcd(abs(ln), ld) == 1
            assert math.gcd(abs(hn), hd) == 1
            assert Fraction(ln, ld) == Fraction(iv.lo)
            assert Fraction(hn, hd) == Fraction(iv.hi)

            for scale in (1, 1_000, 1_000_000, 10**9):
                lo_i, hi_i = iv.to_scaled_int(scale)
                assert isinstance(lo_i, int) and isinstance(hi_i, int)
                f_lo, f_hi = Fraction(iv.lo), Fraction(iv.hi)
                # Sound outward rounding
                assert Fraction(lo_i, scale) <= f_lo
                assert f_hi <= Fraction(hi_i, scale)
                # Tightness (exact floor / ceil)
                assert Fraction(lo_i + 1, scale) > f_lo
                assert Fraction(hi_i - 1, scale) < f_hi

        # Exact float 0.1 * 1_000_000: binary64 0.1 > 1/10, so floor=100000, ceil=100001
        lo_i, hi_i = I(0.1).to_scaled_int(1_000_000)
        assert (lo_i, hi_i) == (100000, 100001)
        # Exact decimal "0.1" encloses 1/10: lo < 0.1 < hi -> (99999, 100001)
        assert I("0.1").to_scaled_int(1_000_000) == (99999, 100001)

        # Error cases
        for bad_iv in (I.invalid(), I(0.0, math.inf), I(-math.inf, 0.0), I.whole()):
            with pytest.raises(ValueError):
                bad_iv.to_rat_bounds()
            with pytest.raises(ValueError):
                bad_iv.to_scaled_int(1000)

        for bad_scale in (0, -1, -1000):
            with pytest.raises(ValueError):
                I(1.0).to_scaled_int(bad_scale)
        for bad_type in (True, False, 1.5, "1000", None):
            with pytest.raises(TypeError):
                I(1.0).to_scaled_int(bad_type)


# ================================================================== 3. Geometry Kernels

class TestGeometryPhase1:
    def _rand_vecs(self, rng, n, lo=-5.0, hi=5.0, max_w=0.2):
        def mk():
            a = np.array([rng.uniform(lo, hi) for _ in range(n)], dtype=np.float64)
            b = a + np.array([rng.uniform(0.0, max_w) for _ in range(n)], dtype=np.float64)
            return a, b
        return mk(), mk(), mk()

    def test_norm2_hypot3_det3x3_sum(self):
        rng = random.Random(303)
        n = 300
        (axl, axh), (ayl, ayh), (azl, azh) = self._rand_vecs(rng, n)
        (bxl, bxh), (byl, byh), (bzl, bzh) = self._rand_vecs(rng, n)
        (cxl, cxh), (cyl, cyh), (czl, czh) = self._rand_vecs(rng, n)

        n2l, n2h = batch_norm2(axl, axh, ayl, ayh, azl, azh)
        h3l, h3h = batch_hypot3(axl, axh, ayl, ayh, azl, azh)
        dtl, dth = batch_det3x3(axl, axh, ayl, ayh, azl, azh,
                                bxl, bxh, byl, byh, bzl, bzh,
                                cxl, cxh, cyl, cyh, czl, czh)
        assert batch_triple_product is batch_det3x3
        assert batch.triple_product is batch.det3x3

        py = ivmod.load_backend("python")
        pn2l, pn2h = _f64([0.0] * n), _f64([0.0] * n)
        ph3l, ph3h = _f64([0.0] * n), _f64([0.0] * n)
        pdtl, pdth = _f64([0.0] * n), _f64([0.0] * n)
        py._batch_norm2(axl, axh, ayl, ayh, azl, azh, pn2l, pn2h)
        py._batch_hypot3(axl, axh, ayl, ayh, azl, azh, ph3l, ph3h)
        py._batch_det3x3(axl, axh, ayl, ayh, azl, azh,
                         bxl, bxh, byl, byh, bzl, bzh,
                         cxl, cxh, cyl, cyh, czl, czh, pdtl, pdth)

        for i in range(n):
            assert n2l[i] >= 0.0 and h3l[i] >= 0.0
            assert Interval64(n2l[i], n2h[i]).same_bits(Interval64(pn2l[i], pn2h[i]))
            assert Interval64(h3l[i], h3h[i]).same_bits(Interval64(ph3l[i], ph3h[i]))
            assert Interval64(dtl[i], dth[i]).same_bits(Interval64(pdtl[i], pdth[i]))

        # hypot3 overflow & underflow safety
        bl, bh = batch_hypot3(_f64([1e300]), _f64([1e300]), _f64([1e300]), _f64([1e300]), _f64([1e300]), _f64([1e300]))
        assert math.isfinite(bl[0]) and math.isfinite(bh[0])
        tl, th = batch_hypot3(_f64([1e-300]), _f64([1e-300]), _f64([1e-300]), _f64([1e-300]), _f64([1e-300]), _f64([1e-300]))
        assert tl[0] > 0.0 and th[0] >= tl[0]

        # batch_sum & IntervalArray.sum
        assert batch_sum(_f64([]), _f64([])) == Interval64(0.0, 0.0)
        assert IntervalArray(_f64([]), _f64([])).sum() == Interval64(0.0, 0.0)
        ones = IntervalArray.from_intervals([Interval64("0.1")] * 1000)
        s = ones.sum()
        assert Fraction(100) in s
        assert s.same_bits(batch_sum(ones.lo, ones.hi))
        # Exact Fraction check on random 500 elements
        arr = IntervalArray(axl, axh)
        s_arr = arr.sum()
        s_lo_exact = sum(Fraction(float(v)) for v in axl)
        s_hi_exact = sum(Fraction(float(v)) for v in axh)
        assert Fraction(s_arr.lo) <= s_lo_exact and s_hi_exact <= Fraction(s_arr.hi)
        # inf + (-inf) invalid policy
        with errstate(invalid="raise"):
            with pytest.raises(FloatingPointError):
                batch_sum(_f64([math.inf, -math.inf]), _f64([math.inf, -math.inf]))

    def test_point_segment_dist2_soundness_and_degenerate(self):
        # Exact cases
        assert point_segment_dist2((0.5, 2.0, 0.0), (0, 0, 0), (1, 0, 0)) == Interval64(4.0)
        assert point_segment_dist2((-1.0, 0.0, 0.0), (0, 0, 0), (1, 0, 0)) == Interval64(1.0)
        assert point_segment_dist2((3.0, 0.0, 0.0), (0, 0, 0), (1, 0, 0)) == Interval64(4.0)
        # Degenerate zero-length segment
        d0 = point_segment_dist2((1.0, 2.0, 3.0), (1.0, 2.0, 0.0), (1.0, 2.0, 0.0))
        assert d0 == Interval64(9.0)
        # Near-degenerate widened segment whose endpoints overlap
        dn = point_segment_dist2((0.0, 2.0, 0.0), ((-0.1, 0.1), 0.0, 0.0), ((-0.1, 0.1), 0.0, 0.0))
        assert dn.is_valid and dn.lo >= 0.0 and 4.0 in dn

        # Monte Carlo soundness + C vs Python + batch parity
        rng = random.Random(404)
        n = 300
        pts_p = self._rand_vecs(rng, n, max_w=0.3)
        pts_a = self._rand_vecs(rng, n, max_w=0.3)
        pts_b = self._rand_vecs(rng, n, max_w=0.3)
        # Inject degenerate cases
        for i in range(0, 20):
            for c in range(3):
                pts_b[c][0][i] = pts_a[c][0][i]
                pts_b[c][1][i] = pts_a[c][1][i]

        out_lo, out_hi = batch_point_segment_dist2(
            pts_p[0][0], pts_p[0][1], pts_p[1][0], pts_p[1][1], pts_p[2][0], pts_p[2][1],
            pts_a[0][0], pts_a[0][1], pts_a[1][0], pts_a[1][1], pts_a[2][0], pts_a[2][1],
            pts_b[0][0], pts_b[0][1], pts_b[1][0], pts_b[1][1], pts_b[2][0], pts_b[2][1],
        )
        py = ivmod.load_backend("python")
        plo, phi = _f64([0.0] * n), _f64([0.0] * n)
        py._batch_point_segment_dist2(
            pts_p[0][0], pts_p[0][1], pts_p[1][0], pts_p[1][1], pts_p[2][0], pts_p[2][1],
            pts_a[0][0], pts_a[0][1], pts_a[1][0], pts_a[1][1], pts_a[2][0], pts_a[2][1],
            pts_b[0][0], pts_b[0][1], pts_b[1][0], pts_b[1][1], pts_b[2][0], pts_b[2][1],
            plo, phi,
        )
        for i in range(n):
            iv = Interval64(out_lo[i], out_hi[i])
            assert iv.is_valid and iv.lo >= 0.0
            assert iv.same_bits(Interval64(plo[i], phi[i]))
            for _ in range(15):
                pr = tuple(rng.uniform(pts_p[c][0][i], pts_p[c][1][i]) for c in range(3))
                ar = tuple(rng.uniform(pts_a[c][0][i], pts_a[c][1][i]) for c in range(3))
                br = tuple(rng.uniform(pts_b[c][0][i], pts_b[c][1][i]) for c in range(3))
                d2 = _exact_pt_seg_dist2(pr, ar, br)
                assert iv.lo - 1e-12 <= d2 <= iv.hi + 1e-12, f"seg dist2 unsound at {i}: {d2} not in {iv}"

    def test_point_triangle_dist2_soundness_and_degenerate(self):
        # Exact interior projection
        assert point_triangle_dist2((0.25, 0.25, 3.0), (0, 0, 0), (1, 0, 0), (0, 1, 0)) == Interval64(9.0)
        # Outside -> closest to vertex (0, 0, 0)
        assert point_triangle_dist2((-1.0, -1.0, 0.0), (0, 0, 0), (1, 0, 0), (0, 1, 0)) == Interval64(2.0)
        # Degenerate collinear triangle
        dc = point_triangle_dist2((0.5, 2.0, 0.0), (0, 0, 0), (0.5, 0, 0), (1, 0, 0))
        assert dc.is_valid and dc.lo >= 0.0 and 4.0 in dc
        # All vertices coincident
        dz = point_triangle_dist2((1.0, 2.0, 3.0), (1, 2, 0), (1, 2, 0), (1, 2, 0))
        assert dz == Interval64(9.0)

        rng = random.Random(505)
        n = 300
        pts_p = self._rand_vecs(rng, n, max_w=0.25)
        pts_a = self._rand_vecs(rng, n, max_w=0.25)
        pts_b = self._rand_vecs(rng, n, max_w=0.25)
        pts_c = self._rand_vecs(rng, n, max_w=0.25)
        # Inject collinear / degenerate triangles
        for i in range(0, 20):
            for c in range(3):
                pts_c[c][0][i] = 0.5 * (pts_a[c][0][i] + pts_b[c][0][i])
                pts_c[c][1][i] = 0.5 * (pts_a[c][1][i] + pts_b[c][1][i])

        out_lo, out_hi = batch_point_triangle_dist2(
            pts_p[0][0], pts_p[0][1], pts_p[1][0], pts_p[1][1], pts_p[2][0], pts_p[2][1],
            pts_a[0][0], pts_a[0][1], pts_a[1][0], pts_a[1][1], pts_a[2][0], pts_a[2][1],
            pts_b[0][0], pts_b[0][1], pts_b[1][0], pts_b[1][1], pts_b[2][0], pts_b[2][1],
            pts_c[0][0], pts_c[0][1], pts_c[1][0], pts_c[1][1], pts_c[2][0], pts_c[2][1],
        )
        py = ivmod.load_backend("python")
        plo, phi = _f64([0.0] * n), _f64([0.0] * n)
        py._batch_point_triangle_dist2(
            pts_p[0][0], pts_p[0][1], pts_p[1][0], pts_p[1][1], pts_p[2][0], pts_p[2][1],
            pts_a[0][0], pts_a[0][1], pts_a[1][0], pts_a[1][1], pts_a[2][0], pts_a[2][1],
            pts_b[0][0], pts_b[0][1], pts_b[1][0], pts_b[1][1], pts_b[2][0], pts_b[2][1],
            pts_c[0][0], pts_c[0][1], pts_c[1][0], pts_c[1][1], pts_c[2][0], pts_c[2][1],
            plo, phi,
        )
        for i in range(n):
            iv = Interval64(out_lo[i], out_hi[i])
            assert iv.is_valid and iv.lo >= 0.0
            assert iv.same_bits(Interval64(plo[i], phi[i]))
            for _ in range(15):
                pr = tuple(rng.uniform(pts_p[c][0][i], pts_p[c][1][i]) for c in range(3))
                ar = tuple(rng.uniform(pts_a[c][0][i], pts_a[c][1][i]) for c in range(3))
                br = tuple(rng.uniform(pts_b[c][0][i], pts_b[c][1][i]) for c in range(3))
                cr = tuple(rng.uniform(pts_c[c][0][i], pts_c[c][1][i]) for c in range(3))
                d2 = _exact_pt_tri_dist2(pr, ar, br, cr)
                assert iv.lo - 1e-11 <= d2 <= iv.hi + 1e-11, f"tri dist2 unsound at {i}: {d2} not in {iv}"

    def test_segment_and_ray_triangle_intersect(self):
        tri = ((0, 0, 0), (1, 0, 0), (0, 1, 0))
        # Strict interior hit
        cls, t = segment_triangle_intersect((0.25, 0.25, -1), (0.25, 0.25, 1), *tri, return_t=True)
        assert cls == INTERSECTS and 0.5 in t
        cls, t = ray_triangle_intersect((0.25, 0.25, -1), (0, 0, 2), *tri, return_t=True)
        assert cls == INTERSECTS and 0.5 in t

        # Strict misses
        assert segment_triangle_intersect((2.0, 2.0, -1), (2.0, 2.0, 1), *tri) == DISJOINT
        cls, t = segment_triangle_intersect((0.25, 0.25, 1), (0.25, 0.25, 2), *tri, return_t=True)
        assert cls == DISJOINT and t is None
        assert ray_triangle_intersect((0.25, 0.25, 1), (0, 0, 1), *tri) == DISJOINT
        # Parallel offset above triangle (det == 0, plane-side disjoint)
        assert segment_triangle_intersect((0, 0, 5), (1, 1, 5), *tri) == DISJOINT
        assert ray_triangle_intersect((0, 0, 5), (1, 1, 0), *tri) == DISJOINT

        # Grazing edge / vertex / coplanar / endpoint -> conservatively INDETERMINATE
        assert segment_triangle_intersect((0.5, 0.0, -1), (0.5, 0.0, 1), *tri) == INDETERMINATE
        assert segment_triangle_intersect((0.0, 0.0, -1), (0.0, 0.0, 1), *tri) == INDETERMINATE
        assert segment_triangle_intersect((0.0, 0.0, 0), (0.5, 0.5, 0), *tri) == INDETERMINATE
        assert segment_triangle_intersect((0.25, 0.25, 0), (0.25, 0.25, 1), *tri) == INDETERMINATE
        assert ray_triangle_intersect((0.5, 0.0, -1), (0, 0, 1), *tri) == INDETERMINATE
        assert ray_triangle_intersect((0.0, 0.0, 0), (1, 1, 0), *tri) == INDETERMINATE

        # Randomized Monte Carlo soundness + batch C vs Python parity
        rng = random.Random(606)
        n = 300
        p0 = self._rand_vecs(rng, n, lo=-2.0, hi=2.0, max_w=0.1)
        p1 = self._rand_vecs(rng, n, lo=-2.0, hi=2.0, max_w=0.1)
        ta = self._rand_vecs(rng, n, lo=-2.0, hi=2.0, max_w=0.1)
        tb = self._rand_vecs(rng, n, lo=-2.0, hi=2.0, max_w=0.1)
        tc = self._rand_vecs(rng, n, lo=-2.0, hi=2.0, max_w=0.1)

        s_lab, s_tlo, s_thi = batch_segment_triangle_intersect(
            p0[0][0], p0[0][1], p0[1][0], p0[1][1], p0[2][0], p0[2][1],
            p1[0][0], p1[0][1], p1[1][0], p1[1][1], p1[2][0], p1[2][1],
            ta[0][0], ta[0][1], ta[1][0], ta[1][1], ta[2][0], ta[2][1],
            tb[0][0], tb[0][1], tb[1][0], tb[1][1], tb[2][0], tb[2][1],
            tc[0][0], tc[0][1], tc[1][0], tc[1][1], tc[2][0], tc[2][1],
            return_t=True,
        )
        r_lab, r_tlo, r_thi = batch_ray_triangle_intersect(
            p0[0][0], p0[0][1], p0[1][0], p0[1][1], p0[2][0], p0[2][1],
            p1[0][0], p1[0][1], p1[1][0], p1[1][1], p1[2][0], p1[2][1],
            ta[0][0], ta[0][1], ta[1][0], ta[1][1], ta[2][0], ta[2][1],
            tb[0][0], tb[0][1], tb[1][0], tb[1][1], tb[2][0], tb[2][1],
            tc[0][0], tc[0][1], tc[1][0], tc[1][1], tc[2][0], tc[2][1],
            return_t=True,
        )