"""Tests for the centered (mean-value) form helpers."""
from __future__ import annotations

import array
import math
import random
from fractions import Fraction

import mpmath as mp
import numpy as np
import pytest

import realfp
from realfp import (Interval64, IntervalArray, batch_centered_form, centered_form,
                    errstate, mean_value_form)
from realfp import interval as ivmod

mp.mp.dps = 40
F = Fraction


def _f64(xs):
    return array.array("d", xs)


def _ivs(pairs):
    return [Interval64(a, b) for a, b in pairs]


# ------------------------------------------------------------ basic behaviour

@pytest.mark.parametrize("bname", ivmod.available_backends())
def test_basic_and_validation(bname):
    impl = ivmod.load_backend(bname)
    assert mean_value_form is centered_form
    x = _ivs([(0.9, 1.1), (1.9, 2.1)])
    g = _ivs([(1.9, 2.1), (0.9, 1.1)])   # d(xy)/dx = y, d(xy)/dy = x
    r = centered_form(Interval64(2.0), g, x)
    # 2 + [1.9,2.1]*[-0.1,0.1] + [0.9,1.1]*[-0.1,0.1]
    assert F(r.lo) <= F(2) - F(0.21) - F(0.11) and F(2) + F(0.21) + F(0.11) <= F(r.hi)
    assert r.same_bits(batch_centered_form(Interval64(2.0), IntervalArray.from_intervals(g), None,
                                           IntervalArray.from_intervals(x), None))
    # empty
    assert centered_form(Interval64(3.0), [], []) == Interval64(3.0)
    assert centered_form(Interval64(3.0), [], [], direct=Interval64(0.0, 2.0)).is_invalid
    assert centered_form(Interval64(3.0), [], [], direct=Interval64(2.0, 4.0)) == Interval64(3.0)
    assert batch_centered_form(Interval64(1.0), _f64([]), _f64([]), _f64([]), _f64([])) == Interval64(1.0)
    # explicit mid, including endpoints and exact numbers
    r2 = centered_form(Interval64(0.9 * 1.9), g, x, mid=[0.9, 2])
    assert r2.is_valid
    with pytest.raises(ValueError):
        centered_form(Interval64(2.0), g, x, mid=[1.5, 2.0])
    with pytest.raises(ValueError):
        centered_form(Interval64(2.0), g, x, mid=[math.nan, 2.0])
    with pytest.raises(ValueError):
        centered_form(Interval64(2.0), g, x, mid=[1.0])
    with pytest.raises(ValueError):
        centered_form(Interval64(2.0), g, x[:1])
    with pytest.raises(ValueError):
        centered_form(Interval64(2.0), g, x, mid=[F(1, 3), 2.0])
    # invalid inputs propagate silently
    bad = centered_form(Interval64.invalid(), g, x)
    assert bad.is_invalid
    assert centered_form(Interval64(2.0), [Interval64.invalid(), g[1]], x).is_invalid
    # unbounded X with default mid is fine and sound
    xu = [Interval64(1.0, math.inf)]
    ru = centered_form(Interval64(1.0), [Interval64(2.0, math.inf)], xu)  # f = x^2, f(m)=m^2, G=[2, inf]
    assert ru.is_valid and ru.lo <= 1.0
    # numpy inputs
    gn = IntervalArray.from_intervals(g)
    xn = IntervalArray.from_intervals(x)
    assert batch_centered_form(2.0, np.asarray(gn.lo), np.asarray(gn.hi),
                               np.asarray(xn.lo), np.asarray(xn.hi)).same_bits(r)
    assert realfp.batch.centered_form(Interval64(2.0), gn, xn).same_bits(r)


def test_new_invalid_policy():
    with errstate(invalid="raise"):
        with pytest.raises(FloatingPointError):
            # whole * [0,0] does not create invalid; inf - inf does: X = [inf, inf], m finite
            centered_form(Interval64(0.0), [Interval64(1.0)], [Interval64(1.0)], direct=Interval64(5.0, 6.0))


# ------------------------------------------------------------ parity C vs Python

def _rand_case(rng, n, wide=False):
    xs, gs, ms = [], [], []
    for _ in range(n):
        lo = rng.uniform(-5, 5)
        w = rng.choice([0.0, 1e-9, 0.01, 0.5, 3.0]) if not wide else rng.uniform(0, 20)
        hi = lo + w
        xs.append((lo, hi))
        glo = rng.uniform(-3, 3)
        gs.append((glo, glo + rng.uniform(0, 2)))
        ms.append(rng.uniform(lo, hi) if hi > lo else lo)
    return xs, gs, ms


def test_parity_c_vs_python():
    c = ivmod.load_backend("c") if "c" in ivmod.available_backends() else None
    p = ivmod.load_backend("python")
    if c is None:
        pytest.skip("no C backend")
    rng = random.Random(7)
    for n in (0, 1, 2, 17, 300, 5000):
        xs, gs, ms = _rand_case(rng, n, wide=(n == 17))
        for mids in (None, _f64(ms)):
            for direct in (None, c.Interval64(-1e3, 1e3), c.Interval64(0.0, 0.0)):
                args_c = (c.Interval64(-0.3, 0.7), _f64([g[0] for g in gs]), _f64([g[1] for g in gs]),
                          _f64([x[0] for x in xs]), _f64([x[1] for x in xs]), mids,
                          None if direct is None else direct)
                pd = None if direct is None else p.Interval64(direct.lo, direct.hi)
                args_p = (p.Interval64(-0.3, 0.7),) + args_c[1:6] + (pd,)
                rc = c._centered_form(*args_c)
                rp = p._centered_form(*args_p)
                assert rc[1:] == rp[1:]
                assert rc[0].to_bits() == rp[0].to_bits(), (n, mids is None, direct)


# ------------------------------------------------------------ soundness

def _mp(v):
    # mpmath < 1.4 cannot build an mpf from a Fraction; the numerator /
    # denominator form works on every mpmath version and is exact for the
    # dyadic rationals used here (float values) at dps = 40.
    q = F(v)
    return mp.mpf(q.numerator) / mp.mpf(q.denominator)


def _check_poly_xy(rng, trials=200):
    """f = x*y - x^2 on boxes; gradient (y - 2x, x)."""
    for _ in range(trials):
        xs, _, ms = _rand_case(rng, 2)
        X, Y = Interval64(*xs[0]), Interval64(*xs[1])
        m = ms if rng.random() < 0.5 else None
        mv = m if m is not None else [X.mid(), Y.mid()]
        fm = Interval64(mv[0]) * Interval64(mv[1]) - Interval64(mv[0]).sqr()
        g = [Y - 2 * X, X]
        direct = X * Y - X.sqr() if rng.random() < 0.5 else None
        r = centered_form(fm, g, [X, Y], mid=m, direct=direct)
        for _ in range(10):
            px = rng.uniform(X.lo, X.hi)
            py = rng.uniform(Y.lo, Y.hi)
            v = _mp(px) * _mp(py) - _mp(px) ** 2
            assert _mp(r.lo) <= v <= _mp(r.hi)


def _check_sincos(rng, trials=150):
    """f = sin(x) * cos(y); gradient (cos x cos y, -sin x sin y)."""
    for _ in range(trials):
        xs, _, ms = _rand_case(rng, 2)
        xs = [(a / 2, a / 2 + (b - a) / 2) for a, b in xs]
        ms = [(a + b) / 2 for a, b in xs]
        X, Y = Interval64(*xs[0]), Interval64(*xs[1])
        fm = Interval64(math.sin(ms[0]) * math.cos(ms[1]))
        # math.sin is ~1 ulp; widen f_mid by a few ulps to be safe
        fm = Interval64(math.nextafter(math.nextafter(fm.lo, -math.inf), -math.inf),
                        math.nextafter(math.nextafter(fm.hi, math.inf), math.inf))
        g = [X.cos() * Y.cos(), -(X.sin() * Y.sin())]
        r = centered_form(fm, g, [X, Y], mid=ms)
        for _ in range(8):
            px = rng.uniform(X.lo, X.hi)
            py = rng.uniform(Y.lo, Y.hi)
            v = mp.sin(_mp(px)) * mp.cos(_mp(py))
            assert _mp(r.lo) <= v <= _mp(r.hi)


def _signed_vol6(pts):
    """6 * signed volume of tetra fan for triangles (p0, p1, p2): sum det(p0, p1, p2)."""
    s = 0
    for p0, p1, p2 in pts:
        s += (p0[0] * (p1[1] * p2[2] - p1[2] * p2[1]) + p0[1] * (p1[2] * p2[0] - p1[0] * p2[2])
              + p0[2] * (p1[0] * p2[1] - p1[1] * p2[0]))
    return s


def _check_trilinear(rng, trials=60):
    for _ in range(trials):
        T = rng.randint(1, 6)
        base = [[rng.uniform(-2, 2) for _ in range(3)] for _ in range(3 * T)]
        w = rng.uniform(0.001, 0.05)
        boxes = [[(v - w, v + w) for v in p] for p in base]
        flat_x = [Interval64(*b) for p in boxes for b in p]
        mids = [x.mid() for x in flat_x]
        # gradient of det(a,b,c) wrt a = b x c, wrt b = c x a, wrt c = a x b
        def cross(u, v):
            return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
        grad = []
        fm = 0.0
        P = [flat_x[9 * t:9 * t + 9] for t in range(T)]
        for a, b, c in [(q[0:3], q[3:6], q[6:9]) for q in P]:
            fm += _mid_det(a, b, c)
            for comp in cross(b, c) + cross(c, a) + cross(a, b):
                grad.append(comp)
        fmv = Interval64(fm)
        fmv = Interval64(math.nextafter(fmv.lo, -math.inf), math.nextafter(fmv.hi, math.inf))
        r = centered_form(fmv, grad, flat_x)
        for _ in range(6):
            pts = [[tuple(rng.uniform(b[0], b[1]) for b in p) for p in boxes[3 * t:3 * t + 3]] for t in range(T)]
            v = sum(F(p0[0]) * (F(p1[1]) * F(p2[2]) - F(p1[2]) * F(p2[1]))
                    + F(p0[1]) * (F(p1[2]) * F(p2[0]) - F(p1[0]) * F(p2[2]))
                    + F(p0[2]) * (F(p1[0]) * F(p2[1]) - F(p1[1]) * F(p2[0])) for p0, p1, p2 in pts)
            assert F(r.lo) <= v <= F(r.hi)


def _mid_det(a, b, c):
    a, b, c = [v.mid() for v in a], [v.mid() for v in b], [v.mid() for v in c]
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) + a[1] * (b[2] * c[0] - b[0] * c[2])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def test_soundness_random():
    rng = random.Random(99)
    _check_poly_xy(rng)
    _check_sincos(rng)
    _check_trilinear(rng)


def test_large_n_and_nonfinite():
    rng = random.Random(5)
    n = 20000
    xs, gs, ms = _rand_case(rng, n)
    X = _ivs(xs)
    G = _ivs(gs)
    fm = Interval64(-1.0, 1.0)
    r = centered_form(fm, G, X)
    exact_lo = F(-1.0)
    exact_hi = F(1.0)
    for (gl, gh), (xl, xh) in zip(gs, xs):
        m = Interval64(xl, xh).mid()
        d = (F(xl) - F(m), F(xh) - F(m))
        prods = [F(g) * dd for g in (gl, gh) for dd in d]
        exact_lo += min(prods)
        exact_hi += max(prods)
    assert F(r.lo) <= exact_lo and exact_hi <= F(r.hi)
    # non-finite gradient / box: sound, no crash
    rn = centered_form(Interval64(0.0), [Interval64(-math.inf, 1.0), Interval64(1.0)],
                       [Interval64(-1.0, 1.0), Interval64(-math.inf, math.inf)])
    assert rn.is_valid
    ri = centered_form(Interval64(0.0), [Interval64(1.0)], [Interval64.invalid()])
    assert ri.is_invalid


# ------------------------------------------------------------ tightness

def _naive_det_sum(P):
    s = Interval64(0.0)
    for a, b, c in P:
        bc = [b[1] * c[2] - b[2] * c[1], b[2] * c[0] - b[0] * c[2], b[0] * c[1] - b[1] * c[0]]
        s = s + (a[0] * bc[0] + a[1] * bc[1] + a[2] * bc[2])
    return s


def _centered_det_sum(P):
    flat = [v for tri in P for p in tri for v in p]
    mids = [v.mid() for v in flat]
    fm = 0.0
    for a, b, c in P:
        fm += _mid_det(a, b, c)
    fmv = Interval64(fm)
    fmv = Interval64(math.nextafter(fmv.lo, -math.inf), math.nextafter(fmv.hi, math.inf))

    def cross(u, v):
        return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
    grad = []
    for a, b, c in P:
        grad += cross(b, c) + cross(c, a) + cross(a, b)
    direct = _naive_det_sum(P)
    return centered_form(fmv, grad, flat), centered_form(fmv, grad, flat, direct=direct), direct


def _mesh_case(rng, nv, nt, w, shift=0.0):
    """Closed fan of nt triangles around shared vertices (each interior edge shared by 2 triangles)."""
    verts = [[rng.uniform(-1, 1), rng.uniform(-1, 1), rng.uniform(-0.3, 0.3)] for _ in range(nv)]
    center = [rng.uniform(-0.2, 0.2) for _ in range(3)]
    apex = [0.0, 0.0, 1.0]
    tris = []
    for i in range(nv):
        j = (i + 1) % nv
        tris.append((center, verts[i], verts[j]))
        tris.append((apex, verts[j], verts[i]))
    ivs = {id(p): [Interval64(v + shift - w, v + shift + w) for v in p] for p in [center, apex] + verts}
    return [[ivs[id(p)] for p in tri] for tri in tris]


def _mesh_centered(P, w_direct=True):
    """Centered form over the distinct vertex coordinates (shared vertices = shared variables)."""
    # flatten with identity by object: vertices are distinct lists; rebuild index by position id
    ids = {}
    order = []
    idx = []
    for tri in P:
        for p in tri:
            key = id(p)
            if key not in ids:
                ids[key] = len(order)
                order.append(p)
            idx.append(ids[key])
    flat = [v for p in order for v in p]
    mids = [v.mid() for v in flat]
    grad = [Interval64(0.0) for _ in flat]
    fm = 0.0

    def cross(u, v):
        return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
    for t, (a, b, c) in enumerate(P):
        fm += _mid_det(a, b, c)
        comps = cross(b, c) + cross(c, a) + cross(a, b)
        for j in range(3):
            for k in range(3):
                vi = idx[3 * t + j]
                grad[3 * vi + k] = grad[3 * vi + k] + comps[3 * j + k]
    fmv = Interval64(fm)
    fmv = Interval64(math.nextafter(fmv.lo, -math.inf), math.nextafter(fmv.hi, math.inf))
    direct = _naive_det_sum(P)
    return centered_form(fmv, grad, flat), centered_form(fmv, grad, flat, direct=direct), direct, flat, grad, fmv


def test_dependency_reduction_trilinear():
    rng = random.Random(11)
    report = []
    for w in (0.001, 0.01):
        # translated away from the origin: naive evaluation loses the cancellation of shared vertices
        P = _mesh_case(rng, 64, 128, w, shift=10.0)
        cf, cfd, naive, flat, grad, fmv = _mesh_centered(P)
        wn, wc, wcd = naive.hi - naive.lo, cf.hi - cf.lo, cfd.hi - cfd.lo
        report.append((w, wn, wc, wcd, wn / wc))
        assert wc < wn / 5, (w, wn, wc)
        assert wcd <= wc and wcd <= wn
        # soundness against exact Fraction samples of the shared vertices
        for _ in range(20):
            vals = {}
            samp = []
            for tri in P:
                st = []
                for p in tri:
                    if id(p) not in vals:
                        vals[id(p)] = tuple(rng.uniform(v.lo, v.hi) for v in p)
                    st.append(vals[id(p)])
                samp.append(st)
            v = sum(F(p0[0]) * (F(p1[1]) * F(p2[2]) - F(p1[2]) * F(p2[1]))
                    + F(p0[1]) * (F(p1[2]) * F(p2[0]) - F(p1[0]) * F(p2[2]))
                    + F(p0[2]) * (F(p1[0]) * F(p2[1]) - F(p1[1]) * F(p2[0])) for p0, p1, p2 in samp)
            assert F(cfd.lo) <= v <= F(cfd.hi)
    print("tightness (w, naive width, centered width, centered&direct width, ratio):", report)
