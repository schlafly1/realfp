"""Robust geometric predicates (realfp.predicates).

Each point predicate evaluates the determinant in outward-rounded Interval64
(fixed evaluation order, identical across C, Python, and WASM bindings) as a fast
sound filter, and falls back to exact arithmetic whenever the interval contains 0
(degenerate, near-degenerate, overflow, or underflow).  Because every Interval64
operation encloses the exact real result, a definite filter sign is always exact;
the exact fallback decides the rest, so these functions never return a wrong sign.

Predicates (Section 14 of the Python API design):
  orient2d(a, b, c)        -> -1, 0, +1   det([a - c, b - c])
  orient3d(a, b, c, d)     -> -1, 0, +1   det([a - d, b - d, c - d])
  incircle(a, b, c, d)     -> -1, 0, +1   det([p - d, |p - d|^2] for p in a, b, c)
  insphere(a, b, c, d, e)  -> -1, 0, +1   det([p - e, |p - e|^2] for p in a, b, c, d)
  plane_side(plane, point) -> -1, 0, +1   ((a*x + b*y) + c*z) + d

Orientation conventions:
  * orient2d(a, b, c) > 0 iff (a, b, c) are counterclockwise.
  * incircle(a, b, c, d) > 0 iff d is inside the circle through (a, b, c) when
    orient2d(a, b, c) > 0.
  * insphere(a, b, c, d, e) > 0 iff e is inside the sphere through (a, b, c, d)
    when orient3d(a, b, c, d) > 0.

Interval-input variants (``orient2d_iv``, ``orient3d_iv``, ``incircle_iv``,
``insphere_iv``, ``plane_side_iv``) accept points whose coordinates are
``Interval64`` (or ``(lo, hi)`` pairs / numbers) and return ``+1`` (lo > 0),
``-1`` (hi < 0), ``0`` (exact ``[0, 0]``), or ``"uncertain"``.

Batch variants (``orient2d_batch``, ``orient3d_batch``, ``incircle_batch``,
``insphere_batch`` and ``*_iv_batch``) accept C-contiguous float64 buffers of
shape ``(n, dim)`` (or length ``dim`` to broadcast a single point) and return an
int8 buffer (numpy ``int8`` array if any input is a numpy array, otherwise
``array.array('b')``).  In ``*_iv_batch``, ``2`` (``UNCERTAIN``) means uncertain.
"""
from __future__ import annotations

import array
import math
import sys
from fractions import Fraction
from typing import Sequence, Union

from . import interval as _ivmod
from .interval import Interval64

__all__ = [
    "UNCERTAIN",
    "orient2d", "orient3d", "incircle", "insphere", "plane_side",
    "orient2d_iv", "orient3d_iv", "incircle_iv", "insphere_iv", "plane_side_iv",
    "orient2d_batch", "orient3d_batch", "incircle_batch", "insphere_batch",
    "orient2d_iv_batch", "orient3d_iv_batch", "incircle_iv_batch", "insphere_iv_batch",
]

UNCERTAIN: int = 2
_RF_PRED_INVALID: int = -2


def _c_impl():
    impl = _ivmod._impl
    return impl if hasattr(impl, "_pred_orient2d") else None


def _check_pt(p, dim: int, name: str):
    if len(p) != dim:
        raise ValueError(f"{name} must have length {dim}, got {len(p)}")
    out = tuple(float(v) for v in p)
    for v in out:
        if not math.isfinite(v):
            raise ValueError(f"{name} contains non-finite coordinate {v!r}")
    return out


def _to_iv(x) -> Interval64:
    if isinstance(x, Interval64):
        return x
    if isinstance(x, tuple) and len(x) == 2:
        return Interval64(x[0], x[1])
    return Interval64(x)


def _check_iv_pt(p, dim: int, name: str):
    if len(p) != dim:
        raise ValueError(f"{name} must have length {dim}, got {len(p)}")
    return tuple(_to_iv(v) for v in p)


def _iv_result(r: Interval64) -> Union[int, str]:
    s = r.sign()
    return "uncertain" if s is None else s


def _sign_frac(q: Fraction) -> int:
    if q > 0:
        return 1
    if q < 0:
        return -1
    return 0


# ------------------------------------------------------------------ exact fallbacks (Python)

def _orient2d_exact(a, b, c) -> int:
    ax, ay = Fraction(a[0]), Fraction(a[1])
    bx, by = Fraction(b[0]), Fraction(b[1])
    cx, cy = Fraction(c[0]), Fraction(c[1])
    return _sign_frac((ax - cx) * (by - cy) - (ay - cy) * (bx - cx))


def _orient3d_exact(a, b, c, d) -> int:
    ax, ay, az = Fraction(a[0]), Fraction(a[1]), Fraction(a[2])
    bx, by, bz = Fraction(b[0]), Fraction(b[1]), Fraction(b[2])
    cx, cy, cz = Fraction(c[0]), Fraction(c[1]), Fraction(c[2])
    dx, dy, dz = Fraction(d[0]), Fraction(d[1]), Fraction(d[2])
    adx, ady, adz = ax - dx, ay - dy, az - dz
    bdx, bdy, bdz = bx - dx, by - dy, bz - dz
    cdx, cdy, cdz = cx - dx, cy - dy, cz - dz
    det = (adx * (bdy * cdz - bdz * cdy)
           + bdx * (cdy * adz - cdz * ady)
           + cdx * (ady * bdz - adz * bdy))
    return _sign_frac(det)


def _incircle_exact(a, b, c, d) -> int:
    ax, ay = Fraction(a[0]), Fraction(a[1])
    bx, by = Fraction(b[0]), Fraction(b[1])
    cx, cy = Fraction(c[0]), Fraction(c[1])
    dx, dy = Fraction(d[0]), Fraction(d[1])
    adx, ady = ax - dx, ay - dy
    bdx, bdy = bx - dx, by - dy
    cdx, cdy = cx - dx, cy - dy
    alift = adx * adx + ady * ady
    blift = bdx * bdx + bdy * bdy
    clift = cdx * cdx + cdy * cdy
    det = (alift * (bdx * cdy - bdy * cdx)
           + blift * (cdx * ady - cdy * adx)
           + clift * (adx * bdy - ady * bdx))
    return _sign_frac(det)


def _insphere_exact(a, b, c, d, e) -> int:
    ax, ay, az = Fraction(a[0]), Fraction(a[1]), Fraction(a[2])
    bx, by, bz = Fraction(b[0]), Fraction(b[1]), Fraction(b[2])
    cx, cy, cz = Fraction(c[0]), Fraction(c[1]), Fraction(c[2])
    dx, dy, dz = Fraction(d[0]), Fraction(d[1]), Fraction(d[2])
    ex, ey, ez = Fraction(e[0]), Fraction(e[1]), Fraction(e[2])
    adx, ady, adz = ax - ex, ay - ey, az - ez
    bdx, bdy, bdz = bx - ex, by - ey, bz - ez
    cdx, cdy, cdz = cx - ex, cy - ey, cz - ez
    ddx, ddy, ddz = dx - ex, dy - ey, dz - ez
    alift = adx * adx + ady * ady + adz * adz
    blift = bdx * bdx + bdy * bdy + bdz * bdz
    clift = cdx * cdx + cdy * cdy + cdz * cdz
    dlift = ddx * ddx + ddy * ddy + ddz * ddz
    ab = adx * bdy - bdx * ady
    bc = bdx * cdy - cdx * bdy
    cd = cdx * ddy - ddx * cdy
    da = ddx * ady - adx * ddy
    ac = adx * cdy - cdx * ady
    bd = bdx * ddy - ddx * bdy
    abc = adz * bc - bdz * ac + cdz * ab
    bcd = bdz * cd - cdz * bd + ddz * bc
    cda = cdz * da + ddz * ac + adz * cd
    dab = ddz * ab + adz * bd + bdz * da
    det = dlift * abc - clift * dab + blift * cda - alift * bcd
    return _sign_frac(det)


def _plane_side_exact(plane, pt) -> int:
    a, b, c, d = (Fraction(v) for v in plane)
    x, y, z = (Fraction(v) for v in pt)
    return _sign_frac(a * x + b * y + c * z + d)


# ------------------------------------------------------------------ interval evaluators (fixed order)

def _orient2d_eval(a, b, c) -> Interval64:
    adx = a[0] - c[0]; ady = a[1] - c[1]
    bdx = b[0] - c[0]; bdy = b[1] - c[1]
    return (adx * bdy) - (ady * bdx)


def _orient3d_eval(a, b, c, d) -> Interval64:
    adx = a[0] - d[0]; ady = a[1] - d[1]; adz = a[2] - d[2]
    bdx = b[0] - d[0]; bdy = b[1] - d[1]; bdz = b[2] - d[2]
    cdx = c[0] - d[0]; cdy = c[1] - d[1]; cdz = c[2] - d[2]
    t1 = adx * ((bdy * cdz) - (bdz * cdy))
    t2 = bdx * ((cdy * adz) - (cdz * ady))
    t3 = cdx * ((ady * bdz) - (adz * bdy))
    return (t1 + t2) + t3


def _incircle_eval(a, b, c, d) -> Interval64:
    adx = a[0] - d[0]; ady = a[1] - d[1]
    bdx = b[0] - d[0]; bdy = b[1] - d[1]
    cdx = c[0] - d[0]; cdy = c[1] - d[1]
    alift = adx.sqr() + ady.sqr()
    blift = bdx.sqr() + bdy.sqr()
    clift = cdx.sqr() + cdy.sqr()
    bc = (bdx * cdy) - (bdy * cdx)
    ca = (cdx * ady) - (cdy * adx)
    ab = (adx * bdy) - (ady * bdx)
    return ((alift * bc) + (blift * ca)) + (clift * ab)


def _insphere_eval(a, b, c, d, e) -> Interval64:
    adx = a[0] - e[0]; ady = a[1] - e[1]; adz = a[2] - e[2]
    bdx = b[0] - e[0]; bdy = b[1] - e[1]; bdz = b[2] - e[2]
    cdx = c[0] - e[0]; cdy = c[1] - e[1]; cdz = c[2] - e[2]
    ddx = d[0] - e[0]; ddy = d[1] - e[1]; ddz = d[2] - e[2]
    alift = (adx.sqr() + ady.sqr()) + adz.sqr()
    blift = (bdx.sqr() + bdy.sqr()) + bdz.sqr()
    clift = (cdx.sqr() + cdy.sqr()) + cdz.sqr()
    dlift = (ddx.sqr() + ddy.sqr()) + ddz.sqr()
    ab = (adx * bdy) - (bdx * ady)
    bc = (bdx * cdy) - (cdx * bdy)
    cd = (cdx * ddy) - (ddx * cdy)
    da = (ddx * ady) - (adx * ddy)
    ac = (adx * cdy) - (cdx * ady)
    bd = (bdx * ddy) - (ddx * bdy)
    abc = ((adz * bc) - (bdz * ac)) + (cdz * ab)
    bcd = ((bdz * cd) - (cdz * bd)) + (ddz * bc)
    cda = ((cdz * da) + (ddz * ac)) + (adz * cd)
    dab = ((ddz * ab) + (adz * bd)) + (bdz * da)
    return (((dlift * abc) - (clift * dab)) + (blift * cda)) - (alift * bcd)


def _plane_side_eval(plane, pt) -> Interval64:
    return (((plane[0] * pt[0]) + (plane[1] * pt[1])) + (plane[2] * pt[2])) + plane[3]


# ------------------------------------------------------------------ scalar point predicates

def orient2d(a: Sequence[float], b: Sequence[float], c: Sequence[float]) -> int:
    """Exact sign (-1, 0, +1) of det([a - c, b - c]).  > 0 iff (a, b, c) is CCW."""
    aa, bb, cc = _check_pt(a, 2, "a"), _check_pt(b, 2, "b"), _check_pt(c, 2, "c")
    ci = _c_impl()
    if ci is not None:
        return ci._pred_orient2d(aa[0], aa[1], bb[0], bb[1], cc[0], cc[1])
    I = Interval64
    r = _orient2d_eval((I(aa[0]), I(aa[1])), (I(bb[0]), I(bb[1])), (I(cc[0]), I(cc[1])))
    s = r.sign()
    return s if s is not None else _orient2d_exact(aa, bb, cc)


def orient3d(a: Sequence[float], b: Sequence[float], c: Sequence[float], d: Sequence[float]) -> int:
    """Exact sign (-1, 0, +1) of det([a - d, b - d, c - d])."""
    aa = _check_pt(a, 3, "a"); bb = _check_pt(b, 3, "b")
    cc = _check_pt(c, 3, "c"); dd = _check_pt(d, 3, "d")
    ci = _c_impl()
    if ci is not None:
        return ci._pred_orient3d(aa[0], aa[1], aa[2], bb[0], bb[1], bb[2],
                                 cc[0], cc[1], cc[2], dd[0], dd[1], dd[2])
    I = Interval64
    r = _orient3d_eval((I(aa[0]), I(aa[1]), I(aa[2])), (I(bb[0]), I(bb[1]), I(bb[2])),
                       (I(cc[0]), I(cc[1]), I(cc[2])), (I(dd[0]), I(dd[1]), I(dd[2])))
    s = r.sign()
    return s if s is not None else _orient3d_exact(aa, bb, cc, dd)


def incircle(a: Sequence[float], b: Sequence[float], c: Sequence[float], d: Sequence[float]) -> int:
    """Exact sign (-1, 0, +1) of the 3x3 incircle determinant for (a, b, c, d).
    When orient2d(a, b, c) > 0, returns +1 iff d lies inside the circle through (a, b, c)."""
    aa = _check_pt(a, 2, "a"); bb = _check_pt(b, 2, "b")
    cc = _check_pt(c, 2, "c"); dd = _check_pt(d, 2, "d")
    ci = _c_impl()
    if ci is not None:
        return ci._pred_incircle(aa[0], aa[1], bb[0], bb[1], cc[0], cc[1], dd[0], dd[1])
    I = Interval64
    r = _incircle_eval((I(aa[0]), I(aa[1])), (I(bb[0]), I(bb[1])),
                       (I(cc[0]), I(cc[1])), (I(dd[0]), I(dd[1])))
    s = r.sign()
    return s if s is not None else _incircle_exact(aa, bb, cc, dd)


def insphere(a: Sequence[float], b: Sequence[float], c: Sequence[float],
             d: Sequence[float], e: Sequence[float]) -> int:
    """Exact sign (-1, 0, +1) of the 4x4 insphere determinant for (a, b, c, d, e).
    When orient3d(a, b, c, d) > 0, returns +1 iff e lies inside the sphere through (a, b, c, d)."""
    aa = _check_pt(a, 3, "a"); bb = _check_pt(b, 3, "b"); cc = _check_pt(c, 3, "c")
    dd = _check_pt(d, 3, "d"); ee = _check_pt(e, 3, "e")
    ci = _c_impl()
    if ci is not None:
        return ci._pred_insphere(aa[0], aa[1], aa[2], bb[0], bb[1], bb[2],
                                 cc[0], cc[1], cc[2], dd[0], dd[1], dd[2],
                                 ee[0], ee[1], ee[2])
    I = Interval64
    r = _insphere_eval((I(aa[0]), I(aa[1]), I(aa[2])), (I(bb[0]), I(bb[1]), I(bb[2])),
                       (I(cc[0]), I(cc[1]), I(cc[2])), (I(dd[0]), I(dd[1]), I(dd[2])),
                       (I(ee[0]), I(ee[1]), I(ee[2])))
    s = r.sign()
    return s if s is not None else _insphere_exact(aa, bb, cc, dd, ee)


def plane_side(plane: Sequence[float], point: Sequence[float]) -> int:
    """Exact sign (-1, 0, +1) of a*x + b*y + c*z + d for plane=(a,b,c,d) and point=(x,y,z)."""
    pp = _check_pt(plane, 4, "plane"); xx = _check_pt(point, 3, "point")
    ci = _c_impl()
    if ci is not None:
        return ci._pred_plane_side(pp[0], pp[1], pp[2], pp[3], xx[0], xx[1], xx[2])
    I = Interval64
    r = _plane_side_eval((I(pp[0]), I(pp[1]), I(pp[2]), I(pp[3])),
                         (I(xx[0]), I(xx[1]), I(xx[2])))
    s = r.sign()
    return s if s is not None else _plane_side_exact(pp, xx)


# ------------------------------------------------------------------ interval scalar predicates

def orient2d_iv(a, b, c) -> Union[int, str]:
    """Interval orient2d: returns +1, -1, 0 (exact [0,0]), or 'uncertain'."""
    return _iv_result(_orient2d_eval(_check_iv_pt(a, 2, "a"), _check_iv_pt(b, 2, "b"), _check_iv_pt(c, 2, "c")))


def orient3d_iv(a, b, c, d) -> Union[int, str]:
    """Interval orient3d: returns +1, -1, 0 (exact [0,0]), or 'uncertain'."""
    return _iv_result(_orient3d_eval(_check_iv_pt(a, 3, "a"), _check_iv_pt(b, 3, "b"),
                                     _check_iv_pt(c, 3, "c"), _check_iv_pt(d, 3, "d")))


def incircle_iv(a, b, c, d) -> Union[int, str]:
    """Interval incircle: returns +1, -1, 0 (exact [0,0]), or 'uncertain'."""
    return _iv_result(_incircle_eval(_check_iv_pt(a, 2, "a"), _check_iv_pt(b, 2, "b"),
                                     _check_iv_pt(c, 2, "c"), _check_iv_pt(d, 2, "d")))


def insphere_iv(a, b, c, d, e) -> Union[int, str]:
    """Interval insphere: returns +1, -1, 0 (exact [0,0]), or 'uncertain'."""
    return _iv_result(_insphere_eval(_check_iv_pt(a, 3, "a"), _check_iv_pt(b, 3, "b"),
                                     _check_iv_pt(c, 3, "c"), _check_iv_pt(d, 3, "d"),
                                     _check_iv_pt(e, 3, "e")))


def plane_side_iv(plane, point) -> Union[int, str]:
    """Interval plane_side: returns +1 (lo > 0), -1 (hi < 0), 0 (exact [0,0]), or 'uncertain'."""
    return _iv_result(_plane_side_eval(_check_iv_pt(plane, 4, "plane"), _check_iv_pt(point, 3, "point")))


# ------------------------------------------------------------------ batch predicates

def _alloc_i8(n: int, like):
    for x in like:
        if type(x).__module__ == "numpy" and hasattr(x, "dtype"):
            np = sys.modules.get("numpy")
            if np is not None:
                return np.empty(n, dtype=np.int8)
    return array.array("b", bytes(n))


def _count_pts(bufs, dim: int) -> int:
    ns = []
    for i, b in enumerate(bufs):
        try:
            m = memoryview(b)
        except TypeError:
            raise TypeError(f"input {i} must be a C-contiguous float64 buffer, got {type(b).__name__}") from None
        if m.itemsize != 8 or m.format.lstrip("@=<>!") != "d" or not m.c_contiguous:
            raise TypeError(f"input {i} must be a C-contiguous float64 buffer")
        ne = m.nbytes // 8
        if ne % dim != 0:
            raise ValueError(f"input {i} has {ne} doubles, not a multiple of {dim}")
        ns.append(ne // dim)
    n = max(ns) if ns else 0
    for i, k in enumerate(ns):
        if k != n and k != 1:
            raise ValueError(f"input {i} has {k} points; expected {n} (or 1 to broadcast)")
    return n


def _run_pred_batch(kind: int, dim: int, bufs, out, py_scalar_fn, is_iv: bool):
    n = _count_pts(bufs, dim)
    if out is None:
        out = _alloc_i8(n, bufs)
    ci = _c_impl()
    if ci is not None:
        invalid = ci._pred_batch(kind, *bufs, out)
        if invalid:
            raise ValueError(f"non-finite coordinate encountered in predicate batch ({invalid} elements)")
        return out
    vs = [memoryview(b).cast("B").cast("d") for b in bufs]
    sts = [0 if len(v) == dim else dim for v in vs]
    om = memoryview(out).cast("b")
    if len(om) != n:
        raise ValueError(f"out has length {len(om)}; expected {n}")
    for i in range(n):
        if not is_iv:
            pts = [tuple(v[i * s + k] for k in range(dim)) for v, s in zip(vs, sts)]
            om[i] = py_scalar_fn(*pts)
        else:
            pts = []
            for p_idx in range(0, len(vs), 2):
                vlo, vhi = vs[p_idx], vs[p_idx + 1]
                slo, shi = sts[p_idx], sts[p_idx + 1]
                pts.append(tuple(Interval64(vlo[i * slo + k], vhi[i * shi + k]) for k in range(dim)))
            r = py_scalar_fn(*pts)
            om[i] = UNCERTAIN if r == "uncertain" else r
    return out


def orient2d_batch(a, b, c, out=None):
    """Batch orient2d over (n, 2) float64 buffers (length-2 broadcasts). Returns int8 array."""
    return _run_pred_batch(0, 2, (a, b, c), out, orient2d, False)


def orient3d_batch(a, b, c, d, out=None):
    """Batch orient3d over (n, 3) float64 buffers (length-3 broadcasts). Returns int8 array."""
    return _run_pred_batch(1, 3, (a, b, c, d), out, orient3d, False)


def incircle_batch(a, b, c, d, out=None):
    """Batch incircle over (n, 2) float64 buffers (length-2 broadcasts). Returns int8 array."""
    return _run_pred_batch(2, 2, (a, b, c, d), out, incircle, False)


def insphere_batch(a, b, c, d, e, out=None):
    """Batch insphere over (n, 3) float64 buffers (length-3 broadcasts). Returns int8 array."""
    return _run_pred_batch(3, 3, (a, b, c, d, e), out, insphere, False)


def orient2d_iv_batch(a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, out=None):
    """Batch interval orient2d over (n, 2) float64 lo/hi buffers. Returns int8 array (2 = uncertain)."""
    return _run_pred_batch(4, 2, (a_lo, a_hi, b_lo, b_hi, c_lo, c_hi), out, orient2d_iv, True)


def orient3d_iv_batch(a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi, out=None):
    """Batch interval orient3d over (n, 3) float64 lo/hi buffers. Returns int8 array (2 = uncertain)."""
    return _run_pred_batch(5, 3, (a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi), out, orient3d_iv, True)


def incircle_iv_batch(a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi, out=None):
    """Batch interval incircle over (n, 2) float64 lo/hi buffers. Returns int8 array (2 = uncertain)."""
    return _run_pred_batch(6, 2, (a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi), out, incircle_iv, True)


def insphere_iv_batch(a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi, e_lo, e_hi, out=None):
    """Batch interval insphere over (n, 3) float64 lo/hi buffers. Returns int8 array (2 = uncertain)."""
    return _run_pred_batch(7, 3, (a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi, e_lo, e_hi),
                           out, insphere_iv, True)
