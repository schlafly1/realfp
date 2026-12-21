"""Pure-Python implementation of the :mod:`realfp._iv64` interface.

Used when the C extension is not built: with directed scalar kernels from
:mod:`realfp._iv64_exact` (exact Fraction arithmetic; backend ``"python"``) or from a
shared library built from ``c/interval64.c`` and loaded with ctypes (backend
``"ctypes:<lean backend>"``).  The interval policies are a line-by-line copy of
``_iv64module.c`` (which mirrors Lean's ``Interval64/Interval.lean`` and
``Interval64/Ops.lean``), so results are bit-identical to the C extension, only slower.
"""
from __future__ import annotations

import math
import struct
import sys
from types import SimpleNamespace

from . import _iv64_exact as _ex

_INF = math.inf
_QNAN = _ex._QNAN
_INV = (_QNAN, _QNAN)
_MAXF = _ex.MAX_FINITE
_INVALID_HASH = 0x1A2B3C4D

OPS = ("add", "sub", "mul", "div", "div_whole", "sqrt", "sqr", "neg", "abs", "hull", "intersect",
       "sin", "cos", "acos", "atan2", "hypot")
_UNARY = {"sqrt", "sqr", "neg", "abs", "sin", "cos", "acos"}

_PI_DN = struct.unpack("<d", struct.pack("<Q", 0x400921fb54442d18))[0]
_PI_UP = struct.unpack("<d", struct.pack("<Q", 0x400921fb54442d19))[0]
_HALF_PI_DN = struct.unpack("<d", struct.pack("<Q", 0x3ff921fb54442d18))[0]
_HALF_PI_UP = struct.unpack("<d", struct.pack("<Q", 0x3ff921fb54442d19))[0]
_HALF_PI_LO_DN = struct.unpack("<d", struct.pack("<Q", 0x3c91a62633145c06))[0]
_HALF_PI_LO_UP = struct.unpack("<d", struct.pack("<Q", 0x3c91a62633145c07))[0]
_DBL_MIN = sys.float_info.min
_DBL_MAX = sys.float_info.max
_S_DN600 = math.ldexp(1.0, -600)
_S_UP600 = math.ldexp(1.0, 600)
_RF_DISJOINT = -1
_RF_INDETERMINATE = 0
_RF_INTERSECTS = 1

def _nudge_dn2(y: float) -> float:
    return math.nextafter(math.nextafter(y, -_INF), -_INF)

def _nudge_up2(y: float) -> float:
    return math.nextafter(math.nextafter(y, _INF), _INF)

def _sin_dir(x: float, up: bool) -> float:
    if x == 0.0:
        return 0.0
    if abs(x) < 1.4901161193847656e-8:
        if x > 0.0:
            return x if up else math.nextafter(x, 0.0)
        return math.nextafter(x, 0.0) if up else x
    y = math.sin(x)
    if up:
        u = _nudge_up2(y)
        return 1.0 if u > 1.0 else u
    d = _nudge_dn2(y)
    return -1.0 if d < -1.0 else d

def _cos_dir(x: float, up: bool) -> float:
    if x == 0.0:
        return 1.0
    if abs(x) < 7.450580596923828e-9:
        return 1.0 if up else math.nextafter(1.0, 0.0)
    y = math.cos(x)
    if up:
        u = _nudge_up2(y)
        return 1.0 if u > 1.0 else u
    d = _nudge_dn2(y)
    return -1.0 if d < -1.0 else d

def _acos_dir(x: float, up: bool) -> float:
    if x >= 1.0:
        return 0.0
    if x <= -1.0:
        return _PI_UP if up else _PI_DN
    y = math.acos(x)
    if up:
        u = _nudge_up2(y)
        return _PI_UP if u > _PI_UP else u
    d = _nudge_dn2(y)
    return 0.0 if d < 0.0 else d

def _atan2_dir(y: float, x: float, up: bool) -> float:
    if y == 0.0 and x > 0.0:
        return 0.0
    v = math.atan2(y, x)
    if up:
        u = _nudge_up2(v)
        return _PI_UP if u > _PI_UP else u
    d = _nudge_dn2(v)
    return -_PI_UP if d < -_PI_UP else d


def _bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def make(prims, backend_name: str, rounding_is_nearest=lambda: True):
    """Build a module-like namespace with the same interface as realfp._iv64.

    ``prims`` provides add(a, b, up), sub, mul, div and sqrt(a, up) on floats."""
    d_add, d_sub, d_mul, d_div, d_sqrt = prims.add, prims.sub, prims.mul, prims.div, prims.sqrt
    helpers = {"bounds": None, "hook": None}

    def bad(lo, hi):
        return lo != lo or hi != hi

    INV = (_QNAN, _QNAN)
    WHOLE = (-_INF, _INF)

    def canon(r):
        return INV if (r[0] != r[0] or r[1] != r[1]) else r

    def lfmin(x, y):
        return x if x < y else y

    def lfmax(x, y):
        return x if x > y else y

    def lfminN(x, y):
        return y if x != x else (x if y != y else lfmin(x, y))

    def lfmaxN(x, y):
        return y if x != x else (x if y != y else lfmax(x, y))

    def czero(lo, hi):
        return not bad(lo, hi) and lo <= 0.0 <= hi

    def k_add(a, b):
        if bad(*a) or bad(*b):
            return INV
        return canon((d_add(a[0], b[0], False), d_add(a[1], b[1], True)))

    def k_sub(a, b):
        if bad(*a) or bad(*b):
            return INV
        return canon((d_sub(a[0], b[1], False), d_sub(a[1], b[0], True)))

    def k_mul(a, b):
        if bad(*a) or bad(*b):
            return INV
        lo = hi = 0.0
        got = False
        for x, y in ((a[0], b[0]), (a[0], b[1]), (a[1], b[0]), (a[1], b[1])):
            if (x == 0.0 and math.isinf(y)) or (y == 0.0 and math.isinf(x)):
                continue
            d, u = d_mul(x, y, False), d_mul(x, y, True)
            if d != d or u != u:
                continue
            if not got:
                lo, hi, got = d, u, True
            else:
                if d < lo:
                    lo = d
                if u > hi:
                    hi = u
        return (lo, hi) if got else WHOLE

    def div_core(a, b):
        d0, d1 = d_div(a[0], b[0], False), d_div(a[0], b[1], False)
        d2, d3 = d_div(a[1], b[0], False), d_div(a[1], b[1], False)
        u0, u1 = d_div(a[0], b[0], True), d_div(a[0], b[1], True)
        u2, u3 = d_div(a[1], b[0], True), d_div(a[1], b[1], True)
        lo = lfmin(d0, lfmin(d1, lfmin(d2, d3)))
        hi = lfmax(u0, lfmax(u1, lfmax(u2, u3)))
        if lo != lo or hi != hi:
            lo = lfminN(d0, lfminN(d1, lfminN(d2, d3)))
            hi = lfmaxN(u0, lfmaxN(u1, lfmaxN(u2, u3)))
            if lo != lo or hi != hi:
                return WHOLE
        return (lo, hi)

    def k_div_whole(a, b):
        if bad(*a) or bad(*b):
            return INV
        if czero(*b):
            return WHOLE
        return div_core(a, b)

    def k_div(a, b):
        if bad(*a) or bad(*b):
            return INV
        if not czero(*b):
            return div_core(a, b)
        blo, bhi = b
        if blo == 0.0 and bhi == 0.0:
            return INV
        if blo < 0.0 < bhi:
            return WHOLE
        bpos = blo == 0.0
        alo, ahi = a
        if alo == 0.0 and ahi == 0.0:
            return (0.0, 0.0)
        if alo >= 0.0:
            r = (d_div(alo, bhi, False), _INF) if bpos else (-_INF, d_div(alo, blo, True))
        elif ahi <= 0.0:
            r = (-_INF, d_div(ahi, bhi, True)) if bpos else (d_div(ahi, blo, False), _INF)
        else:
            return WHOLE
        return WHOLE if bad(*r) else r

    def k_sqrt(a):
        if bad(*a) or a[1] < 0.0:
            return INV
        lo = 0.0 if a[0] < 0.0 else a[0]
        return (d_sqrt(lo, False), d_sqrt(a[1], True))

    def k_sqr(a):
        if bad(*a):
            return INV
        lo, hi = a
        if 0.0 <= lo:
            return (d_mul(lo, lo, False), d_mul(hi, hi, True))
        if hi <= 0.0:
            return (d_mul(hi, hi, False), d_mul(lo, lo, True))
        return (0.0, lfmax(d_mul(lo, lo, True), d_mul(hi, hi, True)))

    def k_neg(a):
        return INV if bad(*a) else (-a[1], -a[0])

    def k_abs(a):
        if bad(*a):
            return INV
        lo, hi = a
        if 0.0 <= lo:
            return a
        if hi <= 0.0:
            return (-hi, -lo)
        return (0.0, lfmax(-lo, hi))

    def k_hull(a, b):
        if bad(*a):
            return canon(b)
        if bad(*b):
            return a
        return (lfmin(a[0], b[0]), lfmax(a[1], b[1]))

    def k_intersect(a, b):
        if bad(*a) or bad(*b):
            return INV
        lo, hi = lfmax(a[0], b[0]), lfmin(a[1], b[1])
        return (lo, hi) if lo <= hi else INV

    def k_ipow(b, e):
        acc = (1.0, 1.0)
        fuel = 64
        while True:
            if e == 0:
                return acc
            if fuel == 0:
                return WHOLE
            fuel -= 1
            if e % 2 == 1:
                acc = k_mul(acc, b)
            b = k_sqr(b)
            e //= 2

    def pow_lo(f, n):
        return f if math.isinf(f) else k_ipow((f, f), n)[0]

    def pow_hi(f, n):
        return f if math.isinf(f) else k_ipow((f, f), n)[1]

    def k_pown(a, n):
        if bad(*a):
            return INV
        if n == 0:
            return (1.0, 1.0)
        if n % 2 == 1:
            return canon((pow_lo(a[0], n), pow_hi(a[1], n)))
        b = k_abs(a)
        return canon((pow_lo(b[0], n), pow_hi(b[1], n)))

    def k_mid(a):
        if bad(*a):
            return _QNAN
        m = 0.5 * lfmax(a[0], -_MAXF) + 0.5 * lfmin(a[1], _MAXF)
        return lfmin(lfmax(m, a[0]), a[1])


    def trig_avoids(lo, hi, c):
        if not (math.isfinite(lo) and math.isfinite(hi)):
            return False
        if d_sub(hi, lo, True) >= 2.0 * _PI_DN:
            return False
        if abs(lo) > 1.0e15 or abs(hi) > 1.0e15:
            return False
        k0 = math.floor(lo / _HALF_PI_DN)
        m0 = k0 - 4
        m0 += (c - (m0 % 4)) % 4
        hp_hi = (_HALF_PI_DN, _HALF_PI_DN)
        hp_lo = (_HALF_PI_LO_DN, _HALF_PI_LO_UP)
        for j in range(4):
            m = m0 + 4 * j
            mi = (float(m), float(m))
            p = k_add(k_mul(mi, hp_hi), k_mul(mi, hp_lo))
            if lo <= p[1] and hi >= p[0]:
                return False
        return True

    def k_sin(a):
        if bad(*a):
            return _INV
        if not (math.isfinite(a[0]) and math.isfinite(a[1])):
            return (-1.0, 1.0)
        lo = lfmin(_sin_dir(a[0], False), _sin_dir(a[1], False)) if trig_avoids(a[0], a[1], 3) else -1.0
        hi = lfmax(_sin_dir(a[0], True), _sin_dir(a[1], True)) if trig_avoids(a[0], a[1], 1) else 1.0
        return (lo, hi)

    def k_cos(a):
        if bad(*a):
            return _INV
        if not (math.isfinite(a[0]) and math.isfinite(a[1])):
            return (-1.0, 1.0)
        lo = lfmin(_cos_dir(a[0], False), _cos_dir(a[1], False)) if trig_avoids(a[0], a[1], 2) else -1.0
        hi = lfmax(_cos_dir(a[0], True), _cos_dir(a[1], True)) if trig_avoids(a[0], a[1], 0) else 1.0
        return (lo, hi)

    def k_acos(a):
        if bad(*a):
            return _INV
        if a[1] < -1.0 or a[0] > 1.0:
            return _INV
        l = -1.0 if a[0] < -1.0 else a[0]
        h = 1.0 if a[1] > 1.0 else a[1]
        return (_acos_dir(h, False), _acos_dir(l, True))

    def k_atan2(y, x):
        if bad(*y) or bad(*x):
            return _INV
        if x[0] > 0.0:
            lo = _atan2_dir(y[0], x[0], False) if y[0] < 0.0 else (_atan2_dir(y[0], x[1], False) if y[0] > 0.0 else 0.0)
            hi = _atan2_dir(y[1], x[0], True) if y[1] > 0.0 else (_atan2_dir(y[1], x[1], True) if y[1] < 0.0 else 0.0)
            return (lo, hi)
        if y[0] > 0.0:
            lo = _atan2_dir(y[0], x[1], False) if x[1] > 0.0 else (_atan2_dir(y[1], x[1], False) if x[1] < 0.0 else _HALF_PI_DN)
            hi = _atan2_dir(y[0], x[0], True) if x[0] < 0.0 else (_atan2_dir(y[1], x[0], True) if x[0] > 0.0 else _HALF_PI_UP)
            return (lo, hi)
        if y[1] < 0.0:
            lo = _atan2_dir(y[1], x[0], False) if x[0] < 0.0 else (_atan2_dir(y[0], x[0], False) if x[0] > 0.0 else -_HALF_PI_UP)
            hi = _atan2_dir(y[1], x[1], True) if x[1] > 0.0 else (_atan2_dir(y[0], x[1], True) if x[1] < 0.0 else -_HALF_PI_DN)
            return (lo, hi)
        return (-_PI_UP, _PI_UP)

    def _hypot2_dir(u, v, up):
        if math.isnan(u) or math.isnan(v):
            return _QNAN
        M, m = (u, v) if u >= v else (v, u)
        if M == 0.0:
            return 0.0
        if math.isinf(M):
            return _INF
        if M > 1.0e120:
            Ms, ms = M * _S_DN600, m * _S_DN600
            if up and m > 0.0 and ms == 0.0:
                ms = _DBL_MIN
            r = d_sqrt(d_add(d_mul(Ms, Ms, up), d_mul(ms, ms, up), up), up)
            out = d_mul(r, _S_UP600, up)
            if not up and math.isinf(out):
                out = _DBL_MAX
            return out
        if M < 1.0e-120:
            Ms, ms = M * _S_UP600, m * _S_UP600
            r = d_sqrt(d_add(d_mul(Ms, Ms, up), d_mul(ms, ms, up), up), up)
            return d_mul(r, _S_DN600, up)
        return d_sqrt(d_add(d_mul(M, M, up), d_mul(m, m, up), up), up)

    def k_hypot(x, y):
        if bad(*x) or bad(*y):
            return _INV
        ax, ay = k_abs(x), k_abs(y)
        return (_hypot2_dir(ax[0], ay[0], False), _hypot2_dir(ax[1], ay[1], True))

    def _hypot3_dir(u, v, w, up):
        if math.isnan(u) or math.isnan(v) or math.isnan(w):
            return _QNAN
        M = lfmax(lfmax(u, v), w)
        if M == 0.0:
            return 0.0
        if math.isinf(M):
            return _INF
        if M > 1.0e120:
            us, vs, ws = u * _S_DN600, v * _S_DN600, w * _S_DN600
            if up:
                if u > 0.0 and us == 0.0: us = _DBL_MIN
                if v > 0.0 and vs == 0.0: vs = _DBL_MIN
                if w > 0.0 and ws == 0.0: ws = _DBL_MIN
            r = d_sqrt(d_add(d_add(d_mul(us, us, up), d_mul(vs, vs, up), up), d_mul(ws, ws, up), up), up)
            out = d_mul(r, _S_UP600, up)
            if not up and math.isinf(out):
                out = _DBL_MAX
            return out
        if M < 1.0e-120:
            us, vs, ws = u * _S_UP600, v * _S_UP600, w * _S_UP600
            r = d_sqrt(d_add(d_add(d_mul(us, us, up), d_mul(vs, vs, up), up), d_mul(ws, ws, up), up), up)
            return d_mul(r, _S_DN600, up)
        return d_sqrt(d_add(d_add(d_mul(u, u, up), d_mul(v, v, up), up), d_mul(w, w, up), up), up)

    def k_hypot3(x, y, z):
        if bad(*x) or bad(*y) or bad(*z):
            return _INV
        ax, ay, az = k_abs(x), k_abs(y), k_abs(z)
        return (_hypot3_dir(ax[0], ay[0], az[0], False), _hypot3_dir(ax[1], ay[1], az[1], True))

    def k_norm2_3(x, y, z):
        return k_add(k_add(k_sqr(x), k_sqr(y)), k_sqr(z))

    def k_dot_3(ax, ay, az, bx, by, bz):
        return k_add(k_add(k_mul(ax, bx), k_mul(ay, by)), k_mul(az, bz))

    def k_point_segment_dist2(px, py, pz, ax, ay, az, bx, by, bz):
        if any(bad(*v) for v in (px, py, pz, ax, ay, az, bx, by, bz)):
            return _INV
        abx, aby, abz = k_sub(bx, ax), k_sub(by, ay), k_sub(bz, az)
        apx, apy, apz = k_sub(px, ax), k_sub(py, ay), k_sub(pz, az)
        bpx, bpy, bpz = k_sub(px, bx), k_sub(py, by), k_sub(pz, bz)
        len2 = k_norm2_3(abx, aby, abz)
        proj = k_dot_3(apx, apy, apz, abx, aby, abz)
        proj_b = k_dot_3(bpx, bpy, bpz, abx, aby, abz)
        d2_a = k_norm2_3(apx, apy, apz)
        d2_b = k_norm2_3(bpx, bpy, bpz)
        if bad(*d2_a) or bad(*d2_b):
            return _INV
        hi = lfmin(d2_a[1], d2_b[1])
        if math.isfinite(len2[0]) and math.isfinite(len2[1]) and math.isfinite(proj[0]) and math.isfinite(proj[1]):
            lmid = k_mid(len2)
            if lmid > 0.0:
                tm = k_mid(proj) / lmid
                if 0.0 < tm < 1.0:
                    tiv = (tm, tm)
                    omt = k_sub((1.0, 1.0), tiv)
                    qx = k_add(k_mul(omt, ax), k_mul(tiv, bx))
                    qy = k_add(k_mul(omt, ay), k_mul(tiv, by))
                    qz = k_add(k_mul(omt, az), k_mul(tiv, bz))
                    d2_m = k_norm2_3(k_sub(px, qx), k_sub(py, qy), k_sub(pz, qz))
                    if not bad(*d2_m) and d2_m[1] < hi:
                        hi = d2_m[1]
        if not bad(*proj) and proj[1] <= 0.0:
            lo = d2_a[0]
        elif not bad(*proj_b) and proj_b[0] >= 0.0:
            lo = d2_b[0]
        elif not bad(*len2) and len2[0] > 0.0:
            t_iv = k_div(proj, len2)
            tlo = 0.0 if bad(*t_iv) else lfmax(0.0, lfmin(1.0, t_iv[0]))
            thi = 1.0 if bad(*t_iv) else lfmax(0.0, lfmin(1.0, t_iv[1]))
            t_cl = (tlo, thi)
            d2_cl = k_norm2_3(k_sub(apx, k_mul(t_cl, abx)),
                              k_sub(apy, k_mul(t_cl, aby)),
                              k_sub(apz, k_mul(t_cl, abz)))
            lo = 0.0 if bad(*d2_cl) else d2_cl[0]
            cx = k_sub(k_mul(apy, abz), k_mul(apz, aby))
            cy = k_sub(k_mul(apz, abx), k_mul(apx, abz))
            cz = k_sub(k_mul(apx, aby), k_mul(apy, abx))
            line_d2 = k_div(k_norm2_3(cx, cy, cz), len2)
            if not bad(*line_d2) and line_d2[0] > lo:
                lo = line_d2[0]
        else:
            hx, hy, hz = k_hull(ax, bx), k_hull(ay, by), k_hull(az, bz)
            d2_box = k_norm2_3(k_sub(px, hx), k_sub(py, hy), k_sub(pz, hz))
            lo = 0.0 if bad(*d2_box) else d2_box[0]
        if lo < 0.0:
            lo = 0.0
        if math.isnan(lo) or math.isnan(hi):
            return _INV
        if lo > hi:
            lo = hi
        return (lo, hi)

    def k_point_triangle_dist2(px, py, pz, ax, ay, az, bx, by, bz, cx, cy, cz):
        if any(bad(*v) for v in (px, py, pz, ax, ay, az, bx, by, bz, cx, cy, cz)):
            return _INV
        e_ab = k_point_segment_dist2(px, py, pz, ax, ay, az, bx, by, bz)
        e_bc = k_point_segment_dist2(px, py, pz, bx, by, bz, cx, cy, cz)
        e_ca = k_point_segment_dist2(px, py, pz, cx, cy, cz, ax, ay, az)
        if bad(*e_ab) or bad(*e_bc) or bad(*e_ca):
            return _INV
        bdry_lo = lfmin(lfmin(e_ab[0], e_bc[0]), e_ca[0])
        bdry_hi = lfmin(lfmin(e_ab[1], e_bc[1]), e_ca[1])

        abx, aby, abz = k_sub(bx, ax), k_sub(by, ay), k_sub(bz, az)
        acx, acy, acz = k_sub(cx, ax), k_sub(cy, ay), k_sub(cz, az)
        apx, apy, apz = k_sub(px, ax), k_sub(py, ay), k_sub(pz, az)
        nx = k_sub(k_mul(aby, acz), k_mul(abz, acy))
        ny = k_sub(k_mul(abz, acx), k_mul(abx, acz))
        nz = k_sub(k_mul(abx, acy), k_mul(aby, acx))
        n2 = k_norm2_3(nx, ny, nz)

        lo, hi = 0.0, bdry_hi
        if not bad(*n2) and n2[0] > 0.0:
            h = k_dot_3(apx, apy, apz, nx, ny, nz)
            plane_d2 = k_div(k_sqr(h), n2)
            vx = k_sub(k_mul(apy, acz), k_mul(apz, acy))
            vy = k_sub(k_mul(apz, acx), k_mul(apx, acz))
            vz = k_sub(k_mul(apx, acy), k_mul(apy, acx))
            v_num = k_dot_3(vx, vy, vz, nx, ny, nz)

            wx = k_sub(k_mul(aby, apz), k_mul(abz, apy))
            wy = k_sub(k_mul(abz, apx), k_mul(abx, apz))
            wz = k_sub(k_mul(abx, apy), k_mul(aby, apx))
            w_num = k_dot_3(wx, wy, wz, nx, ny, nz)

            bpx, bpy, bpz = k_sub(bx, px), k_sub(by, py), k_sub(bz, pz)
            cpx, cpy, cpz = k_sub(cx, px), k_sub(cy, py), k_sub(cz, pz)
            ux = k_sub(k_mul(bpy, cpz), k_mul(bpz, cpy))
            uy = k_sub(k_mul(bpz, cpx), k_mul(bpx, cpz))
            uz = k_sub(k_mul(bpx, cpy), k_mul(bpy, cpx))
            u_num = k_dot_3(ux, uy, uz, nx, ny, nz)

            outside = ((not bad(*u_num) and u_num[1] < 0.0) or
                       (not bad(*v_num) and v_num[1] < 0.0) or
                       (not bad(*w_num) and w_num[1] < 0.0))
            inside = ((not bad(*u_num) and u_num[0] >= 0.0) and
                      (not bad(*v_num) and v_num[0] >= 0.0) and
                      (not bad(*w_num) and w_num[0] >= 0.0))
            if outside:
                lo = bdry_lo
            elif inside and not bad(*plane_d2):
                lo = plane_d2[0]
                if plane_d2[1] < hi:
                    hi = plane_d2[1]
            else:
                lo = plane_d2[0] if not bad(*plane_d2) else 0.0
                if math.isfinite(n2[0]) and math.isfinite(n2[1]) and not bad(*v_num) and not bad(*w_num):
                    nm = k_mid(n2)
                    if nm > 0.0:
                        vm = k_mid(v_num) / nm
                        wm = k_mid(w_num) / nm
                        if vm > 0.0 and wm > 0.0 and vm + wm < 1.0:
                            viv, wiv = (vm, vm), (wm, wm)
                            uiv = k_sub(k_sub((1.0, 1.0), viv), wiv)
                            if uiv[0] >= 0.0:
                                qx = k_add(k_add(k_mul(uiv, ax), k_mul(viv, bx)), k_mul(wiv, cx))
                                qy = k_add(k_add(k_mul(uiv, ay), k_mul(viv, by)), k_mul(wiv, cy))
                                qz = k_add(k_add(k_mul(uiv, az), k_mul(viv, bz)), k_mul(wiv, cz))
                                d2_m = k_norm2_3(k_sub(px, qx), k_sub(py, qy), k_sub(pz, qz))
                                if not bad(*d2_m) and d2_m[1] < hi:
                                    hi = d2_m[1]
        else:
            hx = k_hull(k_hull(ax, bx), cx)
            hy = k_hull(k_hull(ay, by), cy)
            hz = k_hull(k_hull(az, bz), cz)
            d2_box = k_norm2_3(k_sub(px, hx), k_sub(py, hy), k_sub(pz, hz))
            lo = 0.0 if bad(*d2_box) else d2_box[0]
        if lo < 0.0:
            lo = 0.0
        if math.isnan(lo) or math.isnan(hi):
            return _INV
        if lo > hi:
            lo = hi
        return (lo, hi)

    def k_ray_or_seg_tri_intersect(is_ray, ox, oy, oz, dx, dy, dz, ax, ay, az, bx, by, bz, cx, cy, cz):
        if any(bad(*v) for v in (ox, oy, oz, dx, dy, dz, ax, ay, az, bx, by, bz, cx, cy, cz)):
            return _RF_INDETERMINATE, _INV
        e1x, e1y, e1z = k_sub(bx, ax), k_sub(by, ay), k_sub(bz, az)
        e2x, e2y, e2z = k_sub(cx, ax), k_sub(cy, ay), k_sub(cz, az)
        pvx = k_sub(k_mul(dy, e2z), k_mul(dz, e2y))
        pvy = k_sub(k_mul(dz, e2x), k_mul(dx, e2z))
        pvz = k_sub(k_mul(dx, e2y), k_mul(dy, e2x))
        det = k_dot_3(e1x, e1y, e1z, pvx, pvy, pvz)

        if not bad(*det) and (det[0] > 0.0 or det[1] < 0.0):
            tvx, tvy, tvz = k_sub(ox, ax), k_sub(oy, ay), k_sub(oz, az)
            u_num = k_dot_3(tvx, tvy, tvz, pvx, pvy, pvz)
            qvx = k_sub(k_mul(tvy, e1z), k_mul(tvz, e1y))
            qvy = k_sub(k_mul(tvz, e1x), k_mul(tvx, e1z))
            qvz = k_sub(k_mul(tvx, e1y), k_mul(tvy, e1x))
            v_num = k_dot_3(dx, dy, dz, qvx, qvy, qvz)
            t_num = k_dot_3(e2x, e2y, e2z, qvx, qvy, qvz)

            u = k_div(u_num, det)
            v = k_div(v_num, det)
            uv = k_div(k_add(u_num, v_num), det)
            t = k_div(t_num, det)

            if not bad(*u) and (u[1] < 0.0 or u[0] > 1.0): return _RF_DISJOINT, _INV
            if not bad(*v) and (v[1] < 0.0 or v[0] > 1.0): return _RF_DISJOINT, _INV
            if not bad(*uv) and uv[0] > 1.0:               return _RF_DISJOINT, _INV
            if not bad(*t) and t[1] < 0.0:                 return _RF_DISJOINT, _INV
            if not is_ray and not bad(*t) and t[0] > 1.0:  return _RF_DISJOINT, _INV

            if (not bad(*u) and not bad(*v) and not bad(*uv) and not bad(*t) and
                u[0] > 0.0 and v[0] > 0.0 and uv[1] < 1.0 and
                t[0] > 0.0 and (is_ray or t[1] < 1.0)):
                return _RF_INTERSECTS, t
            dom = (0.0, _INF) if is_ray else (0.0, 1.0)
            ti = dom if bad(*t) else k_intersect(t, dom)
            if bad(*ti):
                ti = dom
            return _RF_INDETERMINATE, ti

        tri_x = k_hull(k_hull(ax, bx), cx)
        tri_y = k_hull(k_hull(ay, by), cy)
        tri_z = k_hull(k_hull(az, bz), cz)
        tdom = (0.0, _INF) if is_ray else (0.0, 1.0)
        rx = k_add(ox, k_mul(tdom, dx)) if is_ray else k_hull(ox, k_add(ox, dx))
        ry = k_add(oy, k_mul(tdom, dy)) if is_ray else k_hull(oy, k_add(oy, dy))
        rz = k_add(oz, k_mul(tdom, dz)) if is_ray else k_hull(oz, k_add(oz, dz))
        if ((not bad(*rx) and (rx[1] < tri_x[0] or rx[0] > tri_x[1])) or
            (not bad(*ry) and (ry[1] < tri_y[0] or ry[0] > tri_y[1])) or
            (not bad(*rz) and (rz[1] < tri_z[0] or rz[0] > tri_z[1]))):
            return _RF_DISJOINT, _INV
        nx = k_sub(k_mul(e1y, e2z), k_mul(e1z, e2y))
        ny = k_sub(k_mul(e1z, e2x), k_mul(e1x, e2z))
        nz = k_sub(k_mul(e1x, e2y), k_mul(e1y, e2x))
        s0 = k_dot_3(k_sub(ox, ax), k_sub(oy, ay), k_sub(oz, az), nx, ny, nz)
        if is_ray:
            sd = k_dot_3(dx, dy, dz, nx, ny, nz)
            if not bad(*s0) and not bad(*sd):
                if (s0[0] > 0.0 and sd[0] >= 0.0) or (s0[1] < 0.0 and sd[1] <= 0.0):
                    return _RF_DISJOINT, _INV
        else:
            p1x, p1y, p1z = k_add(ox, dx), k_add(oy, dy), k_add(oz, dz)
            s1 = k_dot_3(k_sub(p1x, ax), k_sub(p1y, ay), k_sub(p1z, az), nx, ny, nz)
            if not bad(*s0) and not bad(*s1):
                if (s0[0] > 0.0 and s1[0] > 0.0) or (s0[1] < 0.0 and s1[1] < 0.0):
                    return _RF_DISJOINT, _INV
        return _RF_INDETERMINATE, tdom



    # ------------------------------------------------------------------ Phase 3 kernels

    def _p3_pos(a): return (not bad(*a)) and a[0] > 0.0
    def _p3_neg(a): return (not bad(*a)) and a[1] < 0.0
    def _p3_nozero(a): return _p3_pos(a) or _p3_neg(a)
    def _p3_haszero(a): return bad(*a) or (a[0] <= 0.0 <= a[1])
    def _p3_nonfinite(a): return not (math.isfinite(a[0]) and math.isfinite(a[1]))

    def _v3_dot(a, b): return k_dot_3(a[0], a[1], a[2], b[0], b[1], b[2])
    def _v3_sub(a, b): return tuple(k_sub(a[i], b[i]) for i in range(3))
    def _v3_cross(a, b):
        return (k_sub(k_mul(a[1], b[2]), k_mul(a[2], b[1])),
                k_sub(k_mul(a[2], b[0]), k_mul(a[0], b[2])),
                k_sub(k_mul(a[0], b[1]), k_mul(a[1], b[0])))
    def _v3_norm2(a): return k_norm2_3(a[0], a[1], a[2])
    def _v3_def_nonzero(a): return _p3_pos(_v3_norm2(a))

    def k_segment_segment_dist2(a0, a1, b0, b1):
        ea = k_point_segment_dist2(a0[0], a0[1], a0[2], b0[0], b0[1], b0[2], b1[0], b1[1], b1[2])
        eb = k_point_segment_dist2(a1[0], a1[1], a1[2], b0[0], b0[1], b0[2], b1[0], b1[1], b1[2])
        ec = k_point_segment_dist2(b0[0], b0[1], b0[2], a0[0], a0[1], a0[2], a1[0], a1[1], a1[2])
        ed = k_point_segment_dist2(b1[0], b1[1], b1[2], a0[0], a0[1], a0[2], a1[0], a1[1], a1[2])
        if bad(*ea) or bad(*eb) or bad(*ec) or bad(*ed):
            return _INV
        lo = min(ea[0], eb[0], ec[0], ed[0])
        hi = min(ea[1], eb[1], ec[1], ed[1])
        u, v, w = _v3_sub(a1, a0), _v3_sub(b1, b0), _v3_sub(a0, b0)
        A, B_, C = _v3_dot(u, u), _v3_dot(u, v), _v3_dot(v, v)
        E, F = _v3_dot(u, w), _v3_dot(v, w)
        det = k_sub(k_mul(A, C), k_sqr(B_))
        finite = all(math.isfinite(p[i][0]) and math.isfinite(p[i][1]) for p in (a0, a1, b0, b1) for i in range(3))
        if _p3_pos(det) and finite:
            sn = k_sub(k_mul(B_, F), k_mul(C, E))
            tn = k_sub(k_mul(A, F), k_mul(B_, E))
            ss, tt = k_div(sn, det), k_div(tn, det)
            inside = (not bad(*ss)) and (not bad(*tt)) and ss[0] >= 0.0 and ss[1] <= 1.0 and tt[0] >= 0.0 and tt[1] <= 1.0
            outside = ((not bad(*ss)) and (ss[1] < 0.0 or ss[0] > 1.0)) or ((not bad(*tt)) and (tt[1] < 0.0 or tt[0] > 1.0))
            if not outside:
                n = _v3_cross(u, v)
                n2 = _v3_norm2(n)
                if _p3_pos(n2):
                    h = _v3_dot(w, n)
                    ld = k_div(k_sqr(h), n2)
                    ilo = 0.0 if bad(*ld) else ld[0]
                else:
                    ilo = 0.0
                if inside:
                    lo = ilo
                elif ilo < lo:
                    lo = ilo
                sm = 0.5 * (max(0.0, min(1.0, ss[0])) + max(0.0, min(1.0, ss[1])))
                tm = 0.5 * (max(0.0, min(1.0, tt[0])) + max(0.0, min(1.0, tt[1])))
                if math.isfinite(sm) and math.isfinite(tm):
                    S, T = (sm, sm), (tm, tm)
                    d2 = (0.0, 0.0)
                    for i in range(3):
                        p = k_add(a0[i], k_mul(S, u[i]))
                        q = k_add(b0[i], k_mul(T, v[i]))
                        d2 = k_add(d2, k_sqr(k_sub(p, q)))
                    if not bad(*d2) and d2[1] < hi:
                        hi = d2[1]
        else:
            blo = 0.0
            for i in range(3):
                ha, hb = k_hull(a0[i], a1[i]), k_hull(b0[i], b1[i])
                if ha[0] > hb[1]:
                    gap = k_sub(ha, hb)
                elif hb[0] > ha[1]:
                    gap = k_sub(hb, ha)
                else:
                    continue
                if bad(*gap):
                    continue
                g2 = k_sqr(gap)
                if not bad(*g2) and g2[0] > blo:
                    blo = g2[0]
            lo = blo
        if lo < 0.0:
            lo = 0.0
        if math.isnan(lo) or math.isnan(hi):
            return _INV
        if lo > hi:
            lo = hi
        return (lo, hi)


    def _cross2(ax, ay, bx, by): return k_sub(k_mul(ax, by), k_mul(ay, bx))

    def _clamp01(t):
        if bad(*t):
            return (0.0, 1.0)
        lo, hi = lfmax(0.0, t[0]), lfmin(1.0, t[1])
        if lo > hi:
            return (0.0, 1.0)
        return (lo, hi)

    def k_segment_segment_intersect_2d(a0x, a0y, a1x, a1y, b0x, b0y, b1x, b1y):
        if any(bad(*v) for v in (a0x, a0y, a1x, a1y, b0x, b0y, b1x, b1y)):
            return _RF_INDETERMINATE, _INV, _INV
        hax, hay = k_hull(a0x, a1x), k_hull(a0y, a1y)
        hbx, hby = k_hull(b0x, b1x), k_hull(b0y, b1y)
        if hax[1] < hbx[0] or hbx[1] < hax[0] or hay[1] < hby[0] or hby[1] < hay[0]:
            return _RF_DISJOINT, _INV, _INV
        rx, ry = k_sub(a1x, a0x), k_sub(a1y, a0y)
        sx, sy = k_sub(b1x, b0x), k_sub(b1y, b0y)
        qx, qy = k_sub(b0x, a0x), k_sub(b0y, a0y)
        d = _cross2(rx, ry, sx, sy)
        if _p3_nozero(d):
            t = k_div(_cross2(qx, qy, sx, sy), d)
            u = k_div(_cross2(qx, qy, rx, ry), d)
            if not bad(*t) and (t[1] < 0.0 or t[0] > 1.0):
                return _RF_DISJOINT, _INV, _INV
            if not bad(*u) and (u[1] < 0.0 or u[0] > 1.0):
                return _RF_DISJOINT, _INV, _INV
            ct, cu = _clamp01(t), _clamp01(u)
            if not bad(*t) and not bad(*u) and t[0] > 0.0 and t[1] < 1.0 and u[0] > 0.0 and u[1] < 1.0:
                return _RF_INTERSECTS, ct, cu
            return _RF_INDETERMINATE, ct, cu
        o1 = _cross2(qx, qy, rx, ry)
        o2 = _cross2(k_sub(b1x, a0x), k_sub(b1y, a0y), rx, ry)
        if (_p3_pos(o1) and _p3_pos(o2)) or (_p3_neg(o1) and _p3_neg(o2)):
            return _RF_DISJOINT, _INV, _INV
        p1 = _cross2(k_sub(a0x, b0x), k_sub(a0y, b0y), sx, sy)
        p2 = _cross2(k_sub(a1x, b0x), k_sub(a1y, b0y), sx, sy)
        if (_p3_pos(p1) and _p3_pos(p2)) or (_p3_neg(p1) and _p3_neg(p2)):
            return _RF_DISJOINT, _INV, _INV
        return _RF_INDETERMINATE, (0.0, 1.0), (0.0, 1.0)


    def _tri_plane_separated(p0, n, q0, q1, q2):
        s0 = _v3_dot(n, _v3_sub(q0, p0))
        s1 = _v3_dot(n, _v3_sub(q1, p0))
        s2 = _v3_dot(n, _v3_sub(q2, p0))
        return ((_p3_pos(s0) and _p3_pos(s1) and _p3_pos(s2)) or
                (_p3_neg(s0) and _p3_neg(s1) and _p3_neg(s2)))

    def _aabb_separated(A, B):
        for i in range(3):
            ha = k_hull(k_hull(A[0][i], A[1][i]), A[2][i])
            hb = k_hull(k_hull(B[0][i], B[1][i]), B[2][i])
            if not bad(*ha) and not bad(*hb) and (ha[1] < hb[0] or hb[1] < ha[0]):
                return True
        return False

    def _tri_line_interval(T, o, n, D, mode):
        d, p = [], []
        for i in range(3):
            di = _v3_dot(n, _v3_sub(T[i], o))
            pi = _v3_dot(D, T[i])
            if bad(*di) or bad(*pi) or _p3_nonfinite(di) or _p3_nonfinite(pi):
                return None
            d.append(di); p.append(pi)
        mn, mx, cnt = _INF, -_INF, 0
        imn, imx = _INF, -_INF
        for i in range(3):
            j = (i + 1) % 3
            di, dj = d[i], d[j]
            if mode == 0:
                if _p3_haszero(di):
                    mn = min(mn, p[i][0]); mx = max(mx, p[i][1]); cnt += 1
                may_cross = not ((di[0] > 0.0 and dj[0] > 0.0) or (di[1] < 0.0 and dj[1] < 0.0))
                if may_cross:
                    den = k_sub(di, dj)
                    if _p3_nozero(den):
                        tt = k_div(di, den)
                        if not bad(*tt) and tt[1] >= 0.0 and tt[0] <= 1.0:
                            tc = _clamp01(tt)
                            q = k_add(p[i], k_mul(tc, k_sub(p[j], p[i])))
                            if not bad(*q):
                                mn = min(mn, q[0]); mx = max(mx, q[1]); cnt += 1
                    else:
                        mn = min(mn, p[i][0], p[j][0]); mx = max(mx, p[i][1], p[j][1]); cnt += 1
            else:
                if (di[1] < 0.0 and dj[0] > 0.0) or (di[0] > 0.0 and dj[1] < 0.0):
                    den = k_sub(di, dj)
                    tt = k_div(di, den)
                    if bad(*tt):
                        return None
                    q = k_add(p[i], k_mul(tt, k_sub(p[j], p[i])))
                    if bad(*q) or _p3_nonfinite(q):
                        return None
                    imn = min(imn, q[1]); imx = max(imx, q[0])
                    cnt += 1
                elif _p3_haszero(di):
                    return None
        if cnt < 1:
            return None
        if mode == 0:
            if mn > mx:
                return None
            return (mn, mx)
        return (imn, imx)

    def k_triangle_triangle_intersect(a0, a1, a2, b0, b1, b2):
        A, B = (a0, a1, a2), (b0, b1, b2)
        if any(bad(*p[i]) for p in A + B for i in range(3)):
            return _RF_INDETERMINATE
        if _aabb_separated(A, B):
            return _RF_DISJOINT
        nA = _v3_cross(_v3_sub(a1, a0), _v3_sub(a2, a0))
        nB = _v3_cross(_v3_sub(b1, b0), _v3_sub(b2, b0))
        if _tri_plane_separated(a0, nA, b0, b1, b2) or _tri_plane_separated(b0, nB, a0, a1, a2):
            return _RF_DISJOINT
        all_disjoint = True
        for (p0, p1), tri in (((a0, a1), B), ((a1, a2), B), ((a2, a0), B),
                              ((b0, b1), A), ((b1, b2), A), ((b2, b0), A)):
            dx, dy, dz = k_sub(p1[0], p0[0]), k_sub(p1[1], p0[1]), k_sub(p1[2], p0[2])
            c, _t = k_ray_or_seg_tri_intersect(False, p0[0], p0[1], p0[2], dx, dy, dz,
                                               tri[0][0], tri[0][1], tri[0][2], tri[1][0], tri[1][1], tri[1][2],
                                               tri[2][0], tri[2][1], tri[2][2])
            if c == _RF_INTERSECTS:
                return _RF_INTERSECTS
            if c != _RF_DISJOINT:
                all_disjoint = False
        if all_disjoint:
            return _RF_DISJOINT
        D = _v3_cross(nA, nB)
        if _v3_def_nonzero(nA) and _v3_def_nonzero(nB) and _v3_def_nonzero(D):
            ra = _tri_line_interval(A, b0, nB, D, 0)
            rb = _tri_line_interval(B, a0, nA, D, 0)
            if ra is not None and rb is not None and (ra[1] < rb[0] or rb[1] < ra[0]):
                return _RF_DISJOINT
            ia = _tri_line_interval(A, b0, nB, D, 1)
            ib = _tri_line_interval(B, a0, nA, D, 1)
            if ia is not None and ib is not None and ia[0] < ib[1] and ib[0] < ia[1]:
                return _RF_INTERSECTS
        return _RF_INDETERMINATE


    def k_solve2x2(A, b):
        if any(bad(*v) or _p3_nonfinite(v) for v in tuple(A) + tuple(b)):
            return None
        det = k_sub(k_mul(A[0], A[3]), k_mul(A[1], A[2]))
        if not _p3_nozero(det) or _p3_nonfinite(det):
            return None
        xc0 = k_div(k_sub(k_mul(A[3], b[0]), k_mul(A[1], b[1])), det)
        xc1 = k_div(k_sub(k_mul(A[0], b[1]), k_mul(A[2], b[0])), det)
        if bad(*xc0) or bad(*xc1):
            return None
        x = [xc0, xc1]
        if _p3_nonfinite(xc0) or _p3_nonfinite(xc1):
            return tuple(x)
        m0, m1 = k_mid(xc0), k_mid(xc1)
        if not (math.isfinite(m0) and math.isfinite(m1)):
            return tuple(x)
        X0, X1 = (m0, m0), (m1, m1)
        r0 = k_sub(b[0], k_add(k_mul(A[0], X0), k_mul(A[1], X1)))
        r1 = k_sub(b[1], k_add(k_mul(A[2], X0), k_mul(A[3], X1)))
        y0 = k_div(k_sub(k_mul(A[3], r0), k_mul(A[1], r1)), det)
        y1 = k_div(k_sub(k_mul(A[0], r1), k_mul(A[2], r0)), det)
        z0, z1 = k_add(X0, y0), k_add(X1, y1)
        if not bad(*z0):
            x[0] = k_intersect(xc0, z0)
        if not bad(*z1):
            x[1] = k_intersect(xc1, z1)
        return tuple(x)

    def _m3_adj(A):
        return [k_sub(k_mul(A[4], A[8]), k_mul(A[5], A[7])),
                k_sub(k_mul(A[2], A[7]), k_mul(A[1], A[8])),
                k_sub(k_mul(A[1], A[5]), k_mul(A[2], A[4])),
                k_sub(k_mul(A[5], A[6]), k_mul(A[3], A[8])),
                k_sub(k_mul(A[0], A[8]), k_mul(A[2], A[6])),
                k_sub(k_mul(A[2], A[3]), k_mul(A[0], A[5])),
                k_sub(k_mul(A[3], A[7]), k_mul(A[4], A[6])),
                k_sub(k_mul(A[1], A[6]), k_mul(A[0], A[7])),
                k_sub(k_mul(A[0], A[4]), k_mul(A[1], A[3]))]

    def _m3_apply(J, v, det):
        return [k_div(k_add(k_add(k_mul(J[3*i], v[0]), k_mul(J[3*i+1], v[1])), k_mul(J[3*i+2], v[2])), det) for i in range(3)]

    def k_solve3x3(A, b):
        if any(bad(*v) or _p3_nonfinite(v) for v in tuple(A) + tuple(b)):
            return None
        J = _m3_adj(A)
        det = k_add(k_add(k_mul(A[0], J[0]), k_mul(A[1], J[3])), k_mul(A[2], J[6]))
        if not _p3_nozero(det) or _p3_nonfinite(det):
            return None
        xc = _m3_apply(J, b, det)
        if any(bad(*v) for v in xc):
            return None
        x = list(xc)
        if any(_p3_nonfinite(v) for v in xc):
            return tuple(x)
        m = [k_mid(v) for v in xc]
        if not all(math.isfinite(t) for t in m):
            return tuple(x)
        X = [(t, t) for t in m]
        r = [k_sub(b[i], k_add(k_add(k_mul(A[3*i], X[0]), k_mul(A[3*i+1], X[1])), k_mul(A[3*i+2], X[2]))) for i in range(3)]
        y = _m3_apply(J, r, det)
        for i in range(3):
            z = k_add(X[i], y[i])
            if not bad(*z):
                it = k_intersect(xc[i], z)
                if not bad(*it):
                    x[i] = it
        return tuple(x)

    def k_mig(a):
        if bad(*a):
            return _QNAN
        if 0.0 <= a[0]:
            return a[0]
        if a[1] <= 0.0:
            return -a[1]
        return 0.0

    def report(op, n):
        hook = helpers["hook"]
        if n > 0 and hook is not None:
            hook(op, n)

    def bounds_of(x, coerce):
        b = helpers["bounds"]
        if b is None:
            raise RuntimeError("realfp interval helpers not initialized")
        return b(x, coerce)

    class Interval64:
        __doc__ = ("Interval64(x) or Interval64(lo, hi): binary64 interval with outward directed rounding "
                   "(pure-Python implementation; backend %s)." % backend_name)
        __slots__ = ("_lo", "_hi")

        def __new__(cls, *args, **kw):
            if kw:
                raise TypeError("Interval64() takes no keyword arguments")
            if len(args) == 0:
                return cls._mk((0.0, 0.0))
            if len(args) == 1:
                x = args[0]
                if isinstance(x, Interval64):
                    return cls._mk((x._lo, x._hi))
                if isinstance(x, float):
                    return cls._mk((x, x))
                r = bounds_of(x, 0)
                if r is None:
                    raise TypeError(f"cannot convert {type(x).__name__} to Interval64")
                return cls._mk(r)
            if len(args) == 2:
                e = []
                for i, x in enumerate(args):
                    if isinstance(x, float):
                        e.append(x)
                        continue
                    r = bounds_of(x, 0)
                    if r is None:
                        raise TypeError(f"cannot convert {type(x).__name__} to an endpoint")
                    e.append(r[i])
                if e[0] == e[0] and e[1] == e[1] and e[0] > e[1]:
                    raise ValueError(f"Interval64: lo > hi ({args[0]!r} > {args[1]!r})")
                return cls._mk((e[0], e[1]))
            raise TypeError("Interval64(x) or Interval64(lo, hi)")

        @classmethod
        def _mk(cls, r, raw=False):
            o = object.__new__(cls)
            if not raw:
                r = canon(r)
            object.__setattr__(o, "_lo", r[0])
            object.__setattr__(o, "_hi", r[1])
            return o

        def __setattr__(self, k, v):
            raise AttributeError("Interval64 is immutable")

        def __delattr__(self, k):
            raise AttributeError("Interval64 is immutable")

        # --- conversion of operands ---
        @staticmethod
        def _as(x):
            if isinstance(x, Interval64):
                return (x._lo, x._hi)
            if isinstance(x, float):
                return canon((x, x))
            r = bounds_of(x, 1)
            return None if r is None else canon(r)

        def _need(self, x):
            r = Interval64._as(x)
            if r is None:
                raise TypeError(f"expected an Interval64 or a number, got {type(x).__name__}")
            return r

        # --- properties ---
        lo = property(lambda s: s._lo, doc="Lower endpoint (float).")
        hi = property(lambda s: s._hi, doc="Upper endpoint (float).")
        lo_bits = property(lambda s: _bits(s._lo))
        hi_bits = property(lambda s: _bits(s._hi))
        bits = property(lambda s: (_bits(s._lo), _bits(s._hi)))
        is_invalid = property(lambda s: bad(s._lo, s._hi))
        is_valid = property(lambda s: not bad(s._lo, s._hi))
        is_empty = property(lambda s: bad(s._lo, s._hi) or s._lo > s._hi or s._lo == _INF or s._hi == -_INF)
        is_finite = property(lambda s: not bad(s._lo, s._hi) and math.isfinite(s._lo) and math.isfinite(s._hi))
        is_whole = property(lambda s: s._lo == -_INF and s._hi == _INF)
        contains_zero = property(lambda s: czero(s._lo, s._hi))

        def to_bits(self):
            return (_bits(self._lo), _bits(self._hi))

        def same_bits(self, other):
            if not isinstance(other, Interval64):
                raise TypeError("same_bits expects an Interval64")
            def sb(x, y):
                return (x != x and y != y) or _bits(x) == _bits(y)
            return sb(self._lo, other._lo) and sb(self._hi, other._hi)

        # --- arithmetic ---
        def _bin(self, other, kern, op, can_invalid, swap=False):
            b = Interval64._as(other)
            if b is None:
                return NotImplemented
            a = (self._lo, self._hi)
            if swap:
                a, b = b, a
            r = kern(a, b)
            if can_invalid and bad(*r) and not bad(*a) and not bad(*b):
                report(op, 1)
            return Interval64._mk(r)

        def __add__(self, o): return self._bin(o, k_add, "add", True)
        def __radd__(self, o): return self._bin(o, k_add, "add", True, True)
        def __sub__(self, o): return self._bin(o, k_sub, "sub", True)
        def __rsub__(self, o): return self._bin(o, k_sub, "sub", True, True)
        def __mul__(self, o): return self._bin(o, k_mul, "mul", False)
        def __rmul__(self, o): return self._bin(o, k_mul, "mul", False, True)
        def __truediv__(self, o): return self._bin(o, k_div, "div", True)
        def __rtruediv__(self, o): return self._bin(o, k_div, "div", True, True)
        def __neg__(self): return Interval64._mk(k_neg((self._lo, self._hi)))
        def __pos__(self): return self
        def __abs__(self): return self.abs()
        def __bool__(self): return True

        def __pow__(self, n, mod=None):
            if mod is not None:
                raise TypeError("pow() with a modulus is not supported for Interval64")
            return self.pown(n)

        def pown(self, n):
            if isinstance(n, bool) or not isinstance(n, int):
                raise TypeError("Interval64 power: exponent must be an int >= 0")
            if n < 0:
                raise ValueError("Interval64 power: negative exponents are not supported (use 1 / x**n)")
            return Interval64._mk(k_pown((self._lo, self._hi), min(n, 2**64 - 1)))

        def sqrt(self):
            a = (self._lo, self._hi)
            r = k_sqrt(a)
            if bad(*r) and not bad(*a):
                report("sqrt", 1)
            return Interval64._mk(r)

        def sin(self): return Interval64._mk(k_sin((self._lo, self._hi)))
        def cos(self): return Interval64._mk(k_cos((self._lo, self._hi)))

        def acos(self):
            a = (self._lo, self._hi)
            r = k_acos(a)
            if bad(*r) and not bad(*a):
                report("acos", 1)
            return Interval64._mk(r)

        def to_rat_bounds(self):
            if not (math.isfinite(self._lo) and math.isfinite(self._hi)):
                raise ValueError("Interval64.to_rat_bounds() requires finite bounds")
            return (self._lo.as_integer_ratio(), self._hi.as_integer_ratio())

        def to_scaled_int(self, scale):
            if isinstance(scale, bool) or not isinstance(scale, int):
                raise TypeError("Interval64.to_scaled_int(scale): scale must be a positive int")
            if scale <= 0:
                raise ValueError("Interval64.to_scaled_int(scale): scale must be positive")
            if not (math.isfinite(self._lo) and math.isfinite(self._hi)):
                raise ValueError("Interval64.to_scaled_int() requires finite bounds")
            n_lo, d_lo = self._lo.as_integer_ratio()
            n_hi, d_hi = self._hi.as_integer_ratio()
            return ((n_lo * scale) // d_lo, -((-n_hi * scale) // d_hi))

        def sqr(self): return Interval64._mk(k_sqr((self._lo, self._hi)))
        def abs(self): return Interval64._mk(k_abs((self._lo, self._hi)))

        def width(self):
            return _QNAN if bad(self._lo, self._hi) else d_sub(self._hi, self._lo, True)

        def mid(self): return k_mid((self._lo, self._hi))

        def mag(self):
            return lfmax(-self._lo, self._hi)  # Lean mag (no NaN guard)

        def mig(self): return k_mig((self._lo, self._hi))

        def rad(self):
            if bad(self._lo, self._hi):
                return _QNAN
            if not (math.isfinite(self._lo) and math.isfinite(self._hi)):
                return math.inf
            m = k_mid((self._lo, self._hi))
            r1 = d_sub(m, self._lo, True)
            r2 = d_sub(self._hi, m, True)
            return r1 if r1 >= r2 else r2

        def sign(self):
            if bad(self._lo, self._hi):
                return None
            if self._lo > 0.0:
                return 1
            if self._hi < 0.0:
                return -1
            if self._lo == 0.0 and self._hi == 0.0:
                return 0
            return None
        def hull(self, o): return Interval64._mk(k_hull((self._lo, self._hi), self._need(o)))
        def intersect(self, o): return Interval64._mk(k_intersect((self._lo, self._hi), self._need(o)))
        def min(self, o):
            b = self._need(o)
            if bad(self._lo, self._hi) or bad(*b):
                return Interval64._mk((float('nan'), float('nan')))
            return Interval64._mk((min(self._lo, b[0]), min(self._hi, b[1])))
        def max(self, o):
            b = self._need(o)
            if bad(self._lo, self._hi) or bad(*b):
                return Interval64._mk((float('nan'), float('nan')))
            return Interval64._mk((max(self._lo, b[0]), max(self._hi, b[1])))
        def div_whole(self, o): return Interval64._mk(k_div_whole((self._lo, self._hi), self._need(o)))

        def div(self, o):
            a, b = (self._lo, self._hi), self._need(o)
            r = k_div(a, b)
            if bad(*r) and not bad(*a) and not bad(*b):
                report("div", 1)
            return Interval64._mk(r)

        def subset(self, o):
            b = self._need(o)
            return not bad(self._lo, self._hi) and not bad(*b) and b[0] <= self._lo and self._hi <= b[1]

        def overlaps(self, o):
            b = self._need(o)
            return (not bad(self._lo, self._hi) and not bad(*b)
                    and lfmax(self._lo, b[0]) <= lfmin(self._hi, b[1]))

        def contains(self, x):
            if bad(self._lo, self._hi):
                return False
            if isinstance(x, Interval64):
                return x.is_valid and self._lo <= x._lo and x._hi <= self._hi
            if isinstance(x, str):
                from fractions import Fraction
                x = Fraction(x)
            return self._lo <= x <= self._hi

        __contains__ = contains

        # --- comparison / hash / repr ---
        def __eq__(self, o):
            if not isinstance(o, Interval64):
                return NotImplemented
            ia, ib = bad(self._lo, self._hi), bad(o._lo, o._hi)
            if ia or ib:
                return ia and ib
            return self._lo == o._lo and self._hi == o._hi

        def __ne__(self, o):
            r = self.__eq__(o)
            return r if r is NotImplemented else not r

        def __hash__(self):
            if bad(self._lo, self._hi):
                return _INVALID_HASH
            return hash((self._lo + 0.0 if self._lo == 0.0 else self._lo,
                         self._hi + 0.0 if self._hi == 0.0 else self._hi))

        def __repr__(self):
            if bad(self._lo, self._hi):
                return "Interval64.invalid()"
            return f"Interval64({self._lo!r}, {self._hi!r})"

        def __str__(self):
            return f"[{self._lo!r}, {self._hi!r}]"

        def __reduce__(self):
            return (type(self).from_bits, self.to_bits())

        # --- constructors ---
        @classmethod
        def from_bits(cls, lo_bits, hi_bits):
            return cls._mk((_ex.from_bits(_u64(lo_bits)), _ex.from_bits(_u64(hi_bits))), raw=True)

        @classmethod
        def whole(cls): return cls._mk(WHOLE)

        @classmethod
        def invalid(cls): return cls._mk(INV)

        @classmethod
        def zero(cls): return cls._mk((0.0, 0.0))

        @classmethod
        def point(cls, x):
            if isinstance(x, float):
                return cls._mk((x, x))
            r = bounds_of(x, 0)
            if r is None:
                raise TypeError("point() expects a float")
            if _bits(r[0]) != _bits(r[1]):
                raise ValueError(f"{x!r} is not exactly representable as binary64")
            return cls._mk((r[0], r[0]))

        @classmethod
        def exact(cls, x):
            if isinstance(x, float):
                return cls._mk((x, x))
            r = bounds_of(x, 0)
            if r is None:
                raise TypeError(f"cannot convert {type(x).__name__} exactly")
            return cls._mk(r)

        @classmethod
        def from_rat(cls, num, den=None):
            from fractions import Fraction
            return cls.exact(Fraction(num) if den is None else Fraction(num, den))

        @classmethod
        def of_rational(cls, num, den=None):
            return cls.from_rat(num, den)

    Interval64.__name__ = Interval64.__qualname__ = "Interval64"
    Interval64.__module__ = "realfp"

    kern = {"add": k_add, "sub": k_sub, "mul": k_mul, "div": k_div, "div_whole": k_div_whole,
            "sqrt": k_sqrt, "sqr": k_sqr, "neg": k_neg, "abs": k_abs, "hull": k_hull,
            "intersect": k_intersect, "sin": k_sin, "cos": k_cos, "acos": k_acos,
            "atan2": k_atan2, "hypot": k_hypot}

    def _batch(op, *bufs):
        name = OPS[op]
        unary = name in _UNARY
        nin = 2 if unary else 4
        if len(bufs) != nin + 2:
            raise TypeError(f"_batch({name}) expects {nin + 2} buffers")
        names = ("a_lo", "a_hi", "b_lo", "b_hi")
        views = []
        for i, b in enumerate(bufs):
            w = i >= nin
            what = ("out_lo", "out_hi")[i - nin] if w else names[i]
            try:
                m = memoryview(b)
            except TypeError:
                raise TypeError(f"{what} must be a {'writable ' if w else ''}C-contiguous float64 buffer "
                                f"(numpy float64 array, array.array('d'), memoryview cast to 'd'), "
                                f"got {type(b).__name__}") from None
            if m.format.lstrip("@=<") != "d" or m.itemsize != 8:
                raise TypeError(f"{what} must have float64 items (format 'd'), got format '{m.format}'")
            if not m.c_contiguous:
                raise TypeError(f"{what} must be C-contiguous")
            if w and m.readonly:
                raise TypeError(f"{what} must be a writable C-contiguous float64 buffer")
            views.append(m.cast("B").cast("d"))
        olo, ohi = views[nin], views[nin + 1]
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        ins = views[:nin]
        for i, v in enumerate(ins):
            if len(v) not in (n, 1):
                raise ValueError(f"{names[i]} has length {len(v)}; expected {n} (or 1 to broadcast)")
        k = kern[name]
        badn = 0
        for i in range(n):
            a = (ins[0][i if len(ins[0]) > 1 else 0], ins[1][i if len(ins[1]) > 1 else 0])
            if unary:
                b = (0.0, 0.0)
                r = k(a)
            else:
                b = (ins[2][i if len(ins[2]) > 1 else 0], ins[3][i if len(ins[3]) > 1 else 0])
                r = k(a, b)
            r = canon(r)
            if bad(*r) and not bad(*a) and not bad(*b) and name != "intersect":
                badn += 1
            olo[i], ohi[i] = r
        return badn


    def _f64_view(b, what, writable=False):
        try:
            m = memoryview(b)
        except TypeError:
            raise TypeError(f"{what} must be a {'writable ' if writable else ''}C-contiguous float64 buffer "
                            f"(numpy float64 array, array.array('d'), memoryview cast to 'd'), "
                            f"got {type(b).__name__}") from None
        if m.format.lstrip("@=<>!") != "d" or m.itemsize != 8:
            raise TypeError(f"{what} must have float64 items (format 'd'), got format '{m.format}'")
        if not m.c_contiguous:
            raise TypeError(f"{what} must be C-contiguous")
        if writable and m.readonly:
            raise TypeError(f"{what} must be a writable C-contiguous float64 buffer")
        return m.cast("B").cast("d")

    def _i8_view(b, what, writable=False):
        try:
            m = memoryview(b)
        except TypeError:
            raise TypeError(f"{what} must be a {'writable ' if writable else ''}C-contiguous int8 buffer "
                            f"(numpy int8 array, array.array('b'), memoryview), got {type(b).__name__}") from None
        if m.format.lstrip("@=<>!") != "b" or m.itemsize != 1:
            raise TypeError(f"{what} must have int8 items (format 'b'), got format '{m.format}'")
        if not m.c_contiguous:
            raise TypeError(f"{what} must be C-contiguous")
        if writable and m.readonly:
            raise TypeError(f"{what} must be a writable C-contiguous int8 buffer")
        return m.cast("b")

    def _in_views(bufs, n):
        vs = []
        for idx, b in enumerate(bufs):
            v = _f64_view(b, f"in[{idx}]", False)
            if len(v) not in (n, 1):
                raise ValueError(f"input {idx} has length {len(v)}; expected {n} (or 1 to broadcast)")
            vs.append(v)
        return vs

    def _at(v, i):
        return v[i if len(v) > 1 else 0]

    def _batch_dot3(*bufs):
        if len(bufs) != 14:
            raise TypeError("_batch_dot3 expects 14 buffers")
        olo, ohi = _f64_view(bufs[12], "out_lo", True), _f64_view(bufs[13], "out_hi", True)
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        v = _in_views(bufs[:12], n)
        badn = 0
        for i in range(n):
            ax = (_at(v[0], i), _at(v[1], i)); ay = (_at(v[2], i), _at(v[3], i)); az = (_at(v[4], i), _at(v[5], i))
            bx = (_at(v[6], i), _at(v[7], i)); by = (_at(v[8], i), _at(v[9], i)); bz = (_at(v[10], i), _at(v[11], i))
            in_bad = bad(*ax) or bad(*ay) or bad(*az) or bad(*bx) or bad(*by) or bad(*bz)
            r = canon(k_add(k_add(k_mul(ax, bx), k_mul(ay, by)), k_mul(az, bz)))
            if bad(*r) and not in_bad:
                badn += 1
            olo[i], ohi[i] = r
        return badn

    def _batch_cross3(*bufs):
        if len(bufs) != 18:
            raise TypeError("_batch_cross3 expects 18 buffers")
        outs = [_f64_view(bufs[12 + k], f"out[{k}]", True) for k in range(6)]
        n = len(outs[0])
        if any(len(o) != n for o in outs[1:]):
            raise ValueError("all output buffers must have the same length")
        v = _in_views(bufs[:12], n)
        badn = 0
        for i in range(n):
            ax = (_at(v[0], i), _at(v[1], i)); ay = (_at(v[2], i), _at(v[3], i)); az = (_at(v[4], i), _at(v[5], i))
            bx = (_at(v[6], i), _at(v[7], i)); by = (_at(v[8], i), _at(v[9], i)); bz = (_at(v[10], i), _at(v[11], i))
            in_bad = bad(*ax) or bad(*ay) or bad(*az) or bad(*bx) or bad(*by) or bad(*bz)
            rx = canon(k_sub(k_mul(ay, bz), k_mul(az, by)))
            ry = canon(k_sub(k_mul(az, bx), k_mul(ax, bz)))
            rz = canon(k_sub(k_mul(ax, by), k_mul(ay, bx)))
            if not in_bad:
                if bad(*rx): badn += 1
                if bad(*ry): badn += 1
                if bad(*rz): badn += 1
            outs[0][i], outs[1][i] = rx
            outs[2][i], outs[3][i] = ry
            outs[4][i], outs[5][i] = rz
        return badn

    def _batch_plane(*bufs):
        if len(bufs) != 16:
            raise TypeError("_batch_plane expects 16 buffers")
        olo, ohi = _f64_view(bufs[14], "out_lo", True), _f64_view(bufs[15], "out_hi", True)
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        v = _in_views(bufs[:14], n)
        badn = 0
        for i in range(n):
            a = (_at(v[0], i), _at(v[1], i)); b = (_at(v[2], i), _at(v[3], i))
            c = (_at(v[4], i), _at(v[5], i)); d = (_at(v[6], i), _at(v[7], i))
            x = (_at(v[8], i), _at(v[9], i)); y = (_at(v[10], i), _at(v[11], i)); z = (_at(v[12], i), _at(v[13], i))
            in_bad = bad(*a) or bad(*b) or bad(*c) or bad(*d) or bad(*x) or bad(*y) or bad(*z)
            r = canon(k_add(k_add(k_add(k_mul(a, x), k_mul(b, y)), k_mul(c, z)), d))
            if bad(*r) and not in_bad:
                badn += 1
            olo[i], ohi[i] = r
        return badn

    def _batch_plane_classify(*bufs):
        if len(bufs) != 16:
            raise TypeError("_batch_plane_classify expects 16 arguments")
        lab = _i8_view(bufs[14], "out_label", True)
        n = len(lab)
        frac = None
        if bufs[15] is not None:
            frac = _f64_view(bufs[15], "out_frac", True)
            if len(frac) != n:
                raise ValueError("out_frac must match out_label length")
        v = _in_views(bufs[:14], n)
        badn = 0
        for i in range(n):
            a = (_at(v[0], i), _at(v[1], i)); b = (_at(v[2], i), _at(v[3], i))
            c = (_at(v[4], i), _at(v[5], i)); d = (_at(v[6], i), _at(v[7], i))
            x = (_at(v[8], i), _at(v[9], i)); y = (_at(v[10], i), _at(v[11], i)); z = (_at(v[12], i), _at(v[13], i))
            in_bad = bad(*a) or bad(*b) or bad(*c) or bad(*d) or bad(*x) or bad(*y) or bad(*z)
            r = canon(k_add(k_add(k_add(k_mul(a, x), k_mul(b, y)), k_mul(c, z)), d))
            lv = 0
            fv = _QNAN
            if bad(*r):
                if not in_bad:
                    badn += 1
            elif r[0] >= 0.0:
                lv = 1; fv = 1.0
            elif r[1] < 0.0:
                lv = -1; fv = 0.0
            else:
                lv = 0
                span = r[1] - r[0]
                fv = (r[1] / span) if (math.isfinite(r[1]) and math.isfinite(span) and span > 0.0) else _QNAN
            lab[i] = lv
            if frac is not None:
                frac[i] = fv
        return badn

    def _batch_triangle_volume(*bufs):
        if len(bufs) != 20:
            raise TypeError("_batch_triangle_volume expects 20 buffers")
        olo, ohi = _f64_view(bufs[18], "out_lo", True), _f64_view(bufs[19], "out_hi", True)
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        v = _in_views(bufs[:18], n)
        six = (6.0, 6.0)
        badn = 0
        for i in range(n):
            ax = (_at(v[0], i), _at(v[1], i)); ay = (_at(v[2], i), _at(v[3], i)); az = (_at(v[4], i), _at(v[5], i))
            bx = (_at(v[6], i), _at(v[7], i)); by = (_at(v[8], i), _at(v[9], i)); bz = (_at(v[10], i), _at(v[11], i))
            cx = (_at(v[12], i), _at(v[13], i)); cy = (_at(v[14], i), _at(v[15], i)); cz = (_at(v[16], i), _at(v[17], i))
            in_bad = (bad(*ax) or bad(*ay) or bad(*az) or bad(*bx) or bad(*by) or bad(*bz)
                      or bad(*cx) or bad(*cy) or bad(*cz))
            bcx = k_sub(k_mul(by, cz), k_mul(bz, cy))
            bcy = k_sub(k_mul(bz, cx), k_mul(bx, cz))
            bcz = k_sub(k_mul(bx, cy), k_mul(by, cx))
            det = k_add(k_add(k_mul(ax, bcx), k_mul(ay, bcy)), k_mul(az, bcz))
            r = canon(k_div(det, six))
            if bad(*r) and not in_bad:
                badn += 1
            olo[i], ohi[i] = r
        return badn

    def _batch_triangle_area(*bufs):
        if len(bufs) != 20:
            raise TypeError("_batch_triangle_area expects 20 buffers")
        olo, ohi = _f64_view(bufs[18], "out_lo", True), _f64_view(bufs[19], "out_hi", True)
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        v = _in_views(bufs[:18], n)
        half = (0.5, 0.5)
        badn = 0
        for i in range(n):
            ax = (_at(v[0], i), _at(v[1], i)); ay = (_at(v[2], i), _at(v[3], i)); az = (_at(v[4], i), _at(v[5], i))
            bx = (_at(v[6], i), _at(v[7], i)); by = (_at(v[8], i), _at(v[9], i)); bz = (_at(v[10], i), _at(v[11], i))
            cx = (_at(v[12], i), _at(v[13], i)); cy = (_at(v[14], i), _at(v[15], i)); cz = (_at(v[16], i), _at(v[17], i))
            in_bad = (bad(*ax) or bad(*ay) or bad(*az) or bad(*bx) or bad(*by) or bad(*bz)
                      or bad(*cx) or bad(*cy) or bad(*cz))
            ux = k_sub(bx, ax); uy = k_sub(by, ay); uz = k_sub(bz, az)
            vx = k_sub(cx, ax); vy = k_sub(cy, ay); vz = k_sub(cz, az)
            nx = k_sub(k_mul(uy, vz), k_mul(uz, vy))
            ny = k_sub(k_mul(uz, vx), k_mul(ux, vz))
            nz = k_sub(k_mul(ux, vy), k_mul(uy, vx))
            n2 = k_add(k_add(k_sqr(nx), k_sqr(ny)), k_sqr(nz))
            r = canon(k_mul(k_sqrt(n2), half))
            if bad(*r) and not in_bad:
                badn += 1
            olo[i], ohi[i] = r
        return badn


    def _need_pair(o):
        if isinstance(o, Interval64):
            return (o._lo, o._hi)
        iv_o = Interval64(o)
        return (iv_o._lo, iv_o._hi)

    def _atan2(y, x):
        return Interval64._mk(k_atan2(_need_pair(y), _need_pair(x)))

    def _hypot(x, y):
        return Interval64._mk(k_hypot(_need_pair(x), _need_pair(y)))

    def _point_segment_dist2(*args):
        vs = [_need_pair(a) for a in args]
        return Interval64._mk(k_point_segment_dist2(*vs))

    def _point_triangle_dist2(*args):
        vs = [_need_pair(a) for a in args]
        return Interval64._mk(k_point_triangle_dist2(*vs))

    def _segment_triangle_intersect(*args):
        vs = [_need_pair(a) for a in args]
        dx, dy, dz = k_sub(vs[3], vs[0]), k_sub(vs[4], vs[1]), k_sub(vs[5], vs[2])
        cls, t_iv = k_ray_or_seg_tri_intersect(False, vs[0], vs[1], vs[2], dx, dy, dz, *vs[6:])
        return (cls, None if cls == _RF_DISJOINT else Interval64._mk(t_iv))

    def _ray_triangle_intersect(*args):
        vs = [_need_pair(a) for a in args]
        cls, t_iv = k_ray_or_seg_tri_intersect(True, *vs)
        return (cls, None if cls == _RF_DISJOINT else Interval64._mk(t_iv))

    def _batch_norm2(*bufs):
        olo = _f64_view(bufs[6], "out_lo", True)
        ohi = _f64_view(bufs[7], "out_hi", True)
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        ins = _in_views(bufs[:6], n)
        badn = 0
        for i in range(n):
            g = lambda k: ins[k][i if len(ins[k]) > 1 else 0]
            vx, vy, vz = (g(0), g(1)), (g(2), g(3)), (g(4), g(5))
            in_bad = bad(*vx) or bad(*vy) or bad(*vz)
            r = canon(k_norm2_3(vx, vy, vz))
            if bad(*r) and not in_bad:
                badn += 1
            olo[i], ohi[i] = r
        return badn

    def _batch_hypot3(*bufs):
        olo = _f64_view(bufs[6], "out_lo", True)
        ohi = _f64_view(bufs[7], "out_hi", True)
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        ins = _in_views(bufs[:6], n)
        badn = 0
        for i in range(n):
            g = lambda k: ins[k][i if len(ins[k]) > 1 else 0]
            vx, vy, vz = (g(0), g(1)), (g(2), g(3)), (g(4), g(5))
            in_bad = bad(*vx) or bad(*vy) or bad(*vz)
            r = canon(k_hypot3(vx, vy, vz))
            if bad(*r) and not in_bad:
                badn += 1
            olo[i], ohi[i] = r
        return badn

    def _batch_det3x3(*bufs):
        olo = _f64_view(bufs[18], "out_lo", True)
        ohi = _f64_view(bufs[19], "out_hi", True)
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        ins = _in_views(bufs[:18], n)
        badn = 0
        for i in range(n):
            g = lambda k: ins[k][i if len(ins[k]) > 1 else 0]
            ax, ay, az = (g(0), g(1)), (g(2), g(3)), (g(4), g(5))
            bx, by, bz = (g(6), g(7)), (g(8), g(9)), (g(10), g(11))
            cx, cy, cz = (g(12), g(13)), (g(14), g(15)), (g(16), g(17))
            in_bad = any(bad(*v) for v in (ax, ay, az, bx, by, bz, cx, cy, cz))
            bcx = k_sub(k_mul(by, cz), k_mul(bz, cy))
            bcy = k_sub(k_mul(bz, cx), k_mul(bx, cz))
            bcz = k_sub(k_mul(bx, cy), k_mul(by, cx))
            r = canon(k_dot_3(ax, ay, az, bcx, bcy, bcz))
            if bad(*r) and not in_bad:
                badn += 1
            olo[i], ohi[i] = r
        return badn

    def _batch_sum(a_lo, a_hi):
        vlo = _f64_view(a_lo, "a_lo", False)
        vhi = _f64_view(a_hi, "a_hi", False)
        n = len(vlo)
        if len(vhi) != n:
            raise ValueError("a_lo and a_hi must have the same length")
        if n == 0:
            return (Interval64._mk((0.0, 0.0)), 0)
        acc = (vlo[0], vhi[0])
        any_in_bad = bad(*acc)
        for i in range(1, n):
            cur = (vlo[i], vhi[i])
            if bad(*cur):
                any_in_bad = True
            acc = k_add(acc, cur)
        acc = canon(acc)
        return (Interval64._mk(acc), 1 if (bad(*acc) and not any_in_bad) else 0)

    def _batch_point_segment_dist2(*bufs):
        olo = _f64_view(bufs[18], "out_lo", True)
        ohi = _f64_view(bufs[19], "out_hi", True)
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        ins = _in_views(bufs[:18], n)
        badn = 0
        for i in range(n):
            vs = [(ins[2*k][i if len(ins[2*k]) > 1 else 0],
                   ins[2*k+1][i if len(ins[2*k+1]) > 1 else 0]) for k in range(9)]
            in_bad = any(bad(*v) for v in vs)
            r = canon(k_point_segment_dist2(*vs))
            if bad(*r) and not in_bad:
                badn += 1
            olo[i], ohi[i] = r
        return badn

    def _batch_point_triangle_dist2(*bufs):
        olo = _f64_view(bufs[24], "out_lo", True)
        ohi = _f64_view(bufs[25], "out_hi", True)
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        ins = _in_views(bufs[:24], n)
        badn = 0
        for i in range(n):
            vs = [(ins[2*k][i if len(ins[2*k]) > 1 else 0],
                   ins[2*k+1][i if len(ins[2*k+1]) > 1 else 0]) for k in range(12)]
            in_bad = any(bad(*v) for v in vs)
            r = canon(k_point_triangle_dist2(*vs))
            if bad(*r) and not in_bad:
                badn += 1
            olo[i], ohi[i] = r
        return badn

    def _do_batch_tri_intersect(bufs, is_ray):
        lab = _i8_view(bufs[30], "out_label", True)
        n = len(lab)
        tlo = thi = None
        if bufs[31] is not None:
            tlo = _f64_view(bufs[31], "out_t_lo", True)
            thi = _f64_view(bufs[32], "out_t_hi", True)
            if len(tlo) != n or len(thi) != n:
                raise ValueError("out_t_lo and out_t_hi must match out_label length")
        ins = _in_views(bufs[:30], n)
        for i in range(n):
            vs = [(ins[2*k][i if len(ins[2*k]) > 1 else 0],
                   ins[2*k+1][i if len(ins[2*k+1]) > 1 else 0]) for k in range(15)]
            if is_ray:
                dx, dy, dz = vs[3], vs[4], vs[5]
            else:
                dx, dy, dz = k_sub(vs[3], vs[0]), k_sub(vs[4], vs[1]), k_sub(vs[5], vs[2])
            cls, t_iv = k_ray_or_seg_tri_intersect(is_ray, vs[0], vs[1], vs[2], dx, dy, dz, *vs[6:])
            lab[i] = cls
            if tlo is not None:
                t_iv = canon(t_iv)
                tlo[i], thi[i] = t_iv
        return 0

    def _batch_segment_triangle_intersect(*bufs):
        return _do_batch_tri_intersect(bufs, False)

    def _batch_ray_triangle_intersect(*bufs):
        return _do_batch_tri_intersect(bufs, True)


    def _centered_form(f_mid, g_lo, g_hi, x_lo, x_hi, m, direct):
        fm = _need_pair(f_mid)
        gl = _f64_view(g_lo, "g_lo", False)
        gh = _f64_view(g_hi, "g_hi", False)
        xl = _f64_view(x_lo, "x_lo", False)
        xh = _f64_view(x_hi, "x_hi", False)
        n = len(xl)
        if not (len(gl) == len(gh) == len(xh) == n):
            raise ValueError("g_lo, g_hi, x_lo and x_hi must have the same length")
        mv = None
        if m is not None:
            mv = _f64_view(m, "mid", False)
            if len(mv) != n:
                raise ValueError("mid must have the same length as x_lo")
        dv = None if direct is None else _need_pair(direct)
        acc = fm
        in_bad = bad(*fm)
        for k in range(n):
            x = (xl[k], xh[k])
            if mv is not None:
                mk = mv[k]
                if not math.isfinite(mk):
                    return (None, 0, 1, k)
                if not bad(*x) and not (x[0] <= mk <= x[1]):
                    return (None, 0, 3, k)
            else:
                mk = k_mid(x)
            g = (gl[k], gh[k])
            if bad(*g) or bad(*x):
                in_bad = True
            acc = k_add(acc, k_mul(g, k_sub(x, (mk, mk))))
        if dv is not None:
            if bad(*dv):
                in_bad = True
            acc = k_intersect(acc, dv)
        acc = canon(acc)
        return (Interval64._mk(acc), 1 if (bad(*acc) and not in_bad) else 0, 0, -1)


    def _p3_ivs(args):
        return [_need_pair(a) for a in args]

    def _triangle_triangle_intersect(*args):
        v = _p3_ivs(args)
        pts = [tuple(v[3*k:3*k+3]) for k in range(6)]
        return k_triangle_triangle_intersect(*pts)

    def _segment_segment_intersect_2d(*args):
        c, t, u = k_segment_segment_intersect_2d(*_p3_ivs(args))
        if c == _RF_DISJOINT:
            return (c, None, None)
        return (c, Interval64._mk(t), Interval64._mk(u))

    def _segment_segment_dist2(*args):
        v = _p3_ivs(args)
        return Interval64._mk(k_segment_segment_dist2(tuple(v[0:3]), tuple(v[3:6]), tuple(v[6:9]), tuple(v[9:12])))

    def _solve2x2(*args):
        v = _p3_ivs(args)
        r = k_solve2x2(v[0:4], v[4:6])
        return None if r is None else tuple(Interval64._mk(x) for x in r)

    def _solve3x3(*args):
        v = _p3_ivs(args)
        r = k_solve3x3(v[0:9], v[9:12])
        return None if r is None else tuple(Interval64._mk(x) for x in r)

    def _batch_triangle_triangle_intersect(*bufs):
        lab = _i8_view(bufs[36], "out_label", True)
        n = len(lab)
        ins = _in_views(bufs[:36], n)
        for i in range(n):
            v = [_at(ins[k], i) for k in range(36)]
            vv = [(v[2*k], v[2*k+1]) for k in range(18)]
            pts = [tuple(vv[3*k:3*k+3]) for k in range(6)]
            lab[i] = k_triangle_triangle_intersect(*pts)
        return 0

    def _batch_segment_segment_intersect_2d(*bufs):
        lab = _i8_view(bufs[16], "out_label", True)
        n = len(lab)
        outs = None
        if bufs[17] is not None:
            outs = [_f64_view(bufs[j], "out", True) for j in range(17, 21)]
            if any(len(o) != n for o in outs):
                raise ValueError("output buffers must have the same length")
        ins = _in_views(bufs[:16], n)
        for i in range(n):
            v = [(_at(ins[2*k], i), _at(ins[2*k+1], i)) for k in range(8)]
            c, t, u = k_segment_segment_intersect_2d(*v)
            lab[i] = c
            if outs is not None:
                t, u = canon(t), canon(u)
                outs[0][i], outs[1][i], outs[2][i], outs[3][i] = t[0], t[1], u[0], u[1]
        return 0

    def _batch_segment_segment_dist2(*bufs):
        olo = _f64_view(bufs[24], "out_lo", True)
        ohi = _f64_view(bufs[25], "out_hi", True)
        n = len(olo)
        if len(ohi) != n:
            raise ValueError("out_lo and out_hi must have the same length")
        ins = _in_views(bufs[:24], n)
        badn = 0
        for i in range(n):
            v = [(_at(ins[2*k], i), _at(ins[2*k+1], i)) for k in range(12)]
            in_bad = any(bad(*x) for x in v)
            r = canon(k_segment_segment_dist2(tuple(v[0:3]), tuple(v[3:6]), tuple(v[6:9]), tuple(v[9:12])))
            if bad(*r) and not in_bad:
                badn += 1
            olo[i], ohi[i] = r
        return badn

    def _p3_batch_solve(bufs, dim):
        nin = 2 * (dim * dim + dim)
        outs = [_f64_view(bufs[nin + j], "out", True) for j in range(2 * dim)]
        n = len(outs[0])
        if any(len(o) != n for o in outs):
            raise ValueError("output buffers must have the same length")
        ins = _in_views(bufs[:nin], n)
        badn = 0
        for i in range(n):
            v = [(_at(ins[2*k], i), _at(ins[2*k+1], i)) for k in range(nin // 2)]
            r = k_solve2x2(v[0:4], v[4:6]) if dim == 2 else k_solve3x3(v[0:9], v[9:12])
            if r is None:
                badn += 1
                r = [_INV] * dim
            for j in range(dim):
                x = canon(r[j])
                outs[2*j][i], outs[2*j+1][i] = x
        return badn

    def _batch_solve2x2(*bufs):
        return _p3_batch_solve(bufs, 2)

    def _batch_solve3x3(*bufs):
        return _p3_batch_solve(bufs, 3)

    def _set_helpers(bounds, hook):
        helpers["bounds"] = bounds
        helpers["hook"] = hook

    def _dir(op, a, b, up):
        if op == "sqrt":
            return d_sqrt(a, up)
        return {"add": d_add, "sub": d_sub, "mul": d_mul, "div": d_div}[op](a, b, up)

    ns = SimpleNamespace(
        Interval64=Interval64, _batch=_batch, _batch_dot3=_batch_dot3, _batch_cross3=_batch_cross3,
        _batch_plane=_batch_plane, _batch_plane_classify=_batch_plane_classify,
        _batch_triangle_volume=_batch_triangle_volume, _batch_triangle_area=_batch_triangle_area,
        _atan2=_atan2, _hypot=_hypot,
        _point_segment_dist2=_point_segment_dist2, _point_triangle_dist2=_point_triangle_dist2,
        _segment_triangle_intersect=_segment_triangle_intersect, _ray_triangle_intersect=_ray_triangle_intersect,
        _batch_norm2=_batch_norm2, _batch_hypot3=_batch_hypot3, _batch_det3x3=_batch_det3x3,
        _batch_sum=_batch_sum, _centered_form=_centered_form,
        _triangle_triangle_intersect=_triangle_triangle_intersect,
        _segment_segment_intersect_2d=_segment_segment_intersect_2d,
        _segment_segment_dist2=_segment_segment_dist2, _solve2x2=_solve2x2, _solve3x3=_solve3x3,
        _batch_triangle_triangle_intersect=_batch_triangle_triangle_intersect,
        _batch_segment_segment_intersect_2d=_batch_segment_segment_intersect_2d,
        _batch_segment_segment_dist2=_batch_segment_segment_dist2,
        _batch_solve2x2=_batch_solve2x2, _batch_solve3x3=_batch_solve3x3, _batch_point_segment_dist2=_batch_point_segment_dist2,
        _batch_point_triangle_dist2=_batch_point_triangle_dist2,
        _batch_segment_triangle_intersect=_batch_segment_triangle_intersect,
        _batch_ray_triangle_intersect=_batch_ray_triangle_intersect,
        _set_helpers=_set_helpers,
        backend=lambda: backend_name, rounding_is_nearest=rounding_is_nearest, _dir=_dir,
        _set_gil_threshold=lambda n: 256, GIL_THRESHOLD=256,
    )
    for i, name in enumerate(OPS):
        setattr(ns, name, i)
    return ns


def _u64(x) -> int:
    x = int(x)
    if not 0 <= x < 2**64:
        raise OverflowError("bit pattern must be in [0, 2**64)")
    return x


class _ExactPrims:
    add = staticmethod(_ex.add)
    sub = staticmethod(_ex.sub)
    mul = staticmethod(_ex.mul)
    div = staticmethod(_ex.div)
    sqrt = staticmethod(_ex.sqrt)


def make_python():
    """The exact pure-Python backend (no C at all)."""
    return make(_ExactPrims, "python")
