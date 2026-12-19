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
from types import SimpleNamespace

from . import _iv64_exact as _ex

_INF = math.inf
_QNAN = _ex._QNAN
_MAXF = _ex.MAX_FINITE
_INVALID_HASH = 0x1A2B3C4D

OPS = ("add", "sub", "mul", "div", "div_whole", "sqrt", "sqr", "neg", "abs", "hull", "intersect")
_UNARY = {"sqrt", "sqr", "neg", "abs"}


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
            "intersect": k_intersect}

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
