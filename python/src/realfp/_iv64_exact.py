"""Exact (Fraction-based) IEEE 754 binary64 directed rounding, in pure Python.

This is the reference semantics of realfp's directed kernels written out with
Python integers and :class:`fractions.Fraction`:

* :func:`round_down` / :func:`round_up` (and :func:`round_rat`) round an exact
  rational to binary64 toward -inf / +inf.  They match Lean's
  ``Interval64.Float.ofRatDown`` / ``ofRatUp`` (``Interval64/OfRat.lean``):
  IEEE overflow (toward -inf a huge positive gives +maxFinite, a huge negative
  gives -inf; dually toward +inf) and ``0 -> +0``.
* :func:`add`, :func:`sub`, :func:`mul`, :func:`div`, :func:`sqrt` are the
  directed scalar operations with IEEE special values and the IEEE 754-2019
  section 6.3 signed-zero rules (``Interval64/Spec.lean``).

It is slow (big-integer arithmetic) and is used as the ``"python"`` fallback
backend of :mod:`realfp.interval` when the C extension is not available, and as
an independent oracle in the test suite.  No numpy, no C.
"""
from __future__ import annotations

import math
import struct
from decimal import Decimal
from fractions import Fraction
from numbers import Rational

__all__ = [
    "MAX_FINITE", "bits", "from_bits", "next_up", "next_down", "round_down", "round_up",
    "round_rat", "to_fraction", "add", "sub", "mul", "div", "sqrt",
]

MAX_FINITE = 1.7976931348623157e308
_NEG_ZERO = -0.0
_QNAN = struct.unpack("<d", struct.pack("<Q", 0x7FF8000000000000))[0]


def bits(x: float) -> int:
    """The IEEE 754 bit pattern of a double, as an unsigned 64-bit int."""
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def from_bits(u: int) -> float:
    """The double with bit pattern ``u`` (an int in ``[0, 2**64)``)."""
    return struct.unpack("<d", struct.pack("<Q", u & 0xFFFFFFFFFFFFFFFF))[0]


def next_up(x: float) -> float:
    """IEEE nextUp (NaN and +inf unchanged; +-0 -> min subnormal)."""
    if x != x or x == math.inf:
        return x
    if x == 0.0:
        return 5e-324
    u = bits(x)
    return from_bits(u - 1 if u >> 63 else u + 1)


def next_down(x: float) -> float:
    """IEEE nextDown."""
    return -next_up(-x)


def _round_pos(n: int, d: int, up: bool) -> float:
    """Directed rounding of the positive rational n/d (n, d > 0)."""
    # k = max(e - 52, -1074) with m = floor(n/d / 2^k) in [2^52, 2^53) unless subnormal.
    e = n.bit_length() - d.bit_length()
    k = max(e - 53, -1074)
    while True:
        if k >= 0:
            m, r = divmod(n, d << k)
        else:
            m, r = divmod(n << (-k), d)
        if m >= (1 << 53):
            k += 1
            continue
        if m < (1 << 52) and k > -1074:
            k -= 1
            continue
        break
    if k > 971:  # magnitude >= 2^1024
        return math.inf if up else MAX_FINITE
    if r and up:
        m += 1
    if m == (1 << 53) and k == 971:
        return math.inf
    return math.ldexp(m, k)


def round_rat(q, up: bool) -> float:
    """Directed rounding of an exact rational ``q`` (int, Fraction, ...) to binary64."""
    q = Fraction(q)
    if q == 0:
        return 0.0
    if q > 0:
        return _round_pos(q.numerator, q.denominator, up)
    return -_round_pos(-q.numerator, q.denominator, not up)


def round_down(q) -> float:
    """Greatest binary64 ``<= q`` (or -inf); Lean ``Float.ofRatDown``."""
    return round_rat(q, False)


def round_up(q) -> float:
    """Least binary64 ``>= q`` (or +inf); Lean ``Float.ofRatUp``."""
    return round_rat(q, True)


def to_fraction(x) -> Fraction:
    """Exact rational value of a float, int, Fraction, Decimal or decimal string.

    Raises ``ValueError`` for NaN / infinity / unparsable strings."""
    if isinstance(x, bool):
        return Fraction(int(x))
    if isinstance(x, float):
        if not math.isfinite(x):
            raise ValueError(f"not a finite number: {x!r}")
        return Fraction(x)
    if isinstance(x, (int, Fraction, Rational)):
        return Fraction(x)
    if isinstance(x, Decimal):
        if not x.is_finite():
            raise ValueError(f"not a finite number: {x!r}")
        return Fraction(x)
    if isinstance(x, str):
        s = x.strip().replace("_", "")
        try:
            return Fraction(s)  # accepts "1/3", "0.1", "1e-3", "-2.5E+7"
        except (ValueError, ZeroDivisionError):
            raise ValueError(f"not an exact decimal or fraction: {x!r}") from None
    raise TypeError(f"cannot convert {type(x).__name__} to an exact rational")


def _signbit(x: float) -> bool:
    return math.copysign(1.0, x) < 0


def _zero(neg: bool) -> float:
    return _NEG_ZERO if neg else 0.0


def add(a: float, b: float, up: bool) -> float:
    """Directed ``a + b`` (IEEE 754, including signed zeros)."""
    if a != a or b != b:
        return _QNAN
    ia, ib = math.isinf(a), math.isinf(b)
    if ia or ib:
        if ia and ib and _signbit(a) != _signbit(b):
            return _QNAN
        return a if ia else b
    if a == 0.0 and b == 0.0:
        if _signbit(a) == _signbit(b):
            return a
        return 0.0 if up else _NEG_ZERO
    if a == 0.0:
        return b
    if b == 0.0:
        return a
    s = Fraction(a) + Fraction(b)
    if s == 0:
        return 0.0 if up else _NEG_ZERO
    return round_rat(s, up)


def sub(a: float, b: float, up: bool) -> float:
    """Directed ``a - b`` (= ``a + (-b)``)."""
    return add(a, -b, up)


def mul(a: float, b: float, up: bool) -> float:
    """Directed ``a * b``."""
    if a != a or b != b:
        return _QNAN
    neg = _signbit(a) != _signbit(b)
    if math.isinf(a) or math.isinf(b):
        if a == 0.0 or b == 0.0:
            return _QNAN
        return -math.inf if neg else math.inf
    if a == 0.0 or b == 0.0:
        return _zero(neg)
    r = round_rat(Fraction(a) * Fraction(b), up)
    return _zero(neg) if r == 0.0 else r


def div(a: float, b: float, up: bool) -> float:
    """Directed ``a / b``."""
    if a != a or b != b:
        return _QNAN
    neg = _signbit(a) != _signbit(b)
    ia, ib = math.isinf(a), math.isinf(b)
    if ia and ib:
        return _QNAN
    if b == 0.0:
        if a == 0.0:
            return _QNAN
        return -math.inf if neg else math.inf
    if ia:
        return -math.inf if neg else math.inf
    if ib or a == 0.0:
        return _zero(neg)
    r = round_rat(Fraction(a) / Fraction(b), up)
    return _zero(neg) if r == 0.0 else r


def sqrt(a: float, up: bool) -> float:
    """Directed square root (``sqrt(-0) = -0``, negative -> NaN)."""
    if a != a:
        return _QNAN
    if a == 0.0:
        return a
    if a < 0:
        return _QNAN
    if a == math.inf:
        return a
    q = Fraction(a)
    n, d = q.numerator, q.denominator  # d is a power of two
    # The result is always normal (sqrt(min subnormal) ~ 2^-537): m in [2^52, 2^53).
    e = (n.bit_length() - d.bit_length()) // 2
    k = e - 53
    while True:
        # floor(sqrt(q) / 2^k) = isqrt(floor(q / 4^k))
        if k >= 0:
            num, den = n, d << (2 * k)
        else:
            num, den = n << (-2 * k), d
        t, rem = divmod(num, den)
        m = math.isqrt(t)
        if m >= (1 << 53):
            k += 1
            continue
        if m < (1 << 52):
            k -= 1
            continue
        break
    exact = rem == 0 and m * m == t
    if up and not exact:
        m += 1
    return math.ldexp(m, k)
