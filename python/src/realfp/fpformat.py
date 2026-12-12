"""Double -> text formats matching Lean's `Interval64/FloatFormat.lean`.

All functions take a Python `float` (binary64) and return the same strings as the Lean functions:

* `dec17(x)`          -- `decimalOfFloat`: 17 significant digits, round half up on the exact value.
* `shortest(x)`       -- `shortestOfFloat`: the digits of `repr(x)` (shortest round trip).
* `exact_decimal(x, max_digits=17)` -- `exactDecimal?`: the exact value if it has at most
  `max_digits` significant digits, else `None`.
* `exact_or(x, max_digits=17, fallback="dec17")` -- `exactOrElse` (fallback `"dec17"`,
  `"shortest"` or `"hex"`).
* `hex_of_float(x, pad=False)` -- `hexOfFloat`: C99 `%a` (`0x1.4p+0`); `pad=True` is Python's
  `float.hex` (`0x1.4000000000000p+0`).
* `format_float(x, fmt)` -- `formatFloat`, `fmt` one of `"dec17"`, `"shortest"`, `"exact"`,
  `"hex"`, `"hexpad"`.
* `parse_float(s)` -- reads any of these back (hex via `float.fromhex`, decimal via `float`).

Decimal layout (Lean's `decFmt`): fixed notation when the leading decimal exponent `e` satisfies
`-5 <= e < 17`, else `d.ddde±x` (no `+`, no leading zeros in the exponent), trailing zeros dropped.
So `100.0 -> "100"`, `1e16 -> "10000000000000000"`, `1e17 -> "1e17"`, `1e-5 -> "0.00001"`,
`1e-6 -> "1e-6"`. Special values: `"NaN"`, `"inf"`, `"-inf"`, `"0"`, `"-0"`.
"""

from __future__ import annotations

import math
from decimal import ROUND_HALF_UP, Context, Decimal
from fractions import Fraction

__all__ = [
    "dec17",
    "shortest",
    "exact_decimal",
    "exact_or",
    "hex_of_float",
    "format_float",
    "parse_float",
    "parse_hex",
]


def _special(x: float) -> str | None:
    if math.isnan(x):
        return "NaN"
    if math.isinf(x):
        return "-inf" if x < 0 else "inf"
    if x == 0:
        return "-0" if math.copysign(1.0, x) < 0 else "0"
    return None


def _fmt(neg: bool, digits: str, e: int) -> str:
    """Lean `fmtParts`: `digits` (no leading zero) with leading decimal exponent `e`."""
    digits = digits.rstrip("0") or "0"
    if -5 <= e < 17:
        if e >= 0:
            ip = digits[: e + 1].ljust(e + 1, "0")
            fp = digits[e + 1 :]
            body = ip + ("." + fp if fp else "")
        else:
            body = "0." + "0" * (-e - 1) + digits
    else:
        body = digits[0] + ("." + digits[1:] if len(digits) > 1 else "") + "e" + str(e)
    return ("-" if neg else "") + body


def _digits_exp(d: Decimal) -> tuple[bool, str, int]:
    sign, digs, exp = d.as_tuple()
    s = "".join(map(str, digs)).lstrip("0") or "0"
    # value = int(s) * 10**exp ; leading exponent = len(s) - 1 + exp
    return bool(sign), s, len(s) - 1 + exp


def dec17(x: float) -> str:
    """Lean `decimalOfFloat` (17 digits, round half up on the exact binary value)."""
    sp = _special(x)
    if sp is not None:
        return sp
    d = Decimal(x)  # exact
    neg, s, e = _digits_exp(d)
    q = Decimal(int(s)).scaleb(-(len(s) - 1))  # d.ddd...
    q = q.quantize(Decimal(1).scaleb(-16), rounding=ROUND_HALF_UP)
    if q >= 10:  # carry
        q = (q / 10).quantize(Decimal(1).scaleb(-16), rounding=ROUND_HALF_UP)
        e += 1
    _, digs, _ = q.as_tuple()
    return _fmt(neg, "".join(map(str, digs)), e)


def shortest(x: float) -> str:
    """Lean `shortestOfFloat`: the shortest round-trip digits (those of `repr`)."""
    sp = _special(x)
    if sp is not None:
        return sp
    neg, s, e = _digits_exp(Decimal(repr(x)))
    return _fmt(neg, s, e)


def exact_decimal(x: float, max_digits: int = 17) -> str | None:
    """Lean `exactDecimal?`: the exact value if it has at most `max_digits` significant digits."""
    if math.isnan(x) or math.isinf(x):
        return None
    sp = _special(x)
    if sp is not None:
        return sp
    neg, s, e = _digits_exp(Decimal(x))
    s = s.rstrip("0")
    if len(s) > max_digits:
        return None
    return _fmt(neg, s, e)


def hex_of_float(x: float, pad: bool = False) -> str:
    """Lean `hexOfFloat`: C99 `%a` form, or Python `float.hex` form with `pad=True`."""
    if math.isnan(x):
        return "NaN"
    if math.isinf(x):
        return "-inf" if x < 0 else "inf"
    h = x.hex()  # e.g. '-0x1.4000000000000p+0', '0x0.0p+0'
    if pad:
        return h
    mant, ex = h.split("p")
    if "." in mant:
        ip, fp = mant.split(".")
        fp = fp.rstrip("0")
        mant = ip + ("." + fp if fp else "")
    return mant + "p" + ex


def exact_or(x: float, max_digits: int = 17, fallback: str = "dec17") -> str:
    """Lean `exactOrElse`."""
    s = exact_decimal(x, max_digits)
    if s is not None:
        return s
    if fallback == "dec17":
        return dec17(x)
    if fallback == "shortest":
        return shortest(x)
    if fallback == "hex":
        return hex_of_float(x)
    raise ValueError(f"unknown fallback {fallback!r}")


def format_float(x: float, fmt: str = "dec17", **kw) -> str:
    """Lean `formatFloat`: `fmt` in `dec17 | shortest | exact | hex | hexpad`."""
    if fmt == "dec17":
        return dec17(x)
    if fmt == "shortest":
        return shortest(x)
    if fmt == "exact":
        return exact_or(x, **kw)
    if fmt == "hex":
        return hex_of_float(x)
    if fmt == "hexpad":
        return hex_of_float(x, pad=True)
    raise ValueError(f"unknown format {fmt!r}")


def parse_hex(s: str) -> float:
    """Read a hex float (either style) or inf/nan, rounding to nearest even."""
    return float.fromhex(s)


def parse_float(s: str) -> float:
    """Read any of the formats above back to the double (round to nearest even)."""
    t = s.strip().lstrip("+-")
    if t[:2].lower() == "0x":
        return float.fromhex(s)
    return float(s)


def exact_fraction(s: str) -> Fraction:
    """Exact rational value of a decimal string printed above (for checks)."""
    return Fraction(Decimal(s))
