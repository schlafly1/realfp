"""Exact Lean literals for Python numbers, and small helpers for generating Lean source.

Nothing here is trusted.  What matters is that numbers go into the Lean statement *exactly*:
a Python ``float`` is converted with ``fractions.Fraction`` (no decimal rounding), and an
untrusted certificate (``R``, ``X``, ...) is passed as raw IEEE bit patterns.
"""
from __future__ import annotations

import math
import re
from fractions import Fraction
from typing import Iterable, List, Sequence, Union

import numpy as np

Number = Union[int, float, Fraction, str]


def to_fraction(x) -> Fraction:
    """Exact rational value of ``x`` (int, float, numpy scalar, Fraction, or a decimal string
    such as ``"0.1"`` or ``"1/3"``, which is read as the exact decimal/fraction, not a float)."""
    if isinstance(x, Fraction):
        return x
    if isinstance(x, (bool,)):
        raise TypeError("bool is not a number here")
    if isinstance(x, (int, np.integer)):
        return Fraction(int(x))
    if isinstance(x, (float, np.floating)):
        f = float(x)
        if not math.isfinite(f):
            raise ValueError(f"cannot emit non-finite number {x!r}")
        return Fraction(f)  # exact binary value
    if isinstance(x, str):
        return Fraction(x.strip())
    if hasattr(x, "p") and hasattr(x, "q"):          # sympy Rational / Integer
        return Fraction(int(x.p), int(x.q))
    raise TypeError(f"cannot convert {type(x).__name__} to an exact rational")


def rat(x) -> str:
    """Lean ``ℚ`` literal for ``x``, e.g. ``(-3 / 7 : ℚ)``."""
    q = to_fraction(x)
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"


def real(x) -> str:
    """Lean ``ℝ`` literal for ``x`` (exact)."""
    q = to_fraction(x)
    if q.denominator == 1:
        return f"({q.numerator} : ℝ)"
    return f"(({q.numerator} : ℝ) / {q.denominator})"


def float_bits(x: float) -> int:
    """IEEE binary64 bit pattern of ``x`` as an unsigned integer."""
    return int(np.asarray(x, dtype=np.float64).view(np.uint64))


def bits_string(arr: Iterable[float]) -> str:
    """Space separated decimal bit patterns (for ``realfpDecode``)."""
    a = np.ascontiguousarray(np.asarray(list(arr) if not isinstance(arr, np.ndarray) else arr,
                                         dtype=np.float64).ravel())
    return " ".join(str(int(b)) for b in a.view(np.uint64))


def ident(name: str, default: str = "x") -> str:
    """A safe Lean identifier derived from ``name``."""
    s = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not s or s[0].isdigit():
        s = "_" + s
    return s or default


def lean_string(s: str) -> str:
    """Lean string literal."""
    out = ['"']
    for ch in s:
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif ch == "\n":
            out.append("\\n")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def rat_matrix_def(name: str, M: Sequence[Sequence[Number]]) -> str:
    """``def name : List (List ℚ)`` (row-major) with exact entries."""
    rows = ["[" + ", ".join(rat(v) for v in row) + "]" for row in M]
    return f"def {name}L : List (List ℚ) :=\n  [" + ",\n   ".join(rows) + "]\n" \
        f"def {name} (i j : ℕ) : ℚ := (({name}L).getD i []).getD j 0\n"


#: Decoder for raw bit patterns.  It is *not* trusted: certificates are arbitrary inputs of the
#: checkers (soundness of `linCheck` etc. holds for every `R`, `Xt`, `D`).
DECODE_PRELUDE = """\
/-- Decode space separated decimal IEEE-754 binary64 bit patterns (untrusted data transport). -/
def realfpDecode (s : String) : FloatArray :=
  ⟨((s.splitOn " ").filterMap fun t => t.toNat?).toArray.map fun n => Float.ofBits (UInt64.ofNat n)⟩
"""
