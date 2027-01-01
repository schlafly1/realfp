"""Independent Python sanity checks: "does this claim even look true?".

**These are NOT proofs and nothing in this package treats them as evidence of truth.**  They
evaluate the claim at sample points with ``mpmath`` (or plain floats if mpmath is missing) or
with exact ``fractions.Fraction`` arithmetic.  A counterexample is useful (the claim is false at
that point, up to the evaluation); the absence of one proves nothing.  ``Result.proved`` is
decided by Lean alone.
"""
from __future__ import annotations

import ast
import itertools
import math
import random
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

from .expr import TranslationError
from .lean import to_fraction

try:  # optional
    import mpmath as _mp
except Exception:  # pragma: no cover
    _mp = None


@dataclass
class Precheck:
    """Outcome of a pre-check.  ``looks_true`` is a heuristic, **not** a proof."""
    looks_true: bool
    detail: str
    counterexample: Optional[Dict[str, float]] = None
    observed_min: Optional[float] = None
    observed_max: Optional[float] = None
    samples: int = 0
    note: str = "heuristic sampling; NOT a proof"

    def __bool__(self) -> bool:
        return self.looks_true


class _Ev:
    """Evaluator for the same expression grammar as :mod:`realfp.expr`, over mpmath (or math)."""

    def __init__(self, prec: int):
        self.mp = _mp
        if _mp is not None:
            _mp.mp.prec = prec
        m = _mp
        self.f = {
            "exp": m.exp if m else math.exp, "log": m.log if m else math.log,
            "ln": m.log if m else math.log, "sqrt": m.sqrt if m else math.sqrt,
            "sin": m.sin if m else math.sin, "cos": m.cos if m else math.cos,
            "tan": m.tan if m else math.tan, "atan": m.atan if m else math.atan,
            "arctan": m.atan if m else math.atan, "asin": m.asin if m else math.asin,
            "arcsin": m.asin if m else math.asin, "acos": m.acos if m else math.acos,
            "arccos": m.acos if m else math.acos, "sinh": m.sinh if m else math.sinh,
            "cosh": m.cosh if m else math.cosh, "tanh": m.tanh if m else math.tanh,
            "gamma": m.gamma if m else math.gamma,
            "lgamma": (lambda x: m.loggamma(x) if x > 0 else m.nan) if m else (lambda x: math.lgamma(x) if x > 0 else math.nan),
            "zeta": (lambda x: m.zeta(x) if x > 1 else m.nan) if m else (lambda x: sum(k ** (-x) for k in range(1, 2000)) if x > 1 else math.nan),
            "besselJ0": (lambda x: m.besselj(0, x)) if m else (lambda x: sum(((-1) ** k) * ((x / 2) ** (2 * k)) / (math.factorial(k) ** 2) for k in range(35))),
            "besselJ1": (lambda x: m.besselj(1, x)) if m else (lambda x: sum(((-1) ** k) * ((x / 2) ** (2 * k + 1)) / (math.factorial(k) * math.factorial(k + 1)) for k in range(35))),
            "j0": (lambda x: m.besselj(0, x)) if m else (lambda x: sum(((-1) ** k) * ((x / 2) ** (2 * k)) / (math.factorial(k) ** 2) for k in range(35))),
            "j1": (lambda x: m.besselj(1, x)) if m else (lambda x: sum(((-1) ** k) * ((x / 2) ** (2 * k + 1)) / (math.factorial(k) * math.factorial(k + 1)) for k in range(35))),
            "abs": abs, "Abs": abs,
            "log2": (lambda x: m.log(x, 2)) if m else math.log2,
            "log10": (lambda x: m.log10(x)) if m else math.log10,
        }
        self.pi = m.pi if m else math.pi

    def num(self, x):
        if isinstance(x, Fraction):
            return (self.mp.mpf(x.numerator) / x.denominator) if self.mp else x.numerator / x.denominator
        return self.mp.mpf(x) if self.mp else float(x)

    def go(self, n, env):
        if isinstance(n, ast.Expression):
            return self.go(n.body, env)
        if isinstance(n, ast.Constant):
            if isinstance(n.value, bool) or not isinstance(n.value, (int, float)):
                raise TranslationError("unsupported constant")
            return self.num(Fraction(repr(n.value)))
        if isinstance(n, ast.Name):
            if n.id == "pi":
                return self.pi
            if n.id in env:
                return env[n.id]
            raise TranslationError(f"unbound name {n.id}")
        if isinstance(n, ast.UnaryOp):
            v = self.go(n.operand, env)
            if isinstance(n.op, ast.USub):
                return -v
            if isinstance(n.op, ast.UAdd):
                return v
        if isinstance(n, ast.BinOp):
            a = self.go(n.left, env)
            if isinstance(n.op, ast.Pow):
                if not (isinstance(n.right, ast.Constant) and isinstance(n.right.value, int)):
                    raise TranslationError("exponent must be an integer literal")
                return a ** n.right.value
            b = self.go(n.right, env)
            if isinstance(n.op, ast.Add):
                return a + b
            if isinstance(n.op, ast.Sub):
                return a - b
            if isinstance(n.op, ast.Mult):
                return a * b
            if isinstance(n.op, ast.Div):
                return a / b
        if isinstance(n, ast.Call):
            name = n.func.id if isinstance(n.func, ast.Name) else getattr(n.func, "attr", "")
            if name in self.f and len(n.args) == 1:
                return self.f[name](self.go(n.args[0], env))
        raise TranslationError(f"unsupported syntax {type(n).__name__}")


def _parse(e):
    return ast.parse(str(e).strip().replace("^", "**"), mode="eval")


def _points(domain: Mapping[str, Tuple[object, object]], n: int, rng: random.Random):
    names = list(domain)
    ranges = [(float(to_fraction(a)), float(to_fraction(b))) for a, b in domain.values()]
    per = max(2, int(round(n ** (1.0 / max(1, len(names))))))
    grids = [[a + (b - a) * k / (per - 1) for k in range(per)] if b > a else [a] for a, b in ranges]
    for p in itertools.islice(itertools.product(*grids), 4 * n):
        yield dict(zip(names, p))
    for _ in range(n):
        yield {nm: rng.uniform(a, b) for nm, (a, b) in zip(names, ranges)}


def precheck_bound(expr, lo=None, hi=None, domain: Optional[Mapping[str, Tuple[object, object]]] = None,
                   samples: int = 400, prec: int = 80, seed: int = 0) -> Precheck:
    """Evaluate ``expr`` on grid + random points of the box; check ``lo <= expr <= hi`` there.
    ``lo``/``hi`` may be numbers or expression strings.  NOT a proof."""
    if not domain:
        raise ValueError("domain is required")
    ev = _Ev(prec)
    te = _parse(expr)
    tlo = _parse(lo) if lo is not None else None
    thi = _parse(hi) if hi is not None else None
    mn, mx, cnt = None, None, 0
    for pt in _points(domain, samples, random.Random(seed)):
        env = {k: ev.num(v) for k, v in pt.items()}
        try:
            v = ev.go(te, env)
            l = ev.go(tlo, env) if tlo is not None else None
            h = ev.go(thi, env) if thi is not None else None
        except (ZeroDivisionError, ValueError, OverflowError, TranslationError) as e:
            continue
        if isinstance(v, complex) or (hasattr(v, "imag") and getattr(v, "imag", 0) != 0):
            continue
        cnt += 1
        fv = float(v)
        mn = fv if mn is None else min(mn, fv)
        mx = fv if mx is None else max(mx, fv)
        if (l is not None and v < l) or (h is not None and v > h):
            return Precheck(False, f"violated at {pt}: expr = {fv!r}", pt, mn, mx, cnt)
    if cnt == 0:
        return Precheck(False, "expression could not be evaluated at any sample point", None, None, None, 0)
    return Precheck(True, f"no violation at {cnt} sample points (observed range [{mn:.6g}, {mx:.6g}]); "
                    "this proves nothing", None, mn, mx, cnt)


def precheck_sum(expr, var: str, start: int, stop: int, lo=None, hi=None, prec: int = 80) -> Precheck:
    """Add the terms in high precision (mpmath) and compare with ``lo``/``hi``.  NOT a proof
    (it is a plain, unverified evaluation; limited to a few million terms)."""
    if stop - start > 5_000_000:
        raise ValueError("too many terms for a Python pre-check")
    ev = _Ev(prec)
    te = _parse(expr)
    tot = ev.num(0)
    terms = []
    for i in range(start, stop + 1):
        terms.append(ev.go(te, {var: ev.num(i)}))
    tot = _mp.fsum(terms) if _mp else math.fsum(terms)
    ok = True
    if lo is not None and tot < ev.go(_parse(lo), {}):
        ok = False
    if hi is not None and tot > ev.go(_parse(hi), {}):
        ok = False
    return Precheck(ok, f"sum evaluates to {float(tot)!r} (unverified evaluation)", None, float(tot), float(tot), stop - start + 1)


def precheck_integral(expr, a, b, lo=None, hi=None, var: Optional[str] = None, prec: int = 40) -> Precheck:
    """Numerical quadrature with mpmath (needs mpmath).  NOT a proof."""
    if _mp is None:
        raise RuntimeError("mpmath is needed for precheck_integral")
    ev = _Ev(prec)
    te = _parse(expr)
    funcs = {n.func.id for n in ast.walk(te) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}
    names = sorted({n.id for n in ast.walk(te) if isinstance(n, ast.Name) and n.id != "pi"} - funcs)
    v = var or (names[0] if len(names) == 1 else None)
    if v is None:
        raise ValueError("pass var=")
    val = _mp.quad(lambda t: ev.go(te, {v: t}), [ev.num(to_fraction(a)), ev.num(to_fraction(b))])
    ok = (lo is None or val >= ev.num(to_fraction(lo))) and (hi is None or val <= ev.num(to_fraction(hi)))
    return Precheck(ok, f"quadrature gives {_mp.nstr(val, 15)} (unverified)", None, float(val), float(val), 1)


def precheck_posdef(A) -> Precheck:
    """Exact rational ``LDLᵀ`` (Fractions): positive pivots <=> positive definite.  For *rational*
    input this is an exact computation, but it is still Python's, not Lean's."""
    from .linalg import exact_ldl_pivots
    piv = exact_ldl_pivots(A)
    if piv is None:
        return Precheck(False, "a pivot of the exact LDL^T is <= 0: not positive definite")
    return Precheck(True, f"all {len(piv)} exact LDL^T pivots are positive (smallest {float(min(piv)):.3g}); "
                    "Python-side computation, not a proof")


def precheck_linear(A, b=None) -> Precheck:
    """Exact Gauss-Jordan over ``Fraction``: is ``A`` invertible, and what is the exact solution?"""
    from .linalg import frac_matrix
    M = frac_matrix(A)
    n = len(M)
    rhs = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)] if b is None else \
        [[to_fraction(v) for v in (r if isinstance(r, (list, tuple)) else [r])]
         for r in (b.tolist() if hasattr(b, "tolist") else b)]
    aug = [M[i][:] + rhs[i][:] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if aug[r][c] != 0), None)
        if p is None:
            return Precheck(False, "A is singular (exact elimination): no certificate can exist")
        aug[c], aug[p] = aug[p], aug[c]
        pv = aug[c][c]
        aug[c] = [v / pv for v in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[c])]
    return Precheck(True, "A is invertible (exact elimination over the rationals; not a proof in Lean)")
