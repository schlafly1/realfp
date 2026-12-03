"""Roots of one equation or a system, and exclusion (``f ≠ 0``), at 64 or 128 bits.

Python only (a) writes the claim ``∃! x ∈ [a, b], f x = 0`` (or ``∃``, or a system over a box)
into a Lean file and, optionally, (b) *searches* for the root with ``mpmath`` to choose a tiny
box.  Lean's ``root_exists`` / ``root_unique`` tactics prove the claim (sign change +
monotonicity in one variable, a Krawczyk test for systems); nothing the search found is trusted.
A box that misses the root, or a derivative that changes sign inside it, simply gives
``proved == False``.

``precision=128`` selects Lean's 128-bit dyadic interval arithmetic (about 38 digits): boxes
narrower than about ``1e-15`` cannot be certified at the default precision 64.  Works with realfp v0.1.1 or later (the root tactics and the
128-bit path are in that tag).
"""
from __future__ import annotations

import ast
import math
from fractions import Fraction
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

from .bounds import Claim, Domain, _OPTS, _box, _file, _options, _run, _side
from .emit import LeanFile
from .expr import TranslationError, free_variables, lean_var, translate
from .lean import ident, real, to_fraction
from .precheck import _Ev, _parse
from .project import Project
from .result import Result

try:  # optional: only the root *search* (digits=...) needs it
    import mpmath as _mp
except Exception:  # pragma: no cover
    _mp = None

_ROOT_OPTS = {k: v for k, v in _OPTS.items() if k != "block"}
# digits above this cannot be certified in binary64: switch to the 128-bit path
AUTO_128_DIGITS = 12


def _dec(q: Fraction) -> str:
    """Exact decimal text of ``q`` if it terminates, else ``num/den``."""
    d, n2, n5 = q.denominator, 0, 0
    while d % 2 == 0:
        d //= 2; n2 += 1
    while d % 5 == 0:
        d //= 5; n5 += 1
    if d != 1:
        return f"{q.numerator}/{q.denominator}"
    k = max(n2, n5)
    sc = 10 ** k
    v = abs(q) * sc
    ip, fp = divmod(int(v), sc)
    t = f"{ip}.{str(fp).zfill(k)}" if k else str(ip)
    return ("-" if q < 0 else "") + t


# ------------------------------------------------------------------------------ equations
def _split_equation(eq) -> Tuple[str, str]:
    """``"lhs == rhs"`` (or ``"lhs = rhs"``) -> (lhs, rhs); a bare expression means ``expr = 0``."""
    if not isinstance(eq, str):
        return str(eq), "0"
    t = eq.strip()
    if "==" in t:
        parts = t.split("==")
    elif "=" in t and not any(op in t for op in ("<=", ">=", "!=")):
        parts = t.split("=")
    else:
        return t, "0"
    if len(parts) != 2 or not parts[0].strip() or not parts[1].strip():
        raise TranslationError(f"expected one equation  lhs == rhs, got {eq!r}")
    return parts[0].strip(), parts[1].strip()


def _lean_eq(eq, variables: Sequence[str], rename: Optional[Dict[str, str]] = None) -> str:
    lhs, rhs = _split_equation(eq)
    l, _ = translate(lhs, list(variables), rename=rename)
    r, _ = translate(rhs, list(variables), rename=rename)
    return f"{l} = {r}"


def _interval(iv) -> Tuple[Fraction, Fraction]:
    a, b = to_fraction(iv[0]), to_fraction(iv[1])
    if a > b:
        raise ValueError(f"empty interval [{iv[0]}, {iv[1]}]")
    return a, b


def _resolve_precision(precision: Optional[int], digits: Optional[int], opts: dict) -> dict:
    opts = dict(opts)
    if precision is None and digits is not None and digits > AUTO_128_DIGITS:
        precision = 128
    if precision is not None:
        if precision not in (64, 128):
            raise ValueError("precision must be 64 or 128")
        opts["precision"] = precision
    return opts


def _pick_precision_opts(opts: dict) -> dict:
    # `(precision := 64)` is the default: omit it so the file reads like the examples
    return {k: v for k, v in opts.items() if not (k == "precision" and v == 64)}


# ------------------------------------------------------------------------------ search
def _need_mp(what: str):
    if _mp is None:
        raise RuntimeError(f"{what} needs mpmath (pip install mpmath); or pass an explicit interval "
                           "and no digits=")


def _box_around(r, digits: int) -> Tuple[Fraction, Fraction]:
    """Box of width ``10**-digits`` (endpoints with ``digits + 1`` decimals) with the mpmath
    value ``r`` about in its middle, so a search error below ``0.4e-digits`` is harmless."""
    scale = 10 ** (digits + 1)
    k = int(_mp.floor(r * scale - 5))
    lo = Fraction(k, scale)
    return lo, lo + Fraction(1, 10 ** digits)


def find_root(f, interval, var: Optional[str] = None, digits: int = 12) -> Tuple[Fraction, Fraction]:
    """**Untrusted** numerical root search by ``mpmath``: a decimal box of width ``10**-digits``
    around a root of ``f`` in ``interval``.  Nothing is proved; pass the box to :func:`root`."""
    _need_mp("find_root")
    lhs, rhs = _split_equation(f)
    names = [var] if var else free_variables(lhs + "-(" + rhs + ")")
    if len(names) != 1:
        raise ValueError(f"expected one variable, found {names}; pass var=")
    v = names[0]
    a, b = _interval(interval)
    ev = _Ev(max(200, int(digits * 3.4) + 120))
    tl, tr = _parse(lhs), _parse(rhs)

    def g(x):
        return ev.go(tl, {v: x}) - ev.go(tr, {v: x})

    fa, fb = g(ev.num(a)), g(ev.num(b))
    if fa == 0:
        r = ev.num(a)
    elif fb == 0:
        r = ev.num(b)
    elif fa * fb < 0:
        r = _mp.findroot(g, (ev.num(a), ev.num(b)), solver="anderson", tol=_mp.mpf(10) ** (-(digits + 10)),
                         maxsteps=200)
    else:
        # no sign change at the ends: scan for one, else try Newton/secant from the middle
        pts = [ev.num(a + (b - a) * Fraction(k, 64)) for k in range(65)]
        vals = [g(p) for p in pts]
        r = None
        for p0, p1, v0, v1 in zip(pts, pts[1:], vals, vals[1:]):
            if v0 * v1 < 0 or v0 == 0:
                r = _mp.findroot(g, (p0, p1), solver="anderson", tol=_mp.mpf(10) ** (-(digits + 10)),
                                 maxsteps=200) if v0 * v1 < 0 else p0
                break
        if r is None:
            r = _mp.findroot(g, ev.num((a + b) / 2), tol=_mp.mpf(10) ** (-(digits + 10)), maxsteps=200)
    r = _mp.mpf(r)
    if not (ev.num(a) <= r <= ev.num(b)):
        raise ValueError("the search left the interval; no root located (try another interval)")
    return _box_around(r, digits)


def find_root_system(equations: Sequence, box: Domain, digits: int = 12,
                     start: Optional[Mapping[str, object]] = None) -> Dict[str, Tuple[Fraction, Fraction]]:
    """**Untrusted** Newton search (``mpmath.findroot``) for a root of the system; returns one
    decimal box of width ``10**-digits`` per variable.  Nothing is proved."""
    _need_mp("find_root_system")
    names = list(box)
    ev = _Ev(max(200, int(digits * 3.4) + 120))
    trees = [(_parse(l), _parse(r)) for l, r in map(_split_equation, equations)]

    def F(*xs):
        env = dict(zip(names, xs))
        return [ev.go(tl, env) - ev.go(tr, env) for tl, tr in trees]

    x0 = [ev.num(to_fraction(start[v])) if start and v in start
          else ev.num((to_fraction(box[v][0]) + to_fraction(box[v][1])) / 2) for v in names]
    sol = _mp.findroot(F, x0, tol=_mp.mpf(10) ** (-(digits + 10)), maxsteps=200)
    out = {}
    for v, r in zip(names, sol):
        a, b = _interval(box[v])
        if not (ev.num(a) <= r <= ev.num(b)):
            raise ValueError(f"the Newton search left the box in {v}; pass start= nearer the root")
        out[v] = _box_around(r, digits)
    return out


# ------------------------------------------------------------------------------ one variable
def emit_root(f, interval, var: Optional[str] = None, unique: bool = True, name: str = "root",
              trust: str = "kernel", precision: Optional[int] = None, digits: Optional[int] = None,
              **opts) -> LeanFile:
    """File proving ``∃! x ∈ [a, b], lhs = rhs`` (``unique=False``: ``∃``) with ``root_unique``
    (``root_exists``).  ``f`` is ``"x**2 - 2"`` (``= 0``) or ``"cos(x) == x"``.  With ``digits``
    and no usable ``interval`` box, call :func:`root` (which searches first)."""
    lhs, rhs = _split_equation(f)
    names = [var] if var else free_variables(f"({lhs}) - ({rhs})")
    if len(names) != 1:
        raise ValueError(f"expected one variable, found {names}; pass var= (or use root_system)")
    v = names[0]
    a, b = _interval(interval)
    opts = _pick_precision_opts(_resolve_precision(precision, digits, opts))
    eq = _lean_eq(f, [v])
    x = lean_var(v)
    q = "∃!" if unique else "∃"
    stmt = f"{q} {x} : ℝ, {x} ∈ Set.Icc {real(a)} {real(b)} ∧ {eq}"
    tac = ("root_unique" if unique else "root_exists") + _options(trust, opts, _ROOT_OPTS)
    word = "exactly one root" if unique else "a root"
    human = f"{word} of {lhs} = {rhs} in [{_dec(a)}, {_dec(b)}]"
    return _file(name, [Claim("has_root", stmt, tac, human=human)], trust == "native")


def root(f, interval, var: Optional[str] = None, unique: bool = True, digits: Optional[int] = None,
         trust: str = "kernel", precision: Optional[int] = None, project: Optional[Project] = None,
         name: str = "root", timeout: Optional[float] = None, **opts) -> Result:
    """Prove that ``f`` has a root (exactly one, with ``unique=True``) in ``interval``.

    * ``interval=(a, b)``, ``digits=None``: the claim is about exactly that interval.
    * ``digits=d``: ``interval`` is where to look; ``mpmath`` (untrusted) finds a root and the
      claim is made about a decimal box of width ``10**-d`` around it, e.g. ``digits=25``
      certifies ``sqrt(2)`` to 25 digits.  The box used is in ``Result.extra["box"]`` (exact ``Fraction``s; ``Result.extra["box_text"]`` is the same in decimals).
    * ``precision``: 64 (binary64 endpoints) or 128 (dyadic, about 38 digits); default 64, or
      128 when ``digits > 12``.

    ``unique=True`` needs a derivative that keeps its sign on the box (Lean checks that).
    Example: ``root("cos(x) == x", (0, 1), digits=19)`` (the Dottie number)."""
    if digits is not None:
        if isinstance(digits, bool) or not isinstance(digits, int) or digits < 1:
            raise ValueError("digits must be a positive integer")
        box = find_root(f, interval, var, digits)
    else:
        box = _interval(interval)
    fl = emit_root(f, box, var, unique, name, trust, precision, digits, **opts)
    r = _run(fl, project, timeout)
    r.extra["box"] = box
    r.extra["box_text"] = f"[{_dec(box[0])}, {_dec(box[1])}]"
    return r


# ------------------------------------------------------------------------------ systems
def _unknown_terms(names: Sequence[str]) -> Tuple[str, List[str]]:
    n = len(names)
    if n == 2:
        return "ℝ × ℝ", ["p.1", "p.2"]
    return f"Fin {n} → ℝ", [f"p {i}" for i in range(n)]


def emit_root_system(equations: Sequence, box: Domain, unique: bool = True, name: str = "system",
                     trust: str = "kernel", precision: Optional[int] = None,
                     digits: Optional[int] = None, **opts) -> LeanFile:
    """File proving ``∃! p, p ∈ box ∧ eq₁ ∧ … ∧ eqₙ`` (Krawczyk) for ``n ≥ 2`` equations in the
    ``n`` variables of ``box = {"x": (lo, hi), "y": (lo, hi)}`` (``p : ℝ × ℝ`` for ``n = 2``,
    ``p : Fin n → ℝ`` for ``n ≥ 3``, as in the library examples)."""
    names = list(box)
    n = len(names)
    if n < 2:
        raise ValueError("a system needs at least two variables; use root() for one equation")
    if len(equations) != n:
        raise ValueError(f"{len(equations)} equations in {n} variables: Krawczyk needs a square system")
    typ, terms = _unknown_terms(names)
    ren = {v: f"({t})" for v, t in zip(names, terms)}
    opts = _pick_precision_opts(_resolve_precision(precision, digits, opts))
    parts = []
    for v, t in zip(names, terms):
        a, b = _interval(box[v])
        parts.append(f"{t} ∈ Set.Icc {real(a)} {real(b)}")
    parts += [_lean_eq(e, names, ren) for e in equations]
    q = "∃!" if unique else "∃"
    stmt = f"{q} p : {typ}, " + " ∧ ".join(parts)
    tac = ("root_unique" if unique else "root_exists") + _options(trust, opts, _ROOT_OPTS)
    box_h = ", ".join(f"{v} in [{_dec(_interval(box[v])[0])}, {_dec(_interval(box[v])[1])}]" for v in names)
    word = "exactly one solution" if unique else "a solution"
    human = f"{word} of {{{'; '.join(str(e) for e in equations)}}} with {box_h}"
    return _file(name, [Claim("system", stmt, tac, human=human)], trust == "native")


def root_system(equations: Sequence, box: Domain, unique: bool = True, digits: Optional[int] = None,
                start: Optional[Mapping[str, object]] = None, trust: str = "kernel",
                precision: Optional[int] = None, project: Optional[Project] = None,
                name: str = "system", timeout: Optional[float] = None, **opts) -> Result:
    """Prove that the square system ``equations`` (``["x**2 + y == 2", "x + y**2 == 2"]``) has a
    solution (exactly one, ``unique=True``) in the box ``{"x": (0.9, 1.1), "y": (0.9, 1.1)}``.

    With ``digits=d`` the ``box`` is where to look: ``mpmath``'s Newton iteration (untrusted,
    from ``start`` or the box centre) finds a root and the claim is about a decimal box of width
    ``10**-d`` around it (in ``Result.extra["box"]``, and as text in ``Result.extra["box_text"]``).  ``precision``: 64 or 128 (default 128 when
    ``digits > 12``).  Lean's Krawczyk test decides."""
    if digits is not None:
        if isinstance(digits, bool) or not isinstance(digits, int) or digits < 1:
            raise ValueError("digits must be a positive integer")
        use: Domain = find_root_system(equations, box, digits, start)
    else:
        use = box
    fl = emit_root_system(equations, use, unique, name, trust, precision, digits, **opts)
    r = _run(fl, project, timeout)
    r.extra["box"] = dict(use)
    r.extra["box_text"] = ", ".join(f"{v} in [{_dec(_interval(use[v])[0])}, {_dec(_interval(use[v])[1])}]"
                                    for v in use)
    return r


# ------------------------------------------------------------------------------ exclusion
def emit_no_root(expr, domain: Domain, value=0, name: str = "exclude", trust: str = "kernel",
                 **opts) -> LeanFile:
    """File proving ``∀ x ∈ box, expr ≠ value`` (bisection until every box excludes ``value``)."""
    f, vs = translate(expr, list(domain))
    missing = [v for v in vs if v not in domain]
    if missing:
        raise ValueError(f"no domain given for {missing}")
    opts = _pick_precision_opts(dict(opts))
    st = f"{_box(domain, '∀')} {f} ≠ {_side(value, domain)}".strip()
    return _file(name, [Claim("excluded", st, "realfp" + _options(trust, opts),
                              human=f"{expr} != {value} on the box")], trust == "native")


def no_root(expr, domain: Domain, value=0, trust: str = "kernel", project: Optional[Project] = None,
            name: str = "exclude", timeout: Optional[float] = None, **opts) -> Result:
    """Prove ``expr ≠ value`` (default ``0``) at every point of the box ``domain``, i.e. that
    there is *no* root there (``precision=128`` for tiny margins)."""
    return _run(emit_no_root(expr, domain, value, name, trust, **opts), project, timeout)
