"""Bounds on real functions: ``prove``, ``bound``, ``minimize``/``maximize``, ``integral``,
``sum``.  Python only translates the expression (see :mod:`realfp.expr`) and writes the claim
into a Lean file; Lean's ``realfp`` / ``integral_bound`` / ``sum_bound`` tactics produce and
check the proof.  The claim is never "trusted" because Python computed it: it is just a Lean
statement that either gets proved or does not.
"""
from __future__ import annotations

import math
import re
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Mapping, Optional, Sequence, Tuple, Union

from .emit import LeanFile, default_project, need_mathlib
from .expr import TranslationError, lean_var, translate, translate_relation
from .lean import ident, real, to_fraction
from .project import Project
from .result import Result

Domain = Mapping[str, Tuple[object, object]]

_OPTS = {"depth": "num", "maxBoxes": "num", "order": "num", "chunk": "num", "precision": "num",
         "deriv": "bool", "block": "num"}


def _options(trust: str, opts: Mapping[str, object]) -> str:
    if trust not in ("kernel", "native"):
        raise ValueError("trust must be 'kernel' or 'native'")
    s = " (trust := native)" if trust == "native" else ""
    for k, v in opts.items():
        kind = _OPTS.get(k)
        if kind is None:
            raise ValueError(f"unknown option {k!r}; allowed: {', '.join(sorted(_OPTS))}")
        if kind == "num":
            if not isinstance(v, int) or v < 0:
                raise ValueError(f"option {k} must be a non-negative integer")
            s += f" ({k} := {v})"
        else:
            s += f" ({k} := {'true' if v else 'false'})"
    return s


def _box(domain: Domain, quant: str) -> str:
    out = []
    for v, (lo, hi) in domain.items():
        a, b = to_fraction(lo), to_fraction(hi)
        if a > b:
            raise ValueError(f"empty domain for {v}: {lo} > {hi}")
        out.append(f"{quant} {lean_var(v)} ∈ Set.Icc {real(a)} {real(b)},")
    return " ".join(out)


def _side(e, domain: Domain) -> str:
    if isinstance(e, (int, float, Fraction)):
        return real(to_fraction(e))
    t, _ = translate(e, list(domain))
    return t


@dataclass
class Claim:
    theorem: str
    statement: str       # Lean proposition text
    tactic: str          # tactic line(s) after `by`
    human: str = ""


def _file(name: str, claims: List[Claim], native: bool, imports: str = "import RealFPMathlib",
          extra: str = "") -> LeanFile:
    ns = ident(name)
    lines = [imports, "", f"namespace RealfpGen.{ns}", "", extra]
    for c in claims:
        if c.human:
            lines.append(f"/-- {c.human} -/")
        lines.append(f"theorem {c.theorem} : {c.statement} := by\n  {c.tactic}\n")
    lines.append(f"end RealfpGen.{ns}\n")
    stmt = "; ".join(c.human or c.statement for c in claims)
    return LeanFile(name=f"Bound_{ns}", source="\n".join(lines),
                    declarations=[f"RealfpGen.{ns}.{c.theorem}" for c in claims], native=native,
                    statement=stmt)


def _run(f: LeanFile, project: Optional[Project], timeout: Optional[float]) -> Result:
    proj = project or default_project()
    need_mathlib(proj)
    r = f.prove(proj, timeout)
    r.statement = f.statement
    return r


# ---------------------------------------------------------------------------------------------
def emit_prove(relation: str, domain: Domain, name: str = "claim", trust: str = "kernel",
               **opts) -> LeanFile:
    """File proving ``∀ x ∈ box, <relation>`` with ``realfp``."""
    prop, vs, *_ = translate_relation(relation, list(domain))
    missing = [v for v in vs if v not in domain]
    if missing:
        raise ValueError(f"no domain given for {missing}")
    st = f"{_box(domain, '∀')} {prop}".strip()
    return _file(name, [Claim("holds", st, "realfp" + _options(trust, opts),
                              human=f"for all {', '.join(domain)} in the box: {relation}")],
                 trust == "native")


def prove(relation: str, domain: Domain, trust: str = "kernel", project: Optional[Project] = None,
          name: str = "claim", timeout: Optional[float] = None, **opts) -> Result:
    """Prove ``relation`` (e.g. ``"exp(x) <= 1 + x + x**2"``) for every point of the box
    ``domain = {"x": (0, 1)}`` with the ``realfp`` tactic (kernel-checked by default)."""
    return _run(emit_prove(relation, domain, name, trust, **opts), project, timeout)


def emit_bound(expr, lo=None, hi=None, domain: Optional[Domain] = None, name: str = "bound",
               trust: str = "kernel", strict: bool = False, **opts) -> LeanFile:
    if not domain:
        raise ValueError("domain is required, e.g. {'x': (0, 1)}")
    if lo is None and hi is None:
        raise ValueError("give lo and/or hi")
    f, vs = translate(expr, list(domain))
    missing = [v for v in vs if v not in domain]
    if missing:
        raise ValueError(f"no domain given for {missing}")
    tac = "realfp" + _options(trust, opts)
    le = "<" if strict else "≤"
    claims = []
    if lo is not None:
        claims.append(Claim("lower", f"{_box(domain, '∀')} {_side(lo, domain)} {le} {f}", tac,
                            human=f"{lo} {le.replace('≤','<=')} {expr} on the box"))
    if hi is not None:
        claims.append(Claim("upper", f"{_box(domain, '∀')} {f} {le} {_side(hi, domain)}", tac,
                            human=f"{expr} {le.replace('≤','<=')} {hi} on the box"))
    return _file(name, claims, trust == "native")


def _refuse(pc, what: str) -> Result:
    r = Result(proved=False, reason=f"Python pre-check found a counterexample, so Lean was not run: "
               f"{pc.detail} (heuristic evaluation; pass precheck=False to ask Lean anyway)")
    r.extra["precheck"] = pc
    r.statement = what
    return r


def bound(expr, lo=None, hi=None, domain: Optional[Domain] = None, trust: str = "kernel",
          strict: bool = False, project: Optional[Project] = None, name: str = "bound",
          timeout: Optional[float] = None, precheck: bool = False, **opts) -> Result:
    """Prove ``lo <= expr <= hi`` for every point of the box ``domain``.

    ``expr`` is a string (or sympy expression); ``lo``/``hi`` are numbers or expression strings.
    Example: ``bound("exp(x)", hi="1 + x + x**2", domain={"x": (0, 1)})``.

    ``precheck=True`` first evaluates the claim at sample points in Python (mpmath) and, if a
    point violates it, returns a not-proved ``Result`` without running Lean.  The pre-check can
    only *refuse*; it is never evidence that the claim holds."""
    f = emit_bound(expr, lo, hi, domain, name, trust, strict, **opts)
    if precheck:
        from .precheck import precheck_bound
        pc = precheck_bound(expr, lo, hi, domain)
        if pc.counterexample is not None:
            return _refuse(pc, f.statement)
    return _run(f, project, timeout)


# ---------------------------------------------------------------------------------------------
@dataclass
class Extremum:
    """Result of :func:`minimize` / :func:`maximize`.

    ``enclosure`` and ``point`` come from the untrusted branch-and-bound estimate printed by
    Lean's ``#realfp_min`` (``estimated=True``: nothing proved).  ``lower_claim`` /
    ``upper_claim`` are the rational bounds that were then *proved* (``proved_lower``,
    ``proved_upper`` are the Lean results; ``None`` if ``prove=False``)."""
    kind: str
    enclosure: Tuple[Fraction, Fraction]
    point: Dict[str, float]
    estimate_result: Result
    lower_claim: Optional[Fraction] = None
    upper_claim: Optional[Fraction] = None
    proved_lower: Optional[Result] = None
    proved_upper: Optional[Result] = None
    estimated: bool = True

    @property
    def proved(self) -> bool:
        """Both the lower and upper claims were proved by Lean."""
        return bool(self.proved_lower and self.proved_lower.proved
                    and self.proved_upper and self.proved_upper.proved)

    def __str__(self) -> str:
        s = f"{self.kind} in [{float(self.enclosure[0])!r}, {float(self.enclosure[1])!r}] (ESTIMATE: untrusted)"
        if self.lower_claim is not None:
            s += (f"\n  proved: {self.kind} >= {float(self.lower_claim)!r}: "
                  f"{self.proved_lower.proved if self.proved_lower else None}"
                  f"; {self.kind} <= {float(self.upper_claim)!r}: "
                  f"{self.proved_upper.proved if self.proved_upper else None}")
        return s


_EXT_RE = re.compile(r"(minimum|maximum) ∈ \[(\S+), (\S+)\]")
_PT_RE = re.compile(r"attained near (.*)")


def _outward(q: Fraction, digits: int, up: bool) -> Fraction:
    s = Fraction(10) ** digits
    v = q * s
    return Fraction(math.ceil(v) if up else math.floor(v)) / s


def _extremum(expr, domain: Domain, maximize: bool, prove: bool, digits: int, trust: str,
              project: Optional[Project], name: str, timeout: Optional[float], **opts) -> Extremum:
    proj = project or default_project()
    need_mathlib(proj)
    f, vs = translate(expr, list(domain))
    missing = [v for v in vs if v not in domain]
    if missing:
        raise ValueError(f"no domain given for {missing}")
    binders = " ".join(f"({lean_var(v)} ∈ Set.Icc {real(to_fraction(a))} {real(to_fraction(b))})"
                       for v, (a, b) in domain.items())
    word = "#realfp_max" if maximize else "#realfp_min"
    src = f"import RealFPMathlib\n\n{word} {binders}, {f}\n"
    r = proj.check(src, [], name=f"Est_{ident(name)}", timeout=timeout)
    text = "\n".join(r.info)
    m = _EXT_RE.search(text)
    if not m:
        raise RuntimeError("Lean did not print an estimate:\n" + (r.stdout + r.stderr)[-2000:])
    lo, hi = to_fraction(m.group(2)), to_fraction(m.group(3))
    pt: Dict[str, float] = {}
    pm = _PT_RE.search(text)
    if pm:
        for v, val in re.findall(r"(\w+) ≈ (-?[\d.eE+-]+)", pm.group(1)):
            pt[v] = float(val)
    ext = Extremum("maximum" if maximize else "minimum", (lo, hi), pt, r)
    if prove:
        down, up = _outward(lo, digits, False), _outward(hi, digits, True)
        tac = "realfp" + _options(trust, opts)
        all_, ex_ = _box(domain, "∀"), _box(domain, "∃")
        if maximize:
            c1 = Claim("upper", f"{all_} {f} ≤ {real(up)}", tac, human=f"max <= {float(up)}")
            c2 = Claim("witness", f"{ex_} {real(down)} ≤ {f}", tac, human=f"max >= {float(down)}")
        else:
            c1 = Claim("lower", f"{all_} {real(down)} ≤ {f}", tac, human=f"min >= {float(down)}")
            c2 = Claim("witness", f"{ex_} {f} ≤ {real(up)}", tac, human=f"min <= {float(up)}")
        ext.lower_claim, ext.upper_claim = down, up
        rr = [_run(_file(f"{name}_{c.theorem}", [c], trust == "native"), proj, timeout)
              for c in (c1, c2)]
        # lower_claim/upper_claim are the two proved numbers; map the proofs to them
        ext.proved_lower, ext.proved_upper = (rr[1], rr[0]) if maximize else (rr[0], rr[1])
        ext.estimated = False
    return ext


def minimize(expr, domain: Domain, prove: bool = True, digits: int = 6, trust: str = "kernel",
             project: Optional[Project] = None, name: str = "minimize",
             timeout: Optional[float] = None, **opts) -> Extremum:
    """Estimate the minimum of ``expr`` over the box (Lean's untrusted ``#realfp_min``), and, with
    ``prove=True``, *prove* ``min >= lower`` (a ``realfp`` bound) and ``min <= upper`` (a witness
    point) for the estimate rounded outward to ``digits`` decimals."""
    return _extremum(expr, domain, False, prove, digits, trust, project, name, timeout, **opts)


def maximize(expr, domain: Domain, prove: bool = True, digits: int = 6, trust: str = "kernel",
             project: Optional[Project] = None, name: str = "maximize",
             timeout: Optional[float] = None, **opts) -> Extremum:
    """Like :func:`minimize` for the maximum."""
    return _extremum(expr, domain, True, prove, digits, trust, project, name, timeout, **opts)


# ---------------------------------------------------------------------------------------------
def emit_integral(expr, a, b, lo=None, hi=None, var: Optional[str] = None, name: str = "integral",
                  trust: str = "kernel", **opts) -> LeanFile:
    t, vs = translate(expr, None)
    if var is None:
        if len(vs) != 1:
            raise ValueError(f"cannot tell the integration variable (found {vs}); pass var=")
        var = vs[0]
    if set(vs) - {var}:
        raise ValueError(f"free variables other than {var}: {set(vs) - {var}}")
    if lo is None and hi is None:
        raise ValueError("give lo and/or hi")
    t, _ = translate(expr, [var])
    A, B = real(to_fraction(a)), real(to_fraction(b))
    integ = f"∫ {lean_var(var)} in {A}..{B}, {t}"
    tac = "integral_bound" + _options(trust, opts)
    cl = []
    if lo is not None:
        cl.append(Claim("lower", f"{real(to_fraction(lo))} ≤ {integ}", tac, human=f"{lo} <= integral of {expr} on [{a},{b}]"))
    if hi is not None:
        cl.append(Claim("upper", f"{integ} ≤ {real(to_fraction(hi))}", tac, human=f"integral of {expr} on [{a},{b}] <= {hi}"))
    return _file(name, cl, trust == "native")


def integral(expr, a, b, lo=None, hi=None, var: Optional[str] = None, trust: str = "kernel",
             project: Optional[Project] = None, name: str = "integral",
             timeout: Optional[float] = None, precheck: bool = False, **opts) -> Result:
    """Prove ``lo <= ∫_a^b expr dx <= hi`` with ``integral_bound`` (rational ``a``, ``b``).
    ``precheck=True``: refuse (without running Lean) if mpmath quadrature violates the claim."""
    f = emit_integral(expr, a, b, lo, hi, var, name, trust, **opts)
    if precheck:
        from .precheck import precheck_integral
        pc = precheck_integral(expr, a, b, lo, hi, var)
        if not pc.looks_true:
            return _refuse(pc, f.statement)
    return _run(f, project, timeout)


def emit_sum(expr, var: str, start: int, stop: int, lo=None, hi=None, kind: str = "Icc",
             name: str = "sum", trust: str = "kernel", **opts) -> LeanFile:
    """Claim about ``∑ var ∈ Finset.<kind> start stop, expr`` (kind: Icc, Ico, Ioc, Ioo, range).
    For ``range`` only ``stop`` is used (``Finset.range stop``)."""
    if kind not in ("Icc", "Ico", "Ioc", "Ioo", "range"):
        raise ValueError("kind must be one of Icc, Ico, Ioc, Ioo, range")
    for v in (start, stop):
        if not isinstance(v, int) or v < 0:
            raise ValueError("start/stop must be non-negative integers")
    t, vs = translate(expr, [var], index=var)
    idx = f"Finset.range {stop}" if kind == "range" else f"Finset.{kind} ({start} : ℕ) {stop}"
    s = f"∑ {lean_var(var)} ∈ {idx}, {t}"
    if lo is None and hi is None:
        raise ValueError("give lo and/or hi")
    tac = "sum_bound" + _options(trust, opts)
    cl = []
    if lo is not None:
        cl.append(Claim("lower", f"{_side(lo, {})} ≤ {s}", tac, human=f"{lo} <= sum of {expr}"))
    if hi is not None:
        cl.append(Claim("upper", f"{s} ≤ {_side(hi, {})}", tac, human=f"sum of {expr} <= {hi}"))
    return _file(name, cl, trust == "native")


def finite_sum(expr, var: str, start: int, stop: int, lo=None, hi=None, kind: str = "Icc",
               trust: str = "kernel", project: Optional[Project] = None, name: str = "sum",
               timeout: Optional[float] = None, precheck: bool = False, **opts) -> Result:
    """Prove ``lo <= ∑_{var=start}^{stop} expr <= hi`` with ``sum_bound``.  ``lo``/``hi`` may be
    numbers or constant expressions such as ``"pi**2/6 - 1/100"``.
    ``precheck=True``: refuse (without running Lean) if a high-precision Python sum violates it."""
    f = emit_sum(expr, var, start, stop, lo, hi, kind, name, trust, **opts)
    if precheck:
        from .precheck import precheck_sum
        a, b = (0, stop - 1) if kind == "range" else (
            start + (kind in ("Ioc", "Ioo")), stop - (kind in ("Ico", "Ioo")))
        pc = precheck_sum(expr, var, a, b, lo, hi)
        if not pc.looks_true:
            return _refuse(pc, f.statement)
    return _run(f, project, timeout)


sum = finite_sum   # noqa: A001  (module-level alias: realfp.bound.sum)
