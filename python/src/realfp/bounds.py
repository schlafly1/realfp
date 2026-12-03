"""Bounds on real functions: ``prove``, ``bound``, ``minimize``/``maximize``, ``integral``,
``sum``, ``eventually``.  Python only translates the expression (see :mod:`realfp.expr`) and writes the claim
into a Lean file; Lean's ``realfp`` / ``integral_bound`` / ``sum_bound`` / ``eventually_bound`` tactics produce and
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

# eventually_bound / #realfp_eventually. `tactic_timeout` becomes Lean `(timeout := N)`
# so it does not clash with the Python process `timeout=` argument.
_EVENTUAL_STRATS = ("poly", "plain", "log", "exp", "inv", "all")
_EVENTUAL_OPTS = {"points": "num", "budget": "num", "depth": "num", "order": "num",
                  "strategy": "ident", "steps": "bool", "tactic_timeout": "timeout",
                  "max": "num", "cutoff": "num"}
_NAT_NAMES = {"n", "i", "k", "m", "N"}
_REAL_NAMES = {"x", "t", "y", "u", "z"}


def _options(trust: str, opts: Mapping[str, object], allowed: Optional[Mapping[str, str]] = None) -> str:
    if trust not in ("kernel", "native"):
        raise ValueError("trust must be 'kernel' or 'native'")
    table = dict(allowed or _OPTS)
    s = " (trust := native)" if trust == "native" else ""
    for k, v in opts.items():
        kind = table.get(k)
        if kind is None:
            raise ValueError(f"unknown option {k!r}; allowed: {', '.join(sorted(table))}")
        if kind == "num":
            if not isinstance(v, int) or isinstance(v, bool) or v < 0:
                raise ValueError(f"option {k} must be a non-negative integer")
            s += f" ({k} := {v})"
        elif kind == "timeout":
            if isinstance(v, bool) or not isinstance(v, (int, float)) or v < 0:
                raise ValueError(f"option {k} must be a non-negative number of seconds")
            n = int(v) if float(v) == int(v) else v
            s += f" (timeout := {n})"
        elif kind == "ident":
            if not isinstance(v, str) or v not in _EVENTUAL_STRATS:
                raise ValueError(f"strategy must be one of {', '.join(_EVENTUAL_STRATS)}")
            s += f" (strategy := {v})"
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
    precision: int = 64

    def _num(self, q: Fraction) -> str:
        if self.precision == 128:
            return _decimal(q, 36)
        return repr(float(q))

    @property
    def proved(self) -> bool:
        """Both the lower and upper claims were proved by Lean."""
        return bool(self.proved_lower and self.proved_lower.proved
                    and self.proved_upper and self.proved_upper.proved)

    def __str__(self) -> str:
        s = f"{self.kind} in [{self._num(self.enclosure[0])}, {self._num(self.enclosure[1])}] (ESTIMATE: untrusted)"
        if self.lower_claim is not None:
            s += (f"\n  proved: {self.kind} >= {self._num(self.lower_claim)}: "
                  f"{self.proved_lower.proved if self.proved_lower else None}"
                  f"; {self.kind} <= {self._num(self.upper_claim)}: "
                  f"{self.proved_upper.proved if self.proved_upper else None}")
        return s


def _decimal(q: Fraction, nd: int) -> str:
    """``q`` as a decimal with ``nd`` digits after the point (rounded toward zero)."""
    sign = "-" if q < 0 else ""
    v = abs(q) * 10 ** nd
    ip, fp = divmod(int(v), 10 ** nd)
    return f"{sign}{ip}.{str(fp).zfill(nd)}".rstrip("0").rstrip(".") if nd else f"{sign}{ip}"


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
    prec = opts.get("precision")
    if prec not in (None, 64, 128):
        raise ValueError("precision must be 64 or 128")
    popt = " (precision := 128)" if prec == 128 else ""
    src = f"import RealFPMathlib\n\n{word}{popt} {binders}, {f}\n"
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
    ext = Extremum("maximum" if maximize else "minimum", (lo, hi), pt, r, precision=prec or 64)
    if prove:
        down, up = _outward(lo, digits, False), _outward(hi, digits, True)
        popts = dict(opts)
        if prec == 128:
            # a smooth extremum needs deep bisection for margins of 1e-20 and below
            popts.setdefault("depth", 60)
        tac = "realfp" + _options(trust, popts)
        all_, ex_ = _box(domain, "∀"), _box(domain, "∃")
        if maximize:
            c1 = Claim("upper", f"{all_} {f} ≤ {real(up)}", tac, human=f"max <= {_decimal(up, digits)}")
            c2 = Claim("witness", f"{ex_} {real(down)} ≤ {f}", tac, human=f"max >= {_decimal(down, digits)}")
        else:
            c1 = Claim("lower", f"{all_} {real(down)} ≤ {f}", tac, human=f"min >= {_decimal(down, digits)}")
            c2 = Claim("witness", f"{ex_} {f} ≤ {real(up)}", tac, human=f"min <= {_decimal(up, digits)}")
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


# ---------------------------------------------------------------------------------------------
# Eventual bounds (`eventually_bound`, `#realfp_eventually`)
_LEAST_RE = re.compile(r"least certified N = (\d+)")
_CERTN_RE = re.compile(r"(?:^|\n)certified N = (\d+)")
_N0_RE = re.compile(r"N[₀0] = (\d+)")
_EVID_RE = re.compile(r"(at n = .*?)(?:\.\s*\(\d+ ms\)|\.\s*$)")
_MS_RE = re.compile(r"\((\d+) ms\)")


def _nat_cutoff(cutoff) -> int:
    if isinstance(cutoff, bool):
        raise ValueError("nat cutoff must be a non-negative integer")
    if isinstance(cutoff, int):
        if cutoff < 0:
            raise ValueError("nat cutoff must be a non-negative integer")
        return cutoff
    q = to_fraction(cutoff)
    if q.denominator != 1 or q.numerator < 0:
        raise ValueError("nat cutoff must be a non-negative integer")
    return q.numerator


def _infer_var_kind(claim, var: Optional[str], kind: Optional[str]) -> Tuple[str, str]:
    """Return ``(var, kind)`` with ``kind`` in ``{'nat', 'real'}``."""
    from .expr import free_variables
    names = free_variables(claim)
    if var is None:
        if len(names) != 1:
            raise ValueError("pass var= (could not infer a single variable from the claim; "
                             f"found {names or 'none'})")
        var = names[0]
    elif names and var not in names:
        # still allow: the variable might only appear after index translation, or the user
        # may have passed a superset; unknown *other* names are refused by the translator
        pass
    if kind is None:
        if var in _NAT_NAMES:
            kind = "nat"
        elif var in _REAL_NAMES:
            kind = "real"
        else:
            raise ValueError(f"cannot infer kind for variable {var!r}: pass kind='nat' or kind='real'")
    if kind not in ("nat", "real"):
        raise ValueError("kind must be 'nat' or 'real'")
    return var, kind


def _eventual_prop(claim, var: str, kind: str):
    vs = [var]
    if kind == "nat":
        prop, seen, *_ = translate_relation(claim, vs, index=var)
    else:
        prop, seen, *_ = translate_relation(claim, vs)
    missing = [v for v in seen if v != var]
    if missing:
        raise ValueError(f"unexpected free variable(s) {missing}; eventual bounds are univariate")
    return prop


def _eventual_statement(prop: str, var: str, kind: str, cutoff, form: str) -> Tuple[str, str]:
    """Return ``(lean_proposition, human)``."""
    v = lean_var(var)
    ty = "ℕ" if kind == "nat" else "ℝ"
    if form == "forall":
        if cutoff is None:
            raise ValueError("form='forall' needs a cutoff")
        if kind == "nat":
            N = _nat_cutoff(cutoff)
            st = f"∀ {v} : ℕ, {N} ≤ {v} → {prop}"
            human = f"for all naturals {var} >= {N}: {prop}"
        else:
            X = real(to_fraction(cutoff))
            st = f"∀ {v} : ℝ, {X} ≤ {v} → {prop}"
            human = f"for all reals {var} >= {cutoff}: {prop}"
        return st, human
    if form == "exists":
        # avoid clashing with the bound variable when the user called it N
        binder = "N_" if v == "N" else "N"
        st = f"∃ {binder} : ℕ, ∀ {v} ≥ {binder}, {prop}"
        human = f"there exists a cut-off N such that for all {var} >= N: {prop}"
        return st, human
    if form == "atTop":
        st = f"∀ᶠ {v} : {ty} in Filter.atTop, {prop}"
        human = f"eventually in atTop, {var}: {prop}"
        return st, human
    raise ValueError("form must be 'forall', 'exists' or 'atTop'")


def emit_eventually(claim, cutoff=None, var: Optional[str] = None, kind: Optional[str] = None,
                    form: Optional[str] = None, name: str = "eventually", trust: str = "kernel",
                    **opts) -> LeanFile:
    """File proving an eventual bound with ``eventually_bound``.

    With a ``cutoff``, the default goal is ``∀ n, N ≤ n → P`` (``form='forall'``).
    With ``cutoff=None``, the default is ``∃ N, ∀ n ≥ N, P`` (``form='exists'``);
    ``form='atTop'`` emits ``∀ᶠ n in Filter.atTop, P``.  A cutoff together with
    ``form='exists'`` is passed to the tactic as ``(cutoff := N)``.
    """
    var, kind = _infer_var_kind(claim, var, kind)
    if form is None:
        form = "forall" if cutoff is not None else "exists"
    # If the user gave a cutoff and asked for exists, it is a tactic option, not the goal shape.
    tac_opts = dict(opts)
    if form == "exists" and cutoff is not None and "cutoff" not in tac_opts:
        tac_opts["cutoff"] = _nat_cutoff(cutoff)
        cutoff_for_goal = None
    else:
        cutoff_for_goal = cutoff
    prop = _eventual_prop(claim, var, kind)
    st, human = _eventual_statement(prop, var, kind, cutoff_for_goal, form)
    tac = "eventually_bound" + _options(trust, tac_opts, _EVENTUAL_OPTS)
    return _file(name, [Claim("holds", st, tac, human=human)], trust == "native")


def eventually(claim, cutoff=None, var: Optional[str] = None, kind: Optional[str] = None,
               form: Optional[str] = None, trust: str = "kernel",
               project: Optional[Project] = None, name: str = "eventually",
               timeout: Optional[float] = None, **opts) -> Result:
    """Prove that ``claim`` (e.g. ``"n**3 <= 2**n"``, ``"1/x**2 <= 1/100"``) holds for all
    sufficiently large ``var``.

    ``kind`` is ``"nat"`` (default when the variable is called ``n``, ``i``, ``k``, ``m``)
    or ``"real"`` (default for ``x``, ``t``, ``y``, ``u``, ``z``).  With ``cutoff=N`` the
    goal is ``∀ n : ℕ, N ≤ n → P`` (or the real analogue).  With ``cutoff=None`` the goal
    is ``∃ N, ∀ n ≥ N, P``, or ``∀ᶠ n in Filter.atTop, P`` if ``form="atTop"``.

    Tactic options: ``strategy`` (``poly``, ``plain``, ``log``, ``exp``, ``inv``, ``all``),
    ``points``, ``steps``, ``budget``, ``depth``, ``order``, ``tactic_timeout`` (Lean's
    ``(timeout := …)``, in seconds).  ``timeout`` is the Lean *process* wall clock.
    ``trust`` is ``"kernel"`` (default) or ``"native"``.
    """
    return _run(emit_eventually(claim, cutoff, var, kind, form, name, trust, **opts),
                project, timeout)


@dataclass
class Cutoff:
    """Display-only report from :func:`least_cutoff` (``#realfp_eventually``).

    The command certifies a cut-off internally, but it does not produce a declaration
    that ``#print axioms`` can judge, so this is **not** a proof: use :func:`eventually`
    with ``cutoff=N`` for a ``Result`` under the usual ``proved`` rule.  ``cutoff`` is
    the least N the command reported (or the doubling ``n0`` if the least could not be
    re-proved); ``None`` if Lean failed or nothing was parsed.
    """
    cutoff: Optional[int]
    n0: Optional[int] = None
    evidence: str = ""
    milliseconds: Optional[int] = None
    result: Optional[Result] = None
    statement: str = ""

    @property
    def found(self) -> bool:
        return self.cutoff is not None

    def __str__(self) -> str:
        if self.cutoff is None:
            why = self.result.reason if self.result and self.result.reason else "no cut-off reported"
            return f"no certified cut-off: {why}"
        ev = f"; {self.evidence}" if self.evidence else ""
        n0 = f", doubling N0 = {self.n0}" if self.n0 is not None else ""
        ms = f", {self.milliseconds} ms" if self.milliseconds is not None else ""
        return f"least certified N = {self.cutoff}{n0}{ev}{ms} (display only; not a judged proof)"


def _parse_cutoff(text: str) -> Tuple[Optional[int], Optional[int], str, Optional[int]]:
    """Parse ``#realfp_eventually`` info text → (least_or_certified, n0, evidence, ms)."""
    least = None
    m = _LEAST_RE.search(text)
    if m:
        least = int(m.group(1))
    else:
        m = _CERTN_RE.search(text)
        if m:
            least = int(m.group(1))
    n0 = None
    m = _N0_RE.search(text)
    if m:
        n0 = int(m.group(1))
    elif least is not None:
        n0 = least
    ev = ""
    m = _EVID_RE.search(text)
    if m:
        ev = m.group(1).strip()
    ms = None
    m = _MS_RE.search(text)
    if m:
        ms = int(m.group(1))
    return least, n0, ev, ms


def emit_least_cutoff(claim, var: Optional[str] = None, kind: Optional[str] = None,
                      name: str = "least_cutoff", trust: str = "kernel", **opts) -> LeanFile:
    """File containing ``#realfp_eventually fun n : ℕ => P n``.  Nat claims only."""
    var, kind = _infer_var_kind(claim, var, kind)
    if kind != "nat":
        raise ValueError("#realfp_eventually only accepts a predicate on ℕ; pass kind='nat' "
                         "(a real cut-off is a rational you already choose, via eventually(..., cutoff=X))")
    prop = _eventual_prop(claim, var, kind)
    v = lean_var(var)
    bits = _options(trust, opts, _EVENTUAL_OPTS).strip()
    cmd = "#realfp_eventually " + (bits + " " if bits else "") + f"fun {v} : ℕ => {prop}"
    src = f"import RealFPMathlib\n\n{cmd}\n"
    return LeanFile(name=f"Cutoff_{ident(name)}", source=src, declarations=[], native=trust == "native",
                    statement=f"least cut-off for {prop}")


def least_cutoff(claim, var: Optional[str] = None, kind: Optional[str] = None,
                 trust: str = "kernel", project: Optional[Project] = None,
                 name: str = "least_cutoff", timeout: Optional[float] = None, **opts) -> Cutoff:
    """Run ``#realfp_eventually`` and parse the least certified ``N`` (**display only**).

    The N is in ``Cutoff.cutoff`` (and ``Result.info``).  This is not a judged proof:
    call :func:`eventually` with that cut-off to get a ``Result`` under the usual
    ``proved`` rule.  Only natural-number claims are accepted (the Lean command is
    ``fun n : ℕ => P n``).
    """
    f = emit_least_cutoff(claim, var, kind, name, trust, **opts)
    proj = project or default_project()
    need_mathlib(proj)
    # The command produces no declaration, so `proved` will be False ("nothing was checked").
    # That is intentional: this report is for display.
    r = proj.check(f.source, [], name=f.name, allow_native=f.native, timeout=timeout)
    r.statement = f.statement
    text = "\n".join(r.info) + "\n" + r.stdout + "\n" + r.stderr
    N, n0, ev, ms = _parse_cutoff(text)
    return Cutoff(cutoff=N, n0=n0, evidence=ev, milliseconds=ms, result=r, statement=f.statement)
