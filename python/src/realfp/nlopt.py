"""Two-sided enclosures of the minimum (maximum) of a function over a box, proved as one Mathlib
statement::

    sInf ((fun x : ℝ => f x) '' Set.Icc a b) ∈ Set.Icc lo hi
    sInf ((fun p : Fin n → ℝ => f (p 0) … (p (n-1))) '' Set.univ.pi ![Set.Icc a₀ b₀, …]) ∈ Set.Icc lo hi

(``sSup`` for ``enclose_max``).  The *inner* side (``lo ≤ f`` on the whole box for a minimum)
comes from

* ``method="interval"`` (default): the ``realfp`` tactic (branch and bound with interval /
  centred-form enclosures, kernel-checked unless ``trust="native"``), or
* ``method="sos"``: a sum-of-squares certificate with the box constraints as multipliers
  (polynomials only; ``realfp_sos`` checks it exactly, see :mod:`realfp.sos`).

The *outer* side is a point of the box where ``f ≤ hi``: Lean's untrusted ``#realfp_min``
estimate proposes it (or give ``hi``), ``realfp`` proves the witness.  The lemma
``RealFP.NL.sInf_image_mem_Icc_of`` combines both.  Only Lean's verdict counts; Python's
estimate is a hint and is reported as such.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Optional

from .bounds import Domain, _box, _extremum, _options, _outward, _decimal
from .emit import LeanFile, default_project, need_mathlib
from .expr import lean_var, translate
from .lean import ident, real, to_fraction
from .project import Project
from .result import Result


@dataclass
class Enclosure:
    """``kind`` (``"minimum"``/``"maximum"``) proved to lie in ``[lo, hi]`` when ``proved``.
    ``estimate`` is the untrusted ``#realfp_min`` enclosure (``None`` if ``lo``/``hi`` were
    given), ``result`` the Lean run, ``statement`` the theorem, ``method`` how the inner side was
    proved."""
    kind: str
    lo: Fraction
    hi: Fraction
    method: str
    statement: str
    result: Result
    estimate: Optional[tuple] = None
    point: Dict[str, float] = field(default_factory=dict)
    lean_source: str = ""

    @property
    def proved(self) -> bool:
        return bool(self.result and self.result.proved)

    @property
    def width(self) -> Fraction:
        return self.hi - self.lo

    def __str__(self) -> str:
        st = "PROVED" if self.proved else "NOT proved"
        tr = f", trust={self.result.trust}" if self.proved else ""
        return (f"{self.kind} in [{float(self.lo)!r}, {float(self.hi)!r}] ({st}, "
                f"{self.method}{tr})")


def _set_term(domain: Domain) -> str:
    ivs = [f"Set.Icc {real(to_fraction(a))} {real(to_fraction(b))}" for a, b in domain.values()]
    if len(ivs) == 1:
        return ivs[0]
    return "Set.univ.pi ![" + ", ".join(ivs) + "]"


def _fun_term(f: str, vs: List[str]) -> str:
    if len(vs) == 1:
        return f"(fun {lean_var(vs[0])} : ℝ => {f})"
    n = len(vs)
    binders = " ".join(f"({lean_var(v)} : ℝ)" for v in vs)
    args = " ".join(f"(p {i})" for i in range(n))
    return f"(fun p : Fin {n} → ℝ => (fun {binders} => {f}) {args})"


def _box_hyps(domain: Domain) -> List[str]:
    from .sos import _frac_str
    out = []
    for v, (a, b) in domain.items():
        out += [f"{v} >= {_frac_str(to_fraction(a))}", f"{v} <= {_frac_str(to_fraction(b))}"]
    return out


def emit_enclosure(expr, domain: Domain, lo, hi, maximize: bool = False, method: str = "interval",
                   trust: str = "kernel", name: str = "enclose", sos_cert: Optional[str] = None,
                   sos_gram: bool = False, **opts) -> LeanFile:
    """Lean file proving ``sInf/sSup (f '' box) ∈ Set.Icc lo hi`` (see the module doc)."""
    vs = list(domain)
    if not vs:
        raise ValueError("domain is empty")
    f, used = translate(expr, vs)
    missing = [v for v in used if v not in domain]
    if missing:
        raise ValueError(f"no domain given for {missing}")
    lo, hi = to_fraction(lo), to_fraction(hi)
    if lo > hi:
        raise ValueError(f"lo > hi ({lo} > {hi})")
    n = len(vs)
    tac = "realfp" + _options(trust, opts)
    op, word = ("sSup", "maximum") if maximize else ("sInf", "minimum")
    stmt = f"{op} ({_fun_term(f, vs)} '' {_set_term(domain)}) ∈ Set.Icc {real(lo)} {real(hi)}"
    allq, exq = _box(domain, "∀"), _box(domain, "∃")
    # inner: ∀ box, lo ≤ f (min) / f ≤ hi (max); outer: ∃ box, f ≤ hi (min) / lo ≤ f (max)
    inner_prop = f"{f} ≤ {real(hi)}" if maximize else f"{real(lo)} ≤ {f}"
    outer_prop = f"{real(lo)} ≤ {f}" if maximize else f"{f} ≤ {real(hi)}"
    pre: List[str] = []
    native = trust == "native"
    if method == "interval":
        pre.append(f"theorem inner : {allq} {inner_prop} := by\n  {tac}\n")
        inner_use = "inner " + " ".join(f"_ (h{i})" for i in range(n))
    elif method == "sos":
        if sos_cert is None:
            raise ValueError("method='sos' needs sos_cert")
        from .sos import _theorem, _variables
        from .lean import lean_string
        goal = (f"{expr} <= {_frac_str_any(hi)}" if maximize else f"{_frac_str_any(lo)} <= {expr}")
        hyps = _box_hyps(domain)
        svars = _variables(goal, hyps)
        nat = " (native := true)" if (native or sos_gram) else ""
        native = native or sos_gram
        cert = f"(cert := {lean_string(sos_cert.strip() + chr(10))})"
        pre.append(_theorem(goal, hyps, svars, f"realfp_sos {cert}{nat}").replace(
            "theorem claim", "theorem inner", 1))
        idx = {v: i for i, v in enumerate(vs)}
        args = [f"(p {idx[v]})" if n > 1 else "p" for v in svars]
        for v in vs:
            i = idx[v]
            args += [f"(by linarith [h{i}.1])", f"(by linarith [h{i}.2])"]
        inner_use = "inner " + " ".join(args)
    else:
        raise ValueError("method must be 'interval' or 'sos'")
    pre.append(f"theorem outer : {exq} {outer_prop} := by\n  {tac}\n")
    lemma = "RealFP.NL.sSup_image_mem_Icc_of" if maximize else "RealFP.NL.sInf_image_mem_Icc_of"
    lines = [f"theorem enclosure : {stmt} := by",
             f"  refine {lemma} (fun p hp => ?_) ?_"]
    if n == 1:
        lines.append("  · have h0 : p ∈ Set.Icc _ _ := hp")
    else:
        lines.append("  · " + "\n    ".join(
            f"have h{i} : p {i} ∈ Set.Icc {real(to_fraction(a))} {real(to_fraction(b))} := hp {i} trivial"
            for i, (a, b) in enumerate(domain.values())))
    if method == "interval" and n == 1:
        inner_use = "inner _ h0"
    elif method == "interval":
        inner_use = "inner " + " ".join(f"_ h{i}" for i in range(n))
    lines.append(f"    exact {inner_use}")
    if n == 1:
        lines.append("  · exact outer")
    else:
        xs = [f"x{i}" for i in range(n)]
        pat = ", ".join(f"{x}, h{x}" for x in xs)
        lines.append(f"  · obtain ⟨{pat}, h⟩ := outer")
        lines.append(f"    exact ⟨![{', '.join(xs)}], fun i _ => by fin_cases i <;> assumption, h⟩")
    ns = ident(name)
    src = "\n".join(["import RealFPMathlib", "", f"namespace RealfpGen.{ns}", "", *pre,
                     *lines, "", f"end RealfpGen.{ns}", ""])
    human = f"{word} of {expr} over the box is in [{_decimal(lo, 40)}, {_decimal(hi, 40)}]"
    return LeanFile(name=f"Enc_{ns}", source=src, declarations=[f"RealfpGen.{ns}.enclosure"],
                    native=native, statement=stmt, meta={"human": human})


def _frac_str_any(q: Fraction) -> str:
    from .sos import _frac_str
    return _frac_str(q)


def _enclose(expr, domain: Domain, maximize: bool, lo, hi, method: str, digits: int, trust: str,
             project: Optional[Project], name: str, timeout: Optional[float],
             sos_args: str = "", sos_gram: bool = False, **opts) -> Enclosure:
    proj = project or default_project()
    need_mathlib(proj)
    est, point = None, {}
    estopts = {k: v for k, v in opts.items() if k == "precision"}
    need_est = (hi is None) if not maximize else (lo is None)
    if method == "interval" and (lo is None or hi is None):
        need_est = True
    if need_est:
        e = _extremum(expr, domain, maximize, False, digits, trust, proj, name, timeout, **estopts)
        est, point = e.enclosure, e.point
    sos_cert = None
    if method == "sos":
        from .sos import lower_bound
        if (maximize and hi is None) or (not maximize and lo is None):
            neg = f"-({expr})" if maximize else str(expr)
            r = lower_bound(neg, _box_hyps(domain), gram=sos_gram, digits=digits, args=sos_args,
                            project=proj, name=f"{name}_sos", timeout=timeout)
            if "lower" not in r.extra:
                res = r
                return Enclosure("maximum" if maximize else "minimum", Fraction(0), Fraction(0),
                                 method, "", res, est, point)
            g = r.extra["lower"]
            if maximize:
                hi = -g
            else:
                lo = g
            sos_cert = r.extra["certificate"]
        else:
            raise ValueError("method='sos' finds the inner bound itself; do not pass it")
    if lo is None:
        lo = _outward(est[0], digits, False)
    if hi is None:
        hi = _outward(est[1], digits, True)
    if method == "sos" and maximize:
        # the SOS certificate proves 0 <= -(f) - g, i.e. f <= -g: re-search with the max goal
        from .sos import sos as sos_run
        r = sos_run(f"{expr} <= {_frac_str_any(to_fraction(hi))}", _box_hyps(domain),
                    args=sos_args, gram=sos_gram, project=proj, name=f"{name}_sosmax",
                    timeout=timeout)
        sos_cert = r.extra.get("certificate")
        if sos_cert is None:
            return Enclosure("maximum", to_fraction(lo), to_fraction(hi), method, "", r, est, point)
    f = emit_enclosure(expr, domain, lo, hi, maximize, method, trust, name, sos_cert, sos_gram,
                       **{k: v for k, v in opts.items()})
    r = f.prove(proj, timeout)
    r.statement = f.statement
    return Enclosure("maximum" if maximize else "minimum", to_fraction(lo), to_fraction(hi),
                     method, f.statement, r, est, point, f.source)


def enclose_min(expr, domain: Domain, lo=None, hi=None, method: str = "interval", digits: int = 6,
                trust: str = "kernel", project: Optional[Project] = None, name: str = "enclose_min",
                timeout: Optional[float] = None, sos_args: str = "", sos_gram: bool = False,
                **opts) -> Enclosure:
    """Prove ``sInf (f '' box) ∈ Set.Icc lo hi`` as one Lean theorem.

    Missing ``lo``/``hi`` come from Lean's untrusted ``#realfp_min`` estimate rounded outward to
    ``digits`` decimals (``method="interval"``), or ``lo`` from the best SOS lower bound under the
    box constraints (``method="sos"``, polynomials).  ``opts`` (``depth``, ``maxBoxes``, ``order``,
    ``precision``, ...) go to the ``realfp`` tactic.  See the module doc."""
    return _enclose(expr, domain, False, lo, hi, method, digits, trust, project, name, timeout,
                    sos_args, sos_gram, **opts)


def enclose_max(expr, domain: Domain, lo=None, hi=None, method: str = "interval", digits: int = 6,
                trust: str = "kernel", project: Optional[Project] = None, name: str = "enclose_max",
                timeout: Optional[float] = None, sos_args: str = "", sos_gram: bool = False,
                **opts) -> Enclosure:
    """Prove ``sSup (f '' box) ∈ Set.Icc lo hi`` (see :func:`enclose_min`)."""
    return _enclose(expr, domain, True, lo, hi, method, digits, trust, project, name, timeout,
                    sos_args, sos_gram, **opts)
