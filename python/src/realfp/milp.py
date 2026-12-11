"""Mixed-integer linear programs: branch-and-bound tree certificates found in Python and checked
by Lean (``realfp_milp``, ``docs/Optimization.md``).

The search (``milp/realfp_milp.py``: depth-first branch and bound over HiGHS LP relaxations,
started from scipy's MILP solution) is untrusted.  Each leaf of the tree carries an LP dual
vector that bounds its sub-box (Neumaier–Shcherbina) or proves it infeasible; Lean re-checks the
whole tree (float duals: ``native_decide``; ``mode="exact"``: rational duals, ``decide +kernel``).

Example::

    import realfp
    p = realfp.MILP(c=[5, 4, 3], A_ub=[[2, 3, 1], [4, 1, 2]], b_ub=[5, 11], bounds=(0, 3),
                    integrality=[1, 1, 1])
    cert = p.certificate()          # max c·x: cert.bound == cert.value == the exact optimum
    p.verify(cert).ok               # Python re-check of the whole tree
    p.prove(cert).proved            # Lean: p.optVal = bound
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import List, Optional, Sequence, Union

from ._search import load_tool, run_tool, tool_error
from .emit import LeanFile, default_project, need_mathlib
from .lean import ident, lean_string, rat
from .lp import LP, Check, _fmt
from .project import Project, RealfpError
from .result import Result

SENSES = ("le", "ge", "inf")


@dataclass
class MILPCertificate:
    """A ``realfp-milp-cert 1`` tree.  ``bound``: the certified upper bound of max c·x (``le``)
    or lower bound of min c·x (``ge``); ``point`` / ``value``: the incumbent (an integral
    feasible point and its objective, so the optimum lies between ``value`` and ``bound``);
    ``intobj``: the leaves use the integrality of the objective."""
    sense: str
    mode: str
    text: str
    bound: Optional[Fraction]
    point: Optional[List[Fraction]]
    value: Optional[Fraction]
    intobj: bool
    nodes: int = 0
    leaves: int = 0
    depth: int = 0
    seconds: float = 0.0
    stderr: str = ""

    @property
    def exact_optimum(self) -> bool:
        """The incumbent value equals the certified bound."""
        return self.bound is not None and self.value is not None and self.bound == self.value


class MILP(LP):
    """``max c·x`` (``sense="le"``) or ``min c·x`` (``"ge"``) over a box and rows, with some
    variables integer.  Arguments as :class:`realfp.LP`, plus ``integrality``: a list of 0/1
    (or bools) per variable, ``True`` / ``"all"`` for all variables, or a list of indices via
    ``integer=[...]``."""

    def __init__(self, c, A_ub=None, b_ub=None, A_eq=None, b_eq=None, bounds=(0, 1),
                 integrality=None, integer: Optional[Sequence[int]] = None, n: Optional[int] = None,
                 limit_denominator: Optional[int] = None):
        super().__init__(c, A_ub, b_ub, A_eq, b_eq, bounds, n, limit_denominator)
        if integer is not None:
            s = set(int(j) for j in integer)
            self.ints = [j in s for j in range(self.n)]
        elif integrality is None or integrality is True or integrality == "all":
            self.ints = [True] * self.n
        else:
            if len(integrality) != self.n:
                raise ValueError(f"integrality: need {self.n} entries")
            self.ints = [bool(t) for t in integrality]

    @classmethod
    def from_text(cls, text: str) -> "MILP":
        """From ``realfp-milp-data 1`` text."""
        tool = load_tool("milp")
        p = tool.parse_milp(text)
        m = cls.__new__(cls)
        d = p.d
        m.n, m.obj = d.n, sorted(d.obj)
        m.rows = [(bool(e), sorted(r), b) for e, r, b in d.rows]
        m.lo, m.hi = list(d.lo), list(d.hi)
        m.ints = list(p.ints)
        return m

    def to_text(self) -> str:
        """``realfp-milp-data 1`` (what ``RealFP.MILP.parseMILP`` reads)."""
        t = super().to_text().replace("realfp-lp-data 1", "realfp-milp-data 1", 1)
        ints = [j for j in range(self.n) if self.ints[j]]
        return t + ("int " + " ".join(map(str, ints)) + "\n" if ints else "")

    def lp_relaxation(self) -> LP:
        lp = LP.__new__(LP)
        lp.n, lp.obj, lp.rows, lp.lo, lp.hi = self.n, self.obj, self.rows, self.lo, self.hi
        return lp

    # ---- search and re-check ---------------------------------------------------------
    def certificate(self, sense: str = "le", mode: str = "float", gap: float = 1e-9,
                    max_nodes: int = 200000, project: Optional[Project] = None,
                    timeout: Optional[float] = 600) -> MILPCertificate:
        """Branch and bound (untrusted).  ``mode``: ``"float"`` (binary64 duals) or ``"exact"``
        (rational duals, for ``decide +kernel``).  Raises :class:`~realfp.RealfpError` when
        there is no certificate (infeasible problem with sense le/ge, unbounded relaxation,
        node limit)."""
        if sense not in SENSES:
            raise ValueError("sense must be 'le', 'ge' or 'inf'")
        import time
        t0 = time.time()
        rc, out, err = run_tool("milp", ["--sense", sense, "--mode", mode, "--gap", str(gap),
                                         "--max-nodes", str(max_nodes)], self.to_text(), project, timeout)
        if rc != 0:
            raise RealfpError("no MILP certificate: " + tool_error("milp", err))
        return self._parse(out, time.time() - t0, err)

    def _parse(self, text: str, seconds: float = 0.0, err: str = "") -> MILPCertificate:
        c = load_tool("milp").parse_cert(text)
        nodes = leaves = depth = 0
        for l in text.splitlines():
            w = l.split()
            if w[:2] == ["#", "nodes"] and len(w) >= 7:
                nodes, leaves, depth = int(w[2]), int(w[4]), int(w[6])
        return MILPCertificate(c["sense"], c["mode"], text, c["bound"], c["point"], c.get("value"),
                               c["intobj"], nodes, leaves, depth, seconds, err)

    def verify(self, cert, project: Optional[Project] = None) -> Check:
        """Re-check the whole tree here (exact rationals, or outward-rounded floats for float
        leaves) and the incumbent (exactly).  A pre-check; Lean is the judge."""
        tool = load_tool("milp", project)
        text = cert.text if isinstance(cert, MILPCertificate) else cert
        ok, why = tool.verify(tool.parse_milp(self.to_text()), text)
        c = tool.parse_cert(text)
        return Check(bool(ok), None if c["bound"] is None else float(c["bound"]),
                     "" if ok else str(why))

    # ---- Lean -------------------------------------------------------------------------
    def statement(self, sense: str, bound=None, lower=None, name: str = "P", kind: str = "bound") -> str:
        """The Lean proposition.  ``kind``: ``"bound"`` (∀ x feasible integral, c·x ≤ bound /
        ≥ bound), ``"opt"`` (``P.optVal = bound`` / ``P.minVal = bound``) or ``"encl"``
        (``P.optVal ∈ Set.Icc lower bound``, for ge ``P.minVal ∈ Set.Icc bound lower``)."""
        if sense == "inf":
            return f"¬ ∃ x, {name}.inBox x ∧ {name}.feasible x ∧ {name}.integral x"
        v = f"({rat(bound)} : ℝ)"
        val = "optVal" if sense == "le" else "minVal"
        if kind == "opt":
            return f"{name}.{val} = {v}"
        if kind == "encl":
            lo, hi = (lower, bound) if sense == "le" else (bound, lower)
            return f"{name}.{val} ∈ Set.Icc ({rat(lo)} : ℝ) ({rat(hi)} : ℝ)"
        rel = f"{name}.objVal x ≤ {v}" if sense == "le" else f"{v} ≤ {name}.objVal x"
        return f"∀ x, {name}.inBox x → {name}.feasible x → {name}.integral x → {rel}"

    def lean(self, cert: Union[MILPCertificate, str, None] = None, name: str = "milp1",
             kind: Optional[str] = None, project: Optional[Project] = None) -> str:
        """A complete Lean file: the data (``parseMILP``), the theorem and ``realfp_milp``.
        ``kind``: as :meth:`statement`; default ``"opt"`` when the incumbent meets the bound,
        else ``"encl"`` (``"bound"`` when there is no incumbent).  Exact-mode certificates
        give the data as a structure literal (the kernel cannot run the text parser)."""
        if cert is None:
            cert = self.certificate(project=project)
        c = cert if isinstance(cert, MILPCertificate) else self._parse(cert)
        if kind is None:
            kind = ("bound" if c.value is None else ("opt" if c.exact_optimum else "encl"))
        stmt = self.statement(c.sense, c.bound, c.value, kind=kind)
        ns = ident(name)
        data = self._literal() if c.mode == "exact" else f" := parseMILP {lean_string(self.to_text())}"
        opts = "(exact := true) " if c.mode == "exact" else ""
        return (f"import RealFPMathlib\n\nopen RealFP.MILP RealFP.LP.F\n\nnamespace RealfpGen.{ns}\n\n"
                f"def P : RatMILP{data}\n\n"
                f"theorem claim : {stmt} := by\n"
                f"  realfp_milp {opts}(cert := {lean_string(c.text)})\n\nend RealfpGen.{ns}\n")

    def _literal(self) -> str:
        q = rat
        rows = ", ".join("[" + ", ".join(f"({j}, {q(a)})" for j, a in r) + "]" for _, r, _ in self.rows)
        lp = (f"{{ n := {self.n}, rows := #[{rows}], rhs := #[{', '.join(q(b) for _, _, b in self.rows)}], "
              f"isEq := #[{', '.join('true' if e else 'false' for e, _, _ in self.rows)}], "
              f"obj := [{', '.join(f'({j}, {q(a)})' for j, a in self.obj)}], "
              f"lo := #[{', '.join(q(t or 0) for t in self.lo)}], "
              f"hi := #[{', '.join(q(t or 0) for t in self.hi)}], "
              f"noLo := #[{', '.join('true' if t is None else 'false' for t in self.lo)}], "
              f"noHi := #[{', '.join('true' if t is None else 'false' for t in self.hi)}] }}")
        return (f" where\n  lp := {lp}\n  isInt := #[{', '.join('true' if t else 'false' for t in self.ints)}]")

    def prove(self, cert: Union[MILPCertificate, str, None] = None, name: str = "milp1",
              sense: str = "le", mode: str = "float", kind: Optional[str] = None,
              project: Optional[Project] = None, timeout: Optional[float] = None,
              precheck: bool = True) -> Result:
        """Ask Lean to prove it.  Float mode uses ``native_decide`` (``Result.native``); exact
        mode only the standard axioms."""
        proj = project or default_project()
        need_mathlib(proj)
        if cert is None:
            cert = self.certificate(sense, mode, project=proj)
        c = cert if isinstance(cert, MILPCertificate) else self._parse(cert)
        if precheck:
            chk = self.verify(c, project=proj)
            if not chk.ok:
                r = Result(proved=False, reason="Python re-check of the certificate failed: " + chk.reason)
                r.extra["certificate"] = c.text
                return r
        src = self.lean(c, name, kind, project=proj)
        ns = ident(name)
        f = LeanFile(name=f"Milp_{ns}", source=src, declarations=[f"RealfpGen.{ns}.claim"],
                     native=(c.mode != "exact"),
                     statement=f"MILP ({self.n} variables, {sum(self.ints)} integer, {self.m} rows), sense {c.sense}")
        r = f.prove(proj, timeout)
        r.statement = f.statement
        r.extra["certificate"] = c.text
        r.extra["lean"] = src
        return r
