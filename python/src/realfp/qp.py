"""Convex quadratic and second-order cone programs: dual certificates found by Clarabel and
checked by Lean (``realfp_qp``, ``docs/Optimization.md``).

``QP`` minimizes ``½ xᵀPx + q·x`` over a box, rows ``A_ub x ≤ b_ub``, ``A_eq x = b_eq`` and
second-order cones ``‖A_k x + b_k‖₂ ≤ c_k·x + d_k``.  The solver (``qp/realfp_qp.py``: cvxpy +
Clarabel) is untrusted.  Lean (``RealFP.QP.checkQP``, ``native_decide``) re-derives a rigorous
lower bound from binary64 multipliers (weak duality; cone multipliers checked exactly in
rationals; ``P`` checked positive (semi)definite on its support by interval Cholesky), and a
feasible rational point gives the upper end, so ``P.minVal ∈ [bound, value]``.

Example::

    import realfp
    p = realfp.QP(P=[[2, 1], [1, 2]], q=[-2, -4], A_ub=[[1, 1]], b_ub=[2], bounds=(0, 3))
    c = p.certificate()            # c.bound <= min <= c.value
    p.verify(c).ok                 # Python re-check (Lean is the judge)
    p.prove(c).proved              # Lean: P.minVal ∈ Set.Icc bound value
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import List, Optional, Sequence, Tuple, Union

from ._search import load_tool, run_tool, tool_error
from .emit import LeanFile, default_project, need_mathlib
from .lean import ident, lean_string, rat
from .lp import LP, Check, _fmt, _num, _rows
from .project import Project, RealfpError
from .result import Result


@dataclass
class QPCertificate:
    """A ``realfp-qp-cert 1`` text.  ``bound``: certified lower bound of the minimum (for
    ``sense="inf"``: a positive number certifying infeasibility); ``point`` / ``value``: an
    exactly feasible point and an upper bound of its objective."""
    sense: str
    text: str
    bound: Optional[Fraction]
    point: Optional[List[Fraction]]
    value: Optional[Fraction]
    seconds: float = 0.0
    stderr: str = ""


class QP(LP):
    """``min ½ xᵀPx + q·x`` (``P`` symmetric positive semidefinite) subject to the LP
    constraints of :class:`realfp.LP` (``A_ub``, ``b_ub``, ``A_eq``, ``b_eq``, ``bounds``) and
    ``cones``: a list of ``(A_k, b_k, c_k, d_k)`` meaning ``‖A_k x + b_k‖₂ ≤ c_k·x + d_k``.
    ``P=None`` gives an LP/SOCP.  Entries may be ints, Fractions, decimal strings or floats
    (floats are taken exactly unless ``limit_denominator`` is given)."""

    def __init__(self, P=None, q=None, A_ub=None, b_ub=None, A_eq=None, b_eq=None,
                 bounds=(None, None), cones: Sequence = (), n: Optional[int] = None,
                 limit_denominator: Optional[int] = None):
        if q is None:
            if n is None:
                n = len(P) if P is not None else None
            if n is None:
                raise ValueError("give q or n")
            q = [0] * n
        super().__init__(q, A_ub, b_ub, A_eq, b_eq, bounds, n, limit_denominator)
        ld = limit_denominator
        self.quad: List[Tuple[int, int, Fraction]] = []
        if P is not None:
            if len(P) != self.n or any(len(r) != self.n for r in P):
                raise ValueError(f"P must be {self.n}×{self.n}")
            Pq = [[_num(a, ld) for a in r] for r in P]
            for i in range(self.n):
                for j in range(i, self.n):
                    if Pq[i][j] != Pq[j][i]:
                        raise ValueError(f"P is not symmetric at ({i}, {j})")
                    v = Pq[i][i] / 2 if i == j else Pq[i][j]
                    if v:
                        self.quad.append((i, j, v))
        self.cones = []
        for k in cones:
            A, b, c, d = k
            rows = _rows(A, self.n, ld)
            bb = [_num(t, ld) for t in b]
            if len(bb) != len(rows):
                raise ValueError("cone: len(b) != rows of A")
            cl = [(j, _num(a, ld)) for j, a in enumerate(c) if _num(a, ld)]
            self.cones.append((rows, bb, cl, _num(d, ld)))

    @classmethod
    def from_text(cls, text: str) -> "QP":
        """From ``realfp-qp-data 1`` text."""
        tool = load_tool("qp")
        p = tool.parse_qp(text)
        m = cls.__new__(cls)
        d = p.d
        m.n, m.obj = d.n, sorted(d.obj)
        m.rows = [(bool(e), sorted(r), b) for e, r, b in d.rows]
        m.lo, m.hi = list(d.lo), list(d.hi)
        m.quad = [(i, j, v) for i, j, v in p.quad]
        m.cones = [([r for _, r in s.rows], [b for b, _ in s.rows], list(s.lin), s.d) for s in p.socs]
        return m

    def to_text(self) -> str:
        """``realfp-qp-data 1`` (what ``RealFP.QP.parseQP`` reads)."""
        t = super().to_text().replace("realfp-lp-data 1", "realfp-qp-data 1", 1)
        out = [t.rstrip("\n")]
        for i, j, v in self.quad:
            out.append(f"quad {i} {j} {_fmt(v)}")
        for rows, bb, cl, d in self.cones:
            out.append(f"soc {_fmt(d)} " + " ".join(f"{j}:{_fmt(a)}" for j, a in cl))
            for r, b in zip(rows, bb):
                out.append(f"socrow {_fmt(b)} " + " ".join(f"{j}:{_fmt(a)}" for j, a in r))
        return "\n".join(l.rstrip() for l in out) + "\n"

    # ---- solve and re-check -----------------------------------------------------------
    def certificate(self, sense: str = "min", point: bool = True,
                    project: Optional[Project] = None, timeout: Optional[float] = 600) -> QPCertificate:
        """Solve with Clarabel (untrusted) and build the certificate.  ``sense="inf"``: an
        infeasibility certificate.  Raises :class:`~realfp.RealfpError` when none is found."""
        if sense not in ("min", "inf"):
            raise ValueError("sense must be 'min' or 'inf'")
        import time
        t0 = time.time()
        args = ["--sense", sense] + ([] if point else ["--no-point"])
        rc, out, err = run_tool("qp", args, self.to_text(), project, timeout)
        if rc != 0:
            raise RealfpError("no QP certificate: " + tool_error("qp", err))
        return self._parse(out, time.time() - t0, err)

    def _parse(self, text: str, seconds: float = 0.0, err: str = "") -> QPCertificate:
        c = load_tool("qp").parse_cert(text)
        sense = "inf" if any(l.split() == ["sense", "inf"] for l in text.splitlines()) else "min"
        return QPCertificate(sense, text, c.get("bound"), c.get("point"), c.get("value"), seconds, err)

    def verify(self, cert, project: Optional[Project] = None) -> Check:
        """Re-check the bound (Python emulation of Lean's interval evaluation, except the
        positive-semidefiniteness test) and the point (exactly).  Lean is the judge."""
        tool = load_tool("qp", project)
        c = cert if isinstance(cert, QPCertificate) else self._parse(cert)
        try:
            tool.verify(tool.parse_qp(self.to_text()), c.text, c.sense)
            return Check(True, None if c.bound is None else float(c.bound), "")
        except tool.NoCertificate as e:
            return Check(False, None if c.bound is None else float(c.bound), str(e))

    # ---- Lean -------------------------------------------------------------------------
    def statement(self, sense: str = "min", bound=None, value=None, name: str = "P") -> str:
        if sense == "inf":
            return f"¬ ∃ x, {name}.lp.inBox x ∧ {name}.feasible x"
        if value is None:
            return f"∀ x, {name}.lp.inBox x → {name}.feasible x → ({rat(bound)} : ℝ) ≤ {name}.objVal x"
        return f"{name}.minVal ∈ Set.Icc ({rat(bound)} : ℝ) ({rat(value)} : ℝ)"

    def lean(self, cert: Union[QPCertificate, str, None] = None, name: str = "qp1",
             project: Optional[Project] = None) -> str:
        """A complete Lean file: the data (``parseQP``), the theorem and ``realfp_qp``."""
        if cert is None:
            cert = self.certificate(project=project)
        c = cert if isinstance(cert, QPCertificate) else self._parse(cert)
        stmt = self.statement(c.sense, c.bound, c.value)
        ns = ident(name)
        return (f"import RealFPMathlib\n\nopen RealFP.QP RealFP.LP.F\n\nnamespace RealfpGen.{ns}\n\n"
                f"def P : RatQP := parseQP {lean_string(self.to_text())}\n\n"
                f"theorem claim : {stmt} := by\n"
                f"  realfp_qp (cert := {lean_string(c.text)})\n\nend RealfpGen.{ns}\n")

    def prove(self, cert: Union[QPCertificate, str, None] = None, name: str = "qp1",
              sense: str = "min", project: Optional[Project] = None,
              timeout: Optional[float] = None, precheck: bool = True) -> Result:
        """Ask Lean to prove it (``native_decide``: ``Result.native``)."""
        proj = project or default_project()
        need_mathlib(proj)
        if cert is None:
            cert = self.certificate(sense, project=proj)
        c = cert if isinstance(cert, QPCertificate) else self._parse(cert)
        if precheck:
            chk = self.verify(c, project=proj)
            if not chk.ok:
                r = Result(proved=False, reason="Python re-check of the certificate failed: " + chk.reason)
                r.extra["certificate"] = c.text
                return r
        src = self.lean(c, name, project=proj)
        ns = ident(name)
        f = LeanFile(name=f"Qp_{ns}", source=src, declarations=[f"RealfpGen.{ns}.claim"], native=True,
                     statement=f"QP ({self.n} variables, {len(self.quad)} quadratic terms, "
                               f"{self.m} rows, {len(self.cones)} cones), sense {c.sense}")
        r = f.prove(proj, timeout)
        r.statement = f.statement
        r.extra["certificate"] = c.text
        r.extra["lean"] = src
        return r
