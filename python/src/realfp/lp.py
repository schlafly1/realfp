"""Linear programs: build the data in Python, find a dual certificate, re-check it, and get Lean
to prove the bound (``realfp_lp``, ``docs/LP.md``).

Two flows, both Python-untrusted (Lean's checkers decide):

* **LP data** (:class:`LP`, box-bounded, sparse, thousands of rows): a binary64 dual vector from
  HiGHS (scipy, when installed) or the stdlib simplex of ``lp/realfp_lp.py``, a rigorous
  Neumaier–Shcherbina bound, re-checked here in outward-rounded float arithmetic
  (:meth:`LP.verify`) and by Lean (:meth:`LP.prove`, ``native_decide``).
* **Linear goals with hypotheses** (:func:`prove_linear`): exact rational multipliers from the
  exact simplex, checked by ``decide +kernel``.

Example::

    import numpy as np, realfp
    lp = realfp.LP(c=[3, 5], A_ub=[[1, 0], [0, 2], [3, 2]], b_ub=[4, 12, 18], bounds=(0, 10))
    cert = lp.certificate()                # upper bound of c·x: cert.bound == 36 (a decimal >= 36)
    lp.verify(cert).ok                     # Python re-check (outward rounding)
    print(lp.lean(cert))                   # ready-to-paste Lean theorem
    lp.prove(cert).proved                  # Lean (needs a Lean project, see docs/PYTHON.md)
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, Iterable, List, Optional, Sequence, Tuple, Union

from . import _search
from ._search import load_tool, run_tool, tool_error
from .emit import LeanFile, default_project, need_mathlib
from .lean import ident, lean_string, rat, to_fraction
from .project import Project, RealfpError
from .result import Result

Entries = List[Tuple[int, Fraction]]


def _fmt(q: Fraction) -> str:
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def _num(x, limit_denominator: Optional[int] = None) -> Fraction:
    q = to_fraction(x)
    if limit_denominator and q.denominator > limit_denominator:
        q = q.limit_denominator(limit_denominator)
    return q


def _rows(A, ncols: Optional[int], limit_denominator: Optional[int] = None) -> List[Entries]:
    """Sparse rows from a dense array / list of lists, a scipy sparse matrix, a list of
    ``{j: a}`` dicts or a list of ``[(j, a), ...]`` lists.  Exact: floats keep their binary value."""
    if A is None:
        return []
    if hasattr(A, "tocoo"):                                       # scipy sparse
        coo = A.tocsr().tocoo()
        rows: List[Dict[int, Fraction]] = [dict() for _ in range(coo.shape[0])]
        for i, j, v in zip(coo.row, coo.col, coo.data):
            q = _num(v, limit_denominator)
            if q:
                rows[int(i)][int(j)] = rows[int(i)].get(int(j), Fraction(0)) + q
        return [sorted(r.items()) for r in rows]
    out: List[Entries] = []
    for r in A:
        if isinstance(r, dict):
            out.append(sorted((int(j), _num(a, limit_denominator)) for j, a in r.items() if _num(a)))
        elif len(r) and isinstance(r[0], (tuple, list)):
            acc: Dict[int, Fraction] = {}
            for j, a in r:
                acc[int(j)] = acc.get(int(j), Fraction(0)) + _num(a, limit_denominator)
            out.append(sorted((j, a) for j, a in acc.items() if a))
        else:
            out.append([(j, _num(a, limit_denominator)) for j, a in enumerate(r) if _num(a, limit_denominator)])
    return out


@dataclass
class LPCertificate:
    """A float certificate (``realfp-lpf-cert 1``): binary64 duals ``y`` and a rigorous decimal
    ``bound`` (an upper bound of ``c·x`` for ``sense="le"``, a lower bound for ``"ge"``, the
    negative Farkas value for ``"inf"``)."""
    sense: str
    text: str
    y: List[float]
    bound: Fraction
    seconds: float = 0.0
    stderr: str = ""


@dataclass
class LPPointCertificate:
    """A point certificate (``realfp-lpp-cert 1``), exact rationals: the point ``x``, the ray
    ``d`` (``unb`` / ``unb-min``), and for ``encl`` binary64 duals ``y`` with the upper
    ``bound``; ``value`` is ``c·x`` (``opt`` / ``encl``)."""
    sense: str
    text: str
    x: List[Fraction]
    d: Optional[List[Fraction]] = None
    y: Optional[List[float]] = None
    bound: Optional[Fraction] = None
    value: Optional[Fraction] = None
    seconds: float = 0.0
    stderr: str = ""


@dataclass
class Check:
    """Outcome of a Python-side re-check (a pre-check, never a proof)."""
    ok: bool
    bound: Optional[float]
    reason: str = ""

    def __bool__(self) -> bool:
        return self.ok


class LP:
    """``max c·x`` (or bound ``c·x`` below) over a box ``lo ≤ x ≤ hi`` and the rows
    ``A_ub x ≤ b_ub``, ``A_eq x = b_eq`` (the data format ``realfp-lp-data 1``).

    Args:
        c: objective (length ``n``; dense, or ``{j: a}``, or ``[(j, a), ...]``).
        A_ub, b_ub, A_eq, b_eq: constraints as in ``scipy.optimize.linprog`` (dense arrays, lists,
            scipy sparse matrices, or rows given as dicts / lists of ``(j, a)``).
        bounds: ``(lo, hi)`` for every variable, or a list of such pairs.  ``None`` (or
            ``±inf``) is a missing bound: ``(0, None)`` is ``x ≥ 0``, ``(None, None)`` a free
            variable.  Dual certificates then need the reduced cost of such a variable to have a
            rigorous sign (exactly ``0`` for a free one); see ``docs/LP.md``.
        n: number of variables (default: ``len(c)``).
        limit_denominator: round float data to rationals with this denominator limit
            (default: use each float's exact binary value).
    Rows are stored as given: all ``A_ub`` rows first, then the ``A_eq`` rows (the order of the
    certificate's ``y``).  Use :meth:`sense` names ``"le"`` (upper bound of ``c·x``), ``"ge"``
    (lower bound) and ``"inf"`` (the LP is infeasible).
    """

    def __init__(self, c, A_ub=None, b_ub=None, A_eq=None, b_eq=None, bounds=(0, 1),
                 n: Optional[int] = None, limit_denominator: Optional[int] = None):
        ld = limit_denominator
        if isinstance(c, dict) or (len(c) and isinstance(c[0], (tuple, list))):
            n = n if n is not None else (max((j for j, _ in (c.items() if isinstance(c, dict) else c)),
                                             default=-1) + 1)
            self.obj = _rows([c], n, ld)[0]
        else:
            n = len(c) if n is None else n
            self.obj = _rows([list(c)], n, ld)[0]
        self.n = n
        ub = _rows(A_ub, n, ld)
        eq = _rows(A_eq, n, ld)
        bu = [_num(v, ld) for v in (b_ub if b_ub is not None else [])]
        be = [_num(v, ld) for v in (b_eq if b_eq is not None else [])]
        if len(ub) != len(bu) or len(eq) != len(be):
            raise ValueError("A_ub / b_ub (or A_eq / b_eq) have different numbers of rows")
        self.rows: List[Tuple[bool, Entries, Fraction]] = (
            [(False, r, b) for r, b in zip(ub, bu)] + [(True, r, b) for r, b in zip(eq, be)])
        if hasattr(bounds, "tolist"):
            bounds = bounds.tolist()
        if len(bounds) == 2 and not isinstance(bounds[0], (tuple, list)):
            bounds = [tuple(bounds)] * n
        if len(bounds) != n:
            raise ValueError(f"bounds: need a (lo, hi) pair or {n} pairs")
        self.lo, self.hi = [], []
        for lo, hi in bounds:
            self.lo.append(None if _infinite(lo, -1) else _num(lo, ld))
            self.hi.append(None if _infinite(hi, 1) else _num(hi, ld))
        for _, r, _ in self.rows:
            for j, _ in r:
                if not 0 <= j < n:
                    raise ValueError(f"column index {j} out of range 0..{n - 1}")

    @classmethod
    def from_text(cls, text: str) -> "LP":
        """From ``realfp-lp-data 1`` text (the format of :meth:`to_text`)."""
        d = load_tool("lp").parse_data(text)
        lp = cls.__new__(cls)
        lp.n = d.n
        lp.obj = sorted(d.obj)
        lp.rows = [(bool(e), sorted(r), b) for e, r, b in d.rows]
        lp.lo, lp.hi = list(d.lo), list(d.hi)
        return lp

    @classmethod
    def from_file(cls, path) -> "LP":
        from pathlib import Path
        return cls.from_text(Path(path).read_text(encoding="utf-8"))

    # ---- data ---------------------------------------------------------------------------
    @property
    def m(self) -> int:
        return len(self.rows)

    @property
    def nnz(self) -> int:
        return len(self.obj) + sum(len(r) for _, r, _ in self.rows)

    def to_text(self) -> str:
        """The problem in ``realfp-lp-data 1`` format (what ``RealFP.LP.F.parse`` reads)."""
        out = ["realfp-lp-data 1", f"vars {self.n}"]
        for j in range(self.n):
            lo = "-inf" if self.lo[j] is None else _fmt(self.lo[j])
            hi = "inf" if self.hi[j] is None else _fmt(self.hi[j])
            out.append(f"box {j} {lo} {hi}")
        for e, r, b in self.rows:
            out.append(f"row {'eq' if e else 'le'} {_fmt(b)} " + " ".join(f"{j}:{_fmt(a)}" for j, a in r))
        out.append("obj " + " ".join(f"{j}:{_fmt(a)}" for j, a in self.obj))
        return "\n".join(out) + "\n"

    def write(self, path) -> str:
        """Write the data file (for ``include_str`` / the tool); returns the path."""
        from pathlib import Path
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(self.to_text(), encoding="utf-8", newline="\n")
        return str(p)

    # ---- search and re-check ---------------------------------------------------------
    def certificate(self, sense: str = "le", solver: str = "auto",
                    project: Optional[Project] = None, timeout: Optional[float] = 600):
        """Find a certificate (untrusted).

        ``sense``: ``"le"`` / ``"ge"`` / ``"inf"`` give an :class:`LPCertificate` (binary64
        duals); ``"feas"`` (a feasible point), ``"opt"`` (an optimal point), ``"encl"`` (optimal
        point plus duals: the optimum lies in ``[value, bound]``), ``"unb"`` / ``"unb-min"``
        (a point and a ray: unbounded above / below) give an :class:`LPPointCertificate` with
        exact rationals.  ``solver``: ``"auto"`` (exact simplex for small problems, HiGHS when
        scipy is installed, else the built-in simplex), ``"highs"``, ``"simplex"`` or ``"exact"``
        (point senses).  Raises :class:`~realfp.RealfpError` when there is none.  The search runs
        in this process (same result as the ``realfp-lp`` command line); it runs in a subprocess,
        where ``timeout`` is enforced, when ``$REALFP_LP`` names an executable or
        ``$REALFP_LP_PYTHON`` another interpreter."""
        _check_sense(sense)
        import time
        t0 = time.time()
        if _in_process("lp", project):
            return self._certificate_here(sense, solver, project, t0)
        rc, out, err = run_tool("lp", ["--sense", sense, "--solver", solver], self.to_text(), project, timeout)
        if rc != 0:
            raise RealfpError("no LP certificate: " + tool_error("lp", err))
        tool = load_tool("lp", project)
        if sense in POINT_SENSES:
            c = tool.parse_lpp_cert(out)
            return LPPointCertificate(sense, out, c["x"], c["d"], c["y"], c["bound"], c["value"],
                                      time.time() - t0, err)
        s, bound, y = tool.parse_lpf_cert(out)
        return LPCertificate(sense, out, y, Fraction(bound), time.time() - t0, err)

    def _data_here(self, tool):
        """This LP as the tool's ``LPData`` (no text round trip)."""
        d = tool.LPData(self.n)
        d.obj = list(self.obj)
        d.rows = [(e, list(r), b) for e, r, b in self.rows]
        d.lo, d.hi = list(self.lo), list(self.hi)
        return d

    def _certificate_here(self, sense, solver, project, t0):
        """What the ``realfp-lp`` command line does for float data (:func:`main_float` /
        :func:`main_point` of ``lp/realfp_lp.py``), run in this process: same certificate text,
        same messages."""
        import time
        tool = load_tool("lp", project)
        d = self._data_here(tool)

        def fail(msg):
            raise RealfpError("no LP certificate: " + tool_error("lp", "realfp-lp: " + msg))

        if sense in POINT_SENSES:
            try:
                x, ray, val = tool.point_certificate(d, sense, solver)
                y = bound = None
                if sense == "encl":
                    _, y, bound = tool.float_certificate(
                        d, "le", "highs" if solver == "highs" else
                        "auto" if solver != "simplex" else "simplex")
            except (tool.NoCertificate, tool.SimplexFail) as e:
                fail(f"no certificate: {e}")
            except SystemExit as e:
                fail(str(e.code) if isinstance(e.code, str) else "error")
            msg = {"feas": "feasible point", "opt": f"optimal point, objective {tool.fmt(val)}",
                   "encl": f"optimum in [{tool.fmt(val)}, {tool.fmt(bound) if bound is not None else '?'}]",
                   "unb": "unbounded above (point and ray)", "unb-min": "unbounded below (point and ray)"}
            out = tool.lpp_cert_text(sense, x, ray, val if sense in ("opt", "encl") else None, y, bound)
            c = tool.parse_lpp_cert(out)
            return LPPointCertificate(sense, out, c["x"], c["d"], c["y"], c["bound"], c["value"],
                                      time.time() - t0, f"realfp-lp: {msg[sense]}\n")
        try:
            status, y, bound = tool.float_certificate(d, sense, solver)
        except (tool.NoCertificate, tool.SimplexFail) as e:
            fail(f"no certificate: {e}")
        except SystemExit as e:
            fail(str(e.code) if isinstance(e.code, str) else "error")
        if status == "infeasible" and sense != "inf":
            fail("the LP is infeasible; use --sense inf")
        rel = "<=" if sense == "le" else ">="
        msg = "infeasible" if status == "infeasible" else f"objective {rel} {tool.fmt(bound)} (~{float(bound):.12g})"
        out = tool.lpf_cert_text(sense, y, bound)
        s_, b_, y_ = tool.parse_lpf_cert(out)
        return LPCertificate(sense, out, y_, Fraction(b_), time.time() - t0, f"realfp-lp: {msg}\n")

    def solve_float(self, sense: str = "max", solver: str = "auto",
                    project: Optional[Project] = None) -> "LPSolution":
        """Solve this LP in floating point, in this process (:func:`lp_solve`): an
        :class:`LPSolution` with the primal point and the duals.  Not a certificate.  The stored
        data are exact rationals; they are converted to floats here."""
        nub = sum(1 for e, _, _ in self.rows if not e)
        ub = [[(j, float(a)) for j, a in r] for e, r, _ in self.rows if not e]
        eq = [[(j, float(a)) for j, a in r] for e, r, _ in self.rows if e]
        bu = [float(b) for e, _, b in self.rows if not e]
        be = [float(b) for e, _, b in self.rows if e]
        c = [0.0] * self.n
        for j, a in self.obj:
            c[j] += float(a)
        bounds = [(None if l is None else float(l), None if h is None else float(h))
                  for l, h in zip(self.lo, self.hi)]
        del nub
        return lp_solve(c, ub, bu, eq, be, bounds, sense=sense, solver=solver, n=self.n,
                        project=project)

    def verify(self, cert, bound=None, sense: Optional[str] = None,
               project: Optional[Project] = None) -> Check:
        """Re-check ``cert`` here.  Dual certificates: outward-rounded float arithmetic (the
        tool's ``ns_bound``: each operation widened by one ulp, so Lean's directed-rounding
        bound is at least as good), including the sign condition for infinite bounds.  Point
        certificates: exact rational arithmetic, the same tests as Lean's ``checkFeas`` /
        ``checkUnb``.  A pre-check; Lean is the judge.  ``bound``: the claim to test (default:
        the certificate's)."""
        tool = load_tool("lp", project)
        d = tool.parse_data(self.to_text())
        text = cert.text if isinstance(cert, (LPCertificate, LPPointCertificate)) else cert
        sense = sense or (cert.sense if isinstance(cert, (LPCertificate, LPPointCertificate))
                          else _sense_of(text))
        if sense in POINT_SENSES:
            ok, why = tool.verify_point(d, text, sense)
            if ok and sense == "opt" and bound is not None:
                v = tool.lin_q(d.obj, tool.parse_lpp_cert(text)["x"])
                if v < _num(bound):
                    ok, why = False, f"the point's objective {v} is below {bound}"
            return Check(bool(ok), None, why)
        want = None if bound is None else _num(bound)
        ok, b, why = tool.verify_float(d, text, sense, want)
        return Check(bool(ok), b, why)

    # ---- Lean ---------------------------------------------------------------------------
    def statement(self, sense: str, bound=None, name: str = "D", lower=None) -> str:
        """The Lean proposition (``D`` the name of the ``RatLP``).  ``opt``: ``bound`` is the
        value reached; ``encl``: ``lower`` and ``bound`` are the ends of the enclosure."""
        _check_sense(sense)
        if sense == "inf":
            return f"¬ ∃ x, {name}.inBox x ∧ {name}.feasible x"
        if sense == "feas":
            return f"∃ x, {name}.inBox x ∧ {name}.feasible x"
        if sense == "unb":
            return f"∀ M : ℝ, ∃ x, {name}.inBox x ∧ {name}.feasible x ∧ M < {name}.objVal x"
        if sense == "unb-min":
            return f"∀ M : ℝ, ∃ x, {name}.inBox x ∧ {name}.feasible x ∧ {name}.objVal x < M"
        v = f"({rat(bound)} : ℝ)"
        if sense == "opt":
            return f"∃ x, {name}.inBox x ∧ {name}.feasible x ∧ {v} ≤ {name}.objVal x"
        if sense == "encl":
            return f"{name}.optVal ∈ Set.Icc ({rat(lower)} : ℝ) {v}"
        rel = f"{name}.objVal x ≤ {v}" if sense == "le" else f"{v} ≤ {name}.objVal x"
        return f"∀ x, {name}.inBox x → {name}.feasible x → {rel}"

    def lean(self, cert: Union[LPCertificate, str, None] = None, name: str = "lp1", sense: Optional[str] = None,
             bound=None, data: str = "inline", data_file: Optional[str] = None,
             project: Optional[Project] = None) -> str:
        """A complete Lean file: the data, the theorem and ``realfp_lp (cert := …)``.

        ``cert``: an :class:`LPCertificate` (found by :meth:`certificate` when ``None``) or its
        text.  ``bound``: the claimed bound (default: the certificate's decimal).  ``data``:
        ``"inline"`` (the data text inside the file) or ``"file"`` (``include_str data_file``;
        write the file with :meth:`write`)."""
        if cert is None:
            cert = self.certificate(sense or "le", project=project)
        text = cert.text if isinstance(cert, (LPCertificate, LPPointCertificate)) else cert
        sense = sense or (cert.sense if isinstance(cert, (LPCertificate, LPPointCertificate))
                          else _sense_of(text))
        lower = None
        if sense in ("opt", "encl"):
            c = cert if isinstance(cert, LPPointCertificate) else None
            val = c.value if c else _value_of(text)
            if sense == "opt":
                bound = val if bound is None else bound
            else:
                lower = val
                if bound is None:
                    bound = c.bound if c else _bound_of(text)
        elif bound is None and sense not in ("inf",) + tuple(POINT_SENSES):
            bound = cert.bound if isinstance(cert, LPCertificate) else _bound_of(text)
        ns = ident(name)
        src = (f"import RealFPMathlib\n\nopen RealFP.LP.F\n\nnamespace RealfpGen.{ns}\n\n"
               f"def D : RatLP := parse {_data_expr(self.to_text(), data, data_file)}\n\n"
               f"theorem claim : {self.statement(sense, bound, lower=lower)} := by\n"
               f"  realfp_lp (cert := {lean_string(text)})\n\nend RealfpGen.{ns}\n")
        return src

    def prove(self, cert: Union[LPCertificate, str, None] = None, name: str = "lp1",
              sense: Optional[str] = None, bound=None, project: Optional[Project] = None,
              timeout: Optional[float] = None, precheck: bool = True) -> Result:
        """Ask Lean to prove the bound (``native_decide``: ``Result.trust == "native"``).
        ``precheck``: refuse early when :meth:`verify` rejects the certificate."""
        proj = project or default_project()
        need_mathlib(proj)
        if cert is None:
            cert = self.certificate(sense or "le", project=proj)
        c = cert if isinstance(cert, (LPCertificate, LPPointCertificate)) else None
        sense = sense or (c.sense if c else _sense_of(cert))
        if precheck:
            chk = self.verify(cert, bound=bound if bound is not None else None, sense=sense, project=proj)
            if not chk.ok:
                r = Result(proved=False, reason="Python re-check of the certificate failed: " + chk.reason)
                r.extra["certificate"] = c.text if c else cert
                return r
        src = self.lean(cert, name, sense, bound, project=proj)
        ns = ident(name)
        f = LeanFile(name=f"Lp_{ns}", source=src, declarations=[f"RealfpGen.{ns}.claim"], native=True,
                     statement=f"LP ({self.n} variables, {self.m} rows) bound, sense {sense}")
        r = f.prove(proj, timeout)
        r.statement = f.statement
        r.extra["certificate"] = c.text if c else cert
        r.extra["lean"] = src
        return r


# ---------------------------------------------------------------------------------------------

POINT_SENSES = ["feas", "opt", "encl", "unb", "unb-min"]


def _check_sense(sense: str) -> None:
    if sense not in ["le", "ge", "inf"] + POINT_SENSES:
        raise ValueError("sense must be 'le', 'ge', 'inf', 'feas', 'opt', 'encl', 'unb' or 'unb-min'")


def _infinite(v, sign: int) -> bool:
    """`v` is a missing bound: None, or the infinity on its side (the wrong one is an error)."""
    if v is None:
        return True
    try:
        f = float(v)
    except (TypeError, ValueError):
        return False
    if f != f:
        raise ValueError("NaN bound")
    if f in (float("inf"), float("-inf")):
        if (f > 0) != (sign > 0):
            raise ValueError("a lower bound of +inf or an upper bound of -inf")
        return True
    return False


def _value_of(text: str) -> Fraction:
    for l in text.splitlines():
        w = l.split()
        if len(w) == 2 and w[0] == "value":
            return Fraction(w[1])
    raise ValueError("the point certificate has no `value` line: pass bound=")


def _sense_of(text: str) -> str:
    for l in text.splitlines():
        w = l.split()
        if len(w) == 2 and w[0] == "sense":
            return w[1]
    return "le"


def _bound_of(text: str) -> Fraction:
    for l in text.splitlines():
        w = l.split()
        if len(w) == 2 and w[0] == "bound":
            return Fraction(w[1])
    raise ValueError("the certificate has no `bound` line: pass bound=")


def _data_expr(text: str, mode: str, path: Optional[str]) -> str:
    if mode == "file":
        return f"(include_str {lean_string(path or 'problem.lp')})"
    if mode != "inline":
        raise ValueError("data must be 'inline' or 'file'")
    return lean_string(text)


# ---------------------------------------------------------------------------------------------
# exact, hypothesis-style linear goals (realfp_lp with rational multipliers)

def prove_linear(goal: str, hyps: Sequence[str] = (), project: Optional[Project] = None,
                 name: str = "lp", timeout: Optional[float] = None,
                 tool_timeout: Optional[float] = 600) -> Result:
    """Prove a linear inequality from linear hypotheses over ``ℝ`` by exact LP duality
    (``decide +kernel``, standard axioms), e.g. ``prove_linear("3*x + 5*y <= 36",
    ["x <= 4", "2*y <= 12", "3*x + 2*y <= 18"])``.  The multipliers come from the exact simplex
    of ``lp/realfp_lp.py`` (stdlib only); products such as ``x*y`` are atoms."""
    from .sos import _theorem, _variables
    from pathlib import Path
    import tempfile
    proj = project or default_project()
    need_mathlib(proj)
    variables = _variables(goal, hyps)
    ns = ident(name)
    with tempfile.TemporaryDirectory(prefix="realfp_lp_") as td:
        prob = Path(td, "problem.txt")
        pstr = str(prob).replace("\\", "/")
        src1 = "import RealFPMathlib\n\n" + _theorem(goal, hyps, variables,
                                                      f"realfp_lp (problem := {lean_string(pstr)})")
        proj.check(src1, [], name=f"Lp_{ns}_problem", timeout=timeout)
        if not prob.is_file():
            raise RealfpError("Lean did not write the LP problem file (is the goal linear?)")
        rc, out, err = run_tool("lp", [], prob.read_text(encoding="utf-8"), proj, tool_timeout)
    if rc != 0:
        r = Result(proved=False, reason="the LP search tool found no certificate: " + tool_error("lp", err))
        r.extra["tool_stderr"] = err
        r.statement = goal
        return r
    cert_opt = f"(cert := {lean_string(out.strip() + chr(10))})"
    src2 = ("import RealFPMathlib\n\n" + f"namespace RealfpGen.{ns}\n\n" + _theorem(
        goal, hyps, variables, f"realfp_lp {cert_opt}") + f"\nend RealfpGen.{ns}\n")
    f = LeanFile(name=f"Lp_{ns}", source=src2, declarations=[f"RealfpGen.{ns}.claim"], native=False,
                 statement=goal + (f"  given {', '.join(hyps)}" if hyps else ""))
    r = f.prove(proj, timeout)
    r.statement = f.statement
    r.extra["certificate"] = out
    return r


# ---------------------------------------------------------------------------------------------
# in-process float solve (no certificate, no exact arithmetic): for search loops such as
# branch-and-bound, which solve many LPs and only certify some of them.

@dataclass
class LPSolution:
    """Result of :func:`lp_solve`.

    Attributes:
        status: `"optimal"`, `"infeasible"`, `"unbounded"` or `"error"` (solver failure;
            `message` says why).
        value: the optimal value of the objective `c·x` in the requested sense (`None` unless
            optimal).
        x: the optimal point as a list of floats (`None` unless optimal).
        y_ub: multipliers of the rows `A_ub x <= b_ub` (`None` unless optimal).
        y_eq: multipliers of the rows `A_eq x = b_eq` (`None` unless optimal).
        solver: `"highs"` or `"simplex"`, the solver that ran.
        sense: `"min"` or `"max"`, as requested.
        message: the solver's message (`""` when optimal).

    Dual signs: `y_ub` and `y_eq` are the *Neumaier–Shcherbina multipliers* of the solved
    LP, the convention of :meth:`LP.certificate` (`y_ub >= 0`): for `sense="max"` they
    certify an upper bound of `c·x` (as `certificate("le")`), for `sense="min"` a lower
    bound (as `certificate("ge")`).  They are the negatives of the marginals that
    `scipy.optimize.linprog` reports for the minimization it solves (`linprog` minimizes, so
    for `sense="max"` that is `-c`): `y_ub = -res.ineqlin.marginals` and
    `y_eq = -res.eqlin.marginals` of that call.
    """
    status: str
    value: Optional[float] = None
    x: Optional[List[float]] = None
    y_ub: Optional[List[float]] = None
    y_eq: Optional[List[float]] = None
    solver: str = ""
    sense: str = "min"
    message: str = ""

    @property
    def success(self) -> bool:
        return self.status == "optimal"


def _frows(A, n: int) -> List[List[Tuple[int, float]]]:
    """Sparse float rows from a scipy sparse matrix, a dense array / list of lists, a list of
    `{j: a}` dicts or a list of `[(j, a), ...]`; no exact conversion."""
    if A is None:
        return []
    if hasattr(A, "tocoo"):
        coo = A.tocoo()
        rows: List[Dict[int, float]] = [dict() for _ in range(coo.shape[0])]
        for i, j, v in zip(coo.row, coo.col, coo.data):
            i, j = int(i), int(j)
            rows[i][j] = rows[i].get(j, 0.0) + float(v)
        out = [sorted(r.items()) for r in rows]
    else:
        if hasattr(A, "tolist"):
            A = A.tolist()
        out = []
        for r in A:
            if isinstance(r, dict):
                acc: Dict[int, float] = {}
                for j, a in r.items():
                    acc[int(j)] = acc.get(int(j), 0.0) + float(a)
                out.append(sorted(acc.items()))
            else:
                r = list(r)
                if r and isinstance(r[0], (tuple, list)):
                    acc = {}
                    for j, a in r:
                        acc[int(j)] = acc.get(int(j), 0.0) + float(a)
                    out.append(sorted(acc.items()))
                else:
                    out.append([(j, float(a)) for j, a in enumerate(r) if float(a) != 0.0])
    for r in out:
        for j, _ in r:
            if not 0 <= j < n:
                raise ValueError(f"column index {j} out of range 0..{n - 1}")
    return out


def _fast_matrix(A):
    """A scipy sparse matrix or a 2-D numpy array, which HiGHS can take as is (``None`` for
    other inputs, or when numpy / scipy is missing)."""
    if A is None:
        return None
    try:
        import numpy as np
        import scipy.sparse as sp
    except ImportError:
        return None
    if sp.issparse(A):
        return A.tocsr()
    if isinstance(A, np.ndarray) and A.ndim == 2:
        return A
    return None


def _fvec(b, m: int, name: str) -> List[float]:
    if b is None:
        if m:
            raise ValueError(f"{name} is missing")
        return []
    if hasattr(b, "tolist"):
        b = b.tolist()
    if isinstance(b, (int, float)):
        b = [b]
    v = [float(t) for t in b]
    if len(v) != m:
        raise ValueError(f"{name} has {len(v)} entries for {m} rows")
    return v


def _fb(v, sign: int) -> Optional[float]:
    if type(v) is float:                      # fast path (same rules as _infinite)
        if v != v:
            raise ValueError("NaN bound")
        if v == float("inf") or v == float("-inf"):
            if (v > 0) != (sign > 0):
                raise ValueError("a lower bound of +inf or an upper bound of -inf")
            return None
        return v
    if v is None:
        return None
    return None if _infinite(v, sign) else float(v)


def _fbounds(bounds, n: int):
    if hasattr(bounds, "tolist"):
        bounds = bounds.tolist()
    if bounds is None:
        bounds = (0, None)
    if len(bounds) == 2 and not isinstance(bounds[0], (tuple, list)):
        bounds = [tuple(bounds)] * n
    if len(bounds) != n:
        raise ValueError(f"bounds: need a (lo, hi) pair or {n} pairs")
    pairs = [(_fb(lo, -1), _fb(hi, 1)) for lo, hi in bounds]
    return [p[0] for p in pairs], [p[1] for p in pairs]


def _objective(c, n: Optional[int]):
    if isinstance(c, dict) or (len(c) and isinstance(c[0], (tuple, list))):
        items = c.items() if isinstance(c, dict) else c
        items = [(int(j), float(a)) for j, a in items]
        n = n if n is not None else max((j for j, _ in items), default=-1) + 1
        v = [0.0] * n
        for j, a in items:
            if not 0 <= j < n:
                raise ValueError(f"column index {j} out of range 0..{n - 1}")
            v[j] += a
        return v, n
    if hasattr(c, "tolist"):
        c = c.tolist()
    v = [float(t) for t in c]
    return v, (len(v) if n is None else n)


def lp_solve(c, A_ub=None, b_ub=None, A_eq=None, b_eq=None, bounds=(0, None),
             sense: str = "min", solver: str = "auto", n: Optional[int] = None,
             project: Optional[Project] = None) -> LPSolution:
    """Solve `min c·x` (`sense="min"`, the default as in `scipy.optimize.linprog`) or
    `max c·x` (`sense="max"`) over `A_ub x <= b_ub`, `A_eq x = b_eq` and the box
    `bounds`, in this process, in floating point.

    Meant for search loops (branch-and-bound, case splits) that solve many LPs: no `Fraction`
    conversion, no text format and no subprocess.  Nothing is certified; certify a result with
    :meth:`LP.certificate` / :meth:`LP.verify` (the duals use the same sign convention, see
    :class:`LPSolution`).

    Args:
        c: objective, length `n` (dense), or `{j: a}` / `[(j, a), ...]`.
        A_ub, A_eq: dense arrays / lists of lists, scipy sparse matrices, or lists of rows given
            as dicts `{j: a}` or lists of `(j, a)`.
        bounds: `(lo, hi)` for all variables or one pair per variable; `None` or `±inf`
            means unbounded on that side.  Default `(0, None)` (`x >= 0`, as in scipy).
        sense: `"min"` or `"max"`.
        solver: `"auto"` (HiGHS through scipy when scipy is installed, else the built-in
            bounded simplex of `lp/realfp_lp.py`), `"highs"` or `"simplex"`.

    Returns an :class:`LPSolution`.  The built-in simplex is a dense pure-Python tableau (slow
    for large LPs) and replaces missing bounds by a large finite box, so it cannot report
    `"unbounded"` for a variable without a bound on that side.
    """
    if sense not in ("min", "max"):
        raise ValueError("sense must be 'min' or 'max'")
    if solver not in ("auto", "highs", "simplex"):
        raise ValueError("solver must be 'auto', 'highs' or 'simplex'")
    cf, n = _objective(c, n)
    if len(cf) != n:
        raise ValueError(f"c has {len(cf)} entries, n = {n}")
    fub, feq = _fast_matrix(A_ub), _fast_matrix(A_eq)
    ub = None if fub is not None else _frows(A_ub, n)
    eq = None if feq is not None else _frows(A_eq, n)
    mub = fub.shape[0] if fub is not None else len(ub)
    meq = feq.shape[0] if feq is not None else len(eq)
    for M in (fub, feq):
        if M is not None and M.shape[1] > n:
            raise ValueError(f"a constraint matrix has {M.shape[1]} columns, n = {n}")
    bu = _fvec(b_ub, mub, "b_ub")
    be = _fvec(b_eq, meq, "b_eq")
    lo, hi = _fbounds(bounds, n)
    for j in range(n):
        if lo[j] is not None and hi[j] is not None and lo[j] > hi[j]:
            return LPSolution("infeasible", solver="", sense=sense, message="a bound has lo > hi")

    if solver in ("auto", "highs"):
        np = None
        try:
            import numpy as np
            from scipy.optimize import linprog
            from scipy.sparse import csr_matrix
        except ImportError:
            np = None
            if solver == "highs":
                raise RealfpError("lp_solve(solver='highs') needs scipy") from None
        if np is not None:
            def mat(rows):
                rr, cc, vv = [], [], []
                for i, r in enumerate(rows):
                    for j, a in r:
                        rr.append(i); cc.append(j); vv.append(a)
                return csr_matrix((vv, (rr, cc)), shape=(len(rows), n))

            def pad(M):
                if M is not None and M.shape[1] < n:      # trailing zero columns
                    M = csr_matrix(M)
                    M.resize((M.shape[0], n))
                return M
            sgn = 1.0 if sense == "min" else -1.0
            Aub = pad(fub) if fub is not None else (mat(ub) if ub else None)
            Aeq = pad(feq) if feq is not None else (mat(eq) if eq else None)
            res = linprog(np.array([sgn * t for t in cf]),
                          A_ub=Aub if mub else None, b_ub=np.array(bu) if mub else None,
                          A_eq=Aeq if meq else None, b_eq=np.array(be) if meq else None,
                          bounds=list(zip(lo, hi)), method="highs")
            if res.status == 0:
                return LPSolution("optimal", sgn * float(res.fun), [float(t) for t in res.x],
                                  [-float(t) for t in res.ineqlin.marginals] if mub else [],
                                  [-float(t) for t in res.eqlin.marginals] if meq else [],
                                  "highs", sense, str(res.message))
            st = {2: "infeasible", 3: "unbounded"}.get(int(res.status), "error")
            return LPSolution(st, solver="highs", sense=sense, message=str(res.message))

    if ub is None:
        ub = _frows(fub, n)
    if eq is None:
        eq = _frows(feq, n)
    t = load_tool("lp", project)
    d = t.LPData(n)
    # floats throughout when every bound is finite; the tool's boxed() fallback for missing
    # bounds mixes them with a Fraction, so use Fractions of the exact float values then
    if any(v is None for v in lo + hi):
        d.lo = [None if v is None else Fraction(v) for v in lo]
        d.hi = [None if v is None else Fraction(v) for v in hi]
        conv = Fraction
    else:
        d.lo, d.hi = list(lo), list(hi)
        conv = float
    d.rows = [(False, [(j, conv(a)) for j, a in r], conv(b)) for r, b in zip(ub, bu)] + \
             [(True, [(j, conv(a)) for j, a in r], conv(b)) for r, b in zip(eq, be)]
    obj = [(j, conv(a if sense == "max" else -a)) for j, a in enumerate(cf) if a]
    try:
        status, y, x = t.bounded_simplex(d, obj, return_x=True)
    except t.SimplexFail as e:
        st = "unbounded" if "nbounded" in str(e) else "error"
        return LPSolution(st, solver="simplex", sense=sense, message=str(e))
    if status != "optimal":
        return LPSolution("infeasible", solver="simplex", sense=sense, message=str(status))
    y = [float(v) for v in y]
    val = sum(a * b for a, b in zip(cf, x))
    return LPSolution("optimal", val, [float(v) for v in x], y[:len(ub)], y[len(ub):],
                      "simplex", sense, "")


def _in_process(kind: str, project: Optional[Project] = None) -> bool:
    """Whether the search tool can run in this interpreter with the same result as the
    subprocess: it is found as a ``.py`` file (not an executable named by ``$REALFP_LP``), and
    ``$REALFP_LP_PYTHON`` is unset or this interpreter (otherwise the subprocess keeps using the
    configured Python, its packages and its error messages)."""
    import os
    import sys
    from pathlib import Path
    env = os.environ.get("REALFP_LP")
    if env and Path(env).suffix != ".py" and Path(env).exists():
        return False
    py = os.environ.get("REALFP_LP_PYTHON")
    if py and os.path.realpath(py) != os.path.realpath(sys.executable):
        return False
    return _search.find_script(kind, project) is not None


# ---------------------------------------------------------------------------------------------
# in-process infeasibility API (no process start per LP): the functions of ``lp/realfp_lp.py``
# (docs/LP.md "Python API"). ``lp`` may be an :class:`LP`, the tool's ``LPData``, a path or the
# ``realfp-lp-data 1`` text (interval tokens ``[lo,hi]`` allowed).

def _tool(project: Optional[Project] = None):
    return load_tool("lp", project)


def read_data(src, project: Optional[Project] = None):
    """LP data (the tool's ``LPData``) from a path, an open file or the text."""
    if isinstance(src, LP):
        src = src.to_text()
    return _tool(project).read_data(src)


def read_data_many(src, project: Optional[Project] = None):
    """The LPs of a concatenation of ``realfp-lp-data 1`` blocks (Lean ``parseMany``)."""
    return _tool(project).read_data_many(src)


def _data(lp, project=None):
    t = _tool(project)
    return lp if isinstance(lp, t.LPData) else read_data(lp, project)


def farkas(lp, solver: str = "auto", project: Optional[Project] = None) -> List[float]:
    """A binary64 Farkas vector proving ``lp`` infeasible (as ``--sense inf``)."""
    t = _tool(project)
    try:
        return t.farkas(_data(lp, project), solver)
    except (t.NoCertificate, t.SimplexFail) as e:
        raise RealfpError(f"no infeasibility certificate: {e}") from None


def check_inf(lp, y, project: Optional[Project] = None) -> float:
    """The checked infeasibility bound of ``y`` (outward rounded; negative: Lean's ``checkInf``
    passes; ``inf`` for a wrong size or sign)."""
    return _tool(project).check_inf(_data(lp, project), y)


def clean_dual(lp, y, project: Optional[Project] = None) -> List[float]:
    """A caller's dual made a candidate: binary64, one per row, non-finite and wrong-sign entries 0."""
    return _tool(project).clean_dual(_data(lp, project), y)


def certify_inf(lp, y=None, solver: str = "auto", project: Optional[Project] = None,
                return_info: bool = False):
    """``(y, bound)``: the caller's dual (cleaned) if its bound is negative, else the tool's own.
    With ``return_info=True``: ``(y, bound, info)``, ``info`` a ``CertInfo`` whose ``path`` is ``"user"`` (your
    dual was accepted after ``clean_dual``), ``"farkas"`` (no dual given) or ``"farkas_fallback"`` (your dual
    did not give a negative bound; see ``user_bound``, ``cleaned``)."""
    t = _tool(project)
    try:
        return t.certify_inf(_data(lp, project), y, solver, return_info=return_info)
    except (t.NoCertificate, t.SimplexFail) as e:
        raise RealfpError(f"no infeasibility certificate: {e}") from None


def batch_inf(lps, duals=None, solver: str = "auto", project: Optional[Project] = None,
              return_info: bool = False):
    """``(ys, bounds)`` for a list of LPs (or a path to a concatenation); ``duals[i]`` optional.
    With ``return_info=True``: ``(ys, bounds, infos)``, one ``CertInfo`` per LP (``path_counts(infos)``)."""
    t = _tool(project)
    ds = read_data_many(lps, project) if isinstance(lps, str) else [_data(d, project) for d in lps]
    try:
        return t.batch_inf(ds, duals, solver, return_info=return_info)
    except (t.NoCertificate, t.SimplexFail) as e:
        raise RealfpError(str(e)) from None


def path_counts(infos, project: Optional[Project] = None) -> dict:
    """``{path: number of LPs}`` for the ``infos`` of ``batch_inf(..., return_info=True)``."""
    return _tool(project).path_counts(infos)


def write_cert(path, y, bound=None, project: Optional[Project] = None) -> str:
    """Write a ``realfp-lpf-cert 1`` infeasibility certificate."""
    return _tool(project).write_cert(path, y, bound)


def write_certs(path, ys, bounds=None, project: Optional[Project] = None) -> str:
    """Write concatenated certificates (for a batch theorem, Lean ``certsOf``)."""
    return _tool(project).write_certs(path, ys, bounds)


def read_certs(src, project: Optional[Project] = None) -> List[List[float]]:
    """The ``y`` vectors of (concatenated) certificates."""
    return _tool(project).read_certs(src)


def read_cert(src, project: Optional[Project] = None) -> List[float]:
    return _tool(project).read_cert(src)
