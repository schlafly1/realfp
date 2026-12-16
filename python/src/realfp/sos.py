"""Sum-of-squares certificates: Python searches (via realfp's ``sos/realfp_sos.py``: cvxpy/Clarabel
Gram-matrix SDP, exact rational rounding), Lean checks (``realfp_sos (cert := ...)`` with
``decide +kernel``).

Flow (two Lean runs, so the variable/constraint numbering is always the tactic's own):

1. a Lean file with ``realfp_sos (problem := "file")`` writes the problem file;
2. the search tool turns it into a text certificate (exact rationals);
3. a Lean file with the certificate inline is checked; ``Result.proved`` is that run.

With ``gram=True`` the tool writes a Gram-matrix certificate (``realfp-sos-gram 1``: basis and
rational Gram matrix per block); Lean still checks the coefficient identity exactly, and checks
``Q > 0`` by interval Cholesky, all under ``native_decide`` (``trust == "native"``).
``SOS.lower_bound`` finds (and proves) the best rational lower bound of a polynomial.

The certificate is also returned in ``Result.extra["certificate"]``; the search tool is
untrusted and its output only ever reaches Lean as text to be checked.
"""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import List, Optional, Sequence

from .emit import LeanFile, default_project, need_mathlib
from .expr import TranslationError, lean_var, translate_relation
from .lean import ident, lean_string
from .project import Project, RealfpError
from .result import Result


def find_sos_tool(project: Optional[Project] = None) -> List[str]:
    """Command prefix that runs the search tool: ``$REALFP_SOS`` (a program or ``.py`` file),
    ``realfp-sos`` on ``PATH``, or ``sos/realfp_sos.py`` of a realfp checkout (looked for around the
    project, in ``.lake/packages/realfp_core`` (or ``interval64``, the core name before the rename) and under ``$REALFP_REPO``).  The Python used is
    ``$REALFP_SOS_PYTHON`` or the current interpreter."""
    py = os.environ.get("REALFP_SOS_PYTHON") or sys.executable
    cands: List[Path] = []
    env = os.environ.get("REALFP_SOS")
    if env:
        p = Path(env)
        return [py, str(p)] if p.suffix == ".py" else [env]
    w = shutil.which("realfp-sos")
    if w:
        return [w]
    roots: List[Path] = []
    if os.environ.get("REALFP_REPO"):
        roots.append(Path(os.environ["REALFP_REPO"]))
    if project is not None:
        roots += [project.path, project.path.parent, project.path / ".lake" / "packages" / "realfp_core",
                  project.path / ".lake" / "packages" / "interval64",
                  project.path / ".lake" / "packages" / "realfp"]
    for r in roots:
        p = r / "sos" / "realfp_sos.py"
        if p.is_file():
            return [py, str(p)]
    raise RealfpError("SOS search tool not found: set $REALFP_SOS to realfp/sos/realfp_sos.py "
                      "(needs numpy scipy cvxpy clarabel; see docs/SOS.md)")


def _theorem(goal: str, hyps: Sequence[str], variables: List[str], tactic: str) -> str:
    binders = " ".join(f"({lean_var(v)} : ℝ)" for v in variables)
    hs = " ".join(f"(h{i} : {translate_relation(h, variables, polynomial=True)[0]})"
                  for i, h in enumerate(hyps))
    prop = translate_relation(goal, variables, polynomial=True)[0]
    return f"theorem claim {binders} {hs} : {prop} := by\n  {tactic}\n"


def _variables(goal: str, hyps: Sequence[str]) -> List[str]:
    seen: List[str] = []
    for r in [goal, *hyps]:
        _, vs, *_ = translate_relation(r, None, polynomial=True)
        for v in vs:
            if v not in seen:
                seen.append(v)
    return seen


def sos(goal: str, hyps: Sequence[str] = (), native: bool = False, args: str = "",
        project: Optional[Project] = None, name: str = "sos", timeout: Optional[float] = None,
        tool_timeout: Optional[float] = 600, gram: bool = False, _lower: bool = False) -> Result:
    """Prove a polynomial inequality over the reals with an SOS certificate.

    Args:
        goal: e.g. ``"2*x*y <= x**2 + y**2"`` (``<=``, ``<``, ``>=``, ``>``; polynomial only).
        hyps: polynomial hypotheses usable as constraints, e.g. ``["x >= 0", "1 - x**2 >= 0"]``.
        native: check with ``native_decide`` instead of ``decide +kernel`` (faster for big
            certificates; the result is then reported as ``trust == "native"``).
        args: extra options for the search tool (``"--mult 1 --products 3"``, see docs/SOS.md).
        gram: Gram-matrix certificate (float PSD check, ``native_decide``; see the module doc).

    If no certificate is found (or it does not check) ``Result.proved`` is False and the reason
    says which.
    """
    proj = project or default_project()
    need_mathlib(proj)
    variables = _variables(goal, hyps)
    ns = ident(name)
    tool = find_sos_tool(proj)
    with tempfile.TemporaryDirectory(prefix="realfp_sos_") as td:
        prob = Path(td, "problem.txt")
        cert = Path(td, "cert.txt")
        pstr = str(prob).replace("\\", "/")
        src1 = "import RealFPMathlib\n\n" + _theorem(goal, hyps, variables,
                                                      f'realfp_sos (problem := {lean_string(pstr)})')
        proj.check(src1, [], name=f"Sos_{ns}_problem", timeout=timeout)
        if not prob.is_file():
            raise RealfpError("Lean did not write the SOS problem file (is the goal polynomial and "
                              "well-formed?)")
        extra = (args.split() if args else []) + (["--gram"] if gram else []) + \
            (["--lower"] if _lower else [])
        cmd = tool + [str(prob), "-o", str(cert)] + extra
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=tool_timeout)
        if p.returncode != 0 or not cert.is_file():
            r = Result(proved=False, reason="the SOS search tool found no certificate: "
                       + (p.stderr.strip().splitlines() or ["(no message)"])[-1])
            r.extra["tool_stderr"] = p.stderr
            r.statement = goal
            return r
        text = cert.read_text(encoding="utf-8")
    lower = None
    for ln in text.splitlines():
        if ln.startswith("# lower "):
            lower = Fraction(ln.split()[2])
    if _lower:
        if lower is None:
            raise RealfpError("the SOS tool did not report a lower bound")
        goal = f"{_frac_str(lower)} <= {goal.split('<=', 1)[1].strip()}"
    if text.startswith("realfp-sos-gram"):
        native = True
    nat = " (native := true)" if native else ""
    cert_opt = f"(cert := {lean_string(text.strip() + chr(10))})"
    src2 = "import RealFPMathlib\n\n" + f"namespace RealfpGen.{ns}\n\n" + _theorem(
        goal, hyps, variables, f"realfp_sos {cert_opt}{nat}") + f"\nend RealfpGen.{ns}\n"
    f = LeanFile(name=f"Sos_{ns}", source=src2, declarations=[f"RealfpGen.{ns}.claim"], native=native,
                 statement=goal + (f"  given {', '.join(hyps)}" if hyps else ""))
    r = f.prove(proj, timeout)
    r.statement = f.statement
    r.extra["certificate"] = text
    if lower is not None:
        r.extra["lower"] = lower
    return r


def _frac_str(q: Fraction) -> str:
    return str(q.numerator) if q.denominator == 1 else f"({q.numerator})/{q.denominator}"


def lower_bound(expr: str, hyps: Sequence[str] = (), gram: bool = False, digits: int = 6,
                args: str = "", project: Optional[Project] = None, name: str = "sos_lower",
                timeout: Optional[float] = None, tool_timeout: Optional[float] = 600) -> Result:
    """Best rational lower bound ``g`` (``digits`` significant digits, rounded down) with
    ``g <= expr`` provable by an SOS certificate under the hypotheses (multiplier 1).
    ``Result.extra["lower"]`` is ``g`` (a ``Fraction``); ``Result.statement`` the proved claim."""
    a = (args + f" --digits {digits}").strip()
    return sos(f"0 <= {expr}", hyps, args=a, project=project, name=name, timeout=timeout,
               tool_timeout=tool_timeout, gram=gram, _lower=True)


class SOS:
    """A polynomial inequality to prove by a sum-of-squares certificate.

    >>> SOS("2*x*y <= x**2 + y**2").prove().proved            # doctest: +SKIP
    >>> SOS.lower_bound("x**4 - 3*x**2 + 1").extra["lower"]   # doctest: +SKIP
    Fraction(-125001, 100000)

    ``hyps`` are polynomial constraints (``"x >= 0"``, ``"1 - x**2 >= 0"``; boxes ``"x >= -1"``,
    ``"x <= 1"``); ``gram=True`` asks for a Gram-matrix certificate (float PSD check,
    ``native_decide``), else the exact ``L D L^T`` certificate (``decide +kernel`` unless
    ``native``).
    """

    def __init__(self, goal: str, hyps: Sequence[str] = (), gram: bool = False,
                 native: bool = False, args: str = "", name: str = "sos"):
        self.goal, self.hyps, self.gram, self.native = goal, list(hyps), gram, native
        self.args, self.name = args, name

    def prove(self, project: Optional[Project] = None, timeout: Optional[float] = None,
              tool_timeout: Optional[float] = 600) -> Result:
        return sos(self.goal, self.hyps, native=self.native, args=self.args, project=project,
                   name=self.name, timeout=timeout, tool_timeout=tool_timeout, gram=self.gram)

    @staticmethod
    def lower_bound(expr: str, hyps: Sequence[str] = (), **kw) -> Result:
        return lower_bound(expr, hyps, **kw)
