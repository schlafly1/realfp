"""Locating and running the untrusted search tools of a realfp checkout (``lp/realfp_lp.py``,
``sdp/realfp_sdp.py``).  The scripts stay the single source of the search and re-check code; this
module only finds them (like :func:`realfp.sos.find_sos_tool`), runs them in a subprocess with the
right Python (the one that has cvxpy / scipy may not be the current interpreter) and imports
them (standard-library parts only) for the Python-side re-check.

Environment (the same variables as the Lean tactics):

* ``REALFP_LP`` / ``REALFP_SDP``: the tool (a ``.py`` file or an executable);
* ``REALFP_LP_PYTHON`` / ``REALFP_SDP_PYTHON``: the Python that runs it (the SDP tool falls back
  to ``REALFP_SOS_PYTHON``, then the current interpreter);
* ``REALFP_REPO``: a realfp checkout to look in.
"""
from __future__ import annotations

import importlib.util
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from .project import Project, RealfpError

_SPEC = {
    "lp": dict(env="REALFP_LP", py=("REALFP_LP_PYTHON",), exe="realfp-lp", rel=("lp", "realfp_lp.py"),
               need="stdlib only; scipy optional (HiGHS)", extra="lp"),
    "milp": dict(env="REALFP_MILP", py=("REALFP_MILP_PYTHON", "REALFP_LP_PYTHON"), exe="realfp-milp",
                 rel=("milp", "realfp_milp.py"), need="stdlib only; scipy recommended (HiGHS)",
                 extra="lp"),
    "qp": dict(env="REALFP_QP", py=("REALFP_QP_PYTHON", "REALFP_SDP_PYTHON", "REALFP_SOS_PYTHON"),
               exe="realfp-qp", rel=("qp", "realfp_qp.py"), need="numpy, cvxpy and clarabel",
               extra="sdp"),
    "sdp": dict(env="REALFP_SDP", py=("REALFP_SDP_PYTHON", "REALFP_SOS_PYTHON"), exe="realfp-sdp",
                rel=("sdp", "realfp_sdp.py"), need="numpy, cvxpy and clarabel", extra="sdp"),
    # interval split trees with extra rows (docs/LP.md); used in process only (realfp.lptree)
    "ilptree": dict(env="REALFP_ILPTREE", py=("REALFP_LP_PYTHON",), exe="realfp-ilptree",
                    rel=("lp", "realfp_ilptree.py"), need="stdlib only; scipy optional (HiGHS)",
                    extra="lp"),
}
_modules: Dict[str, object] = {}
_DOC = {"milp": "Optimization", "qp": "Optimization", "ilptree": "LP"}


def python_for(kind: str) -> str:
    for v in _SPEC[kind]["py"]:
        if os.environ.get(v):
            return os.environ[v]
    return sys.executable


def find_script(kind: str, project: Optional[Project] = None) -> Optional[Path]:
    """The tool's ``.py`` file, or ``None`` (``$REALFP_<KIND>`` if it is a ``.py`` file, a checkout
    around the package, ``$REALFP_REPO`` or the project)."""
    s = _SPEC[kind]
    env = os.environ.get(s["env"])
    if env and Path(env).suffix == ".py" and Path(env).is_file():
        return Path(env)
    roots: List[Path] = []
    if os.environ.get("REALFP_REPO"):
        roots.append(Path(os.environ["REALFP_REPO"]))
    if project is not None:
        roots += [project.path, project.path.parent, project.path / ".lake" / "packages" / "realfp_core",
                  project.path / ".lake" / "packages" / "interval64",
                  project.path / ".lake" / "packages" / "realfp"]
    roots.append(Path(__file__).resolve().parents[3])        # python/src/realfp -> the checkout
    for r in roots:
        p = r.joinpath(*s["rel"])
        if p.is_file():
            return p
    return None


def tool_command(kind: str, project: Optional[Project] = None) -> List[str]:
    """Command prefix that runs the tool."""
    s = _SPEC[kind]
    env = os.environ.get(s["env"])
    if env and Path(env).suffix != ".py" and Path(env).exists():
        return [env]
    p = find_script(kind, project)
    if p is not None:
        return [python_for(kind), str(p)]
    w = shutil.which(s["exe"])
    if w:
        return [w]
    raise RealfpError(
        f"the realfp-{kind} search tool was not found: set ${s['env']} to {Path(*s['rel'])} of a "
        f"realfp checkout (or set $REALFP_REPO), and ${s['py'][0]} to the Python 3 that runs it "
        f"({s['need']}); see docs/{_DOC.get(kind, kind.upper())}.md")


def run_tool(kind: str, args: List[str], text: Optional[str] = None,
             project: Optional[Project] = None, timeout: Optional[float] = 600
             ) -> Tuple[int, str, str]:
    """Run the tool; ``text`` goes to a temporary problem file given as the first argument.
    Returns ``(returncode, stdout, stderr)``."""
    import tempfile
    cmd = tool_command(kind, project)
    try:
        with tempfile.TemporaryDirectory(prefix=f"realfp_{kind}_") as td:
            argv = list(args)
            if text is not None:
                f = Path(td, "problem.txt")
                f.write_text(text, encoding="utf-8")
                argv = [str(f)] + argv
            p = subprocess.run(cmd + argv, capture_output=True, text=True, timeout=timeout)
    except OSError as e:
        raise RealfpError(f"could not run {cmd[0]!r} ({e}); set ${_SPEC[kind]['py'][0]} to a "
                          "Python 3 that can run the tool") from None
    return p.returncode, p.stdout, p.stderr


def tool_error(kind: str, stderr: str) -> str:
    """One readable line from a failed run (with an install hint for a missing module)."""
    lines = [l for l in stderr.strip().splitlines() if l.strip()] or ["(no message)"]
    msg = lines[-1]
    for pre in (f"realfp-{kind}: ",):
        if msg.startswith(pre):
            msg = msg[len(pre):]
    if "No module named" in stderr:
        s = _SPEC[kind]
        msg += (f" -- install it (pip install \"realfp[{s['extra']}]\") or set ${s['py'][0]} to a "
                "Python that has it")
    return msg


def load_tool(kind: str, project: Optional[Project] = None):
    """The tool as an imported module (for its parsers and re-check functions)."""
    if kind in _modules:
        return _modules[kind]
    p = find_script(kind, project)
    if p is None:
        raise RealfpError(f"the realfp-{kind} tool was not found (set ${_SPEC[kind]['env']} or "
                          "$REALFP_REPO to a realfp checkout)")
    spec = importlib.util.spec_from_file_location(f"_realfp_{kind}_tool", p)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    try:
        spec.loader.exec_module(mod)  # type: ignore[union-attr]
    except SystemExit as e:
        sys.modules.pop(spec.name, None)
        raise RealfpError(str(e)) from None
    _modules[kind] = mod
    return mod
