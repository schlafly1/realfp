import os
import shutil
import sys
from pathlib import Path

import pytest

# Test the source tree, unless REALFP_TEST_INSTALLED=1 (wheel tests: use the installed
# package, which carries the compiled realfp._iv64 extension).
if os.environ.get("REALFP_TEST_INSTALLED", "") in ("", "0"):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import realfp  # noqa: E402

REPO = Path(__file__).resolve().parents[2]


def _find_project():
    env = os.environ.get("REALFP_PROJECT")
    cands = [Path(env)] if env else []
    cands.append(REPO / "RealFPMathlib")
    for c in cands:
        if (c / "lakefile.lean").is_file() or (c / "lakefile.toml").is_file():
            # Mathlib must be fetched/built for a real run
            if (c / ".lake" / "packages" / "mathlib").is_dir():
                return c
    return None


@pytest.fixture(scope="session")
def project():
    """A realfp project with Mathlib available; Lean-dependent tests are skipped without one."""
    if realfp.find_lake() is None:
        pytest.skip("lake not found")
    p = _find_project()
    if p is None:
        pytest.skip("no realfp project with Mathlib (set REALFP_PROJECT)")
    proj = realfp.Project(p)
    if not proj.available():
        pytest.skip(f"lake not runnable: {proj.lake_version}")
    realfp.set_default_project(proj)
    return proj


def have(mod):
    try:
        __import__(mod)
        return True
    except Exception:
        return False


def sdp_search_ok():
    """True if the Python that `realfp.SDP.certificate` would use has numpy, cvxpy and clarabel."""
    import subprocess
    from realfp import _search
    try:
        return subprocess.run([_search.python_for("sdp"), "-c", "import numpy, cvxpy, clarabel"],
                              capture_output=True, timeout=120).returncode == 0
    except Exception:
        return False
