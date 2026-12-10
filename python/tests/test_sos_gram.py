"""Gram-matrix SOS certificates and lower bounds (``realfp.SOS``, ``docs/SOS.md``)."""
import subprocess
import sys
from fractions import Fraction

import pytest

import realfp
from realfp import sos as S

from conftest import REPO, have

TOOL = REPO / "sos" / "realfp_sos.py"
HAVE = have("cvxpy") and have("clarabel") and TOOL.is_file()
pytestmark = pytest.mark.skipif(not HAVE, reason="needs cvxpy + clarabel and the sos/ tool")


def run_tool(tmp_path, text, *args):
    p = tmp_path / "p.txt"
    p.write_text(text)
    r = subprocess.run([sys.executable, str(TOOL), str(p), *args], capture_output=True, text=True,
                       timeout=600)
    return r


def test_tool_gram_and_lower(tmp_path):
    r = run_tool(tmp_path, "realfp-sos-problem 1\nvars 1\ngoal nonneg\np 1@4 -3@2 1@\n", "--lower", "--gram")
    assert r.returncode == 0, r.stderr
    lines = r.stdout.splitlines()
    assert lines[0] == "realfp-sos-gram 1"
    g = Fraction(next(l for l in lines if l.startswith("# lower")).split()[2])
    assert Fraction(-5, 4) - Fraction(1, 10**4) < g < Fraction(-5, 4)
    assert any(l.startswith("gram -") for l in lines) and any(l.startswith("q 0 0 ") for l in lines)


def test_tool_gram_box(tmp_path):
    # x^2 <= x on [0, 1] (strict version x^2 < x + 1/10)
    r = run_tool(tmp_path, "realfp-sos-problem 1\nvars 1\ngoal pos\np 1@1 -1@2 1/10@\ng 1@1\ng 1@ -1@1\n",
                 "--gram")
    assert r.returncode == 0, r.stderr
    assert r.stdout.startswith("realfp-sos-gram 1") and "\neps " in r.stdout


def test_sos_class_offline():
    s = realfp.SOS("2*x*y <= x**2 + y**2", gram=True)
    assert s.goal.startswith("2*x*y") and s.gram and s.hyps == []
    assert S._frac_str(Fraction(-3, 2)) == "(-3)/2" and S._frac_str(Fraction(4)) == "4"


@pytest.mark.lean
def test_sos_gram_lean(project):
    r = realfp.SOS("2*x*y < x**2 + y**2 + 1", gram=True, name="gram1").prove()
    assert r.proved and r.trust == "native", r.reason
    assert r.extra["certificate"].startswith("realfp-sos-gram 1")
    r = realfp.SOS("x**2 <= x", ["x >= 0", "x <= 1"], gram=True, name="gram_box").prove()
    assert r.proved, r.reason


@pytest.mark.lean
def test_sos_lower_bound_lean(project):
    r = realfp.SOS.lower_bound("x**4 - 3*x**2 + 1", gram=True, name="low1")
    assert r.proved, r.reason
    g = r.extra["lower"]
    assert Fraction(-5, 4) - Fraction(1, 10**4) < g < Fraction(-5, 4)
    # on a box, exact certificate (decide +kernel)
    r = realfp.sos_lower_bound("x**3 - 3*x", ["x >= 0", "x <= 2"], name="low2", digits=4)
    assert r.proved and r.trust == "kernel", r.reason
    assert Fraction(-21, 10) < r.extra["lower"] <= -2


def test_cli_parses_sos_flags():
    # the parser accepts --gram / --lower / --digits
    r = subprocess.run([sys.executable, "-m", "realfp", "sos", "--help"], capture_output=True, text=True,
                       cwd=str(REPO / "python"), env={**__import__("os").environ,
                                                       "PYTHONPATH": str(REPO / "python" / "src")})
    assert "--gram" in r.stdout and "--lower" in r.stdout and "--digits" in r.stdout
