"""LP / SDP wrappers (`realfp.LP`, `realfp.SDP`, `realfp.prove_linear`).  The Python-only tests
need no optional dependency (the LP search uses the stdlib simplex; SDP certificates are
hand-written or skipped without cvxpy + clarabel); the Lean tests run only with a Lean project."""
import os
import subprocess
import sys
from fractions import Fraction

import numpy as np
import pytest

import realfp
from realfp import _search
from realfp.project import RealfpError

from conftest import REPO, have, sdp_search_ok

HAVE_TOOLS = _search.find_script("lp") is not None and _search.find_script("sdp") is not None
pytestmark = pytest.mark.skipif(not HAVE_TOOLS, reason="needs a realfp checkout (lp/, sdp/ tools)")

A = [[1, 0], [0, 2], [3, 2]]
B = [4, 12, 18]


def textbook():
    return realfp.LP(c=[3, 5], A_ub=A, b_ub=B, bounds=(0, 10))


# ---------------------------------------------------------------------------------- LP data
def test_lp_text_roundtrip_and_inputs():
    lp = textbook()
    assert (lp.n, lp.m, lp.nnz) == (2, 3, 6)
    assert realfp.LP.from_text(lp.to_text()).to_text() == lp.to_text()
    # dicts, (j, a) pairs, numpy, equality rows and per-variable bounds give the same data
    lp2 = realfp.LP(c={0: 3, 1: 5}, A_ub=[{0: 1}, [(1, 2)], np.array([3.0, 2.0])], b_ub=np.array(B),
                    bounds=[(0, 10), (0, 10)])
    assert lp2.to_text() == lp.to_text()
    lp3 = realfp.LP(c=[1, 1], A_eq=[[1, 1]], b_eq=[1], bounds=(0, 1))
    assert "row eq 1 0:1 1:1" in lp3.to_text()


def test_lp_floats_are_exact_unless_limited():
    lp = realfp.LP(c=[1], A_ub=[[0.1]], b_ub=[1], bounds=(0, 1))
    assert f"0:{Fraction(0.1).numerator}/{Fraction(0.1).denominator}" in lp.to_text()
    lp = realfp.LP(c=[1], A_ub=[[0.1]], b_ub=[1], bounds=(0, 1), limit_denominator=1000)
    assert "0:1/10" in lp.to_text()


def test_lp_scipy_sparse():
    sp = pytest.importorskip("scipy.sparse")
    lp = realfp.LP(c=[3, 5], A_ub=sp.csr_matrix(np.array(A)), b_ub=B, bounds=(0, 10))
    assert lp.to_text() == textbook().to_text()


def test_lp_bad_input():
    with pytest.raises(ValueError):
        realfp.LP(c=[1], A_ub=[[1]], b_ub=[1, 2], bounds=(0, 1))
    with pytest.raises(ValueError):
        realfp.LP(c=[1], bounds=(float("inf"), 1))       # +inf is not a lower bound
    with pytest.raises(ValueError):
        realfp.LP(c=[1], bounds=(0, float("nan")))
    with pytest.raises(ValueError):
        realfp.LP(c=[1], A_ub=[[(5, 1)]], b_ub=[1], bounds=(0, 1))


# -------------------------------------------------------------------- LP search and re-check
@pytest.mark.parametrize("solver", ["simplex", "auto"])
def test_lp_certificate_and_verify(solver):
    lp = textbook()
    cert = lp.certificate(solver=solver)
    assert Fraction(36) <= cert.bound < Fraction(36) + Fraction(1, 10**6)
    assert cert.text.startswith("realfp-lpf-cert 1") and len(cert.y) == 3
    assert lp.verify(cert).ok
    assert lp.verify(cert, bound=37).ok
    assert not lp.verify(cert, bound=35)                    # too tight
    lo = lp.certificate("ge", solver=solver)                # lower bound of c·x over the same set: 0
    assert lo.bound <= 0 and lp.verify(lo).ok


def test_lp_verify_rejects_bad_certificates():
    lp = textbook()
    cert = lp.certificate(solver="simplex")
    zero = "realfp-lpf-cert 1\nsense le\nbound 36\ny " + " ".join(["0000000000000000"] * 3) + "\n"
    assert not lp.verify(zero)                              # bound is 3*10 + 5*10 = 80 > 36
    neg = cert.text.replace("y ", "y bff0000000000000 ", 1).rsplit(" ", 1)[0] + "\n"   # wrong length
    assert not lp.verify(neg)
    nan = "realfp-lpf-cert 1\nsense le\nbound 36\ny 7ff8000000000000 0000000000000000 0000000000000000\n"
    assert not lp.verify(nan)
    negrow = "realfp-lpf-cert 1\nsense le\nbound 99\ny bff0000000000000 0000000000000000 0000000000000000\n"
    assert not lp.verify(negrow)                            # negative multiplier on a <= row


def test_lp_infeasible():
    lp = realfp.LP(c=[1], A_ub=[[1], [-1]], b_ub=[-1, -1], bounds=(0, 5))   # x <= -1 and x >= 1
    cert = lp.certificate("inf", solver="simplex")
    assert cert.bound < 0 and lp.verify(cert).ok
    with pytest.raises(RealfpError, match="feasible"):
        textbook().certificate("inf", solver="simplex")


def test_lp_lean_snippet():
    lp = textbook()
    src = lp.lean(lp.certificate(solver="simplex"), name="my lp")
    assert "namespace RealfpGen.my_lp" in src and "def D : RatLP := parse \"realfp-lp-data 1" in src
    assert "theorem claim : ∀ x, D.inBox x → D.feasible x → D.objVal x ≤ ((" in src
    assert "realfp_lp (cert := \"realfp-lpf-cert 1" in src
    src = lp.lean(lp.certificate("ge", solver="simplex"), data="file", data_file="d.lp")
    assert "include_str \"d.lp\"" in src and "≤ D.objVal x" in src
    inf = realfp.LP(c=[1], A_ub=[[1], [-1]], b_ub=[-1, -1], bounds=(0, 5))
    assert "¬ ∃ x, D.inBox x ∧ D.feasible x" in inf.lean(inf.certificate("inf", solver="simplex"))


def test_lp_write(tmp_path):
    p = textbook().write(tmp_path / "d" / "t.lp")
    assert realfp.LP.from_file(p).to_text() == textbook().to_text()


# ------------------------------------------------------------------------------------ SDP data
C5 = [(i, (i + 1) % 5) for i in range(5)]
C5_TEXT = """realfp-sdp-data 1
size 5
obj 0:0:1/2 1:1:1/2 2:2:1/2 3:3:1/2 4:4:1/2 0:1:-1/4 1:2:-1/4 2:3:-1/4 3:4:-1/4 4:0:-1/4
row eq 1 0:0:1
row eq 1 1:1:1
row eq 1 2:2:1
row eq 1 3:3:1
row eq 1 4:4:1
"""


def test_sdp_generators_match_lean():
    s = realfp.SDP.maxcut(5, C5)
    assert s.to_text() == C5_TEXT                           # same as `RealFP.SDP.maxcut 5 (cycle 5)`.toText
    assert (s.n, s.m, s.nnz) == (5, 5, 15)
    t = realfp.SDP.theta(5, C5)
    assert (t.n, t.m, t.nnz) == (5, 6, 25)                  # as `(theta 5 (cycle 5)).stats`
    assert realfp.SDP.from_text(s.to_text()).to_text() == s.to_text()


def test_sdp_from_matrices_and_ge_rows():
    C = np.array([[0, 1, 0], [1, 0, 1], [0, 1, 0]])
    s = realfp.SDP.from_matrices(C, [np.eye(3), np.diag([0, 0, 1])], [1, Fraction(1, 2)], ["eq", "ge"])
    assert s.rows[0][0] == "eq" and s.rows[1][:2] == ("le", Fraction(-1, 2))
    assert "obj 0:1:1 1:2:1" in s.to_text()
    with pytest.raises(ValueError, match="symmetric"):
        realfp.SDP.from_matrices(np.array([[0, 1], [0, 0]]), [], [])
    with pytest.raises(ValueError):
        realfp.SDP(2, [(0, 2, 1)])


def test_sdp_literal_is_lean_structure():
    lit = realfp.SDP.maxcut(3, [(0, 1)]).literal()
    assert lit.startswith("\n  { n := 3, obj := [") and "isEq := #[true, true, true] }" in lit


# ------------------------------------------------------------- SDP re-check without a solver
P3 = realfp.SDP(3, [(0, 1, 1), (1, 2, 1)], [("eq", 1, [(0, 0, 1), (1, 1, 1), (2, 2, 1)])])   # λmax(P3) = √2
P3_EXACT = "realfp-sdp-cert 1\nsense le\nbound 1.4143\nlambda -1/57144082\ny 1236734/874503\nmu 1\n"
P3_FLOAT = "realfp-sdpf-cert 1\nsense le\nbound 1.4143\nlambda be52ca42a06fe8f8\ny 3ff6a09e65988239\nmu 1\n"


def test_sdp_verify_handwritten():
    for text in (P3_EXACT, P3_FLOAT):
        assert P3.verify(text, bound="1.4143").ok
        assert not P3.verify(text, bound="1.4142")           # √2 = 1.41421356
    assert P3.verify(P3_EXACT, sense="ge", bound="-1.4143").ok
    c = P3.verify(P3_EXACT)
    assert abs(c.bound - 2 ** 0.5) < 1e-6


def test_sdp_verify_rejects():
    # λ above λ_min(Z): Z = √2 I - A is singular
    assert not P3.verify("realfp-sdp-cert 1\nlambda 1/2\ny 1236734/874503\n")
    # λ < 0 without μ, or with a wrong μ
    assert not P3.verify("realfp-sdp-cert 1\nlambda -1/57144082\ny 1236734/874503\n")
    assert not P3.verify("realfp-sdp-cert 1\nlambda -1/57144082\ny 1236734/874503\nmu 2\n")
    # wrong number of multipliers, negative multiplier on a <= row
    assert not P3.verify("realfp-sdp-cert 1\nlambda 0\ny 1 1\n")
    s = realfp.SDP(2, [(0, 1, 1)], [("le", 1, [(0, 0, 1), (1, 1, 1)])])
    assert not s.verify("realfp-sdp-cert 1\nlambda 0\ny -1\n")
    # infeasibility needs a negative Farkas value
    assert not P3.verify("realfp-sdp-cert 1\nsense inf\nlambda 1\ny 1\n")
    # size cap
    big = realfp.SDP.maxcut(5, C5)
    r = big.verify("realfp-sdp-cert 1\nlambda 0\ny 1 1 1 1 1\n", max_n=3)
    assert not r.ok and "skipped" in r.reason


def test_sdp_lean_snippets():
    src = P3.lean(P3_FLOAT, name="p3")
    assert "def D : RatSDP := parse \"realfp-sdp-data 1" in src
    assert "theorem claim : ∀ X : D.Mat, X.PosSemidef → D.feasible X → D.objVal X ≤ ((14143 / 10000 : ℚ) : ℝ)" in src
    assert "realfp_sdp (cert := \"realfp-sdpf-cert 1" in src
    src = P3.lean(P3_EXACT, name="p3x")
    assert "def D : RatSDP :=\n  { n := 3," in src               # a literal: the kernel can evaluate it
    src = P3.lean(P3_EXACT, sense="ge", bound="-1.4143", data="file", data_file="p3.sdp")
    assert "parse (include_str \"p3.sdp\")" in src and "((-14143 / 10000 : ℚ) : ℝ) ≤ D.objVal X" in src


# ------------------------------------------------------------------------ SDP search (cvxpy)
@pytest.mark.skipif(not sdp_search_ok(), reason="needs numpy, cvxpy and clarabel for the SDP search")
@pytest.mark.parametrize("exact", [False, True])
def test_sdp_certificate_maxcut(exact):
    s = realfp.SDP.maxcut(5, C5)
    cert = s.certificate(exact=exact)
    assert cert.kind == ("exact" if exact else "float")
    assert Fraction(452254, 100000) < cert.bound < Fraction(45226, 10000)    # 25/8 + 5√5/8 = 4.52254
    assert s.verify(cert).ok and not s.verify(cert, bound=4.5)
    low = s.certificate("ge", exact=exact)                    # max-cut objective is >= 0 on X = I... bound ≤ 0
    assert s.verify(low).ok


@pytest.mark.skipif(not sdp_search_ok(), reason="needs numpy, cvxpy and clarabel for the SDP search")
def test_sdp_infeasible_and_none():
    s = realfp.SDP(3, [(0, 1, 1)], [("le", -1, [(0, 0, 1), (1, 1, 1)]), ("eq", 1, [(2, 2, 1)])])
    cert = s.certificate("inf", exact=True)
    assert cert.bound == 0 and s.verify(cert).ok
    with pytest.raises(RealfpError):
        realfp.SDP.maxcut(5, C5).certificate("inf")


# ------------------------------------------------------------------------- tool discovery
def test_tool_errors_name_the_env_vars(monkeypatch, tmp_path):
    monkeypatch.delenv("REALFP_SDP", raising=False)
    monkeypatch.setattr(_search, "find_script", lambda kind, project=None: None)
    monkeypatch.setattr(_search.shutil, "which", lambda *_: None)
    with pytest.raises(RealfpError) as e:
        _search.tool_command("sdp")
    assert "$REALFP_SDP" in str(e.value) and "$REALFP_SDP_PYTHON" in str(e.value)
    with pytest.raises(RealfpError) as e:
        _search.tool_command("lp")
    assert "$REALFP_LP" in str(e.value) and "$REALFP_LP_PYTHON" in str(e.value)


def test_missing_module_hint():
    msg = _search.tool_error("sdp", "Traceback...\nrealfp-sdp: needs cvxpy (No module named 'cvxpy'): pip install cvxpy clarabel\n")
    assert "REALFP_SDP_PYTHON" in msg and "realfp[sdp]" in msg and not msg.startswith("realfp-sdp:")


def test_bad_python_is_reported(monkeypatch):
    monkeypatch.setenv("REALFP_LP_PYTHON", "/nonexistent/python3")
    with pytest.raises(RealfpError, match="REALFP_LP_PYTHON"):
        textbook().certificate()


def test_sdp_tool_without_cvxpy_is_friendly(monkeypatch):
    """The SDP tool run by a Python that lacks cvxpy says what to install (simulated with a stub)."""
    if sdp_search_ok():
        pytest.skip("cvxpy is installed here; the message is covered by test_missing_module_hint")
    with pytest.raises(RealfpError) as e:
        realfp.SDP.maxcut(5, C5).certificate()
    assert "REALFP_SDP_PYTHON" in str(e.value)


# ---------------------------------------------------------------------------------------- CLI
def run_cli(*args):
    # The CLI writes UTF-8 (Lean source has \u2200, \u2192, ...); decode it as UTF-8 rather than the
    # locale encoding (cp1252 on Windows, where text=True otherwise fails to decode).
    env = dict(os.environ, PYTHONPATH=str(REPO / "python" / "src"), PYTHONIOENCODING="utf-8")
    return subprocess.run([sys.executable, "-m", "realfp", *args], capture_output=True, text=True,
                          encoding="utf-8", env=env)


def test_cli_lp_and_check(tmp_path):
    f = textbook().write(tmp_path / "t.lp")
    r = run_cli("lp", f, "--solver", "simplex", "-o", str(tmp_path / "t.cert"))
    assert r.returncode == 0 and "re-check ok" in r.stderr
    r = run_cli("lp", f, "--check", str(tmp_path / "t.cert"))
    assert r.returncode == 0
    r = run_cli("lp", f, "--check", str(tmp_path / "t.cert"), "--sense", "ge")      # wrong sense: rejected
    assert r.returncode == 1 and "RE-CHECK FAILED" in r.stderr
    r = run_cli("lp", f, "--solver", "simplex", "--lean")
    assert r.returncode == 0 and "realfp_lp (cert :=" in r.stdout
    assert run_cli("lp", str(tmp_path / "missing.lp")).returncode == 2


def test_cli_sdp_check(tmp_path):
    (tmp_path / "p3.sdp").write_text(P3.to_text())
    (tmp_path / "p3.cert").write_text(P3_EXACT)
    r = run_cli("sdp", str(tmp_path / "p3.sdp"), "--check", str(tmp_path / "p3.cert"), "--lean")
    assert r.returncode == 0 and "re-check ok" in r.stderr and "realfp_sdp (cert :=" in r.stdout


# ------------------------------------------------------------------------------------- Lean
def test_lean_lp(project):
    r = textbook().prove(name="t1")
    assert r.proved and r.trust == "native"
    r = textbook().prove(sense="ge", name="t2")
    assert r.proved
    # the precheck refuses a tight claim; with the precheck off Lean rejects it too
    lp = textbook()
    cert = lp.certificate(solver="simplex")
    assert not lp.prove(cert, bound=35, name="t3").proved
    assert not lp.prove(cert, bound=35, name="t4", precheck=False).proved


def test_lean_lp_infeasible(project):
    lp = realfp.LP(c=[1], A_ub=[[1], [-1]], b_ub=[-1, -1], bounds=(0, 5))
    assert lp.prove(sense="inf", name="inf1").proved


def test_lean_prove_linear(project):
    r = realfp.prove_linear("3*x + 5*y <= 36", ["x <= 4", "2*y <= 12", "3*x + 2*y <= 18"])
    assert r.proved and r.trust == "kernel"
    assert not realfp.prove_linear("3*x + 5*y <= 35", ["x <= 4", "2*y <= 12", "3*x + 2*y <= 18"], name="bad").proved


def test_lean_sdp_handwritten(project):
    r = P3.prove(P3_EXACT, name="p3x", bound="1.4143")
    assert r.proved and r.trust == "kernel"
    r = P3.prove(P3_FLOAT, name="p3f", bound="1.4143")
    assert r.proved and r.trust == "native"
    r = P3.prove(P3_EXACT, name="p3ge", sense="ge", bound="-1.4143")
    assert r.proved
    r = P3.prove(P3_EXACT, name="p3t", bound="1.4142", precheck=False)    # Lean itself rejects
    assert not r.proved


@pytest.mark.skipif(not sdp_search_ok(), reason="needs numpy, cvxpy and clarabel for the SDP search")
def test_lean_sdp_search(project):
    s = realfp.SDP.maxcut(5, C5)
    assert s.prove(name="c5f").proved
    r = s.prove(s.certificate(exact=True), name="c5x")
    assert r.proved and r.trust == "kernel"
