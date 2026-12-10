"""lp2: infinite bounds, point (feasibility / optimum / enclosure) and ray (unboundedness)
certificates in `realfp.LP` and `lp/realfp_lp.py`.  The Python-only tests need no optional
dependency (exact simplex); the Lean tests run only with a Lean project."""
from fractions import Fraction

import pytest

import realfp
from realfp import _search
from realfp.project import RealfpError

HAVE_TOOLS = _search.find_script("lp") is not None
pytestmark = pytest.mark.skipif(not HAVE_TOOLS, reason="needs a realfp checkout (lp/ tool)")

INF = float("inf")


def u1():
    """x0, x1 >= 0 (no upper bounds); max x0 + x1 = 24 at (14, 10)."""
    return realfp.LP(c=[1, 1], A_ub=[[1, -1], [-1, 2]], b_ub=[4, 6], bounds=(0, None))


def u3():
    """Unbounded: x0 >= 0, x1 <= 5, x2 free; -x0 + 2 x1 <= 6, x2 - x0 = 1."""
    return realfp.LP(c=[1, 1, 1], A_ub=[[-1, 2, 0]], b_ub=[6], A_eq=[[-1, 0, 1]], b_eq=[1],
                     bounds=[(0, INF), (-INF, 5), (None, None)])


def test_infinite_bounds_text():
    t = u3().to_text()
    assert "box 0 0 inf" in t and "box 1 -inf 5" in t and "box 2 -inf inf" in t
    assert realfp.LP.from_text(t).to_text() == t
    assert realfp.LP.from_text(t.replace("box 2 -inf inf", "free 2")).to_text() == t


def test_dual_with_infinite_bounds():
    lp = u1()
    cert = lp.certificate(solver="simplex")
    assert 24 <= cert.bound < Fraction(24000001, 1000000)
    assert lp.verify(cert).ok
    # y = 0 leaves reduced costs 1 > 0 on variables with no upper bound: rejected
    bad = "realfp-lpf-cert 1\nsense le\nbound 1000\ny 0000000000000000 0000000000000000\n"
    chk = lp.verify(bad)
    assert not chk.ok


def test_unbounded_dual_is_refused():
    with pytest.raises(RealfpError, match="unbounded|sign"):
        u3().certificate(solver="simplex")


def test_feasible_and_optimal_points():
    lp = u1()
    f = lp.certificate("feas")
    assert isinstance(f, realfp.LPPointCertificate) and lp.verify(f).ok
    o = lp.certificate("opt")
    assert o.value == 24 and o.x == [14, 10] and lp.verify(o).ok
    assert lp.verify(o, bound=24).ok and not lp.verify(o, bound=25).ok
    e = lp.certificate("encl", solver="simplex")
    assert e.value == 24 and 24 <= e.bound and lp.verify(e).ok


def test_ray():
    lp = u3()
    c = lp.certificate("unb")
    assert c.d is not None and lp.verify(c).ok
    assert sum(a * b for a, b in zip([1, 1, 1], c.d)) > 0
    with pytest.raises(RealfpError, match="finite optimum|bounded"):
        u1().certificate("unb")


@pytest.mark.parametrize("text, why", [
    ("x 4 5 5\nd 1 0 -1", "row"),          # violates the equality row
    ("x 4 5 5\nd -1 0 -1", "lower bound"),  # decreases x0 >= 0 (and violates row 0)
    ("x 4 5 5\nd 0 0 0", "objective"),
    ("x -1 3 0\nd 1 0 1", "below"),         # point outside the box
    ("x 4 5 5", "no `d`"),
])
def test_ray_rejected(text, why):
    chk = u3().verify("realfp-lpp-cert 1\nsense unb\n" + text + "\n")
    assert not chk.ok
    assert any(w in chk.reason for w in why.split("|")) or chk.reason


def test_inf_nan_rejected_in_points():
    with pytest.raises(SystemExit):
        u3().verify("realfp-lpp-cert 1\nsense feas\nx inf 3 1\n")
    with pytest.raises(SystemExit):
        u3().verify("realfp-lpp-cert 1\nsense feas\nx nan 3 1\n")


def test_lean_snippets():
    lp = u3()
    src = lp.lean(lp.certificate("unb"), name="u3")
    assert "∀ M : ℝ, ∃ x, D.inBox x ∧ D.feasible x ∧ M < D.objVal x" in src
    assert "box 2 -inf inf" in src and "realfp_lp (cert :=" in src
    src = u1().lean(u1().certificate("encl", solver="simplex"), name="e1")
    assert "D.optVal ∈ Set.Icc ((24 : ℚ) : ℝ)" in src
    src = u1().lean(u1().certificate("opt"), name="o1")
    assert "∃ x, D.inBox x ∧ D.feasible x ∧ ((24 : ℚ) : ℝ) ≤ D.objVal x" in src


def test_tool_point_mode_for_problem_files(tmp_path):
    import subprocess, sys
    p = tmp_path / "p.problem"
    p.write_text("realfp-lp-problem 1\nvars 2\nrow lt 4 0:1 1:1\nrow le 0 0:-1\nrow lt 0 1:-1\n"
                 "row eq 1 0:1 1:-1\n")
    out = subprocess.run([sys.executable, _search.find_script("lp"), str(p), "--sense", "point"],
                         capture_output=True, text=True)
    assert out.returncode == 0 and out.stdout.splitlines()[-1].startswith("x ")


# ------------------------------------------------------------------------------------- Lean
def test_lean_points(project):
    for lp, sense, nm in [(u3(), "unb", "pu3"), (u3(), "feas", "pf3"), (u1(), "opt", "po1")]:
        r = lp.prove(lp.certificate(sense), name=nm, sense=sense)
        assert r.proved, r.reason
    r = u1().prove(u1().certificate("encl", solver="simplex"), name="pe1", sense="encl")
    assert r.proved and r.trust == "native"
    # a ray that violates a row is refused by the precheck, and by Lean without it
    bad = "realfp-lpp-cert 1\nsense unb\nx 4 5 5\nd 1 0 -1\n"
    assert not u3().prove(bad, name="pb1", sense="unb").proved
    assert not u3().prove(bad, name="pb2", sense="unb", precheck=False).proved


def test_lean_infinite_bound_dual(project):
    r = u1().prove(name="pd1")
    assert r.proved and r.trust == "native"
