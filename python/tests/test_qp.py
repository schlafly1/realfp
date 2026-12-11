"""Convex QP / SOCP certificates (`realfp.QP`, `qp/realfp_qp.py`, docs/Optimization.md).
Solving needs cvxpy + clarabel; the Lean tests run only with a Lean project."""
from fractions import Fraction

import pytest

import realfp
from realfp import _search

pytestmark = pytest.mark.skipif(_search.find_script("qp") is None,
                                reason="needs a realfp checkout (qp/ tool)")


def _solver():
    try:
        import subprocess
        py = _search.python_for("qp")
        r = subprocess.run([py, "-c", "import cvxpy, clarabel"], capture_output=True)
        return r.returncode == 0
    except Exception:
        return False


needs_solver = pytest.mark.skipif(not _solver(), reason="needs cvxpy and clarabel")


def small():
    """min x0² + x1² + x0 x1 - 2 x0 - 4 x1 on x0 + x1 <= 2, 0 <= x <= 3: -4 at (0, 2)."""
    return realfp.QP(P=[[2, 1], [1, 2]], q=[-2, -4], A_ub=[[1, 1]], b_ub=[2], bounds=(0, 3))


def disc():
    """min -x0 on the unit disc: -1."""
    return realfp.QP(q=[-1, 0], bounds=(-2, 2), cones=[([[1, 0], [0, 1]], [0, 0], [0, 0], 1)])


def disc_inf():
    return realfp.QP(q=[0, 0], A_ub=[[-1, -1]], b_ub=[-2], bounds=(-2, 2),
                     cones=[([[1, 0], [0, 1]], [0, 0], [0, 0], 1)])


def test_text_roundtrip():
    t = disc().to_text()
    assert t.startswith("realfp-qp-data 1") and "socrow 0 0:1" in t
    assert realfp.QP.from_text(t).to_text() == t
    t = small().to_text()
    assert "quad 0 0 1" in t and "quad 0 1 1" in t and "quad 1 1 1" in t
    with pytest.raises(ValueError):
        realfp.QP(P=[[1, 2], [0, 1]], q=[0, 0])


@needs_solver
def test_small_and_disc():
    c = small().certificate()
    assert c.bound <= -4 <= c.value and c.value - c.bound < Fraction(1, 10 ** 8)
    assert small().verify(c).ok
    bad = c.text.replace(f"bound {c.bound}", "bound -3")
    assert bad != c.text and not small().verify(bad).ok
    d = disc().certificate()
    assert d.bound <= -1 <= d.value and disc().verify(d).ok


@needs_solver
def test_infeasible():
    c = disc_inf().certificate("inf")
    assert c.sense == "inf" and c.bound > 0 and disc_inf().verify(c).ok


@needs_solver
def test_lean_snippet():
    src = small().lean(small().certificate(), name="q1")
    assert "realfp_qp (cert := " in src and "P.minVal ∈ Set.Icc" in src


# ------------------------------------------------------------------------------------- Lean
@needs_solver
def test_lean_qp(project):
    r = small().prove(name="qs1")
    assert r.proved and r.trust == "native", r.reason
    r = disc().prove(name="qd1")
    assert r.proved, r.reason
    r = disc_inf().prove(disc_inf().certificate("inf"), name="qi1")
    assert r.proved, r.reason
    c = small().certificate()
    bad = c.text.replace(f"bound {c.bound}", "bound -3")
    assert not small().prove(bad, name="qb1", precheck=False).proved
