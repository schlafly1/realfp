"""Mixed-integer LP certificates (`realfp.MILP`, `milp/realfp_milp.py`, docs/Optimization.md).
Python-only tests run without scipy for small problems (exact simplex at the nodes); the Lean
tests run only with a Lean project."""
from fractions import Fraction

import pytest

import realfp
from realfp import _search
from realfp.project import RealfpError

pytestmark = pytest.mark.skipif(_search.find_script("milp") is None,
                                reason="needs a realfp checkout (milp/ tool)")


def knap():
    return realfp.MILP(c=[5, 4, 3], A_ub=[[2, 3, 1], [4, 1, 2]], b_ub=[5, 11], bounds=(0, 3))


def mixed():
    """x0 integer >= 0 (no upper bound), x1 free continuous: max x0 + x1 = 5."""
    return realfp.MILP(c=[1, 1], A_ub=[[2, 1], [-1, 1]], b_ub=[7.5, 1],
                       bounds=[(0, None), (None, None)], integrality=[1, 0])


def parity():
    return realfp.MILP(c=[0, 0], A_eq=[[2, 2]], b_eq=[3], bounds=(-3, 3))


def test_text_roundtrip():
    t = mixed().to_text()
    assert t.startswith("realfp-milp-data 1") and t.rstrip().endswith("int 0")
    assert realfp.MILP.from_text(t).to_text() == t


def test_knapsack_optimum_float_and_exact():
    for mode in ("float", "exact"):
        c = knap().certificate(mode=mode)
        assert c.intobj and c.exact_optimum and c.bound == 14
        assert knap().verify(c).ok
    # tampered bound: rejected
    c = knap().certificate()
    bad = c.text.replace("bound 14", "bound 13")
    assert bad != c.text and not knap().verify(bad).ok


def test_mixed_and_lower_bound():
    c = mixed().certificate()
    assert not c.intobj and c.bound == 5 and c.value == 5 and mixed().verify(c).ok
    m = realfp.MILP(c=[1, 1], A_ub=[[-2, -1], [1, -1]], b_ub=[-7.5, -1], bounds=(0, 10))
    g = m.certificate("ge")
    assert g.sense == "ge" and g.bound == g.value and m.verify(g).ok


def test_infeasible():
    c = parity().certificate("inf")
    assert c.bound is None and parity().verify(c).ok
    with pytest.raises(RealfpError, match="integral feasible point"):
        knap().certificate("inf")


def test_split_on_continuous_rejected():
    c = mixed().certificate("le", mode="exact")
    bad = c.text.replace("split 0 2", "split 1 2")
    assert "split 0 2" in c.text and not mixed().verify(bad).ok


def test_lean_snippets():
    src = knap().lean(knap().certificate(mode="exact"), name="k1")
    assert "realfp_milp (exact := true)" in src and "P.optVal = " in src and " where\n" in src
    src = parity().lean(parity().certificate("inf"), name="p1")
    assert "¬ ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x" in src


# ------------------------------------------------------------------------------------- Lean
def test_lean_milp(project):
    r = knap().prove(name="mk1")
    assert r.proved and r.trust == "native", r.reason
    r = knap().prove(knap().certificate(mode="exact"), name="mk2")
    assert r.proved and r.trust != "native", r.reason
    r = mixed().prove(name="mm1")
    assert r.proved, r.reason
    r = parity().prove(parity().certificate("inf"), name="mp1")
    assert r.proved, r.reason
    bad = knap().certificate().text.replace("bound 14", "bound 13")
    assert not knap().prove(bad, name="mb1", precheck=False).proved
