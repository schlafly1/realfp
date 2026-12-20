"""In-process float LP solve (`realfp.lp_solve`, `LP.solve_float`) and in-process
`LP.certificate`.  Needs no optional dependency: the HiGHS tests are skipped without scipy."""
import time

import numpy as np
import pytest

import realfp
from realfp import _search, lp
from realfp.project import RealfpError

HAVE_TOOLS = _search.find_script("lp") is not None
pytestmark = pytest.mark.skipif(not HAVE_TOOLS, reason="needs a realfp checkout (lp/ tool)")
try:
    import scipy.optimize  # noqa: F401
    HAVE_SCIPY = True
except ImportError:
    HAVE_SCIPY = False

SOLVERS = ["simplex"] + (["highs", "auto"] if HAVE_SCIPY else ["auto"])

A = [[1, 0], [0, 2], [3, 2]]
B = [4, 12, 18]


def close(a, b, tol=1e-7):
    return len(a) == len(b) and all(abs(x - y) <= tol for x, y in zip(a, b))


# ------------------------------------------------------------------------------ input forms
@pytest.mark.parametrize("solver", SOLVERS)
def test_input_forms_agree(solver):
    forms = [A, np.array(A, dtype=float), [{0: 1}, {1: 2}, {0: 3, 1: 2}],
             [[(0, 1)], [(1, 2)], [(0, 3), (1, 2)]]]
    if HAVE_SCIPY:
        from scipy.sparse import csr_matrix
        forms.append(csr_matrix(np.array(A, dtype=float)))
    for A_ in forms:
        r = realfp.lp_solve([3, 5], A_, B, bounds=(0, 10), sense="max", solver=solver)
        assert r.status == "optimal" and r.success
        assert abs(r.value - 36) < 1e-9 and close(r.x, [2, 6])
        assert close(r.y_ub, [0, 1.5, 1]) and r.y_eq == []
    r = realfp.lp_solve({0: 3, 1: 5}, A, B, bounds=[(0, 10), (0, 10)], sense="max", solver=solver)
    assert abs(r.value - 36) < 1e-9
    r = lp.lp_solve([(0, 3), (1, 5)], A, np.array(B, dtype=float), bounds=(0, 10), sense="max",
                    solver=solver)
    assert abs(r.value - 36) < 1e-9


@pytest.mark.parametrize("solver", SOLVERS)
def test_min_and_max(solver):
    mx = realfp.lp_solve([3, 5], A, B, bounds=(0, 10), sense="max", solver=solver)
    mn = realfp.lp_solve([3, 5], A, B, bounds=(0, 10), sense="min", solver=solver)
    assert abs(mx.value - 36) < 1e-9 and abs(mn.value - 0) < 1e-9 and close(mn.x, [0, 0])
    assert mx.sense == "max" and mn.sense == "min"
    assert mn.solver == ("simplex" if solver == "simplex" or not HAVE_SCIPY else "highs")
    # default sense is "min", default bounds x >= 0 (as scipy.optimize.linprog)
    d = realfp.lp_solve([-1, -1], [[1, 1]], [3], solver=solver)
    assert d.sense == "min" and abs(d.value + 3) < 1e-9


@pytest.mark.parametrize("solver", SOLVERS)
def test_equalities_and_free_signs(solver):
    for sense in ("min", "max"):
        r = realfp.lp_solve([1, 1], A_ub=[[1, 0]], b_ub=[1.5], A_eq=[[1, 1]], b_eq=[2],
                            bounds=(0, None), sense=sense, solver=solver)
        assert r.status == "optimal" and abs(r.value - 2) < 1e-9
        assert close(r.y_ub, [0]) and close(r.y_eq, [-1] if sense == "min" else [1])
        # the duals are the Neumaier–Shcherbina multipliers of LP.certificate
        L = realfp.LP(c=[1, 1], A_ub=[[1, 0]], b_ub=[1.5], A_eq=[[1, 1]], b_eq=[2], bounds=(0, None))
        cert = L.certificate("ge" if sense == "min" else "le", solver=solver)
        assert close(r.y_ub + r.y_eq, cert.y)


@pytest.mark.parametrize("solver", SOLVERS)
def test_duals_match_certificate(solver):
    L = realfp.LP(c=[3, 5], A_ub=A, b_ub=B, bounds=(0, 10))
    r = realfp.lp_solve([3, 5], A, B, bounds=(0, 10), sense="max", solver=solver)
    assert close(r.y_ub, L.certificate("le", solver=solver).y)
    assert all(y >= 0 for y in r.y_ub)
    if HAVE_SCIPY and solver != "simplex":
        from scipy.optimize import linprog
        res = linprog([-3, -5], A_ub=A, b_ub=B, bounds=(0, 10), method="highs")
        assert close(r.y_ub, [-float(v) for v in res.ineqlin.marginals])


@pytest.mark.parametrize("solver", SOLVERS)
def test_infeasible(solver):
    r = realfp.lp_solve([1, 1], [[1, 1], [-1, -1]], [1, -2], bounds=(0, 5), solver=solver)
    assert r.status == "infeasible" and not r.success and r.x is None and r.y_ub is None
    r = realfp.lp_solve([1], bounds=(2, 1), solver=solver)
    assert r.status == "infeasible"


@pytest.mark.skipif(not HAVE_SCIPY, reason="unboundedness is detected by HiGHS")
def test_unbounded():
    r = realfp.lp_solve([1, 0], [[-1, 1]], [1], bounds=(0, None), sense="max")
    assert r.status == "unbounded" and r.value is None


def test_bad_arguments():
    with pytest.raises(ValueError):
        realfp.lp_solve([1], [[1]], [1], sense="upper")
    with pytest.raises(ValueError):
        realfp.lp_solve([1], [[1]], [1], solver="cplex")
    with pytest.raises(ValueError):
        realfp.lp_solve([1], [[1]], [1, 2])
    with pytest.raises(ValueError):
        realfp.lp_solve([1, 1], [[(5, 1)]], [1])


def test_no_fraction_or_subprocess(monkeypatch):
    """The float fast path converts nothing to Fraction, writes no text and starts no process."""
    from fractions import Fraction

    def boom(*a, **k):
        raise AssertionError("not allowed on the float fast path")
    monkeypatch.setattr(lp, "to_fraction", boom)
    monkeypatch.setattr(lp, "run_tool", boom)
    monkeypatch.setattr(lp.LP, "to_text", boom)
    r = realfp.lp_solve([3, 5], A, B, bounds=(0, 10), sense="max")
    assert r.status == "optimal"
    assert isinstance(r.value, float) and not isinstance(r.value, Fraction)


def test_solve_float_method():
    L = realfp.LP(c=[3, 5], A_ub=A, b_ub=B, bounds=(0, 10))
    r = L.solve_float()
    assert r.status == "optimal" and abs(r.value - 36) < 1e-9 and close(r.y_ub, [0, 1.5, 1])
    r = L.solve_float(sense="min", solver="simplex")
    assert abs(r.value) < 1e-9


# ------------------------------------------------------------------ in-process certificate
def _subprocess_cert(monkeypatch, L, sense, solver):
    monkeypatch.setattr(lp, "_in_process", lambda *a, **k: False)
    try:
        c = L.certificate(sense, solver=solver)
        return (c.text, c.stderr)
    except RealfpError as e:
        return ("ERR", str(e))
    finally:
        monkeypatch.undo()


@pytest.mark.parametrize("solver", ["auto", "simplex"])
def test_certificate_in_process_matches_subprocess(monkeypatch, solver):
    lps = [realfp.LP(c=[3, 5], A_ub=A, b_ub=B, bounds=(0, 10)),
           realfp.LP(c=[1, 1], A_ub=[[1, 0]], b_ub=[1.5], A_eq=[[1, 1]], b_eq=[2], bounds=(0, None)),
           realfp.LP(c=[1, 0], A_ub=[[-1, 1]], b_ub=[1], bounds=(0, None)),
           realfp.LP(c=[1, 1], A_ub=[[1, 1], [-1, -1]], b_ub=[1, -2], bounds=(0, 5))]
    for L in lps:
        for sense in ("le", "ge", "inf", "feas", "opt", "encl", "unb", "unb-min"):
            try:
                c = L.certificate(sense, solver=solver)
                got = (c.text, c.stderr)
            except RealfpError as e:
                got = ("ERR", str(e))
            assert got == _subprocess_cert(monkeypatch, L, sense, solver), (sense, solver)


def test_certificate_other_python_uses_subprocess(monkeypatch):
    monkeypatch.setenv("REALFP_LP_PYTHON", "/nonexistent/python3")
    assert not lp._in_process("lp")
    with pytest.raises(RealfpError, match="REALFP_LP_PYTHON"):
        realfp.LP(c=[3, 5], A_ub=A, b_ub=B, bounds=(0, 10)).certificate()


def test_certificate_in_process_faster():
    L = realfp.LP(c=[3, 5], A_ub=A, b_ub=B, bounds=(0, 10))
    L.certificate(solver="simplex")
    t0 = time.perf_counter()
    for _ in range(5):
        L.certificate(solver="simplex")
    t_in = time.perf_counter() - t0
    orig = lp._in_process
    lp._in_process = lambda *a, **k: False
    try:
        t0 = time.perf_counter()
        for _ in range(5):
            L.certificate(solver="simplex")
        t_sub = time.perf_counter() - t0
    finally:
        lp._in_process = orig
    assert t_in < t_sub
