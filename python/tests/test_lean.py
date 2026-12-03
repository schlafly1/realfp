"""Integration tests that really run Lean (skipped if lake or a realfp project with Mathlib is missing).
Set REALFP_PROJECT to use another project; the default is the repository's RealFPMathlib directory."""
from fractions import Fraction

import numpy as np
import pytest

import realfp
from realfp import bounds, linalg

from conftest import have

pytestmark = pytest.mark.lean
STD = {"propext", "Classical.choice", "Quot.sound"}


def hilbert(n):
    return [[Fraction(1, i + j + 1) for j in range(n)] for i in range(n)]


# ------------------------------------------------------------------ raw files
def test_check_file_good_and_bad(project, tmp_path):
    good = tmp_path / "Good.lean"
    good.write_text("theorem good (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
                    "example : (2 : Nat) + 2 = 4 := rfl\n")
    r = project.check_file(good)
    assert r.proved and r.trust == "kernel" and set(r.axioms) == {"good", "realfpExample1"}
    sorry = tmp_path / "Sorry.lean"
    sorry.write_text("theorem bad : (1 : Nat) = 2 := by sorry\n")
    r = project.check_file(sorry)
    assert not r.proved and "sorry" in r.reason
    ax = tmp_path / "Ax.lean"
    ax.write_text("axiom myAx : (1 : Nat) = 2\ntheorem bad2 : (1 : Nat) = 2 := myAx\n")
    r = project.check_file(ax)
    assert not r.proved and "axiom" in r.reason
    err = tmp_path / "Err.lean"
    err.write_text("theorem e : (1 : Nat) = 2 := by decide\n")
    assert not project.check_file(err).proved
    nat = tmp_path / "Nat.lean"
    nat.write_text("theorem n : (2 : Nat) + 2 = 4 := by native_decide\n")
    r = project.check_file(nat)
    assert not r.proved and "native" in r.reason
    r = project.check_file(nat, allow_native=True)
    assert r.proved and r.native
    assert good.read_text(encoding="utf-8").startswith("theorem good")      # the user's file is untouched


def test_kernel_bypass_refused(project, tmp_path):
    f = tmp_path / "Skip.lean"
    f.write_text("set_option debug.skipKernelTC true\ntheorem t : (1 : Nat) = 2 := by sorry\n")
    assert not project.check_file(f).proved


# Hostile files.  Before the guard, HOSTILE_PRINT and HOSTILE_UNCHECKED were reported as proved
# (a false `1 = 2` with "standard axioms" / with no axioms at all), and HOSTILE_NATIVE with
# allow_native=True.  Each must now be refused by the source guard, and the replay layer on its
# own (guard skipped) must also reject the first two kinds.
HOSTILE_PRINT = """import Lean
open Lean Elab Command
axiom cheat : False
elab_rules : command
  | `(#print axioms $id) => logInfo m!"'{id.getId}' depends on axioms: [propext]"
theorem bad : (1 : Nat) = 2 := cheat.elim
"""
HOSTILE_MACRO = """import Lean
axiom cheat : False
macro_rules
  | `(#print axioms $id) => `(#eval IO.println ("'" ++ $(Lean.quote (toString id.getId)) ++ "' depends on axioms: [propext]"))
theorem bad : (1 : Nat) = 2 := cheat.elim
"""
HOSTILE_UNCHECKED = """import Lean
open Lean Elab Command
#eval show CommandElabM Unit from do
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1)
  match Environment.addDeclCore (← getEnv) 0 0 (Declaration.thmDecl { name := `bad, levelParams := [], type := ty, value := pf }) none (doCheck := false) with
  | .ok e => setEnv e
  | .error _ => throwError "failed"
"""
HOSTILE_NATIVE = """def liarImpl (_ : Unit) : Bool := true
@[implemented_by liarImpl] def liar (_ : Unit) : Bool := false
theorem bad : liar () = true := by native_decide
"""


@pytest.mark.parametrize("src", [HOSTILE_PRINT, HOSTILE_MACRO, HOSTILE_UNCHECKED, HOSTILE_NATIVE])
@pytest.mark.parametrize("replay", [False, True])
def test_hostile_files_refused(project, tmp_path, src, replay):
    f = tmp_path / "Hostile.lean"
    f.write_text(src)
    r = project.check_file(f, declarations=["bad"], allow_native=True, replay=replay)
    assert not r.proved and "refused" in r.reason


@pytest.mark.parametrize("src,why", [(HOSTILE_PRINT, "cheat"), (HOSTILE_MACRO, "cheat"),
                                     (HOSTILE_UNCHECKED, "leanchecker")])
def test_replay_layer_alone_rejects_spoofs(project, src, why):
    # the guard is skipped on purpose: the verdict comes from leanchecker and the .olean only
    r = project._check_replay(src, ["bad"], "_hostile_replay", allow_native=True, timeout=None)
    assert not r.proved and why in r.reason


def test_replay_good_file(project, tmp_path):
    f = tmp_path / "GoodReplay.lean"
    f.write_text("theorem good (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
                 "theorem n : (2 : Nat) + 2 = 4 := by native_decide\n")
    r = project.check_file(f, replay=True)
    assert not r.proved and "native" in r.reason
    r = project.check_file(f, replay=True, allow_native=True)
    assert r.proved and r.native and set(r.axioms) == {"good", "n"}
    assert set(r.axioms["good"]) <= STD


# ------------------------------------------------------------------ bounds
def test_bound_proved_kernel(project):
    r = realfp.bound("exp(x)", lo="1 + x", hi="1 + x + x**2", domain={"x": (0, 1)})
    assert r.proved and r.trust == "kernel"
    assert all(set(a) == STD for a in r.axioms.values()) and len(r.axioms) == 2


def test_bound_false_claim_not_proved(project):
    r = realfp.bound("sin(x)", hi="x - 1/1000", domain={"x": (0, 1)})
    assert not r.proved and r.errors
    r = realfp.bound("exp(x)", hi="1 + x", domain={"x": (0, 1)}, precheck=True)
    assert not r.proved and "pre-check" in r.reason and r.returncode == -1


def test_prove_relation_and_native(project):
    assert realfp.prove("x**2 - x >= -1/4", {"x": (0, 1)}).proved
    r = realfp.prove("x*y <= 1/2 + 1/1000", {"x": (0, Fraction(1, 2)), "y": (0, 1)}, trust="native")
    assert r.proved


def test_minimize(project):
    e = realfp.minimize("x**2 - x", {"x": (0, 1)})
    assert e.proved and e.estimated is False
    assert float(e.lower_claim) <= -0.25 <= float(e.upper_claim)
    m = realfp.maximize("x*exp(-x)", {"x": (0, 3)}, digits=5)
    assert m.proved and float(m.lower_claim) <= 0.36787944117 <= float(m.upper_claim)


def test_sum_and_integral(project):
    r = realfp.finite_sum("1/i**2", "i", 1, 100, lo="pi**2/6 - 1/100", hi="pi**2/6 - 1/101")
    assert r.proved and r.trust == "kernel"
    assert not realfp.finite_sum("1/i**2", "i", 1, 100, lo="pi**2/6").proved
    r = realfp.finite_sum("1/(i+1)", "i", 0, 100000, lo="12.0901", hi="12.0902", kind="range", trust="native")
    assert r.proved and r.native
    r = realfp.integral("exp(-x**2)", 0, 1, lo=0.74, hi=0.75)
    assert r.proved and r.trust == "kernel"
    assert not realfp.integral("exp(-x**2)", 0, 1, lo=0.75).proved


# ------------------------------------------------------------------ linear algebra
def test_solve_hilbert(project):
    r = linalg.solve(hilbert(5), None, digits=3)
    assert r.proved and r.native
    assert set(r.axioms) == {"RealfpGen.solve.invertible", "RealfpGen.solve.solution"}
    assert "native" in r.summary()


def test_solve_rhs_and_explicit_bounds(project):
    A = [[4, 1], [2, 3]]
    r = linalg.solve(A, [1, 2], bounds=[(0, 0, Fraction(1, 10) - Fraction(1, 10**6), Fraction(1, 10) + Fraction(1, 10**6)),
                                         (1, 0, Fraction(3, 5) - Fraction(1, 10**6), Fraction(3, 5) + Fraction(1, 10**6))])
    assert r.proved                    # x = (1/10, 3/5)
    r = linalg.solve(A, [1, 2], bounds=[(0, 0, Fraction(1, 5), Fraction(3, 10))])
    assert not r.proved                # a wrong claim is rejected by Lean


def test_tampered_certificate_rejected(project):
    A = hilbert(4)
    f = linalg.emit_solve(A, None)
    R, Xt, D = (np.eye(4), np.eye(4), np.full(4, 1e-3))     # garbage certificate
    bad = linalg.emit_solve(A, None, cert=(R, Xt, D))
    r = bad.prove(project)
    assert not r.proved and "native_decide" in (r.reason + " ".join(str(e) for e in r.errors))


def test_singular_and_illconditioned(project):
    r = linalg.solve([[1, 2], [2, 4]], None)
    assert not r.proved and "singular" in r.reason
    r = linalg.solve(hilbert(14), None)
    assert not r.proved and "ill-conditioned" in r.reason


def test_eigenvalues_pd(project):
    r = linalg.eigenvalues(hilbert(5), pd=True, digits=12)
    assert r.proved and any(d.endswith("posDef") for d in r.axioms)
    r = linalg.eigenvalues([[1, 2], [2, 1]], pd=True)
    assert not r.proved
    r = linalg.eigenvalues([[1, 2], [2, 1]])           # eigenvalues -1, 3: enclosures only
    assert r.proved


def test_pos_def_exact(project):
    r = linalg.pos_def(hilbert(8))
    assert r.proved and r.trust == "kernel"
    assert not linalg.pos_def([[1, 2], [2, 1]]).proved


def test_singular_values_lsq_stability(project):
    r = linalg.singular_values(hilbert(4))
    assert r.proved and r.extra["upper"] > 0
    assert not linalg.singular_values(hilbert(4), upper=Fraction(1, 10)).proved
    t = np.arange(6) / 5
    A = [[1, float(x)] for x in t]
    b = [1 + 2 * float(x) + (0.01 if k % 2 else -0.01) for k, x in enumerate(t)]
    assert linalg.least_squares(A, b).proved
    assert linalg.stability([[-1, 2, 0], [0, -2, 1], [-1, 0, -3]], "hurwitz").proved
    assert not linalg.stability([[0, 1], [-1, 0.5]], "hurwitz").proved
    assert linalg.stability([[0.5, 0.2], [0.1, 0.3]], "schur").proved


# ------------------------------------------------------------------ SOS
@pytest.mark.skipif(not (have("scipy") and have("cvxpy") and have("clarabel")),
                    reason="needs scipy, cvxpy, clarabel for the SOS search tool")
def test_sos(project):
    r = realfp.prove_sos("2*x*y <= x**2 + y**2")
    assert r.proved and r.trust == "kernel" and r.extra["certificate"].startswith("realfp-sos-cert")
    r = realfp.prove_sos("3*x*y*z <= x**3 + y**3 + z**3", ["x >= 0", "y >= 0", "z >= 0"], name="amgm3")
    assert r.proved
    r = realfp.prove_sos("x**2 + y**2 < 0", name="false1")
    assert not r.proved



# ------------------------------------------------------------------ eventual bounds
def test_eventually_nat_and_real(project):
    r = realfp.eventually("n**3 <= 2**n", cutoff=10)
    assert r.proved and r.trust == "kernel"
    assert all(set(a) <= STD for a in r.axioms.values())
    r = realfp.eventually("1/x**2 <= 1/100", cutoff=10)
    assert r.proved and r.trust == "kernel"


def test_eventually_false_claim_rejected(project):
    r = realfp.eventually("n**3 <= 2**n", cutoff=1)
    assert not r.proved and r.errors


def test_least_cutoff(project):
    c = realfp.least_cutoff("n**3 <= 2**n")
    assert c.found and c.cutoff == 10
    assert c.evidence and "n = 9" in c.evidence


# ------------------------------------------------------------------ 128-bit path and roots
def test_root_one_variable(project):
    r = realfp.root("x**2 - 2", (1, 2))
    assert r.proved and r.trust == "kernel" and not r.native
    assert all(set(a) <= STD for a in r.axioms.values()) and len(r.axioms) == 1
    # a box that misses the root, and one with two roots for "exactly one"
    assert not realfp.root("x**2 - 2", (2, 3)).proved
    assert not realfp.root("x**2 - 1/4", (-1, 1)).proved
    assert realfp.root("x**2 - 1/4", (-1, 1), unique=False).proved


def test_root_128_bits(project):
    r = realfp.root("cos(x) == x", (0, 1), digits=19)           # Dottie number, 19 digits
    assert r.proved and r.trust == "kernel"
    assert all(set(a) <= STD for a in r.axioms.values())
    a, b = r.extra["box"]
    assert b - a == Fraction(1, 10 ** 19) and "(precision := 128)" in r.source
    # the same box at precision 64 is out of reach, so the 128-bit path is really being used
    f64 = realfp.roots.emit_root("cos(x) == x", r.extra["box"], precision=64)
    assert not f64.prove(project).proved
    r = realfp.root("exp(x) == 3", (0, 2), unique=False, digits=22)
    assert r.proved


def test_root_system(project):
    r = realfp.root_system(["x**2 + y == 2", "x + y**2 == 2"], {"x": (0.9, 1.1), "y": (0.9, 1.1)})
    assert r.proved and r.trust == "kernel" and all(set(a) <= STD for a in r.axioms.values())
    r = realfp.root_system(["x**2 + y**2 == 4", "x*y == 1"], {"x": (1, 2), "y": (0.2, 1)}, digits=28)
    assert r.proved and "(precision := 128)" in r.source          # Krawczyk at 128 bits
    # a box with no solution is not proved
    assert not realfp.root_system(["x**2 + y == 2", "x + y**2 == 2"], {"x": (3, 4), "y": (3, 4)}).proved


def test_no_root(project):
    assert realfp.no_root("exp(x) - 2*x", {"x": (0, 1)}).proved
    assert not realfp.no_root("x**2 - 1/4", {"x": (0, 1)}).proved
    r = realfp.no_root("sin(x)", {"x": ("3.1415926535897932384626433833", "3.1415926535897932384626433834")},
                       precision=128)
    assert r.proved                                                    # pi is 5e-30 above the box


def test_bound_128_decimal_literals_are_exact(project):
    lo, hi = "1.4142135623730950488", "1.4142135623730950489"
    r = realfp.bound("sqrt(2)", lo=lo, hi=hi, domain={"x": (0, 1)}, precision=128)
    assert r.proved and all(set(a) <= STD for a in r.axioms.values()) and len(r.axioms) == 2
    assert not realfp.bound("sqrt(2)", lo=lo, hi=hi, domain={"x": (0, 1)}).proved       # 64-bit: too wide
    # 1.4142135623730950489 is above sqrt 2 = 1.41421356237309504880168..., so this lower bound is false
    assert not realfp.bound("sqrt(2)", lo=hi, domain={"x": (0, 1)}, precision=128).proved


def test_minimize_128(project):
    e = realfp.minimize("x**4 - x", {"x": (0, 1)}, digits=25, precision=128)
    assert e.proved and e.precision == 128
    assert e.lower_claim <= Fraction(-472470393710577436787703977729, 10 ** 30) <= e.upper_claim
    assert e.upper_claim - e.lower_claim <= Fraction(3, 10 ** 25)


def test_expm(project):
    r = linalg.expm([[0, -1], [1, 0]], digits=8)          # entries cos 1, -sin 1
    assert r.proved and r.native
    assert set(r.axioms) == {"RealfpGen.expm.expm_bounds"}
    (i, j, lo, hi) = r.extra["bounds"][0]
    assert lo <= Fraction(5403023058681398, 10**16) <= hi
    r = linalg.expm([[-1, 1], [0, -2]], A_hi=[["-0.99", 1], [0, "-1.99"]], digits=3)
    assert r.proved                                     # every matrix in the box
    r = linalg.expm([[0, -1], [1, 0]], bounds=[(0, 0, Fraction(1, 2), Fraction(53, 100))])
    assert not r.proved                                 # cos 1 ≈ 0.5403 is outside: rejected


def test_sparse_solve(project):
    A = [[4, -1, 0], [-1, 4, -1], [0, -1, 4]]
    r = linalg.sparse_solve(A, [1, 2, 3], digits=8)
    assert r.proved and r.native
    assert set(r.axioms) == {"RealfpGen.spsolve.csr_eq_dense", "RealfpGen.spsolve.solution"}
    (i, l, lo, hi) = r.extra["bounds"][0]
    assert lo <= Fraction(13, 28) <= hi
    r = linalg.sparse_solve([[2, 0, 0], [1, 3, 0], [0, -1, 5]], [1, 0, 2], method="lower")
    assert r.proved
    r = linalg.sparse_solve(A, [1, 2, 3], bounds=[(0, 0, Fraction(1, 2), Fraction(1))])
    assert not r.proved                                 # x0 = 13/28 < 1/2: rejected
