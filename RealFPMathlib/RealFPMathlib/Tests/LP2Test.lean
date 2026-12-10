/-
Tests for the lp2 LP features (`docs/LP.md`): infinite bounds in float mode, feasibility and
unboundedness certificates, the enclosure of the optimum, `∃` goals, and rejected certificates.
Every certificate is given inline (no tool needed).
-/
import RealFPMathlib.LP.FloatTactic

open RealFP.LP.F

namespace RealFP.Examples.LP2Tests

/-! ### Data -/

/-- `x₀ ≥ 0`, `x₁ ≥ 0` (no upper bounds); `x₀ - x₁ ≤ 4`, `-x₀ + 2x₁ ≤ 6`; max `x₀ + x₁` = 24. -/
def U1 : RatLP := parse "realfp-lp-data 1
vars 2
box 0 0 inf
box 1 0 inf
row le 4 0:1 1:-1
row le 6 0:-1 1:2
obj 0:1 1:1
"

/-- Unbounded: `x₀ ≥ 0`, `x₁ ≤ 5`, `x₂` free; `-x₀ + 2x₁ ≤ 6`, `x₂ - x₀ = 1`; max `x₀+x₁+x₂`.
    A structure literal, so the exact checks run by `decide +kernel`. -/
def U3 : RatLP :=
  { n := 3, rows := #[[(0, -1), (1, 2)], [(2, 1), (0, -1)]], rhs := #[6, 1],
    isEq := #[false, true], obj := [(0, 1), (1, 1), (2, 1)], lo := #[0, 0, 0], hi := #[0, 5, 0],
    noLo := #[false, true, true], noHi := #[true, false, true] }

/-- One variable `x₀ ≥ 0`, no rows, objective `x₀`. -/
def H1 : RatLP :=
  { n := 1, rows := #[], rhs := #[], isEq := #[], obj := [(0, 1)], lo := #[0], hi := #[0],
    noHi := #[true] }

/-- `x₀ ≥ 0` (no upper bound), row `x₀ ≤ 5`, objective `x₀`. -/
def H5 : RatLP :=
  { n := 1, rows := #[[(0, 1)]], rhs := #[5], isEq := #[false], obj := [(0, 1)], lo := #[0],
    hi := #[0], noHi := #[true] }

/-! ### Infinite bounds in float mode (Neumaier–Shcherbina sign condition) -/

-- y = (2.0000000000003, 1.5000000000002) (from the tool, perturbed costs)
theorem u1_le : ∀ x, U1.inBox x → U1.feasible x → U1.objVal x ≤ 24.000001 := by
  realfp_lp (cert := "y 4008000000001a64 4000000000001198")

theorem h5_le : ∀ x, H5.inBox x → H5.feasible x → H5.objVal x ≤ 5 := by
  realfp_lp (cert := "y 3ff0000000000000")

-- rejected: `y = 0` leaves the reduced cost `1 > 0` on a variable with no upper bound
example : check H5 (parseFloats "0000000000000000") 100 = false := by native_decide
example : ∀ x, H5.inBox x → H5.feasible x → H5.objVal x ≤ 100 := by
  fail_if_success realfp_lp (cert := "y 0000000000000000")
  realfp_lp (cert := "y 3ff0000000000000")
-- rejected: NaN and +∞ multipliers
example : check H5 (parseFloats "7ff8000000000000") 100 = false := by native_decide
example : check H5 (parseFloats "7ff0000000000000") 100 = false := by native_decide
-- the old (all-bounded) data keeps its meaning: missing flags are `false`
example : allBounded (randomLP 4 5 2 1) = true := by native_decide
-- `-inf` is not an upper bound, `inf` not a lower bound
example : (parse? "realfp-lp-data 1\nvars 1\nbox 0 0 -inf\n").toBool = false := by native_decide
example : (parse? "realfp-lp-data 1\nvars 1\nbox 0 inf 1\n").toBool = false := by native_decide
example : (parse? "realfp-lp-data 1\nvars 1\nfree 0\nobj 0:1\n").toBool = true := by native_decide
example : (parse "realfp-lp-data 1\nvars 2\nbox 0 -inf 3\nfree 1\n").hasLo 0 = false := by native_decide

-- a free variable: its reduced cost must be exactly `0` (here `y = (1, 1)` makes it so)
def F2 : RatLP :=
  { n := 2, rows := #[[(0, 1), (1, -1)], [(1, 1)]], rhs := #[1, 2], isEq := #[false, false],
    obj := [(0, 1)], lo := #[0, 0], hi := #[0, 0], noLo := #[false, true], noHi := #[true, true] }
theorem f2_le : ∀ x, F2.inBox x → F2.feasible x → F2.objVal x ≤ 3 := by
  realfp_lp (cert := "y 3ff0000000000000 3ff0000000000000")
example : check F2 (parseFloats "3ff0000000000000 3feccccccccccccd") 100 = false := by native_decide

/-! ### Feasibility -/

theorem u3_feas : ∃ x, U3.inBox x ∧ U3.feasible x := by
  realfp_lp (cert := "x 0 3 1")

theorem u1_feas_ge : ∃ x, U1.inBox x ∧ U1.feasible x ∧ 24 ≤ U1.objVal x := by
  realfp_lp (cert := "realfp-lpp-cert 1\nsense opt\nx 14 10")

theorem u1_feas_gt : ∃ x, U1.inBox x ∧ U1.feasible x ∧ (23.5 : ℝ) < U1.objVal x := by
  realfp_lp (cert := "x 14 10")

-- the check theorem directly (kernel)
example : ∃ x, U3.inBox x ∧ U3.feasible x := exists_of_checkFeas (x := #[0, 3, 1]) (by decide +kernel)

-- rejected: outside the box, violating a row, `inf` / `nan` in the point
example : ∃ x, U3.inBox x ∧ U3.feasible x := by
  fail_if_success realfp_lp (cert := "x -1 3 0")      -- x₀ < 0
  fail_if_success realfp_lp (cert := "x 0 3 2")       -- x₂ - x₀ ≠ 1
  fail_if_success realfp_lp (cert := "x inf 3 1")
  fail_if_success realfp_lp (cert := "x nan 3 1")
  realfp_lp (cert := "x 0 3 1")
example : checkFeas U3 #[0, 6, 1] = false := by decide +kernel

/-! ### Unboundedness -/

theorem u3_unb : ∀ M : ℝ, ∃ x, U3.inBox x ∧ U3.feasible x ∧ M < U3.objVal x := by
  realfp_lp (cert := "x 4 5 5\nd 1 0 1")

theorem u3_not_bdd : ¬ ∃ B : ℝ, ∀ x, U3.inBox x → U3.feasible x → U3.objVal x ≤ B := by
  realfp_lp (cert := "x 4 5 5\nd 1 0 1")

theorem h1_unb : ∀ M : ℝ, ∃ x, H1.inBox x ∧ H1.feasible x ∧ M < H1.objVal x := by
  realfp_lp (cert := "x 0\nd 1")

-- unbounded below: `x₁ ≤ 5` and free `x₂` let `x₀ + x₁ + x₂`… no; use `-x₀` on `H1`
def H1n : RatLP := { H1 with obj := [(0, -1)] }
theorem h1n_unb_below : ∀ M : ℝ, ∃ x, H1n.inBox x ∧ H1n.feasible x ∧ H1n.objVal x < M := by
  realfp_lp (cert := "x 0\nd 1")

-- rejected rays
example : ∀ M : ℝ, ∃ x, U3.inBox x ∧ U3.feasible x ∧ M < U3.objVal x := by
  fail_if_success realfp_lp (cert := "x 4 5 5\nd 1 0 -1")   -- violates the equality row
  fail_if_success realfp_lp (cert := "x 4 5 5\nd 0 1 0")    -- leaves x₁ ≤ 5; also row 0
  fail_if_success realfp_lp (cert := "x 4 5 5\nd -1 0 -1")  -- leaves x₀ ≥ 0
  fail_if_success realfp_lp (cert := "x 4 5 5\nd 0 0 0")    -- c·d = 0
  fail_if_success realfp_lp (cert := "x 4 5 5")             -- no ray
  fail_if_success realfp_lp (cert := "x 4 5 5\nd inf 0 inf")
  realfp_lp (cert := "x 4 5 5\nd 1 0 1")
example : checkUnb H1 #[0] #[-1] = false := by decide +kernel     -- bad ray sign (x₀ ≥ 0)
example : checkUnb H5 #[0] #[1] = false := by decide +kernel      -- the ray violates x₀ ≤ 5
example : checkUnb U3 #[4, 5, 5] #[2, 0, 2] = true := by decide +kernel

/-! ### Enclosure of the optimum -/

theorem u1_opt : U1.optVal ∈ Set.Icc (24 : ℝ) 24.000001 := by
  realfp_lp (cert := "x 14 10\ny 4008000000001a64 4000000000001198")

example : U1.optVal ∈ Set.Icc (24 : ℝ) 24.000001 := by
  fail_if_success realfp_lp (cert := "x 14 11\ny 4008000000001a64 4000000000001198")  -- infeasible
  fail_if_success realfp_lp (cert := "x 14 10")                                      -- no dual
  realfp_lp (cert := "x 14 10\ny 4008000000001a64 4000000000001198")

/-! ### `∃` goals over ℝ (hypothesis-free) -/

example : ∃ x y : ℝ, x + y < 4 ∧ 0 ≤ x ∧ 0 < y ∧ x - y = 1 := by
  realfp_lp (cert := "x 2 1")

example : ∃ x : ℝ, 2 * x ≤ 3 ∧ 1 < x := by
  realfp_lp (cert := "x 5/4")

example : ∃ x : ℝ, x ∈ Set.Icc (1 : ℝ) 2 := by
  realfp_lp (cert := "x 3/2")

example : ∃ x y : ℝ, x + y < 4 ∧ 0 ≤ x := by
  fail_if_success realfp_lp (cert := "x 3 1")     -- 3 + 1 < 4 is false
  fail_if_success realfp_lp (cert := "x 1")       -- wrong length
  realfp_lp (cert := "x 0 0")

/-! ### Hypothesis-style float mode without upper bounds -/

-- `x`, `y ≥ 0` only from below; the rows bound the objective (max `x + y` = 14/5)
example (x y : ℝ) (h1 : 0 ≤ x) (h2 : 0 ≤ y) (h3 : x + 2 * y ≤ 4) (h4 : 3 * x + y ≤ 6) :
    x + y ≤ 2.8001 := by
  realfp_lp (float := true) (cert := "y 0000000000000000 0000000000000000 3fd999999999b5c0 3fc999999999b5bf")

end RealFP.Examples.LP2Tests
