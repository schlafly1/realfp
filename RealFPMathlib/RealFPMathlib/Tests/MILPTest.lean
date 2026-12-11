/-
Tests for the mixed-integer LP certificates (`docs/Optimization.md`): float and exact trees,
lower/upper bounds, infinite bounds on integer and continuous variables, the enclosure and
exact value of the optimum, and rejected certificates. Every certificate is inline (no tool).
-/
import RealFPMathlib.MILP.Tactic

open RealFP.MILP RealFP.LP.F

namespace RealFP.Examples.MILPTests

/-- `2x₀ + 3x₁ + 4x₂ ≤ 9`, `xᵢ ∈ {0, …, 3}`; max `3x₀ + 4x₁ + 5x₂ = 13`. -/
def S3 : RatMILP where
  lp := { n := 3, rows := #[[(0, 2), (1, 3), (2, 4)]], rhs := #[9], isEq := #[false],
          obj := [(0, 3), (1, 4), (2, 5)], lo := #[0, 0, 0], hi := #[3, 3, 3] }
  isInt := #[true, true, true]

/-- `x₀ ≥ 0` integer (no upper bound), `x₁` free continuous; `2x₀ + x₁ ≤ 7.5`, `x₁ - x₀ ≤ 1`;
    max `x₀ + x₁ = 5` (LP relaxation `16/3`). -/
def U2 : RatMILP where
  lp := { n := 2, rows := #[[(0, 2), (1, 1)], [(0, -1), (1, 1)]], rhs := #[15/2, 1],
          isEq := #[false, false], obj := [(0, 1), (1, 1)], lo := #[0, 0], hi := #[0, 0],
          noLo := #[false, true], noHi := #[true, true] }
  isInt := #[true, false]

def s3Q : String := "realfp-milp-cert 1
mode exact
sense le
intobj 1
bound 13
point 3 1 0
value 13
tree
leaf 4/3
"

def s3F : String := "realfp-milp-cert 1
mode float
sense le
intobj 1
bound 13
point 3 1 0
value 13
tree
leaf 3ff5555555555555
"

def u2Q : String := "realfp-milp-cert 1
mode exact
sense le
intobj 0
bound 5
point 2 3
value 5
tree
split 0 2
leaf 0 1
leaf 1 0
"

def u2F : String := "realfp-milp-cert 1
mode float
sense le
intobj 0
bound 5
point 2 3
value 5
tree
split 0 2
leaf 0000000000000000 3ff0000000000000
leaf 3ff0000000000000 0000000000000000
"

/-! ### Tactic, exact and float -/

theorem s3_opt_exact : S3.optVal = 13 := by realfp_milp (exact := true) (cert := s3Q)

theorem s3_le_float : ∀ x, S3.inBox x → S3.feasible x → S3.integral x → S3.objVal x ≤ 13.5 := by
  realfp_milp (cert := s3F)

theorem s3_mem : S3.optVal ∈ Set.Icc 12 14 := by realfp_milp (cert := s3F)

theorem u2_opt_exact : U2.optVal = 5 := by realfp_milp (exact := true) (cert := u2Q)

theorem u2_opt_float : U2.optVal ∈ Set.Icc (5 : ℝ) 5 := by realfp_milp (cert := u2F)

/-! ### The checkers directly -/

def treeQ : BB (Array ℚ) := .split 0 2 (.leaf #[0, 1]) (.leaf #[1, 0])

example : checkQT U2 false false 5 treeQ = true := by decide +kernel

/-- A smaller bound fails. -/
example : checkQT U2 false false (49/10) treeQ = false := by decide +kernel

/-- Splitting on the continuous variable `x₁` is rejected. -/
example : checkQT U2 false false 5 (.split 1 2 (.leaf #[0, 1]) (.leaf #[1, 0])) = false := by
  decide +kernel

/-- Without the split, the LP relaxation (`16/3 > 5`) does not give `5`. -/
example : checkQT U2 false false 5 (.leaf #[2/3, 1/3]) = false := by decide +kernel
example : checkQT U2 false false (16/3) (.leaf #[2/3, 1/3]) = true := by decide +kernel

/-- `intObj` needs an integer bound. -/
example : checkQT S3 false true (27/2) (.leaf #[4/3]) = false := by decide +kernel

/-- A negative multiplier on an inequality row is rejected. -/
example : checkQT S3 false false 100 (.leaf #[-1]) = false := by decide +kernel

/-- Non-integral incumbents are rejected. -/
example : checkPoint U2 #[5/2, 2] 4 = false := by decide +kernel
example : checkPoint U2 #[2, 3] 5 = true := by decide +kernel

/-- Empty sub-boxes: `x₀ ≤ 1` and `x₀ ≥ 2` on `[0, 3]`. -/
example : checkBB (fun _ (_ : Unit) => false) S3 (setLo (setHi S3.lp 0 1) 0 2) .empty = true := by
  decide +kernel

/-- Float leaves: the tree and a tampered bound. -/
example : checkF U2 false false 5 (certTreeF u2F) = true := by native_decide
example : checkF U2 false false (499/100) (certTreeF u2F) = false := by native_decide

/-- Parsing. -/
example : (parseMILP "realfp-milp-data 1
vars 2
boxall 0 1
row le 1 0:1 1:1
obj 0:1
int 1").isInt = #[false, true] := by native_decide

end RealFP.Examples.MILPTests
