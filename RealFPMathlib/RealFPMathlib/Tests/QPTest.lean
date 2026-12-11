/-
Tests for the QP / SOCP certificates (`realfp_qp`, `RealFP.QP.checkQP`): literal problems with
inline certificates, and rejected certificates.
-/
import RealFPMathlib.QP.Tactic

namespace RealFP.Examples.QPTests

open RealFP.QP RealFP.LP.F

/-- `min x₀² + x₁²/2 + x₁` with `x₀ ≥ 1` (one-sided), `x₁ ∈ [-3, 3]`: minimum `1/2` at `(1, -1)`. -/
def T1 : RatQP where
  lp := { n := 2, rows := #[], rhs := #[], isEq := #[], obj := [(1, 1)], lo := #[1, -3],
          hi := #[0, 3], noHi := #[true, false] }
  quad := [(0, 0, 1), (1, 1, 1/2)]

def T1cert : String := "realfp-qp-cert 1
bound 4999999999999/10000000000000
s 3fdffffde7207f2c
y
z bff0000000005a29 3fefffffffff6324
t
sq 1
sup 0 1
point 1 -1
value 1/2"

theorem T1_min : T1.minVal ∈ Set.Icc (0.4999 : ℝ) (1/2) := by
  realfp_qp (cert := T1cert)

theorem T1_ge : ∀ x, T1.lp.inBox x → T1.feasible x → (0.4999 : ℝ) ≤ T1.objVal x := by
  realfp_qp (cert := T1cert)

/-- `min -x₀` on the unit disc (a cone with no quadratic term): `-1`. -/
def T2 : RatQP where
  lp := { n := 2, rows := #[], rhs := #[], isEq := #[], obj := [(0, -1)], lo := #[-2, -2],
          hi := #[2, 2] }
  socs := #[{ rows := #[[(0, 1)], [(1, 1)]], off := #[0, 0], lin := [], d := 1 }]

def T2cert : String := "realfp-qp-cert 1
bound -500000000011/500000000000
s 0000000000000000
y
z bfefffffffff4ad8 8000000000000000
t 3feffffffffe105c
u 0 bfeffffffffd9446 0000000000000000
sq
sup
point 1 0
value -1"

theorem T2_min : T2.minVal ∈ Set.Icc (-1.0001 : ℝ) (-1) := by
  realfp_qp (cert := T2cert)

/-! ### Rejected certificates -/

/-- A bound above the minimum. -/
example : checkQP T1 (parseQCert T1cert) (51/100) = false := by native_decide

/-- A cone multiplier outside the cone (`u` scaled up). -/
example : checkQP T2 (parseQCert (T2cert.replace "u 0 bfeffffffffd9446" "u 0 bff8000000000000"))
    (-2) = false := by native_decide

/-- Curvature claimed too large (`s = 2`): the interval Cholesky check fails. -/
example : checkQP T1 (parseQCert (T1cert.replace "s 3fdffffde7207f2c" "s 4000000000000000"))
    0 = false := by native_decide

/-- An infeasible point. -/
example : checkPointQP T2 #[1, 1] 0 = false := by native_decide

end RealFP.Examples.QPTests
