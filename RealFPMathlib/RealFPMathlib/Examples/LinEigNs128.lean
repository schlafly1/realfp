/-
Verified eigenvalue enclosures for general real matrices with a double-double residual
(`docs/LINALG.md`). `native_decide` on `Interval64.Lin.hurwitzCheck128` / `schurCheck128`; the
statements about complex eigenvalues follow from `RealFP.Lin.hurwitz128_sound` / `schur128_sound`.

* `frank_hurwitz128` : with `F` the 14 × 14 Frank-type matrix (`F_ij = 15 - max i j` for
  `j + 1 ≥ i`, else `0`), every eigenvalue of `F` has real part above `0.02` (the smallest is
  `0.02354…`; the matrix has very ill-conditioned eigenvalues). It is stated as `0.02 I - F` being
  Hurwitz. The binary64 path cannot prove it (`frank_hurwitz64_fails`: its Gershgorin radii, up to
  `2·10⁻²`, are too large); `hurwitzCheck128` can (radii below `10⁻³`).
* `rot_schur128` : the 0.9-rotation is Schur stable.
-/
import RealFPMathlib.LinEigNs128

open Interval64 Interval64.Lin RealFP.Lin RealFP.Mat Matrix

namespace RealFP.Examples.LinEigNs128

/-- `0.02 I - F`. -/
def fq (i j : ℕ) : ℚ :=
  (if i = j then 1 / 50 else 0) + (if j + 1 ≥ i then -((15 - max i j : ℕ) : ℚ) else 0)

def G14 : Matrix (Fin 14) (Fin 14) ℝ := Matrix.of fun i j => (fq i j : ℝ)

theorem frank_hurwitz128_check : hurwitzCheck128 (ratMat128 14 fq) = true := by native_decide

/-- Every complex eigenvalue of `0.02 I - F` has negative real part, i.e. every eigenvalue of the
    Frank-type matrix `F` has real part above `0.02`. -/
theorem frank_hurwitz128 {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (G14.map Complex.ofReal)) μ) : μ.re < 0 :=
  hurwitz128_sound frank_hurwitz128_check (ratMat128_mem 14 fq) hμ

/-- The binary64 check cannot prove the same statement (its residual is too coarse); it never
    claims more than it proves. -/
theorem frank_hurwitz64_fails : hurwitzCheck (ratMat 14 fq) = false := by native_decide

def rq (i j : ℕ) : ℚ := if i = 0 ∧ j = 1 then -9 / 10 else if i = 1 ∧ j = 0 then 9 / 10 else 0

def R2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (rq i j : ℝ)

theorem rot_schur128_check : schurCheck128 (ratMat128 2 rq) = true := by native_decide

theorem rot_schur128 {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (R2.map Complex.ofReal)) μ) : ‖μ‖ < 1 :=
  schur128_sound rot_schur128_check (ratMat128_mem 2 rq) hμ

end RealFP.Examples.LinEigNs128
