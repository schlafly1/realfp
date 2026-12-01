/-
Verified linear systems with a double-double residual (`docs/LINALG.md`).
`native_decide` on `solveCheck128`; invertibility follows from
`det_ne_zero_of_solveCheck128` (standard axioms only).

* `hilbert12_invertible` : `H₁₂` is invertible. The binary64 path `solveCheck`
  fails at n = 12; `solveCheck128` succeeds through n = 21 (see `linTests` /
  `ddres_smoke`). Absolute inverse widths grow rapidly; this example only claims
  invertibility.
-/
import RealFPMathlib.LinSolve128
import RealFPMathlib.Examples.MatrixPD

open Interval64 Interval64.Lin RealFP.Lin RealFP.Mat Matrix

namespace RealFP.Examples.LinSolve128

def hq (i j : ℕ) : ℚ := 1 / ((i : ℚ) + j + 1)

theorem hilbert_eq (n : ℕ) : RealFP.Examples.MatrixPD.hilbert n =
    Matrix.of fun i j : Fin n => ((hq i j : ℚ) : ℝ) := by
  ext i j; simp [RealFP.Examples.MatrixPD.hilbert, hq]

theorem h12_inv_check : solveCheck128 (ratMat128 12 hq) (IRect128.eye 12) = true := by
  native_decide

/-- The 12 × 12 Hilbert matrix is invertible. -/
theorem hilbert12_invertible : (RealFP.Examples.MatrixPD.hilbert 12).det ≠ 0 := by
  rw [hilbert_eq]
  exact det_ne_zero_of_solveCheck128 h12_inv_check (ratMat128_mem 12 hq) (eye128_mem 12)

end RealFP.Examples.LinSolve128
