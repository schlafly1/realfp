/-
Verified eigenvalue enclosures with a double-double residual (`docs/LINALG.md`).
Each check is `native_decide` on `eigIsPD128`; the real-number statements follow
from `RealFP.Lin.posDef_of_eigIsPD128` (standard axioms only).

* `hilbert12_posDef` : the 12 × 12 Hilbert matrix is positive definite. The
  binary64 path `eigIsPD` fails at n = 12; `eigIsPD128` succeeds through n = 21
  (see `eigTests` / `ddres_smoke`).
-/
import RealFPMathlib.LinEig128
import RealFPMathlib.Examples.MatrixPD

open Interval64 Interval64.Lin RealFP.Lin RealFP.Mat Matrix

namespace RealFP.Examples.LinEig128

def hq (i j : ℕ) : ℚ := 1 / ((i : ℚ) + j + 1)

theorem hilbert_eq (n : ℕ) : RealFP.Examples.MatrixPD.hilbert n =
    Matrix.of fun i j : Fin n => ((hq i j : ℚ) : ℝ) := by
  ext i j; simp [RealFP.Examples.MatrixPD.hilbert, hq]

theorem hilbert_symm (n : ℕ) :
    (Matrix.of fun i j : Fin n => ((hq i j : ℚ) : ℝ))ᵀ =
      Matrix.of fun i j : Fin n => ((hq i j : ℚ) : ℝ) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, hq]
  field_simp
  ring

theorem h12_pd_check : eigIsPD128 (ratMat128 12 hq) = true := by
  native_decide

/-- The 12 × 12 Hilbert matrix is positive definite. -/
theorem hilbert12_posDef : (RealFP.Examples.MatrixPD.hilbert 12).PosDef := by
  rw [hilbert_eq]
  exact posDef_of_eigIsPD128 h12_pd_check (hilbert_symm 12) (ratMat128_mem 12 hq)

end RealFP.Examples.LinEig128
