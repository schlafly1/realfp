/-
The opt-in GPU path (`docs/LINALG.md`, "GPU"). `native_decide` on the `…Gpu` checks runs the
GPU kernels when a CUDA GPU is usable and the CPU kernels otherwise (same bits either way);
the real-number statements follow from `RealFP.Lin.*Gpu` theorems (standard axioms only).
Under `native_decide`, a GPU run trusts the GPU kernel, the CUDA driver and NVRTC, in the same
way the CPU path trusts the C kernel; set `REALFP_NO_GPU=1` to keep the GPU out.

* `hilbert8_invertible_gpu`, `hilbert8_posDef_gpu` : binary64 (`solveCheckGpu`, `eigIsPDGpu`).
* `hilbert12_invertible_gpu`, `hilbert12_posDef_gpu` : double-double (`…128Gpu`).
* `hilbert8_posDef_count_gpu`, `hilbert6_invertible_sv_gpu` : eigenvalue counting and
  singular values on the GPU (`eigCountPDGpu`, `svMinGtGpu`; `Interval64.LinGpu2`).
-/
import RealFPMathlib.LinGpu
import RealFPMathlib.LinGpu2
import RealFPMathlib.Examples.LinEig128

open Interval64 Interval64.Lin RealFP.Lin RealFP.Mat Matrix

namespace RealFP.Examples.LinGpu

open RealFP.Examples.LinEig128 (hq hilbert_eq hilbert_symm)

theorem h8_inv_check : solveCheckGpu (ratMat 8 hq) (IRect.eye 8) = true := by native_decide

theorem h8_pd_check : eigIsPDGpu (ratMat 8 hq) = true := by native_decide

theorem h12_inv_check : solveCheck128Gpu (ratMat128 12 hq) (IRect128.eye 12) = true := by
  native_decide

theorem h12_pd_check : eigIsPD128Gpu (ratMat128 12 hq) = true := by native_decide

/-- The 8 × 8 Hilbert matrix is invertible (binary64 GPU path). -/
theorem hilbert8_invertible_gpu : (RealFP.Examples.MatrixPD.hilbert 8).det ≠ 0 := by
  rw [hilbert_eq]
  have hB : (IRect.eye 8).Mem (n := 8)
      (Matrix.of fun i j => (1 : Matrix (Fin 8) (Fin 8) ℝ) i (Fin.cast (eye_cols 8) j)) :=
    fun i j => one_mem_eye 8 i j
  exact det_ne_zero_of_solveCheckGpu h8_inv_check (ratMat_mem 8 hq) hB

/-- The 8 × 8 Hilbert matrix is positive definite (binary64 GPU path). -/
theorem hilbert8_posDef_gpu : (RealFP.Examples.MatrixPD.hilbert 8).PosDef := by
  rw [hilbert_eq]
  exact posDef_of_eigIsPDGpu h8_pd_check (hilbert_symm 8) (ratMat_mem 8 hq)

/-- The 12 × 12 Hilbert matrix is invertible (double-double GPU path). -/
theorem hilbert12_invertible_gpu : (RealFP.Examples.MatrixPD.hilbert 12).det ≠ 0 := by
  rw [hilbert_eq]
  exact det_ne_zero_of_solveCheck128Gpu h12_inv_check (ratMat128_mem 12 hq) (eye128_mem 12)

/-- The 12 × 12 Hilbert matrix is positive definite (double-double GPU path). -/
theorem hilbert12_posDef_gpu : (RealFP.Examples.MatrixPD.hilbert 12).PosDef := by
  rw [hilbert_eq]
  exact posDef_of_eigIsPD128Gpu h12_pd_check (hilbert_symm 12) (ratMat128_mem 12 hq)

theorem h8_count_check : eigCountPDGpu (ratMat 8 hq) = true := by native_decide

/-- The 8 × 8 Hilbert matrix is positive definite (eigenvalue counting, GPU path). -/
theorem hilbert8_posDef_count_gpu : (RealFP.Examples.MatrixPD.hilbert 8).PosDef := by
  rw [hilbert_eq]
  exact posDef_of_eigCountPDGpu h8_count_check (hilbert_symm 8) (ratMat_mem 8 hq)

theorem h6_sv_check : svMinGtGpu (ratMat 6 hq) (1 / 10 ^ 7) = true := by native_decide

/-- The 6 × 6 Hilbert matrix is invertible (`σ_min > 10⁻⁷`, singular values on the GPU path). -/
theorem hilbert6_invertible_sv_gpu : (RealFP.Examples.MatrixPD.hilbert 6).det ≠ 0 := by
  rw [hilbert_eq]
  exact det_ne_zero_of_svMinGtGpu h6_sv_check (ratMat_mem 6 hq)

end RealFP.Examples.LinGpu
