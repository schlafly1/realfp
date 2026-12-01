/-
Soundness of the opt-in GPU path (`Interval64.LinGpu`, `Interval64.LinGpu128`).

Every GPU check is definitionally the CPU check (the GPU kernels are attached to the same
Lean specifications by `@[implemented_by]`), so these theorems are the CPU theorems
(`linCheck_sound`, `eigCheck_sound`, `posDef_of_eigIsPD`, … and the `128` versions) restated
for the GPU names. The binary64 `…Gpu` convenience functions build their (untrusted)
certificates with GPU helpers, so their theorems go through the check on that certificate.
-/
import RealFPMathlib.LinEig128
import Interval64.LinGpu128

open Interval64 Interval64.Mat Interval64.Lin Interval128
open Matrix Finset RealFP.Mat RealFP.I128 RealFP.Lin

namespace RealFP.Lin

/-! ### binary64 -/

theorem linCheckGpu_sound {A : IMat} {B : IRect} {R Xt D : FloatArray}
    (h : linCheckGpu A B R Xt D = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin A.n) (l : Fin B.cols),
      (A'⁻¹ * B') i l ∈ enclOf B.cols (linOutGpu A B R Xt D) i l ∧
      |(A'⁻¹ * B') i l - (fget Xt (i * B.cols + l)).toReal| < (fget D l).toReal :=
  linCheck_sound (linCheckGpu_eq ▸ h) hA hB

theorem det_ne_zero_of_solveCheckGpu {A : IMat} {B : IRect} (h : solveCheckGpu A B = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') {B' : Matrix (Fin A.n) (Fin B.cols) ℝ}
    (hB : B.Mem B') : A'.det ≠ 0 :=
  det_ne_zero_of_linCheck (A := A) (B := B) h hA hB

theorem bounds_of_solveWithinGpu {A : IMat} {B : IRect} {bnds : List Bound}
    (h : solveWithinGpu A B bnds = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' X : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') (hX : A' * X = B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin A.n) (l : Fin B.cols) (lo hi : ℚ), ((i : ℕ), (l : ℕ), lo, hi) ∈ bnds →
      (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) :=
  bounds_of_certWithin (c := mkLinCertGpu A B) h hA hB hX

theorem eigCheckGpu_sound {A : IMat} {c : EigCert} (h : eigCheckGpu A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    ∃ i : Fin A.n, μ ∈ (eigEnclGpu A c).getD i.val zeroI :=
  eigCheck_sound (eigCheckGpu_eq ▸ h) hA hμ

theorem ev_mem_of_eigOKGpu {A : IMat} (h : eigOKGpu A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    ∃ i : Fin A.n, μ ∈ (eigIGpu A).getD i.val zeroI :=
  eigCheckGpu_sound h hA hμ

theorem lamMin_ge_of_lamMinGeGpu {A : IMat} {s : ℚ} (h : lamMinGeGpu A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : (s : ℝ) ≤ μ := by
  simp only [lamMinGeGpu, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hc, hb⟩ := h
  obtain ⟨i, hi⟩ := eigCheckGpu_sound hc hA hμ
  exact ge_of_mem_loGe hi (hb i i.isLt)

theorem lamMax_le_of_lamMaxLeGpu {A : IMat} {s : ℚ} (h : lamMaxLeGpu A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : μ ≤ (s : ℝ) := by
  simp only [lamMaxLeGpu, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hc, hb⟩ := h
  obtain ⟨i, hi⟩ := eigCheckGpu_sound hc hA hμ
  exact le_of_mem_hiLe (by exact hi) (hb i i.isLt)

theorem posDef_of_eigIsPDGpu {A : IMat} (h : eigIsPDGpu A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') : A'.PosDef := by
  simp only [eigIsPDGpu, Bool.and_eq_true, eigPos, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hc, hp⟩ := h
  refine (isHermitian_of_symm hsym).posDef_iff_eigenvalues_pos.2 fun i => ?_
  obtain ⟨j, hj⟩ := ev_mem_of_eigCheck (eigCheckGpu_eq ▸ hc) hsym hA i
  have hsz : (eigEnclGpu A (mkEigCertGpu A)).size = A.n := by simp [eigEnclGpu]
  have hlo : 0 < ((eigEnclGpu A (mkEigCertGpu A)).getD j.val zeroI).lo :=
    hp j (by rw [hsz]; exact j.isLt)
  exact pos_of_mem_lo hj hlo

/-! ### double-double (definitionally the CPU functions, certificates included) -/

theorem linCheck128Gpu_sound {A : IMat128} {B : IRect128} {R Xt : DDRect} {D : FloatArray}
    (h : linCheck128Gpu A B R Xt D = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') : A'.det ≠ 0 :=
  det_ne_zero_of_linCheck128 (linCheck128Gpu_eq ▸ h) hA hB

theorem det_ne_zero_of_solveCheck128Gpu {A : IMat128} {B : IRect128}
    (h : solveCheck128Gpu A B = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') : A'.det ≠ 0 :=
  det_ne_zero_of_solveCheck128 (A := A) (B := B) h hA hB

theorem eigCheck128Gpu_sound {A : IMat128} {c : EigCert128} (h : eigCheck128Gpu A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    ∃ i : Fin A.n, μ ∈ (eigEncl128Gpu A c).getD i.val zeroI :=
  eigCheck128_sound (eigCheck128Gpu_eq ▸ h) hA hμ

theorem lamMin_ge_of_lamMinGe128Gpu {A : IMat128} {s : ℚ} (h : lamMinGe128Gpu A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : (s : ℝ) ≤ μ :=
  lamMin_ge_of_lamMinGe128 (lamMinGe128Gpu_eq ▸ h) hA hμ

theorem lamMax_le_of_lamMaxLe128Gpu {A : IMat128} {s : ℚ} (h : lamMaxLe128Gpu A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : μ ≤ (s : ℝ) :=
  lamMax_le_of_lamMaxLe128 (lamMaxLe128Gpu_eq ▸ h) hA hμ

theorem posDef_of_eigIsPD128Gpu {A : IMat128} (h : eigIsPD128Gpu A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') : A'.PosDef :=
  posDef_of_eigIsPD128 (eigIsPD128Gpu_eq ▸ h) hsym hA

end RealFP.Lin
