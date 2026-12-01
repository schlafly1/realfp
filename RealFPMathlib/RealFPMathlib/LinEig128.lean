/-
Soundness of the double-double residual eigenvalue check (`eigCheck128`).

The argument is the same as `eigCheck_sound`: `B = A X` is enclosed by
`mulXP128`, `linCheck128` on the almost-orthogonal `X` encloses
`C = X⁻¹ A X`, and Gershgorin disks of that enclosure contain every
eigenvalue (`eigenvalue_mem_ball`).
-/
import RealFPMathlib.LinEig
import RealFPMathlib.LinSolve128
import Interval64.LinEig128

open Interval64 Interval64.Mat Interval64.Lin Interval128
open Matrix Finset RealFP.Mat RealFP.I128 RealFP.Lin

noncomputable section

namespace RealFP.Lin

theorem mem_ofDD {n : ℕ} {X : DDRect} (hf : allFiniteDD X (n * n) = true) :
    (IMat128.ofDD n X).Mem (rmatDD n n X) := by
  intro i j
  have : (IMat128.ofDD n X).get i j = X.ent n i j := get_ofFn128 i.isLt j.isLt
  rw [this]
  exact mem_R (A := IMat128.ofDD n X) (R := X) hf i j

theorem fget_mulXPSpec128_word {A : IMat128} {X : DDRect} {i l r : ℕ}
    (hi : i < A.n) (hl : l < A.n) (hr : r < 4) :
    fget (mulXPSpec128 A X) (4 * (i * A.n + l) + r) =
      (if r = 0 then (axEnt128 A X i l).lh
       else if r = 1 then (axEnt128 A X i l).ll
       else if r = 2 then (axEnt128 A X i l).uh
       else (axEnt128 A X i l).ul) := by
  have hidx : 4 * (i * A.n + l) + r < 4 * (A.n * A.n) := by
    have := idx_lt' (m := A.n) hi hl; nlinarith
  have hp : (4 * (i * A.n + l) + r) / 4 = i * A.n + l := by omega
  have hm : (4 * (i * A.n + l) + r) % 4 = r := by omega
  simp only [mulXPSpec128, fget_ofFn hidx, hp, hm, idx_div hl, idx_mod hl]

theorem Interval128.eq_iff (X Y : Interval128) :
    X = Y ↔ X.lh = Y.lh ∧ X.ll = Y.ll ∧ X.uh = Y.uh ∧ X.ul = Y.ul := by
  cases X; cases Y; simp

theorem mulXP128_get {A : IMat128} {X : DDRect} {i l : ℕ} (hi : i < A.n) (hl : l < A.n) :
    (mulXP128 A X).get i l = axEnt128 A X i l := by
  simp only [mulXP128]
  rw [get_ofFnRect128 hi hl]
  simp only [mulXPOut128]
  rw [Interval128.eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using fget_mulXPSpec128_word hi hl (r := 0) (by decide)
  · simpa using fget_mulXPSpec128_word hi hl (r := 1) (by decide)
  · simpa using fget_mulXPSpec128_word hi hl (r := 2) (by decide)
  · simpa using fget_mulXPSpec128_word hi hl (r := 3) (by decide)

theorem mulXP128_cols (A : IMat128) (X : DDRect) : (mulXP128 A X).cols = A.n := rfl

theorem mem_mulXP128 {A : IMat128} {X : DDRect} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (hX : allFiniteDD X (A.n * A.n) = true) (i l : Fin A.n) :
    (A' * rmatDD A.n A.n X) i l ∈ toSet ((mulXP128 A X).get i l) := by
  rw [mulXP128_get i.isLt l.isLt, Matrix.mul_apply, sum_fin_mul, axEnt128]
  refine mem_idot128 A.n (fun k hk => ?_) (fun k hk => ?_)
  · simp only [extV, hk, ↓reduceDIte]; exact hA i ⟨k, hk⟩
  · simp only [extV, hk, ↓reduceDIte]
    exact mem_R (A := IMat128.ofDD A.n X) (R := X) hX ⟨k, hk⟩ l

theorem mem_mulXP128_rect {A : IMat128} {X : DDRect} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (hX : allFiniteDD X (A.n * A.n) = true) :
    (mulXP128 A X).Mem (n := A.n) (A' * rmatDD A.n A.n X) :=
  fun i l => mem_mulXP128 hA hX i (Fin.cast (mulXP128_cols A X) l)

theorem eigC128_get {A : IMat128} {c : EigCert128} {i j : ℕ} (hi : i < A.n) (hj : j < A.n) :
    (eigC128 A c).getD (i * A.n + j) zeroI =
      enclOf A.n (linOut128 (IMat128.ofDD A.n c.X) (mulXP128 A c.X) c.R c.Xt c.D) i j := by
  simp only [eigC128, getD_ofFn (idx_lt hi hj), idx_div hj, idx_mod hj]

theorem eigEncl128_get {A : IMat128} {c : EigCert128} {i : ℕ} (hi : i < A.n) :
    (eigEncl128 A c).getD i zeroI = gEncl A.n (eigC128 A c) i := by
  simp only [eigEncl128, getD_ofFn hi]

theorem eigCheck128_sound {A : IMat128} {c : EigCert128} (h : eigCheck128 A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    ∃ i : Fin A.n, μ ∈ (eigEncl128 A c).getD i.val zeroI := by
  rcases Nat.eq_zero_or_pos A.n with hn | hn
  · obtain ⟨v, -, hv0⟩ := hμ.exists_hasEigenvector
    exact absurd (funext fun i =>
      (Nat.not_lt_zero i.val (by rw [← hn]; exact i.isLt)).elim) hv0
  have ⟨hXfin, hlin, hg⟩ : allFiniteDD c.X (A.n * A.n) = true ∧
      linCheck128 (IMat128.ofDD A.n c.X) (mulXP128 A c.X) c.R c.Xt c.D = true ∧
      gFinite A.n (eigC128 A c) = true := by
    have h0 : (A.n == 0) = false := by
      apply Bool.eq_false_iff.2
      intro hb
      exact hn.ne' (beq_iff_eq.1 hb)
    simp only [eigCheck128] at h
    rw [h0, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨h1, h2, h3⟩
  set X' := rmatDD A.n A.n c.X
  set B' := A' * X'
  have hXm : (IMat128.ofDD A.n c.X).Mem X' := mem_ofDD hXfin
  have hB : (mulXP128 A c.X).Mem (n := A.n) B' := mem_mulXP128_rect hA hXfin
  have hs := linCheck128_sound hlin hXm hB
  have hC : ∀ i j : Fin A.n,
      (X'⁻¹ * A' * X') i j ∈ (eigC128 A c).getD (i * A.n + j) zeroI := by
    intro i j
    have : X'⁻¹ * A' * X' = X'⁻¹ * B' := by simp [B', Matrix.mul_assoc]
    rw [this, eigC128_get i.isLt j.isLt]
    exact (hs.2 i j).1
  have hμC : Module.End.HasEigenvalue (Matrix.toLin' (X'⁻¹ * A' * X')) μ :=
    hasEigenvalue_conj hs.1 hμ
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμC
  refine ⟨k, ?_⟩
  rw [eigEncl128_get k.isLt]
  have hk' : μ ∈ Metric.closedBall ((X'⁻¹ * A' * X') k k)
      (∑ j ∈ univ.erase k, |(X'⁻¹ * A' * X') k j|) := by
    simpa [Real.norm_eq_abs] using hk
  exact mem_gEncl hC hg hk'

theorem ev_mem_of_eigCheck128 {A : IMat128} {c : EigCert128} (h : eigCheck128 A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') (i : Fin A.n) :
    ∃ j : Fin A.n,
      (isHermitian_of_symm hsym).eigenvalues i ∈ (eigEncl128 A c).getD j.val zeroI :=
  eigCheck128_sound h hA (hasEigenvalue_eigenvalues (isHermitian_of_symm hsym) i)

theorem lamMin_ge_of_lamMinGe128 {A : IMat128} {s : ℚ} (h : lamMinGe128 A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : (s : ℝ) ≤ μ := by
  simp only [lamMinGe128, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hc, hb⟩ := h
  obtain ⟨i, hi⟩ := eigCheck128_sound hc hA hμ
  have hlo := hb i i.isLt
  exact ge_of_mem_loGe hi hlo

theorem lamMax_le_of_lamMaxLe128 {A : IMat128} {s : ℚ} (h : lamMaxLe128 A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : μ ≤ (s : ℝ) := by
  simp only [lamMaxLe128, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hc, hb⟩ := h
  obtain ⟨i, hi⟩ := eigCheck128_sound hc hA hμ
  have hhi := hb i i.isLt
  exact le_of_mem_hiLe (by exact hi) hhi

theorem posDef_of_eigIsPD128 {A : IMat128} (h : eigIsPD128 A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') : A'.PosDef := by
  simp only [eigIsPD128, Bool.and_eq_true, eigPos, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hc, hp⟩ := h
  refine (isHermitian_of_symm hsym).posDef_iff_eigenvalues_pos.2 fun i => ?_
  obtain ⟨j, hj⟩ := ev_mem_of_eigCheck128 hc hsym hA i
  have hsz : (eigEncl128 A (mkEigCert128 A)).size = A.n := by simp [eigEncl128]
  have hlo : 0 < ((eigEncl128 A (mkEigCert128 A)).getD j.val zeroI).lo :=
    hp j (by rw [hsz]; exact j.isLt)
  exact pos_of_mem_lo hj hlo

theorem ev_mem_of_eigOK128 {A : IMat128} (h : eigOK128 A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    ∃ i : Fin A.n, μ ∈ (eigI128 A).getD i.val zeroI := by
  simp only [eigOK128, eigI128] at h ⊢
  exact eigCheck128_sound h hA hμ

end RealFP.Lin
