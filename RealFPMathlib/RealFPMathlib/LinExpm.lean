/-
Soundness of the verified matrix exponential (`Interval64.Lin`, core file
`Interval64/LinExpm.lean`).

* `exp_tail_le` : in a complete normed `ℝ`-algebra, `‖x‖ ≤ 1`, `0 < N` →
  `‖exp x - Σ_{k<N} x^k/k!‖ ≤ ‖x‖^N (N+1)/(N! N)` (from `Real.exp_bound`).
* `mem_mulII` : interval × interval matrix products enclose real products.
* `expm_mem` : if `expmCheck A s N q = true`, then for every real `A' ∈ A`, every entry of
  `NormedSpace.exp A'` lies in the matching entry of `expmEncl A s N q`.
-/
import RealFPMathlib.LinEig
import RealFPMathlib.Tight
import Interval64.LinExpm
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

open Interval64 Interval64.Mat Interval64.Lin Matrix Finset RealFP.Mat NormedSpace

noncomputable section

namespace RealFP.Lin

/-! ### Tail bound for the exponential series -/

theorem exp_tail_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (x : 𝔸) (hx : ‖x‖ ≤ 1) {N : ℕ} (hN : 0 < N) :
    ‖exp x - ∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • x ^ k‖ ≤
      ‖x‖ ^ N * (N.succ / (N.factorial * N)) := by
  have h1 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • x ^ k) (exp x) :=
    exp_series_hasSum_exp' (𝕂 := ℝ) x
  have h2 := (hasSum_nat_add_iff' N).2 h1
  have g1 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • ‖x‖ ^ k) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]; exact exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  have g2 := (hasSum_nat_add_iff' N).2 g1
  have hb := h2.norm_le_of_bounded g2 (fun k => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity))
  refine hb.trans ?_
  have he := Real.exp_bound (x := ‖x‖) (by rwa [abs_of_nonneg (norm_nonneg x)]) hN
  rw [abs_of_nonneg (norm_nonneg x)] at he
  have heq : ∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • ‖x‖ ^ k =
      ∑ m ∈ range N, ‖x‖ ^ m / m.factorial :=
    Finset.sum_congr rfl fun m _ => by rw [smul_eq_mul, div_eq_inv_mul]
  rw [heq]
  exact (le_abs_self _).trans he

/-! ### Matrix norm facts (`L∞` operator norm, local instances) -/

section Norms
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

theorem abs_entry_le_norm (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : |M i j| ≤ ‖M‖ := by
  have := Matrix.norm_apply_le_linfty_opNorm M i j
  rwa [Real.norm_eq_abs] at this

theorem norm_le_of_rows (M : Matrix (Fin n) (Fin n) ℝ) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i, ∑ j, |M i j| ≤ q) : ‖M‖ ≤ q := by
  rw [Matrix.linfty_opNorm_def]
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin n)), (∑ j, ‖M i j‖₊ : NNReal) ≤ q.toNNReal := by
    intro i _
    have : ((∑ j, ‖M i j‖₊ : NNReal) : ℝ) ≤ q := by
      rw [NNReal.coe_sum]; simpa [Real.norm_eq_abs] using h i
    exact (Real.le_toNNReal_iff_coe_le hq).2 this
  calc _ ≤ (q.toNNReal : ℝ) := NNReal.coe_le_coe.2 (Finset.sup_le hs)
    _ = q := Real.coe_toNNReal q hq

/-- Entrywise tail bound for the matrix exponential. -/
theorem exp_entry_tail (B : Matrix (Fin n) (Fin n) ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hrow : ∀ i, ∑ j, |B i j| ≤ q) {N : ℕ} (hN : 0 < N) (i j : Fin n) :
    |(exp B - ∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B ^ k) i j| ≤
      q ^ N * (N.succ / (N.factorial * N)) := by
  have hn := norm_le_of_rows B hq0 hrow
  refine (abs_entry_le_norm _ i j).trans ((exp_tail_le B (hn.trans hq1) hN).trans ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn N) (by positivity)

end Norms

/-! ### Entrywise membership with an explicit size -/

/-- `X` lies entrywise in `M` (indices `< n`). -/
def MemN (n : ℕ) (M : IMat) (X : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j : Fin n, X i j ∈ M.get i j

theorem fget_mulIISpec_lo {P Q : IMat} {i j : ℕ} (hi : i < P.n) (hj : j < P.n) :
    fget (mulIISpec P Q) (2 * (i * P.n + j)) = (mmEnt P Q i j).lo := by
  have hidx : 2 * (i * P.n + j) < 2 * (P.n * P.n) := by have := idx_lt hi hj; omega
  have hp : 2 * (i * P.n + j) / 2 = i * P.n + j := by omega
  have h0 : 2 * (i * P.n + j) % 2 = 0 := by omega
  simp only [mulIISpec, fget_ofFn hidx, hp, h0, idx_div hj, idx_mod hj, ↓reduceIte]

theorem fget_mulIISpec_hi {P Q : IMat} {i j : ℕ} (hi : i < P.n) (hj : j < P.n) :
    fget (mulIISpec P Q) (2 * (i * P.n + j) + 1) = (mmEnt P Q i j).hi := by
  have hidx : 2 * (i * P.n + j) + 1 < 2 * (P.n * P.n) := by have := idx_lt hi hj; omega
  have hp : (2 * (i * P.n + j) + 1) / 2 = i * P.n + j := by omega
  have h1 : (2 * (i * P.n + j) + 1) % 2 = 1 := by omega
  simp only [mulIISpec, fget_ofFn hidx, hp, h1, idx_div hj, idx_mod hj, one_ne_zero, ↓reduceIte]

theorem mulII_get {P Q : IMat} {i j : ℕ} (hi : i < P.n) (hj : j < P.n) :
    (mulII P Q).get i j = mmEnt P Q i j := by
  have hidx : i * P.n + j < P.n * P.n := idx_lt hi hj
  simp only [IMat.get, mulII, fget_ofFn hidx, mulIIOut]
  rw [fget_mulIISpec_lo hi hj, fget_mulIISpec_hi hi hj]

theorem mem_mulII {n : ℕ} {P Q : IMat} {X Y : Matrix (Fin n) (Fin n) ℝ} (hP : P.n = n)
    (hX : MemN n P X) (hY : MemN n Q Y) : MemN n (mulII P Q) (X * Y) := by
  subst hP
  intro i j
  rw [mulII_get i.isLt j.isLt, Matrix.mul_apply, sum_fin_mul]
  refine mem_idot P.n (fun k hk => ?_) (fun k hk => ?_)
  · simp only [extV, hk, ↓reduceDIte]; exact hX i ⟨k, hk⟩
  · simp only [extV, hk, ↓reduceDIte]; exact hY ⟨k, hk⟩ j

theorem mem_ofRat' (q : ℚ) {x : ℝ} (h : x = q) : x ∈ ofRat q := h ▸ mem_toSet_ofRat q

/-! ### Scaling, Taylor terms, squaring -/

theorem mem_expmScale {A : IMat} {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : MemN A.n A A')
    (s : ℕ) : MemN A.n (expmScale A s) (((2 : ℝ) ^ s)⁻¹ • A') := by
  intro i j
  rw [expmScale, get_ofFn i.isLt j.isLt, Matrix.smul_apply, smul_eq_mul, mul_comm]
  exact Iv.mem_mul (hA i j) (mem_ofRat' _ (by push_cast; ring))

/-- The real Taylor term `B^k / k!`. -/
def tTerm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((k.factorial : ℝ)⁻¹) • B ^ k

theorem tTerm_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    tTerm B (k + 1) = ((k : ℝ) + 1)⁻¹ • (tTerm B k * B) := by
  simp only [tTerm, Matrix.smul_mul, smul_smul, pow_succ, Nat.factorial_succ]
  congr 1
  push_cast
  rw [mul_inv]

theorem expmTS_fst_n (B : IMat) (k : ℕ) : (expmTS B k).1.n = B.n := by cases k <;> rfl
theorem expmTS_snd_n (B : IMat) (k : ℕ) : (expmTS B k).2.n = B.n := by cases k <;> rfl

theorem mem_expmTS {B : IMat} {B' : Matrix (Fin B.n) (Fin B.n) ℝ} (hB : MemN B.n B B') :
    ∀ k, MemN B.n (expmTS B k).1 (∑ m ∈ range k, tTerm B' m) ∧
      MemN B.n (expmTS B k).2 (tTerm B' k)
  | 0 => by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · simp only [expmTS, get_ofFn i.isLt j.isLt, Finset.range_zero, Finset.sum_empty,
        Matrix.zero_apply]
      exact zeroI_mem
    · simp only [expmTS, eyeM, get_ofFn i.isLt j.isLt, tTerm, Nat.factorial_zero, Nat.cast_one,
        inv_one, pow_zero, one_smul, Matrix.one_apply]
      by_cases h : i = j
      · have : (i : ℕ) = j := congrArg Fin.val h
        simp only [h, ↓reduceIte]; exact RealFP.mem_one
      · have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
        simp only [h, ↓reduceIte, this]; exact zeroI_mem
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := mem_expmTS hB k
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · simp only [expmTS, get_ofFn i.isLt j.isLt, Finset.sum_range_succ, Matrix.add_apply]
      exact Iv.add_mem (ih1 i j) (ih2 i j)
    · simp only [expmTS, expmNext, get_ofFn i.isLt j.isLt]
      rw [tTerm_succ, Matrix.smul_apply, smul_eq_mul, mul_comm]
      refine Iv.mem_mul (mem_mulII (expmTS_snd_n B k) ih2 hB i j) (mem_ofRat' _ ?_)
      push_cast; ring

theorem expmSq_n : ∀ (j : ℕ) (E : IMat), (expmSq j E).n = E.n
  | 0, _ => rfl
  | j + 1, E => (expmSq_n j (mulII E E)).trans rfl

theorem mem_expmSq {n : ℕ} : ∀ (j : ℕ) {E : IMat} {X : Matrix (Fin n) (Fin n) ℝ}, E.n = n →
    MemN n E X → MemN n (expmSq j E) (X ^ (2 ^ j))
  | 0, _, _, _, hX => by simpa [expmSq] using hX
  | j + 1, E, X, hE, hX => by
    have h := mem_expmSq j (E := mulII E E) (X := X * X) hE (mem_mulII hE hX hX)
    have : (X * X) ^ (2 ^ j) = X ^ (2 ^ (j + 1)) := by
      rw [← pow_two, ← pow_mul, pow_succ, mul_comm]
    rw [this] at h
    exact h

theorem factN_eq : ∀ k, factN k = k.factorial
  | 0 => rfl
  | k + 1 => by rw [factN, factN_eq k, Nat.factorial_succ]

/-! ### The check -/

theorem mem_expmE0 {B : IMat} {B' : Matrix (Fin B.n) (Fin B.n) ℝ} (hB : MemN B.n B B')
    {N : ℕ} {q : ℚ} (h : expmOK B N q = true) : MemN B.n (expmE0 B N q) (exp B') := by
  simp only [expmOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hN, hq1⟩, hrn⟩, hri⟩, hrows⟩ := h
  -- row sums
  have hrow : ∀ i, ∑ j, |B' i j| ≤ (q : ℝ) := by
    intro i
    have hm : (∑ j, |B' i j|) ∈ rowAbs B i := by
      rw [rowAbs, sum_fin]
      refine mem_isum B.n fun k hk => ?_
      simp only [extV, hk, ↓reduceDIte]
      exact mem_abs (hB i ⟨k, hk⟩)
    exact le_of_mem_hiLe hm (hrows i i.isLt)
  rcases Nat.eq_zero_or_pos B.n with h0 | hpos
  · intro i; exact absurd i.isLt (by omega)
  have hq0 : (0 : ℝ) ≤ q := (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (hrow ⟨0, hpos⟩)
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  intro i j
  have ht := exp_entry_tail B' hq0 hq1' hrow hN i j
  have hS : MemN B.n (expmTS B N).1 (∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B' ^ k) :=
    (mem_expmTS hB N).1
  have hτ : (q : ℝ) ^ N * (N.succ / (N.factorial * N)) = ((expmTau N q : ℚ) : ℝ) := by
    simp only [expmTau, factN_eq]; push_cast; ring
  have hle : |(exp B' - ∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B' ^ k) i j| ≤
      (expmRad N q).toReal := by
    have hm : ((expmTau N q : ℚ) : ℝ) ∈ ofRat (expmTau N q) := mem_ofRat' _ rfl
    rw [hτ] at ht
    exact ht.trans (le_of_mem_hi hm hrn hri)
  rw [expmE0, get_ofFn i.isLt j.isLt]
  have he : exp B' i j = (∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B' ^ k) i j +
      (exp B' - ∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B' ^ k) i j := by
    rw [Matrix.sub_apply]; ring
  rw [he]
  exact Iv.add_mem (hS i j) (mem_dI hrn hri hle)

/-- **Soundness of the matrix exponential.** If `expmCheck A s N q = true`, then for every real
    matrix `A'` in the interval matrix `A`, each entry of `exp A'` (Mathlib's
    `NormedSpace.exp`, the matrix exponential) lies in the matching entry of
    `expmEncl A s N q`. -/
theorem expm_mem {A : IMat} {s N : ℕ} {q : ℚ} (h : expmCheck A s N q = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (i j : Fin A.n) :
    exp A' i j ∈ (expmEncl A s N q).get i j := by
  have hB : MemN A.n (expmScale A s) (((2 : ℝ) ^ s)⁻¹ • A') := mem_expmScale hA s
  have hE0 : MemN A.n (expmE0 (expmScale A s) N q) (exp (((2 : ℝ) ^ s)⁻¹ • A')) :=
    mem_expmE0 (B := expmScale A s) hB h
  have hsq := mem_expmSq s (n := A.n) (E := expmE0 (expmScale A s) N q) rfl hE0
  have hexp : exp A' = exp (((2 : ℝ) ^ s)⁻¹ • A') ^ (2 ^ s) := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), one_smul]
  rw [hexp]
  exact hsq i j

theorem expmTry_spec {A : IMat} {N : ℕ} {q : ℚ} :
    ∀ (t s0 : ℕ) {s N' : ℕ} {q' : ℚ} {E : IMat}, expmTry A N q s0 t = some (s, N', q', E) →
      expmCheck A s N' q' = true ∧ E = expmEncl A s N' q'
  | 0, _, _, _, _, _, h => by simp [expmTry] at h
  | t + 1, s0, s, N', q', E, h => by
    unfold expmTry at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨hc, rfl⟩
    · exact expmTry_spec t (s0 + 1) h

/-- `expm?` returns a sound enclosure. -/
theorem expm?_mem {A : IMat} {s N : ℕ} {q : ℚ} {E : IMat} (h : expm? A = some (s, N, q, E))
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (i j : Fin A.n) :
    exp A' i j ∈ E.get i j := by
  obtain ⟨hc, rfl⟩ := expmTry_spec 3 _ h
  exact expm_mem hc hA i j

/-- `expmWithin A bnds = true` (e.g. by `native_decide`) → for every real `A' ∈ A` and every
    `(i, j, lo, hi) ∈ bnds`, `lo ≤ (exp A') i j ≤ hi`. -/
theorem bounds_of_expmWithin {A : IMat} {bnds : List Bound} (h : expmWithin A bnds = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') :
    ∀ (i j : Fin A.n) (lo hi : ℚ), ((i : ℕ), (j : ℕ), lo, hi) ∈ bnds →
      (lo : ℝ) ≤ exp A' i j ∧ exp A' i j ≤ (hi : ℝ) := by
  intro i j lo hi hmem
  unfold expmWithin at h
  split at h
  · rename_i s N q E he
    have hx := expm?_mem he hA i j
    simp only [expmBoundsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h _ hmem
    exact ⟨ge_of_mem_loGe hx h1, le_of_mem_hiLe hx h2⟩
  · exact absurd h (by simp)

end RealFP.Lin
