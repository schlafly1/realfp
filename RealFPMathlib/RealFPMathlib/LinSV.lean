/-
Soundness of verified singular-value bounds (`Interval64.Lin`, `Interval64/LinCount.lean`).

For every real `A' ∈ A` (no symmetry needed; `‖·‖` is the Euclidean norm, written with
dot products):

* `svMaxLt_sound` : `‖A' v‖² ≤ s² ‖v‖²` (so `‖A'‖₂ ≤ s`),
* `svMinGt_sound` : `s² ‖v‖² ≤ ‖A' v‖²` (so `σ_min(A') ≥ s`), and `det_ne_zero_of_svMinGt`,
* `cond2Le_sound` : `‖A' x‖² ‖y‖² ≤ c² ‖x‖² ‖A' y‖²` (so `cond₂(A') ≤ c`),
* `svBounds_sound`.
-/
import RealFPMathlib.LinSVAlg
import RealFPMathlib.LinCount

open Interval64 Interval64.Mat Interval64.Lin Matrix Finset RealFP.Mat

noncomputable section

namespace RealFP.Lin

theorem mem_jwI {A : IMat} {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') :
    (jwI A).Mem (jw A') := by
  intro i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  change i < A.n + A.n at hi
  change j < A.n + A.n at hj
  show jw A' ⟨i, hi⟩ ⟨j, hj⟩ ∈ (IMat.ofFn (A.n + A.n) _).get i j
  rw [get_ofFn hi hj]
  simp only [jw]
  by_cases h1 : i < A.n <;> by_cases h2 : j < A.n <;> simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
  · exact zeroI_mem
  · exact hA ⟨i, h1⟩ ⟨j - A.n, by omega⟩
  · exact hA ⟨j, h2⟩ ⟨i - A.n, by omega⟩
  · exact zeroI_mem

theorem not_between_of_card {ι : Type*} [Fintype ι] (ev : ι → ℝ) (a b : ℝ)
    (hb : (univ.filter fun i => a < ev i ∧ ev i < b).card = 0) (i : ι) : a < ev i → b ≤ ev i := by
  intro h
  by_contra h'
  have : i ∈ univ.filter fun i => a < ev i ∧ ev i < b := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h, lt_of_not_ge h'⟩
  rw [Finset.card_eq_zero.1 hb] at this
  simp at this

theorem abs_ge_aux (x s : ℝ) (hs : 0 < s) (h1 : x ≠ -s) (h2 : -s < x → s ≤ x) : s ≤ |x| := by
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · rw [abs_of_neg (by linarith)]; linarith
  · have := h2 h3
    rw [abs_of_pos (by linarith)]; exact this

/-- `svMaxLt A s` : `‖A' v‖² ≤ s² ‖v‖²` for every real `A' ∈ A` and every `v`. -/
theorem svMaxLt_sound {A : IMat} {s : ℚ} (h : svMaxLt A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (v : Fin A.n → ℝ) :
    (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v) ≤ (s : ℝ) ^ 2 * (v ⬝ᵥ v) := by
  simp only [svMaxLt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs, hm⟩ := h
  have hev := eigMaxLt_sound (A := jwI A) hm (A' := jw A') (jw_symm A') (mem_jwI hA)
  exact sv_upper A' s (by exact_mod_cast hs) hev v

/-- `svMinGt A s` : `s² ‖v‖² ≤ ‖A' v‖²` for every real `A' ∈ A` and every `v`. -/
theorem svMinGt_sound {A : IMat} {s : ℚ} (h : svMinGt A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (v : Fin A.n → ℝ) :
    (s : ℝ) ^ 2 * (v ⬝ᵥ v) ≤ (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v) := by
  simp only [svMinGt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs, hc⟩ := h
  have hsym := jw_symm A'
  have hJ := mem_jwI hA
  obtain ⟨c1, n1⟩ := countsOK_sound (A := jwI A) hc (A' := jw A') hsym hJ
    (List.mem_cons_self ..)
  obtain ⟨c2, n2⟩ := countsOK_sound (A := jwI A) hc (A' := jw A') hsym hJ
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hb := card_between _ c1 c2 n1
  rw [Nat.sub_self] at hb
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  refine sv_lower A' s hs'.le (fun i => ?_) v
  have hni := not_between_of_card _ _ _ hb i
  have h1 := n1 i
  push_cast at h1 hni
  exact abs_ge_aux _ _ hs' h1 hni

/-- `svMinGt A s` : every real `A' ∈ A` is invertible. -/
theorem det_ne_zero_of_svMinGt {A : IMat} {s : ℚ} (h : svMinGt A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') : A'.det ≠ 0 := by
  have hs : (0 : ℚ) < s := by
    simp only [svMinGt, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (exists_mulVec_eq_zero_iff (M := A')).2 hdet
  have := svMinGt_sound h hA v
  rw [hv, dotProduct_zero] at this
  have hvv : v ⬝ᵥ v = 0 := by
    have hs2 : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
    have hnn : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    nlinarith
  exact hv0 (dotProduct_self_eq_zero.1 hvv)

/-- `cond2Le A lo hi c` : `‖A' x‖² ‖y‖² ≤ c² ‖x‖² ‖A' y‖²` for all `x, y`, i.e.
    `cond₂(A') = σ_max / σ_min ≤ c`, for every real `A' ∈ A`. -/
theorem cond2Le_sound {A : IMat} {lo hi c : ℚ} (h : cond2Le A lo hi c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (x y : Fin A.n → ℝ) :
    (A' *ᵥ x) ⬝ᵥ (A' *ᵥ x) * (y ⬝ᵥ y) ≤ (c : ℝ) ^ 2 * (x ⬝ᵥ x) * ((A' *ᵥ y) ⬝ᵥ (A' *ᵥ y)) := by
  simp only [cond2Le, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hmin, hmax⟩, hc⟩ := h
  have hlo : (0 : ℚ) < lo := by
    simp only [svMinGt, Bool.and_eq_true, decide_eq_true_eq] at hmin; exact hmin.1
  have hhi : (0 : ℚ) < hi := by
    simp only [svMaxLt, Bool.and_eq_true, decide_eq_true_eq] at hmax; exact hmax.1
  have u := svMaxLt_sound hmax hA x
  have l := svMinGt_sound hmin hA y
  have hyy : 0 ≤ y ⬝ᵥ y := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hc' : (hi : ℝ) ≤ c * lo := by exact_mod_cast hc
  have hhi' : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hc2 : (hi : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (lo : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ hi := hhi'.le
    nlinarith
  calc (A' *ᵥ x) ⬝ᵥ (A' *ᵥ x) * (y ⬝ᵥ y) ≤ (hi : ℝ) ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) :=
        mul_le_mul_of_nonneg_right u hyy
    _ ≤ (c : ℝ) ^ 2 * (lo : ℝ) ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
        have := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hxx hyy)
        nlinarith
    _ = (c : ℝ) ^ 2 * (x ⬝ᵥ x) * ((lo : ℝ) ^ 2 * (y ⬝ᵥ y)) := by ring
    _ ≤ (c : ℝ) ^ 2 * (x ⬝ᵥ x) * ((A' *ᵥ y) ⬝ᵥ (A' *ᵥ y)) :=
        mul_le_mul_of_nonneg_left l (mul_nonneg (sq_nonneg _) hxx)

/-- `svBounds A = some (lo, hi)` : `‖A' v‖² ≤ hi² ‖v‖²`, and (when `lo ≠ 0`)
    `lo² ‖v‖² ≤ ‖A' v‖²`, for every real `A' ∈ A`. -/
theorem svBounds_sound {A : IMat} {lo hi : ℚ} (h : svBounds A = some (lo, hi))
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (v : Fin A.n → ℝ) :
    (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v) ≤ (hi : ℝ) ^ 2 * (v ⬝ᵥ v) ∧
      (lo ≠ 0 → (lo : ℝ) ^ 2 * (v ⬝ᵥ v) ≤ (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v)) := by
  simp only [svBounds] at h
  split at h
  · split_ifs at h with hc
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
    subst h1; subst h2
    simp only [svBoundsCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨hmax, hmin⟩ := hc
    refine ⟨svMaxLt_sound hmax hA v, fun hne => ?_⟩
    rcases hmin with h0 | h1
    · exact absurd h0 hne
    · exact svMinGt_sound h1 hA v
  · cases h

end RealFP.Lin
