/-
Pure linear algebra behind the verified determinant (`RealFPMathlib.LinDet`).

* `abs_det_le_prod_rowsum` : `|det B| ≤ ∏ᵢ Σⱼ |B i j|`.
* `det_one_sub_bounds` : if every absolute row sum of `C` is `≤ a < 1`, then
  `(1 - a)ⁿ ≤ det (1 - C) ≤ (1 + a)ⁿ`.
-/
import RealFPMathlib.LinAlg
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

open Matrix Finset

namespace RealFP.Lin

variable {n : ℕ}

theorem abs_det_le_prod_colsum (B : Matrix (Fin n) (Fin n) ℝ) :
    |B.det| ≤ ∏ i, ∑ j, |B j i| := by
  rw [Matrix.det_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, B (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i, B (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, |B (σ i) i| := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, Finset.abs_prod]
    _ = ∑ f ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).map
          ⟨fun σ : Equiv.Perm (Fin n) => (⇑σ : Fin n → Fin n), DFunLike.coe_injective⟩,
          ∏ i, |B (f i) i| := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ f : Fin n → Fin n, ∏ i, |B (f i) i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun f _ _ => Finset.prod_nonneg fun i _ => abs_nonneg _)

theorem abs_det_le_prod_rowsum (B : Matrix (Fin n) (Fin n) ℝ) :
    |B.det| ≤ ∏ i, ∑ j, |B i j| := by
  have := abs_det_le_prod_colsum Bᵀ
  rwa [Matrix.det_transpose] at this

theorem rowsum_one_sub_le (C : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, |(1 - C) i j| ≤ 1 + ∑ j, |C i j| := by
  calc ∑ j, |(1 - C) i j| ≤ ∑ j, (|(1 : Matrix (Fin n) (Fin n) ℝ) i j| + |C i j|) :=
        Finset.sum_le_sum fun j _ => by rw [Matrix.sub_apply]; exact abs_sub _ _
    _ = 1 + ∑ j, |C i j| := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne (Ne.symm hj)])
          (by simp)]
        simp

theorem det_one_sub_ne_zero (C : Matrix (Fin n) (Fin n) ℝ) {a : ℝ} (ha : a < 1)
    (h : ∀ i, ∑ j, |C i j| ≤ a) : (1 - C).det ≠ 0 :=
  det_ne_zero_of_rowsum 1 (1 - C) fun i => by
    simp only [Matrix.one_mul, sub_sub_cancel]; exact lt_of_le_of_lt (h i) ha

theorem det_one_sub_pos (C : Matrix (Fin n) (Fin n) ℝ) {a : ℝ} (ha : a < 1)
    (h : ∀ i, ∑ j, |C i j| ≤ a) : 0 < (1 - C).det := by
  set f : ℝ → ℝ := fun t => (1 - t • C).det
  have hf : Continuous f := by
    refine Continuous.matrix_det ?_
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht
    refine det_one_sub_ne_zero (t • C) ha fun i => ?_
    calc ∑ j, |(t • C) i j| = t * ∑ j, |C i j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
      _ ≤ 1 * a := by
          have h0 : 0 ≤ ∑ j, |C i j| := Finset.sum_nonneg fun j _ => abs_nonneg _
          nlinarith [ht.1, ht.2, h i]
      _ = a := one_mul a
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = (1 - C).det := by simp [f]
  by_contra hle
  push Not at hle
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨by rw [h1]; exact hle, by rw [h0]; norm_num⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf.continuousOn hmem
  exact hne c hc hfc

theorem det_one_sub_le (C : Matrix (Fin n) (Fin n) ℝ) {a : ℝ}
    (h : ∀ i, ∑ j, |C i j| ≤ a) : (1 - C).det ≤ (1 + a) ^ n := by
  calc (1 - C).det ≤ |(1 - C).det| := le_abs_self _
    _ ≤ ∏ i, ∑ j, |(1 - C) i j| := abs_det_le_prod_rowsum _
    _ ≤ ∏ _i : Fin n, (1 + a) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
          (fun i _ => (rowsum_one_sub_le C i).trans (by linarith [h i]))
    _ = (1 + a) ^ n := by simp

theorem det_one_sub_ge (C : Matrix (Fin n) (Fin n) ℝ) {a : ℝ} (ha : a < 1)
    (h : ∀ i, ∑ j, |C i j| ≤ a) : (1 - a) ^ n ≤ (1 - C).det := by
  have hpos := det_one_sub_pos C ha h
  have hdet : IsUnit (1 - C).det := isUnit_iff_ne_zero.2 hpos.ne'
  set Y := (1 - C)⁻¹
  have hY : Y = 1 + C * Y := by
    have : (1 - C) * Y = 1 := Matrix.mul_nonsing_inv _ hdet
    rw [Matrix.sub_mul, Matrix.one_mul] at this
    rw [← this]; abel
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set s : Fin n → ℝ := fun i => ∑ j, |Y i j|
  have hs0 : ∀ i, 0 ≤ s i := fun i => Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ s ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set S := s i0
  have hrow : ∀ i, s i ≤ 1 + a * S := by
    intro i
    have hYij : ∀ j, |Y i j| ≤ |(1 : Matrix (Fin n) (Fin n) ℝ) i j| + ∑ k, |C i k| * |Y k j| := by
      intro j
      conv_lhs => rw [hY]
      rw [Matrix.add_apply, Matrix.mul_apply]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    calc s i ≤ ∑ j, (|(1 : Matrix (Fin n) (Fin n) ℝ) i j| + ∑ k, |C i k| * |Y k j|) :=
          Finset.sum_le_sum fun j _ => hYij j
      _ = 1 + ∑ k, |C i k| * s k := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne (Ne.symm hj)])
              (by simp)]
            simp
          · exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ ≤ 1 + ∑ k, |C i k| * S := by
          gcongr with k
          exact hmax k (Finset.mem_univ _)
      _ ≤ 1 + a * S := by
          rw [← Finset.sum_mul]
          linarith [mul_le_mul_of_nonneg_right (h i) (hs0 i0)]
  have hS : S * (1 - a) ≤ 1 := by have := hrow i0; linarith
  have hdY : Y.det ≤ S ^ n := by
    calc Y.det ≤ |Y.det| := le_abs_self _
      _ ≤ ∏ i, s i := abs_det_le_prod_rowsum Y
      _ ≤ ∏ _i : Fin n, S :=
          Finset.prod_le_prod₀ (fun i _ => hs0 i) (fun i _ => hmax i (Finset.mem_univ _))
      _ = S ^ n := by simp
  have hprod : (1 - C).det * Y.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.det_one]
  have hYpos : 0 < Y.det := by
    by_contra hh; push Not at hh; nlinarith
  have ha1 : 0 ≤ 1 - a := by linarith
  have hS0 : 0 ≤ S := hs0 i0
  have hpow : (1 - a) ^ n * S ^ n ≤ 1 := by
    rw [← mul_pow, mul_comm]
    exact pow_le_one₀ (mul_nonneg hS0 ha1) hS
  have : (1 - a) ^ n * Y.det ≤ (1 - C).det * Y.det := by
    rw [hprod]
    calc (1 - a) ^ n * Y.det ≤ (1 - a) ^ n * S ^ n :=
          mul_le_mul_of_nonneg_left hdY (pow_nonneg ha1 n)
      _ ≤ 1 := hpow
  exact le_of_mul_le_mul_right this hYpos

end RealFP.Lin
