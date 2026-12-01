/-
Pure linear algebra behind the verified linear-system certificate (`RealFPMathlib.LinSolve`).

* `abs_lt_of_fixed` : if `e = z + C e` and `|z i| + (Σ_j |C i j|) δ < δ` with `δ > 0` for all
  `i`, then `|e i| < δ` for all `i`.
* `det_ne_zero_of_rowsum` : if `Σ_j |(1 - R A) i j| < 1` for all `i`, then `det A ≠ 0`.
* `err_eq` : with `A X = B`, `X - Xt = R (B - A Xt) + (1 - R A) (X - Xt)`.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Matrix Finset

namespace RealFP.Lin

variable {n : ℕ}

theorem abs_lt_of_fixed (C : Matrix (Fin n) (Fin n) ℝ) (z e : Fin n → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (he : ∀ i, e i = z i + ∑ j, C i j * e j)
    (hc : ∀ i, |z i| + (∑ j, |C i j|) * δ < δ) : ∀ i, |e i| < δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro i; exact i.elim0
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |e i|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set M := |e i0|
  have hr : 0 ≤ ∑ j, |C i0 j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hM : M ≤ |z i0| + (∑ j, |C i0 j|) * M := by
    calc M = |z i0 + ∑ j, C i0 j * e j| := by rw [← he i0]
      _ ≤ |z i0| + |∑ j, C i0 j * e j| := abs_add_le _ _
      _ ≤ |z i0| + ∑ j, |C i0 j| * M := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ _)) (abs_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have h1 := hc i0
  have hz := abs_nonneg (z i0)
  have hrl : ∑ j, |C i0 j| < 1 := by
    by_contra hh; push Not at hh; nlinarith
  have hMl : M < δ := by nlinarith
  intro i
  exact lt_of_le_of_lt (hmax i (Finset.mem_univ _)) hMl

theorem det_ne_zero_of_rowsum (R A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i, ∑ j, |(1 - R * A) i j| < 1) : A.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hAv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).2 hd
  apply hv
  funext i
  have key : ∀ i, v i = 0 + ∑ j, (1 - R * A) i j * v j := by
    intro i
    have : (1 - R * A) *ᵥ v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hAv,
        Matrix.mulVec_zero, sub_zero]
    rw [zero_add]
    have := congrFun this i
    rw [Matrix.mulVec, dotProduct] at this
    exact this.symm
  have hall : ∀ ε > 0, |v i| < ε := by
    intro ε hε
    refine abs_lt_of_fixed (1 - R * A) 0 v ε hε key (fun k => ?_) i
    simp only [Pi.zero_apply, abs_zero, zero_add]
    have := h k
    nlinarith
  by_contra hne
  have := hall (|v i|) (abs_pos.2 hne)
  exact lt_irrefl _ this

variable {m : ℕ}

theorem err_eq (R A : Matrix (Fin n) (Fin n) ℝ) (X Xt B : Matrix (Fin n) (Fin m) ℝ)
    (hX : A * X = B) : X - Xt = R * (B - A * Xt) + (1 - R * A) * (X - Xt) := by
  rw [← hX]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

theorem err_entry (R A : Matrix (Fin n) (Fin n) ℝ) (X Xt B : Matrix (Fin n) (Fin m) ℝ)
    (hX : A * X = B) (i : Fin n) (l : Fin m) :
    (X - Xt) i l = (R * (B - A * Xt)) i l + ∑ j, (1 - R * A) i j * (X - Xt) j l := by
  conv_lhs => rw [err_eq R A X Xt B hX]
  rw [Matrix.add_apply, Matrix.mul_apply (M := 1 - R * A)]

end RealFP.Lin
