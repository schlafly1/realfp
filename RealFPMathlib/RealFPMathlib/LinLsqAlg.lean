/-
Pure linear algebra behind verified least squares and minimum-norm solutions
(`RealFPMathlib.LinLsq`), by Rump's augmented system.

For `A : Matrix (Fin p) (Fin q) ℝ` and `α : ℝ`, `augR α A = [[α I_p, A], [Aᵀ, 0]]`
(`(p + q) × (p + q)`; `Fin.addCases` on both indices). Then
`augR α A *ᵥ Fin.append s x = Fin.append (α • s + A *ᵥ x) (Aᵀ *ᵥ s)`.

* `inj_of_det` : `det (augR α A) ≠ 0 → A *ᵥ x = 0 → x = 0` (full column rank).
* `isLSQ_of_aug`, `eq_of_isLSQ` : if `α • s + A x = b` and `Aᵀ s = 0` (`A` of full column rank),
  `x` is the unique least-squares solution (`‖b - A x‖² ≤ ‖b - A y‖²` for all `y`), `b - A x = α s`.
* `isMinNorm_of_aug`, `eq_of_isMinNorm` : if `α > 0`, `α • s + Aᵀ y = 0` and `A s = b`,
  `s` is the unique minimum-norm solution of `A z = b`.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Matrix Finset

noncomputable section

namespace RealFP.Lsq

variable {p q : ℕ}

theorem dot_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Rump's augmented matrix `[[α I_p, A], [Aᵀ, 0]]`. -/
def augR (α : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.of fun i j => Fin.addCases
    (fun i' => Fin.addCases (fun j' => if i' = j' then α else 0) (fun j' => A i' j') j)
    (fun i' => Fin.addCases (fun j' => A j' i') (fun _ => 0) j) i

@[simp] theorem augR_ll (α : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (i j : Fin p) :
    augR α A (Fin.castAdd q i) (Fin.castAdd q j) = if i = j then α else 0 := by
  simp [augR]

@[simp] theorem augR_lr (α : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (i : Fin p) (j : Fin q) :
    augR α A (Fin.castAdd q i) (Fin.natAdd p j) = A i j := by
  simp [augR]

@[simp] theorem augR_rl (α : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (i : Fin q) (j : Fin p) :
    augR α A (Fin.natAdd p i) (Fin.castAdd q j) = A j i := by
  simp [augR]

@[simp] theorem augR_rr (α : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (i j : Fin q) :
    augR α A (Fin.natAdd p i) (Fin.natAdd p j) = 0 := by
  simp [augR]

theorem augR_mulVec (α : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ) (x : Fin q → ℝ) :
    augR α A *ᵥ Fin.append s x = Fin.append (α • s + A *ᵥ x) (Aᵀ *ᵥ s) := by
  ext i
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, augR_ll, augR_lr, Fin.append_left,
      Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [mul_comm]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, augR_rl, augR_rr, Fin.append_left,
      Fin.append_right, transpose_apply]
    simp [mul_comm]

/-- The augmented matrix is invertible ⇒ `A` has full column rank. -/
theorem inj_of_det {α : ℝ} {A : Matrix (Fin p) (Fin q) ℝ} (hdet : (augR α A).det ≠ 0)
    {x : Fin q → ℝ} (hx : A *ᵥ x = 0) : x = 0 := by
  have h := augR_mulVec α A 0 x
  rw [hx] at h
  simp only [smul_zero, add_zero, mulVec_zero] at h
  have h0 : augR α A *ᵥ Fin.append (0 : Fin p → ℝ) x = 0 := by
    rw [h]; ext i; refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;> simp
  have := Matrix.eq_zero_of_mulVec_eq_zero hdet h0
  ext j
  have := congrFun this (Fin.natAdd p j)
  simpa using this

/-- Existence of the solution of the augmented system with right-hand side `[c; d]`. -/
theorem exists_aug {α : ℝ} {A : Matrix (Fin p) (Fin q) ℝ} (hdet : (augR α A).det ≠ 0)
    (c : Fin p → ℝ) (d : Fin q → ℝ) :
    ∃ (s : Fin p → ℝ) (x : Fin q → ℝ), α • s + A *ᵥ x = c ∧ Aᵀ *ᵥ s = d := by
  set v := (augR α A)⁻¹ *ᵥ Fin.append c d
  have hv : augR α A *ᵥ v = Fin.append c d := by
    simp only [v, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  have hv' : v = Fin.append (fun i => v (Fin.castAdd q i)) (fun j => v (Fin.natAdd p j)) :=
    (Fin.append_castAdd_natAdd (f := v)).symm
  refine ⟨fun i => v (Fin.castAdd q i), fun j => v (Fin.natAdd p j), ?_, ?_⟩
  · rw [hv'] at hv
    rw [augR_mulVec] at hv
    ext i; have := congrFun hv (Fin.castAdd q i); simpa using this
  · rw [hv'] at hv
    rw [augR_mulVec] at hv
    ext j; have := congrFun hv (Fin.natAdd p j); simpa using this

/-! ### Least squares -/

/-- `x` minimises `‖b - A y‖²`. -/
def IsLSQ (A : Matrix (Fin p) (Fin q) ℝ) (b : Fin p → ℝ) (x : Fin q → ℝ) : Prop :=
  ∀ y, (b - A *ᵥ x) ⬝ᵥ (b - A *ᵥ x) ≤ (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y)

theorem lsq_pythagoras {A : Matrix (Fin p) (Fin q) ℝ} {b : Fin p → ℝ} {s : Fin p → ℝ}
    {x : Fin q → ℝ} (α : ℝ) (h1 : α • s + A *ᵥ x = b) (h2 : Aᵀ *ᵥ s = 0) (y : Fin q → ℝ) :
    (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y) =
      (b - A *ᵥ x) ⬝ᵥ (b - A *ᵥ x) + (A *ᵥ (x - y)) ⬝ᵥ (A *ᵥ (x - y)) := by
  have hr : b - A *ᵥ x = α • s := by rw [← h1]; abel
  have hd : b - A *ᵥ y = α • s + A *ᵥ (x - y) := by
    rw [mulVec_sub, ← hr]; abel
  have hz : s ⬝ᵥ (A *ᵥ (x - y)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h2]; simp
  rw [hd, hr, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_comm (A *ᵥ (x - y)) (α • s), smul_dotProduct, hz]
  simp

theorem isLSQ_of_aug {A : Matrix (Fin p) (Fin q) ℝ} {b s : Fin p → ℝ} {x : Fin q → ℝ} (α : ℝ)
    (h1 : α • s + A *ᵥ x = b) (h2 : Aᵀ *ᵥ s = 0) : IsLSQ A b x := fun y => by
  rw [lsq_pythagoras α h1 h2 y]
  have := dot_self_nonneg (A *ᵥ (x - y))
  linarith

/-- With full column rank the least-squares solution is unique. -/
theorem eq_of_isLSQ {A : Matrix (Fin p) (Fin q) ℝ} {b s : Fin p → ℝ} {x y : Fin q → ℝ} (α : ℝ)
    (h1 : α • s + A *ᵥ x = b) (h2 : Aᵀ *ᵥ s = 0) (hinj : ∀ z, A *ᵥ z = 0 → z = 0)
    (hy : IsLSQ A b y) : y = x := by
  have h := hy x
  have hp := lsq_pythagoras α h1 h2 y
  have h3 : (A *ᵥ (x - y)) ⬝ᵥ (A *ᵥ (x - y)) ≤ 0 := by linarith
  have h4 : (A *ᵥ (x - y)) ⬝ᵥ (A *ᵥ (x - y)) = 0 :=
    le_antisymm h3 (dot_self_nonneg _)
  have h5 : A *ᵥ (x - y) = 0 := dotProduct_self_eq_zero.1 h4
  have := hinj _ h5
  exact (sub_eq_zero.1 this).symm

/-- The residual of the least-squares solution is `α s`. -/
theorem residual_eq {A : Matrix (Fin p) (Fin q) ℝ} {b s : Fin p → ℝ} {x : Fin q → ℝ} (α : ℝ)
    (h1 : α • s + A *ᵥ x = b) : b - A *ᵥ x = α • s := by rw [← h1]; abel

/-- The residual is orthogonal to the range of `A`: the normal equations `Aᵀ (b - A x) = 0`. -/
theorem normal_eq {A : Matrix (Fin p) (Fin q) ℝ} {b s : Fin p → ℝ} {x : Fin q → ℝ} (α : ℝ)
    (h1 : α • s + A *ᵥ x = b) (h2 : Aᵀ *ᵥ s = 0) : Aᵀ *ᵥ (b - A *ᵥ x) = 0 := by
  rw [residual_eq α h1, mulVec_smul, h2]; simp

/-! ### Minimum norm -/

/-- `z` solves `A z = b` with the smallest norm. -/
def IsMinNorm (A : Matrix (Fin q) (Fin p) ℝ) (b : Fin q → ℝ) (z : Fin p → ℝ) : Prop :=
  A *ᵥ z = b ∧ ∀ w, A *ᵥ w = b → z ⬝ᵥ z ≤ w ⬝ᵥ w

theorem mn_pythagoras {A : Matrix (Fin q) (Fin p) ℝ} {b : Fin q → ℝ} {s : Fin p → ℝ}
    {y : Fin q → ℝ} {α : ℝ} (hα : α ≠ 0) (h1 : α • s + Aᵀ *ᵥ y = 0) (h2 : A *ᵥ s = b)
    {w : Fin p → ℝ} (hw : A *ᵥ w = b) :
    w ⬝ᵥ w = s ⬝ᵥ s + (w - s) ⬝ᵥ (w - s) := by
  have hz : s ⬝ᵥ (w - s) = 0 := by
    have h3 : α • s = -(Aᵀ *ᵥ y) := by rw [eq_neg_iff_add_eq_zero]; exact h1
    have h4 : y ⬝ᵥ (A *ᵥ (w - s)) = 0 := by rw [mulVec_sub, hw, h2]; simp
    have h5 : (Aᵀ *ᵥ y) ⬝ᵥ (w - s) = 0 := by
      rw [mulVec_transpose, ← dotProduct_mulVec] at *; exact h4
    have : α * (s ⬝ᵥ (w - s)) = 0 := by
      rw [← smul_eq_mul, ← smul_dotProduct, h3, neg_dotProduct, h5]; simp
    exact (mul_eq_zero.1 this).resolve_left hα
  have : w = s + (w - s) := by abel
  conv_lhs => rw [this]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (w - s) s, hz]
  simp

theorem isMinNorm_of_aug {A : Matrix (Fin q) (Fin p) ℝ} {b : Fin q → ℝ} {s : Fin p → ℝ}
    {y : Fin q → ℝ} {α : ℝ} (hα : α ≠ 0) (h1 : α • s + Aᵀ *ᵥ y = 0) (h2 : A *ᵥ s = b) :
    IsMinNorm A b s := ⟨h2, fun w hw => by
  rw [mn_pythagoras hα h1 h2 hw]
  have := dot_self_nonneg (w - s)
  linarith⟩

theorem eq_of_isMinNorm {A : Matrix (Fin q) (Fin p) ℝ} {b : Fin q → ℝ} {s : Fin p → ℝ}
    {y : Fin q → ℝ} {α : ℝ} (hα : α ≠ 0) (h1 : α • s + Aᵀ *ᵥ y = 0) (h2 : A *ᵥ s = b)
    {z : Fin p → ℝ} (hz : IsMinNorm A b z) : z = s := by
  have hle := hz.2 s h2
  have hp := mn_pythagoras hα h1 h2 hz.1
  have h3 : (z - s) ⬝ᵥ (z - s) ≤ 0 := by linarith
  have h4 : (z - s) ⬝ᵥ (z - s) = 0 :=
    le_antisymm h3 (dot_self_nonneg _)
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h4)

end RealFP.Lsq
