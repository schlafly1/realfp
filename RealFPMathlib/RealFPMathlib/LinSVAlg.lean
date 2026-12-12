/-
Pure linear algebra behind verified singular-value bounds (`RealFPMathlib.LinSV`).

The Jordan–Wielandt matrix `J = [[0, A], [Aᵀ, 0]]` (`jw A`, index `Fin (n + n)`) is symmetric
and its eigenvalues are `±σ_i(A)`. We only use its quadratic form and its spectral
decomposition:

* `sv_upper` : every eigenvalue of `J` below `s > 0` ⇒ `‖A v‖² ≤ s² ‖v‖²`.
* `sv_lower` : every eigenvalue of `J` has `|λ| ≥ s ≥ 0` ⇒ `s² ‖v‖² ≤ ‖A v‖²`.
-/
import RealFPMathlib.LinCountAlg
import RealFPMathlib.LinEigAlg

open Matrix Finset

namespace RealFP.Lin

section Spec
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)

/-- `‖A x‖² = Σ_i λ_i² y_i²`, `y = Uᵀ x`. -/
theorem norm_sq_spectral (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ∑ i, (hA.eigenvalues i) ^ 2 * ((star (eU hA) *ᵥ x) i) ^ 2 := by
  set y := star (eU hA) *ᵥ x
  have hx : x = eU hA *ᵥ y := by simp only [y, mulVec_mulVec, eU_mul_star, one_mulVec]
  clear_value y
  subst hx
  rw [mulVec_mulVec, A_mul_eU, ← mulVec_mulVec, dot_eU]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- All eigenvalues `< s` ⇒ `xᵀ A x ≤ s xᵀx`. -/
theorem quad_le_of_ev_lt (s : ℝ) (h : ∀ i, hA.eigenvalues i < s) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ s * (x ⬝ᵥ x) := by
  have e := quad_spectral hA x s
  have : ∑ i, (hA.eigenvalues i - s) * ((star (eU hA) *ᵥ x) i) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h i).le) (sq_nonneg _)
  linarith

/-- All `|λ_i| ≥ s ≥ 0` ⇒ `s² xᵀx ≤ ‖A x‖²`. -/
theorem norm_ge_of_ev_abs (s : ℝ) (hs : 0 ≤ s) (h : ∀ i, s ≤ |hA.eigenvalues i|)
    (x : n → ℝ) : s ^ 2 * (x ⬝ᵥ x) ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [norm_sq_spectral hA]
  have hxx : x ⬝ᵥ x = (star (eU hA) *ᵥ x) ⬝ᵥ (star (eU hA) *ᵥ x) := by
    conv_lhs => rw [show x = eU hA *ᵥ (star (eU hA) *ᵥ x) by
      simp only [mulVec_mulVec, eU_mul_star, one_mulVec]]
    rw [dot_eU]
  rw [hxx, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : s ^ 2 ≤ (hA.eigenvalues i) ^ 2 := by
    rw [← sq_abs (hA.eigenvalues i)]; exact pow_le_pow_left₀ hs (h i) 2
  have := mul_le_mul_of_nonneg_right h2 (mul_self_nonneg ((star (eU hA) *ᵥ x) i))
  nlinarith [this]

end Spec

/-! ### The Jordan–Wielandt matrix -/

variable {n : ℕ}

/-- `J = [[0, A], [Aᵀ, 0]]` on `Fin (n + n)`. -/
def jw (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ := fun i j =>
  if h1 : (i : ℕ) < n then
    (if h2 : (j : ℕ) < n then 0 else A ⟨i, h1⟩ ⟨j - n, by omega⟩)
  else
    (if h2 : (j : ℕ) < n then A ⟨j, h2⟩ ⟨i - n, by omega⟩ else 0)

theorem jw_cc (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    jw A (Fin.castAdd n i) (Fin.castAdd n j) = 0 := by
  simp [jw]

theorem jw_cn (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    jw A (Fin.castAdd n i) (Fin.natAdd n j) = A i j := by
  simp only [jw, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.val_natAdd]
  rw [dite_eq_right (by omega)]
  congr 1; ext; simp

theorem jw_nc (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    jw A (Fin.natAdd n i) (Fin.castAdd n j) = A j i := by
  simp only [jw, Fin.val_natAdd, Fin.val_castAdd, j.isLt, ↓reduceDIte]
  rw [dite_eq_right (by omega)]
  congr 1; ext; simp

theorem jw_nn (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    jw A (Fin.natAdd n i) (Fin.natAdd n j) = 0 := by
  simp only [jw, Fin.val_natAdd]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem jw_symm (A : Matrix (Fin n) (Fin n) ℝ) : (jw A)ᵀ = jw A := by
  ext i j
  simp only [transpose_apply, jw]
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n <;> simp [hi, hj]

theorem append_dot (u v : Fin n → ℝ) :
    Fin.append u v ⬝ᵥ Fin.append u v = u ⬝ᵥ u + v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem jw_quad (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    Fin.append u v ⬝ᵥ (jw A *ᵥ Fin.append u v) = 2 * (u ⬝ᵥ (A *ᵥ v)) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    jw_cc, jw_cn, jw_nc, jw_nn, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have hswap : ∑ i, v i * ∑ j, A j i * u j = ∑ i, u i * ∑ j, A i j * v j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]; ring

theorem jw_mulVec_right (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    jw A *ᵥ Fin.append 0 v = Fin.append (A *ᵥ v) 0 := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      jw_cc, jw_cn, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      jw_nc, jw_nn, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- **Upper singular-value bound.** -/
theorem sv_upper (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (hs : 0 < s)
    (h : ∀ i, (isHermitian_of_symm (jw_symm A)).eigenvalues i < s)
    (v : Fin n → ℝ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ s ^ 2 * (v ⬝ᵥ v) := by
  have hq := quad_le_of_ev_lt _ s h (Fin.append (s⁻¹ • (A *ᵥ v)) v)
  rw [jw_quad, append_dot] at hq
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hq
  set a := (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
  have h2 : 2 * a ≤ a + s ^ 2 * (v ⬝ᵥ v) := by
    have := mul_le_mul_of_nonneg_left hq hs.le
    have e1 : s * (2 * (s⁻¹ * a)) = 2 * a := by field_simp
    have e2 : s * (s * (s⁻¹ * (s⁻¹ * a) + v ⬝ᵥ v)) = a + s ^ 2 * (v ⬝ᵥ v) := by
      field_simp
    linarith
  linarith

/-- **Lower singular-value bound.** -/
theorem sv_lower (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ i, s ≤ |(isHermitian_of_symm (jw_symm A)).eigenvalues i|)
    (v : Fin n → ℝ) : s ^ 2 * (v ⬝ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  have := norm_ge_of_ev_abs _ s hs h (Fin.append 0 v)
  rw [jw_mulVec_right, append_dot, append_dot] at this
  simpa using this

end RealFP.Lin
