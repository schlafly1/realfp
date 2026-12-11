/-
Lyapunov certificates for linear stability (a small SDP application).

A real matrix `A` is *Hurwitz* (every complex eigenvalue has negative real part) if some
`P ≻ 0` has `-(Aᵀ P + P A) ≻ 0` (`re_neg_of_lyapunov`); it is *Schur* (every complex eigenvalue
has modulus `< 1`) if some `P ≻ 0` has `P - Aᵀ P A ≻ 0` (`normSq_lt_one_of_stein`). An untrusted
solver (Lyapunov / Stein equation, `realfp.lyapunov`) proposes a rational `P`; Lean checks the two
`PosDef` facts (`pos_def`: exact rational congruence, kernel) and these theorems give the
spectral conclusion. Eigenvectors are complex: write `v = x + i y` and use the real quadratic
forms of `x` and `y`. Standard axioms only.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic

namespace RealFP.Lyap

open Matrix

variable {n : Type*} [Fintype n]

/-- The bilinear form `B u w = (P u) · w`. -/
noncomputable def B (P : Matrix n n ℝ) (u w : n → ℝ) : ℝ := dotProduct (mulVec P u) w

theorem B_symm {P : Matrix n n ℝ} (hP : Pᵀ = P) (u w : n → ℝ) : B P u w = B P w u := by
  unfold B
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hP]

theorem B_add_right (P : Matrix n n ℝ) (u w z : n → ℝ) : B P u (w + z) = B P u w + B P u z := by
  simp [B, dotProduct_add]

theorem B_sub_right (P : Matrix n n ℝ) (u w z : n → ℝ) : B P u (w - z) = B P u w - B P u z := by
  simp [B, dotProduct_sub]

theorem B_smul_right (P : Matrix n n ℝ) (u w : n → ℝ) (c : ℝ) : B P u (c • w) = c * B P u w := by
  simp [B, dotProduct_smul]

theorem B_add_left (P : Matrix n n ℝ) (u w z : n → ℝ) : B P (u + w) z = B P u z + B P w z := by
  simp [B, mulVec_add, add_dotProduct]

theorem B_sub_left (P : Matrix n n ℝ) (u w z : n → ℝ) : B P (u - w) z = B P u z - B P w z := by
  simp [B, mulVec_sub, sub_dotProduct]

theorem B_smul_left (P : Matrix n n ℝ) (u w : n → ℝ) (c : ℝ) : B P (c • u) w = c * B P u w := by
  simp [B, mulVec_smul, smul_dotProduct]

omit [Fintype n] in
theorem symm_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef) : Pᵀ = P := by
  have := hP.1
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  exact this

theorem B_pos {P : Matrix n n ℝ} (hP : P.PosDef) {u : n → ℝ} (hu : u ≠ 0) : 0 < B P u u := by
  have h := hP.dotProduct_mulVec_pos hu
  rw [star_trivial] at h
  unfold B; rw [dotProduct_comm]; exact h

theorem B_nonneg {P : Matrix n n ℝ} (hP : P.PosDef) (u : n → ℝ) : 0 ≤ B P u u := by
  by_cases hu : u = 0
  · simp [B, hu]
  · exact (B_pos hP hu).le

/-- Real and imaginary parts of a complex eigenvector of a real matrix. -/
theorem re_im_eigen (A : Matrix n n ℝ) {μ : ℂ} {v : n → ℂ}
    (hAv : mulVec (A.map (↑)) v = μ • v) :
    mulVec A (fun i => (v i).re) = μ.re • (fun i => (v i).re) - μ.im • (fun i => (v i).im) ∧
    mulVec A (fun i => (v i).im) = μ.im • (fun i => (v i).re) + μ.re • (fun i => (v i).im) := by
  constructor <;> funext i <;> have h := congrFun hAv i <;>
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at h
  · have := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at this
    simp only [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this]
  · have := congrArg Complex.im h
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero] at this
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
    ring

theorem re_im_ne_zero {v : n → ℂ} (hv : v ≠ 0) :
    (fun i => (v i).re) ≠ 0 ∨ (fun i => (v i).im) ≠ 0 := by
  by_contra h
  push Not at h
  apply hv
  funext i
  exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)

/-- `xᵀ (-(AᵀP + PA)) x = -2 (P x)·(A x)`. -/
theorem lyap_form (A P : Matrix n n ℝ) (hP : Pᵀ = P) (u : n → ℝ) :
    B (-(Aᵀ * P + P * A)) u u = -2 * B P u (mulVec A u) := by
  have h1 : dotProduct (mulVec (Aᵀ * P) u) u = B P u (mulVec A u) := by
    rw [← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rfl
  have h2 : dotProduct (mulVec (P * A) u) u = B P u (mulVec A u) := by
    rw [← mulVec_mulVec]
    exact B_symm hP _ _
  simp only [B, neg_mulVec, add_mulVec, neg_dotProduct, add_dotProduct] at h1 h2 ⊢
  rw [h1, h2]; ring

/-- `xᵀ (P - AᵀPA) x = (P x)·x - (P A x)·(A x)`. -/
theorem stein_form (A P : Matrix n n ℝ) (u : n → ℝ) :
    B (P - Aᵀ * P * A) u u = B P u u - B P (mulVec A u) (mulVec A u) := by
  have h : dotProduct (mulVec (Aᵀ * P * A) u) u = B P (mulVec A u) (mulVec A u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_transpose,
      dotProduct_comm]
    rfl
  simp only [B, sub_mulVec, sub_dotProduct] at h ⊢
  rw [h]

/-- **Lyapunov.** If `P ≻ 0` and `-(AᵀP + PA) ≻ 0` then every complex eigenvalue of `A` has
negative real part (`A` is Hurwitz). -/
theorem re_neg_of_lyapunov {A P : Matrix n n ℝ} (hP : P.PosDef) (hQ : (-(Aᵀ * P + P * A)).PosDef)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (hAv : mulVec (A.map (↑)) v = μ • v) : μ.re < 0 := by
  have hs := symm_of_posDef hP
  obtain ⟨hx, hy⟩ := re_im_eigen A hAv
  set x : n → ℝ := fun i => (v i).re
  set y : n → ℝ := fun i => (v i).im
  have qx := lyap_form A P hs x
  have qy := lyap_form A P hs y
  rw [hx, B_sub_right, B_smul_right, B_smul_right] at qx
  rw [hy, B_add_right, B_smul_right, B_smul_right] at qy
  have hyx := B_symm hs y x
  have hQx := B_nonneg hQ x
  have hQy := B_nonneg hQ y
  have hPx := B_nonneg hP x
  have hPy := B_nonneg hP y
  have key : B (-(Aᵀ * P + P * A)) x x + B (-(Aᵀ * P + P * A)) y y =
      -2 * μ.re * (B P x x + B P y y) := by rw [qx, qy, hyx]; ring
  have hpos : 0 < B (-(Aᵀ * P + P * A)) x x + B (-(Aᵀ * P + P * A)) y y ∧
      0 < B P x x + B P y y := by
    rcases (re_im_ne_zero hv : x ≠ 0 ∨ y ≠ 0) with h | h
    · exact ⟨by linarith [B_pos hQ h], by linarith [B_pos hP h]⟩
    · exact ⟨by linarith [B_pos hQ h], by linarith [B_pos hP h]⟩
  by_contra hre
  push Not at hre
  nlinarith [mul_nonneg hre hpos.2.le]

/-- **Stein (discrete Lyapunov).** If `P ≻ 0` and `P - AᵀPA ≻ 0` then every complex eigenvalue
of `A` has modulus `< 1` (`A` is Schur stable). -/
theorem normSq_lt_one_of_stein {A P : Matrix n n ℝ} (hP : P.PosDef) (hQ : (P - Aᵀ * P * A).PosDef)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (hAv : mulVec (A.map (↑)) v = μ • v) :
    Complex.normSq μ < 1 := by
  have hs := symm_of_posDef hP
  obtain ⟨hx, hy⟩ := re_im_eigen A hAv
  set x : n → ℝ := fun i => (v i).re
  set y : n → ℝ := fun i => (v i).im
  have qx := stein_form A P x
  have qy := stein_form A P y
  rw [hx] at qx
  rw [hy] at qy
  simp only [B_sub_left, B_add_left, B_sub_right, B_add_right, B_smul_left, B_smul_right] at qx qy
  have hyx := B_symm hs y x
  have hQx := B_nonneg hQ x
  have hQy := B_nonneg hQ y
  have hPx := B_nonneg hP x
  have hPy := B_nonneg hP y
  have key : B (P - Aᵀ * P * A) x x + B (P - Aᵀ * P * A) y y =
      (1 - (μ.re * μ.re + μ.im * μ.im)) * (B P x x + B P y y) := by
    rw [qx, qy]; simp only [hyx]
    ring
  have hpos : 0 < B (P - Aᵀ * P * A) x x + B (P - Aᵀ * P * A) y y ∧
      0 < B P x x + B P y y := by
    rcases (re_im_ne_zero hv : x ≠ 0 ∨ y ≠ 0) with h | h
    · exact ⟨by linarith [B_pos hQ h], by linarith [B_pos hP h]⟩
    · exact ⟨by linarith [B_pos hQ h], by linarith [B_pos hP h]⟩
  rw [Complex.normSq_apply]
  by_contra hre
  push Not at hre
  nlinarith [mul_nonneg (sub_nonneg.2 hre) hpos.2.le]

/-- Spectrum form: every eigenvalue of the complexified `A` has negative real part. -/
theorem hurwitz_of_lyapunov [DecidableEq n] {A P : Matrix n n ℝ} (hP : P.PosDef)
    (hQ : (-(Aᵀ * P + P * A)).PosDef) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (toLin' (A.map (↑) : Matrix n n ℂ)) μ → μ.re < 0 := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact re_neg_of_lyapunov hP hQ hv.2 (by simpa using hv.apply_eq_smul)

theorem schur_of_stein [DecidableEq n] {A P : Matrix n n ℝ} (hP : P.PosDef) (hQ : (P - Aᵀ * P * A).PosDef) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (toLin' (A.map (↑) : Matrix n n ℂ)) μ → ‖μ‖ < 1 := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := normSq_lt_one_of_stein hP hQ hv.2 (by simpa using hv.apply_eq_smul)
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg μ]

end RealFP.Lyap
