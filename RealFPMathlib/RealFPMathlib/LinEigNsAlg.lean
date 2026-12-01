/-
Pure linear algebra behind the nonsymmetric eigenvalue enclosure (`RealFPMathlib.LinEigNs`).

A complex `n × n` matrix `X = Xr + i Xi` is represented by the real `2n × 2n` block matrix
`X̂ = [[Xr, -Xi], [Xi, Xr]]` (rows and columns indexed through `finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2 * n)`).

* `nsEmb_similar` : if `X̂ W = [A Xr; A Xi]` with `X̂` invertible, then `X = Xr + i Xi` is
  invertible and `A X = X M` for `M = P + i Q`, `W = [P; Q]`.
* `hasEigenvalue_conj_field` : eigenvalues over any field are preserved by `A X = X M`,
  `det X ≠ 0`.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

open Matrix Finset

noncomputable section

namespace RealFP.Lin

/-- Index of the top (`0`) or bottom (`1`) half of a `2n`-vector. -/
def eIdx (n : ℕ) (a : Fin 2) (j : Fin n) : Fin (2 * n) := finProdFinEquiv (a, j)

theorem eIdx_val (n : ℕ) (a : Fin 2) (j : Fin n) : (eIdx n a j : ℕ) = j + n * a := rfl

theorem sum_halves {M : Type*} [AddCommMonoid M] {n : ℕ} (g : Fin (2 * n) → M) :
    ∑ J, g J = ∑ j : Fin n, g (eIdx n 0 j) + ∑ j : Fin n, g (eIdx n 1 j) := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2 * n)) g,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

/-- The complex matrix with real part `P` and imaginary part `Q`. -/
def cmat {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ⟨P i j, Q i j⟩

theorem cmat_mul_re {n : ℕ} (P Q P' Q' : Matrix (Fin n) (Fin n) ℝ) (i l : Fin n) :
    ((cmat P Q * cmat P' Q') i l).re = (P * P') i l - (Q * Q') i l := by
  simp [cmat, Matrix.mul_apply, Complex.re_sum, Finset.sum_sub_distrib]

theorem cmat_mul_im {n : ℕ} (P Q P' Q' : Matrix (Fin n) (Fin n) ℝ) (i l : Fin n) :
    ((cmat P Q * cmat P' Q') i l).im = (P * Q') i l + (Q * P') i l := by
  simp [cmat, Matrix.mul_apply, Complex.im_sum, Finset.sum_add_distrib]

theorem map_mul_cmat_re {n : ℕ} (A P Q : Matrix (Fin n) (Fin n) ℝ) (i l : Fin n) :
    ((A.map (Complex.ofReal) * cmat P Q) i l).re = (A * P) i l := by
  simp [cmat, Matrix.mul_apply, Complex.re_sum]

theorem map_mul_cmat_im {n : ℕ} (A P Q : Matrix (Fin n) (Fin n) ℝ) (i l : Fin n) :
    ((A.map (Complex.ofReal) * cmat P Q) i l).im = (A * Q) i l := by
  simp [cmat, Matrix.mul_apply, Complex.im_sum]

/-- Top half `P` and bottom half `Q` of a `2n × n` matrix `W = [P; Q]`. -/
def topM {n : ℕ} (W : Matrix (Fin (2 * n)) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i l => W (eIdx n 0 i) l

def botM {n : ℕ} (W : Matrix (Fin (2 * n)) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i l => W (eIdx n 1 i) l

/-- The block structure of the real embedding `Xh` of `Xr + i Xi`. -/
structure IsEmb {n : ℕ} (Xh : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (Xr Xi : Matrix (Fin n) (Fin n) ℝ) : Prop where
  tl : ∀ i j, Xh (eIdx n 0 i) (eIdx n 0 j) = Xr i j
  tr : ∀ i j, Xh (eIdx n 0 i) (eIdx n 1 j) = - Xi i j
  bl : ∀ i j, Xh (eIdx n 1 i) (eIdx n 0 j) = Xi i j
  br : ∀ i j, Xh (eIdx n 1 i) (eIdx n 1 j) = Xr i j

theorem IsEmb.mul_top {n : ℕ} {Xh : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {Xr Xi : Matrix (Fin n) (Fin n) ℝ} (h : IsEmb Xh Xr Xi) (W : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (k : Fin n) (l : Fin n) :
    (Xh * W) (eIdx n 0 k) l =
      (Xr * topM W - Xi * botM W) k l := by
  rw [Matrix.mul_apply, sum_halves]
  simp only [h.tl, h.tr, Matrix.sub_apply, Matrix.mul_apply, topM, botM, Matrix.of_apply, neg_mul,
    Finset.sum_neg_distrib]
  ring

theorem IsEmb.mul_bot {n : ℕ} {Xh : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {Xr Xi : Matrix (Fin n) (Fin n) ℝ} (h : IsEmb Xh Xr Xi) (W : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (k : Fin n) (l : Fin n) :
    (Xh * W) (eIdx n 1 k) l =
      (Xi * topM W + Xr * botM W) k l := by
  rw [Matrix.mul_apply, sum_halves]
  simp only [h.bl, h.br, Matrix.add_apply, Matrix.mul_apply, topM, botM, Matrix.of_apply]

/-- **Similarity from the real embedding.** If `X̂ W = [A Xr; A Xi]` and `X̂` is invertible, then
    `Xr + i Xi` is invertible and `A (Xr + i Xi) = (Xr + i Xi) (P + i Q)` where `W = [P; Q]`. -/
theorem nsEmb_similar {n : ℕ} {Xh : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {Xr Xi A : Matrix (Fin n) (Fin n) ℝ} (hE : IsEmb Xh Xr Xi)
    (hdet : Xh.det ≠ 0) {W : Matrix (Fin (2 * n)) (Fin n) ℝ}
    (hW : ∀ l : Fin n, ∀ k : Fin n, (Xh * W) (eIdx n 0 k) l = (A * Xr) k l ∧
      (Xh * W) (eIdx n 1 k) l = (A * Xi) k l) :
    (cmat Xr Xi).det ≠ 0 ∧
      A.map Complex.ofReal * cmat Xr Xi =
        cmat Xr Xi * cmat (topM W) (botM W) := by
  have h1 : ∀ k l, (Xr * topM W - Xi * botM W) k l = (A * Xr) k l := fun k l => by
    rw [← hE.mul_top W k l]; exact (hW l k).1
  have h2 : ∀ k l, (Xi * topM W + Xr * botM W) k l = (A * Xi) k l := fun k l => by
    rw [← hE.mul_bot W k l]; exact (hW l k).2
  refine ⟨?_, ?_⟩
  · intro hd
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    set a : Fin n → ℝ := fun j => (v j).re
    set b : Fin n → ℝ := fun j => (v j).im
    have hre : ∀ k, ∑ j, (Xr k j * a j - Xi k j * b j) = 0 := fun k => by
      have := congrArg Complex.re (congrFun hv k)
      simpa [cmat, Matrix.mulVec, dotProduct, Complex.re_sum, a, b] using this
    have him : ∀ k, ∑ j, (Xr k j * b j + Xi k j * a j) = 0 := fun k => by
      have := congrArg Complex.im (congrFun hv k)
      simpa [cmat, Matrix.mulVec, dotProduct, Complex.im_sum, a, b] using this
    set u : Fin (2 * n) → ℝ := fun J =>
      if (finProdFinEquiv.symm J).1 = 0 then a (finProdFinEquiv.symm J).2
      else b (finProdFinEquiv.symm J).2 with hu
    have hu0 : ∀ j, u (eIdx n 0 j) = a j := fun j => by
      have h : (finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2 * n)).symm (eIdx n 0 j) = (0, j) :=
        Equiv.symm_apply_apply _ _
      simp only [hu, h]; simp
    have hu1 : ∀ j, u (eIdx n 1 j) = b j := fun j => by
      have h : (finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2 * n)).symm (eIdx n 1 j) = (1, j) :=
        Equiv.symm_apply_apply _ _
      simp only [hu, h]; simp
    apply hdet
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, ?_, ?_⟩
    · intro hz
      apply hv0
      ext j
      have ha : a j = 0 := by rw [← hu0 j, hz]; rfl
      have hb : b j = 0 := by rw [← hu1 j, hz]; rfl
      exact Complex.ext (by simpa [a] using ha) (by simpa [b] using hb)
    · funext J
      obtain ⟨⟨p, k⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2 * n)).surjective J
      fin_cases p
      · change (Xh *ᵥ u) (eIdx n 0 k) = 0
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_halves]
        simp only [hE.tl, hE.tr, hu0, hu1, neg_mul, Finset.sum_neg_distrib]
        have := hre k
        rw [Finset.sum_sub_distrib] at this
        linarith
      · change (Xh *ᵥ u) (eIdx n 1 k) = 0
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_halves]
        simp only [hE.bl, hE.br, hu0, hu1]
        have := him k
        rw [Finset.sum_add_distrib] at this
        linarith
  · ext k l
    refine Complex.ext ?_ ?_
    · rw [map_mul_cmat_re, cmat_mul_re]
      exact (h1 k l).symm
    · rw [map_mul_cmat_im, cmat_mul_im]
      have := h2 k l
      simp only [Matrix.add_apply] at this ⊢
      linarith

/-- Eigenvalues over a field are preserved by `A X = X M` with `X` invertible. -/
theorem hasEigenvalue_conj_field {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    {A X M : Matrix n n K} (hX : X.det ≠ 0) (hAXM : A * X = X * M) {μ : K}
    (h : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ := by
  obtain ⟨v, hv, hv0⟩ := h.exists_hasEigenvector
  have hAv : A *ᵥ v = μ • v := by
    have := Module.End.mem_eigenspace_iff.1 hv
    rwa [Matrix.toLin'_apply] at this
  have hunit : IsUnit X.det := isUnit_iff_ne_zero.2 hX
  set w := X⁻¹ *ᵥ v
  have hXv : X *ᵥ w = v := by
    simp [w, mulVec_mulVec, mul_nonsing_inv X hunit, one_mulVec]
  have hw0 : w ≠ 0 := by
    intro hw
    apply hv0
    calc v = X *ᵥ w := hXv.symm
      _ = X *ᵥ 0 := by rw [hw]
      _ = 0 := mulVec_zero _
  have hMw : M *ᵥ w = μ • w := by
    have hM : M = X⁻¹ * A * X := by
      rw [Matrix.mul_assoc, hAXM, ← Matrix.mul_assoc, nonsing_inv_mul X hunit, Matrix.one_mul]
    calc M *ᵥ w = (X⁻¹ * A * X) *ᵥ w := by rw [← hM]
      _ = X⁻¹ *ᵥ (A *ᵥ (X *ᵥ w)) := by simp [mulVec_mulVec, Matrix.mul_assoc]
      _ = X⁻¹ *ᵥ (A *ᵥ v) := by rw [hXv]
      _ = X⁻¹ *ᵥ (μ • v) := by rw [hAv]
      _ = μ • w := by rw [mulVec_smul]
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hw0⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact hMw

end RealFP.Lin
