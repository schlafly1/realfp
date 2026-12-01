/-
Pure linear algebra behind the verified eigenvalue enclosure (`RealFPMathlib.LinEig`).

* `isHermitian_of_symm` : a real symmetric matrix is Hermitian.
* `hasEigenvalue_conj` : eigenvalues are preserved by similarity `C = X⁻¹ A X`.
* `hasEigenvalue_eigenvalues` : each `IsHermitian.eigenvalues i` is a `HasEigenvalue`.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

open Matrix

namespace RealFP.Lin

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- A real symmetric matrix is Hermitian. -/
theorem isHermitian_of_symm {A : Matrix n n ℝ} (h : Aᵀ = A) : A.IsHermitian :=
  (isHermitian_iff_isSymm (α := ℝ)).2 h

/-- Eigenvalues are preserved by the similarity `X⁻¹ A X`. -/
theorem hasEigenvalue_conj {A X : Matrix n n ℝ} (hX : X.det ≠ 0) {μ : ℝ}
    (h : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' (X⁻¹ * A * X)) μ := by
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
  have hw : (X⁻¹ * A * X) *ᵥ w = μ • w := by
    calc (X⁻¹ * A * X) *ᵥ w
        = X⁻¹ *ᵥ (A *ᵥ (X *ᵥ w)) := by simp [mulVec_mulVec, Matrix.mul_assoc]
      _ = X⁻¹ *ᵥ (A *ᵥ v) := by rw [hXv]
      _ = X⁻¹ *ᵥ (μ • v) := by rw [hAv]
      _ = μ • (X⁻¹ *ᵥ v) := by rw [mulVec_smul]
      _ = μ • w := rfl
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hw0⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact hw

/-- Every `IsHermitian.eigenvalues i` is a `HasEigenvalue` of `toLin' A`. -/
theorem hasEigenvalue_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i) := by
  set e := hA.eigenvectorBasis i
  have he0 : e ≠ 0 := by
    have h1 : ‖e‖ = 1 := (hA.eigenvectorBasis).orthonormal.norm_eq_one i
    intro hz
    rw [hz, norm_zero] at h1
    exact zero_ne_one h1
  have hv0 : ⇑e ≠ 0 := by
    intro hf
    apply he0
    ext j
    exact congrFun hf j
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv0⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact hA.mulVec_eigenvectorBasis i

end RealFP.Lin
