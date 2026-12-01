/-
Verified eigenvalue enclosures (`docs/LINALG.md`). Each check is `native_decide`
on `Interval64.Lin.eigIsPD` / `lamMinGe` / `lamMaxLe` / `eigWithin`; the real-number
statements follow from `RealFP.Lin` (standard axioms only).

* `sym2_posDef`, `sym2_bounds` : eigenvalues of `!![2, 1; 1, 2]` lie in
  `[1 - 10⁻⁶, 1 + 10⁻⁶]` and `[3 - 10⁻⁶, 3 + 10⁻⁶]`.
* `hilbert11_posDef` : the 11 × 11 Hilbert matrix is positive definite
  (`λ_min > 0`), via the eigenvalue certificate (the linear solver already fails at n = 12).
* `box2_bounds` : every symmetric real matrix in a 10⁻⁶-neighbourhood of
  `!![2, 1; 1, 2]` has `1/2 ≤ λ_min` and `λ_max ≤ 7/2`.
-/
import RealFPMathlib.LinEig
import RealFPMathlib.Examples.MatrixPD

open Interval64 Interval64.Lin RealFP.Lin RealFP.Mat Matrix

namespace RealFP.Examples.LinEig

def a2 (i j : ℕ) : ℚ := if i = j then 2 else 1

def A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (a2 i j : ℝ)

theorem A2_symm : A2ᵀ = A2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A2, a2]

def a2bnds : List EigBound :=
  [(0, (999999 / 1000000 : ℚ), (1000001 / 1000000 : ℚ)),
   (1, (2999999 / 1000000 : ℚ), (3000001 / 1000000 : ℚ))]

theorem a2_check : eigWithin (ratMat 2 a2) a2bnds = true := by
  native_decide

theorem a2_pd_check : eigIsPD (ratMat 2 a2) = true := by
  native_decide

theorem a2_min_check : lamMinGe (ratMat 2 a2) (999999 / 1000000) = true := by
  native_decide

theorem a2_max_check : lamMaxLe (ratMat 2 a2) (3000001 / 1000000) = true := by
  native_decide

/-- `!![2, 1; 1, 2]` is positive definite. -/
theorem sym2_posDef : A2.PosDef :=
  posDef_of_eigIsPD a2_pd_check A2_symm (ratMat_mem 2 a2)

/-- Every eigenvalue of `!![2, 1; 1, 2]` lies in `[1 - 10⁻⁶, 3 + 10⁻⁶]`. -/
theorem sym2_bounds {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A2) μ) :
    ((999999 / 1000000 : ℚ) : ℝ) ≤ μ ∧ μ ≤ ((3000001 / 1000000 : ℚ) : ℝ) := by
  have hA : (ratMat 2 a2).Mem A2 := ratMat_mem 2 a2
  exact ⟨lamMin_ge_of_lamMinGe a2_min_check hA hμ,
    lamMax_le_of_lamMaxLe a2_max_check hA hμ⟩

/-! ### Hilbert 11 -/

def hq (i j : ℕ) : ℚ := 1 / ((i : ℚ) + j + 1)

theorem hilbert_eq (n : ℕ) : RealFP.Examples.MatrixPD.hilbert n =
    Matrix.of fun i j : Fin n => ((hq i j : ℚ) : ℝ) := by
  ext i j; simp [RealFP.Examples.MatrixPD.hilbert, hq]

theorem h11_pd_check : eigIsPD (ratMat 11 hq) = true := by
  native_decide

/-- The 11 × 11 Hilbert matrix is positive definite. -/
theorem hilbert11_posDef : (RealFP.Examples.MatrixPD.hilbert 11).PosDef := by
  rw [hilbert_eq]
  have hsym : (Matrix.of fun i j : Fin 11 => ((hq i j : ℚ) : ℝ))ᵀ =
      Matrix.of fun i j : Fin 11 => ((hq i j : ℚ) : ℝ) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, hq]
    field_simp
    ring
  exact posDef_of_eigIsPD h11_pd_check hsym (ratMat_mem 11 hq)

/-! ### Interval box -/

def boxLo (i j : ℕ) : ℚ := a2 i j - 1 / 1000000
def boxHi (i j : ℕ) : ℚ := a2 i j + 1 / 1000000

theorem box_min_check : lamMinGe (boxMat 2 boxLo boxHi) (1 / 2) = true := by
  native_decide

theorem box_max_check : lamMaxLe (boxMat 2 boxLo boxHi) (7 / 2) = true := by
  native_decide

/-- Every symmetric real matrix in a 10⁻⁶-neighbourhood of `!![2, 1; 1, 2]` has
    `1/2 ≤ λ` and `λ ≤ 7/2` for every eigenvalue `λ`. -/
theorem box2_bounds {A' : Matrix (Fin 2) (Fin 2) ℝ} (_hsym : A'ᵀ = A')
    (hA : (boxMat 2 boxLo boxHi).Mem A') {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    ((1 / 2 : ℚ) : ℝ) ≤ μ ∧ μ ≤ ((7 / 2 : ℚ) : ℝ) :=
  ⟨lamMin_ge_of_lamMinGe box_min_check hA hμ,
    lamMax_le_of_lamMaxLe box_max_check hA hμ⟩

end RealFP.Examples.LinEig
