/-
Verified sparse (CSR) linear algebra (`docs/LINALG.md`). Each check is `native_decide` on a
Boolean checker (`spSolveWithin`, `lowerWithin`); the real-number statements follow from
`RealFP.Sparse.bounds_of_spSolveWithin` / `bounds_of_lowerWithin` (standard axioms only).

* `tri_solve` : the tridiagonal system `[[4,-1,0],[-1,4,-1],[0,-1,4]] x = (1,2,3)` has
  `x = (13/28, 6/7, 27/28)` (to `10⁻¹²`), via the sparse `linCheck`.
* `low_solve` : forward substitution for `[[2,0,0],[1,3,0],[0,-1,5]] x = (1,0,2)`,
  `x = (1/2, -1/6, 11/30)`.
-/
import RealFPMathlib.Sparse

open Interval64 Interval64.Lin Interval64.ISparse RealFP.Lin RealFP.Sparse Matrix

namespace RealFP.Examples.Sparse

/-! ### A tridiagonal system (CSR data, exact rationals) -/

def triS : ISparse := ofRatCSR 3 3 #[0, 2, 5, 7] #[0, 1, 0, 1, 2, 1, 2] #[4, -1, -1, 4, -1, -1, 4]

/-- The real matrix of the CSR data is the familiar tridiagonal matrix. -/
def triQ (i j : ℕ) : ℚ := ([[4, -1, 0], [-1, 4, -1], [0, -1, 4]] : List (List ℚ)).getD i [] |>.getD j 0

theorem triS_eq : ratCSR 3 3 #[0, 2, 5, 7] #[0, 1, 0, 1, 2, 1, 2] #[4, -1, -1, 4, -1, -1, 4] =
    Matrix.of fun (i j : Fin 3) => ((triQ i j : ℚ) : ℝ) :=
  ratCSR_eq_of (by decide)

def triB : IRect := ratRect 3 1 fun i _ => ((i : ℚ) + 1)

def eps : ℚ := 1 / 10^12

def triBnds : List Bound :=
  [(0, 0, 13/28 - eps, 13/28 + eps), (1, 0, 6/7 - eps, 6/7 + eps), (2, 0, 27/28 - eps, 27/28 + eps)]

theorem tri_check : spSolveWithin triS triB triBnds = true := by native_decide

/-- **The tridiagonal solve**: the matrix is invertible and every solution of
    `A X = (1, 2, 3)ᵀ` is within `10⁻¹²` of `(13/28, 6/7, 27/28)`. -/
theorem tri_solve {X : Matrix (Fin 3) (Fin 1) ℝ}
    (hX : (Matrix.of fun i j : Fin 3 => ((triQ i j : ℚ) : ℝ)) * X =
      Matrix.of fun (i : Fin 3) (_ : Fin 1) => ((((i : ℕ) : ℚ) + 1 : ℚ) : ℝ)) :
    (Matrix.of fun i j : Fin 3 => ((triQ i j : ℚ) : ℝ)).det ≠ 0 ∧
      ∀ (i : Fin 3) (l : Fin 1) (lo hi : ℚ), ((i : ℕ), (l : ℕ), lo, hi) ∈ triBnds →
        (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) := by
  have hA := mem_ofRatCSR 3 3 #[0, 2, 5, 7] #[0, 1, 0, 1, 2, 1, 2] #[4, -1, -1, 4, -1, -1, 4]
  rw [triS_eq] at hA
  have hB := ratRect_mem 3 1 fun i _ => ((i : ℚ) + 1)
  exact bounds_of_spSolveWithin (S := triS) tri_check hA hB hX

/-! ### Forward substitution -/

def lowS : ISparse := ofRatCSR 3 3 #[0, 1, 3, 5] #[0, 0, 1, 1, 2] #[2, 1, 3, -1, 5]

def lowLQ (i j : ℕ) : ℚ := ([[2, 0, 0], [1, 3, 0], [0, -1, 5]] : List (List ℚ)).getD i [] |>.getD j 0

theorem lowS_eq : ratCSR 3 3 #[0, 1, 3, 5] #[0, 0, 1, 1, 2] #[2, 1, 3, -1, 5] =
    Matrix.of fun (i j : Fin 3) => ((lowLQ i j : ℚ) : ℝ) :=
  ratCSR_eq_of (by decide)

def lowQ (i : ℕ) : ℚ := [1, 0, 2].getD i 0

def lowB : IRect := ratRect 3 1 fun i _ => lowQ i

def lowBnds : List Bound :=
  [(0, 0, 1/2 - eps, 1/2 + eps), (1, 0, -1/6 - eps, -1/6 + eps), (2, 0, 11/30 - eps, 11/30 + eps)]

theorem low_check : lowerWithin lowS lowB lowBnds = true := by native_decide

/-- **The triangular solve** (forward substitution with directed rounding). -/
theorem low_solve {X : Matrix (Fin 3) (Fin 1) ℝ}
    (hX : (Matrix.of fun i j : Fin 3 => ((lowLQ i j : ℚ) : ℝ)) * X =
      Matrix.of fun (i : Fin 3) (_ : Fin 1) => ((lowQ i : ℚ) : ℝ)) :
    (Matrix.of fun i j : Fin 3 => ((lowLQ i j : ℚ) : ℝ)).det ≠ 0 ∧
      ∀ (i : Fin 3) (l : Fin 1) (lo hi : ℚ), ((i : ℕ), (l : ℕ), lo, hi) ∈ lowBnds →
        (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) := by
  have hA := mem_ofRatCSR 3 3 #[0, 1, 3, 5] #[0, 0, 1, 1, 2] #[2, 1, 3, -1, 5]
  rw [lowS_eq] at hA
  have hB := ratRect_mem 3 1 fun i _ => lowQ i
  exact bounds_of_lowerWithin (S := lowS) low_check hA hB hX

end RealFP.Examples.Sparse
