/-
Verified matrix exponentials (`docs/LINALG.md`). Each check is `native_decide` on
`Interval64.Lin.expmWithin` (scaling and squaring with a Taylor polynomial and a proved tail
bound, evaluated with directed rounding); the real-number statements about Mathlib's
`NormedSpace.exp` follow from `RealFP.Lin.bounds_of_expmWithin` (standard axioms only).

* `exp_rot` : `exp [[0, -1], [1, 0]]` (entries `cos 1`, `∓ sin 1`) to 12 digits.
* `exp_stiff` : `exp [[-1, 1], [0, -1000]]`, a stiff upper-triangular matrix.
* `exp_box` : every matrix in an interval box `[[-1 ± 0.01, 1], [0, -2 ± 0.01]]`.
-/
import RealFPMathlib.LinExpm

open Interval64 Interval64.Lin RealFP.Lin RealFP.Mat Matrix NormedSpace

namespace RealFP.Examples.LinExpm

/-! ### Rotation generator -/

def rotQ (i j : ℕ) : ℚ := ([[0, -1], [1, 0]] : List (List ℚ)).getD i [] |>.getD j 0

def rotB : List Bound :=
  [(0, 0, 540302305868 / 10^12, 540302305869 / 10^12),
   (0, 1, -841470984808 / 10^12, -841470984807 / 10^12),
   (1, 0, 841470984807 / 10^12, 841470984808 / 10^12),
   (1, 1, 540302305868 / 10^12, 540302305869 / 10^12)]

theorem rot_check : expmWithin (ratMat 2 rotQ) rotB = true := by native_decide

/-- **`exp [[0, -1], [1, 0]]`** to 12 digits (`cos 1 ≈ 0.540302305868`, `sin 1 ≈ 0.841470984808`). -/
theorem exp_rot : ∀ (i j : Fin 2) (lo hi : ℚ), ((i : ℕ), (j : ℕ), lo, hi) ∈ rotB →
    (lo : ℝ) ≤ exp (Matrix.of fun i j : Fin 2 => ((rotQ i j : ℚ) : ℝ)) i j ∧
      exp (Matrix.of fun i j : Fin 2 => ((rotQ i j : ℚ) : ℝ)) i j ≤ (hi : ℝ) :=
  bounds_of_expmWithin rot_check (ratMat_mem 2 rotQ)

/-- The `(0, 1)` entry (`-sin 1`) in particular. -/
theorem exp_rot_01 :
    exp (Matrix.of fun i j : Fin 2 => ((rotQ i j : ℚ) : ℝ)) 0 1 ≤ -841470984807 / 10^12 := by
  have := (exp_rot 0 1 (-841470984808 / 10^12) (-841470984807 / 10^12) (by simp [rotB])).2
  push_cast at this
  exact this

/-! ### A stiff matrix -/

def stiffQ (i j : ℕ) : ℚ := ([[-1, 1], [0, -1000]] : List (List ℚ)).getD i [] |>.getD j 0

def stiffB : List Bound :=
  [(0, 0, 367879441170 / 10^12, 367879441173 / 10^12),
   (0, 1, 368247688 / 10^12, 368247689 / 10^12),
   (1, 0, -1 / 10^12, 1 / 10^12),
   (1, 1, -1 / 10^12, 1 / 10^12)]

theorem stiff_check : expmWithin (ratMat 2 stiffQ) stiffB = true := by native_decide

/-- **`exp [[-1, 1], [0, -1000]]`**: `(0, 1)` entry `(e⁻¹ - e⁻¹⁰⁰⁰)/999 ≈ 3.68247688e-4`. -/
theorem exp_stiff : ∀ (i j : Fin 2) (lo hi : ℚ), ((i : ℕ), (j : ℕ), lo, hi) ∈ stiffB →
    (lo : ℝ) ≤ exp (Matrix.of fun i j : Fin 2 => ((stiffQ i j : ℚ) : ℝ)) i j ∧
      exp (Matrix.of fun i j : Fin 2 => ((stiffQ i j : ℚ) : ℝ)) i j ≤ (hi : ℝ) :=
  bounds_of_expmWithin stiff_check (ratMat_mem 2 stiffQ)

/-! ### An interval box -/

def boxLo (i j : ℕ) : ℚ := ([[-101/100, 1], [0, -201/100]] : List (List ℚ)).getD i [] |>.getD j 0
def boxHi (i j : ℕ) : ℚ := ([[-99/100, 1], [0, -199/100]] : List (List ℚ)).getD i [] |>.getD j 0

def boxB : List Bound :=
  [(0, 0, 361 / 1000, 374 / 1000), (0, 1, 227 / 1000, 238 / 1000),
   (1, 0, -1 / 10^6, 1 / 10^6), (1, 1, 131 / 1000, 140 / 1000)]

theorem box_check : expmWithin (boxMat 2 boxLo boxHi) boxB = true := by native_decide

/-- **Every** real `A'` with `A' i j ∈ [boxLo i j, boxHi i j]` has `exp A'` within `boxB`. -/
theorem exp_box {A' : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, (boxLo i j : ℝ) ≤ A' i j ∧ A' i j ≤ boxHi i j) :
    ∀ (i j : Fin 2) (lo hi : ℚ), ((i : ℕ), (j : ℕ), lo, hi) ∈ boxB →
      (lo : ℝ) ≤ exp A' i j ∧ exp A' i j ≤ (hi : ℝ) :=
  bounds_of_expmWithin box_check (boxMat_mem hA)

end RealFP.Examples.LinExpm
