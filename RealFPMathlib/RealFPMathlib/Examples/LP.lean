/-
Exact LP certificates (`realfp_lp`, `docs/LP.md`).

Each proof checks rational multipliers `y` (weak duality, or Farkas for infeasible hypotheses)
with `decide +kernel`, so only Lean's kernel is trusted (standard axioms, no `native_decide`).
The multipliers were found by the untrusted tool `lp/realfp_lp.py` (an exact rational simplex,
Python standard library only) and are given inline, so this file builds without the tool. To
redo a search, delete the `(cert := …)`.

    cd RealFPMathlib && lake lean RealFPMathlib/Examples/LP.lean
-/
import RealFPMathlib.LP.Duality
import RealFPMathlib.LP.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum


-- `realfp_lp` uses only the hypotheses with a nonzero multiplier; the others are unused
set_option linter.unusedVariables false

namespace RealFP.Examples.LP
open RealFP.LP Matrix

/-- A textbook LP (Hillier–Lieberman's Wyndor Glass): `max 3x + 5y` s.t. `x ≤ 4`, `2y ≤ 12`,
`3x + 2y ≤ 18`, `x, y ≥ 0`. The optimum `36` (at `(2, 6)`) is a tight bound. -/
theorem wyndor (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 3 * x + 5 * y ≤ 36 := by
  realfp_lp (cert := "y 0 3/2 1 0 0")

/-- The same optimum as a matrix statement, and attained: `IsGreatest`. -/
theorem wyndor_isGreatest :
    IsGreatest {t | ∃ x : Fin 2 → ℝ, !![1, 0; 0, 2; 3, 2; -1, 0; 0, -1] *ᵥ x ≤ ![4, 12, 18, 0, 0] ∧
      ![3, 5] ⬝ᵥ x = t} 36 := by
  refine isGreatest_of_dual (y := ![0, 3/2, 1, 0, 0]) (x₀ := ![2, 6]) ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · ext j; fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]; norm_num
  · simp [dotProduct, Fin.sum_univ_succ]; norm_num
  · intro i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · simp [dotProduct, Fin.sum_univ_succ]; norm_num

/-- Diet-style lower bound (`≥` goal, `≥` hypotheses). -/
theorem diet (a b : ℝ) (h₁ : 2 * a + b ≥ 8) (h₂ : a + 3 * b ≥ 9) (ha : a ≥ 0) (hb : b ≥ 0) :
    3 * a + 4 * b ≥ 17 := by
  realfp_lp (cert := "y 1 1 0 0")

/-- Infeasible hypotheses (Farkas): `x + y ≤ 1`, `x ≥ 1`, `y ≥ 1`. -/
theorem farkas (x y : ℝ) (h₁ : x + y ≤ 1) (h₂ : 1 ≤ x) (h₃ : 1 ≤ y) : False := by
  realfp_lp (cert := "y 1 1 1")

/-- Infeasible only because of the strict rows. -/
theorem strict_farkas (x y : ℝ) (h₁ : x < y) (h₂ : y < x) : False := by
  realfp_lp (cert := "y 1/2 1/2")

/-- A strict bound that is attained only in the closure (`x < 1` is used with `y > 0`). -/
theorem strict_tight (x y : ℝ) (h₁ : x < 1) (h₂ : y ≤ 2) : x + y < 3 := by
  realfp_lp (cert := "y 1 1")

/-- Equalities (free multipliers): an `=` goal takes two certificates, `≤` then `≥`. -/
theorem solve2 (x y : ℝ) (h₁ : x + y = 3) (h₂ : x - y = 1) : x = 2 := by
  realfp_lp (cert := "y 1/2 1/2
y -1/2 -1/2")

/-- Beale's degenerate LP (cycles under Dantzig's rule without anti-cycling), optimum `5/4`. -/
theorem beale (x₀ x₁ x₂ x₃ : ℝ) (h₁ : x₀ / 4 - 8 * x₁ - x₂ + 9 * x₃ ≤ 0)
    (h₂ : x₀ / 2 - 12 * x₁ - x₂ / 2 + 3 * x₃ ≤ 0) (h₃ : x₂ ≤ 1)
    (p₀ : 0 ≤ x₀) (p₁ : 0 ≤ x₁) (p₂ : 0 ≤ x₂) (p₃ : 0 ≤ x₃) :
    3 / 4 * x₀ - 20 * x₁ + x₂ / 2 - 6 * x₃ ≤ 5 / 4 := by
  realfp_lp (cert := "y 0 3/2 5/4 0 2 0 21/2")

/-- Nonlinear subterms are atoms: from `x * y ≤ 2` and `x * y ≥ 4`. -/
theorem atoms (x y : ℝ) (h₁ : x * y ≤ 2) (h₂ : x * y ≥ 4) : False := by
  realfp_lp (cert := "y 1 1")

/-- Interval hypotheses: `x ∈ [0, 1]`, `y ∈ [-1, 2]` bound `2x - 3y`. -/
theorem box (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 2) :
    2 * x - 3 * y ≤ 5 := by
  realfp_lp (cert := "y 0 2 3 0")

/-- A concrete LP in matrix form, checked by one `decide +kernel` (`le_of_checkM`). -/
theorem wyndor_matrix (x : Fin 2 → ℝ)
    (hx : matOf 5 2 [[1, 0], [0, 2], [3, 2], [-1, 0], [0, -1]] *ᵥ x ≤ vecOf 5 [4, 12, 18, 0, 0]) :
    vecOf 2 [3, 5] ⬝ᵥ x ≤ (36 : ℚ) :=
  le_of_checkM (ys := [0, 3/2, 1, 0, 0]) (by decide +kernel) x hx

/-- Infeasibility in matrix form (`infeasible_of_checkM`). -/
theorem infeasible_matrix :
    ¬ ∃ x : Fin 2 → ℝ, matOf 3 2 [[1, 1], [-1, 0], [0, -1]] *ᵥ x ≤ vecOf 3 [1, -1, -1] :=
  infeasible_of_checkM (ys := [1, 1, 1]) (by decide +kernel)

end RealFP.Examples.LP
