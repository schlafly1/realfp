import RealFPGrid

/-! Strict goals for `interval_grid`: `f < c`, `c < f`, `f > g` and disjunctions with strict
disjuncts are proved directly (internally as `f ≤ c - 2⁻¹¹⁰⁰`, which the checker tests as
`hi < c`, then `linarith`). -/

namespace RealFP.Grid.StrictExamples

theorem single_lt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    x * y - x ^ 2 < 1 / 4 + 1 / 1000 := by
  interval_grid (tool := none)

theorem single_gt : ∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ y ∈ Set.Icc (-1 / 2 : ℝ) 1, x ^ 2 + y > 0 := by
  interval_grid (tool := none)

theorem const_lt : ∀ x ∈ Set.Icc (1 : ℝ) 2, (0 : ℝ) < x * x - 1 / 2 := by
  interval_grid (tool := none)

/-- A strict disjunction (the Flyspeck cases have this shape: `f₁ < 0 ∨ f₂ < 0`). -/
theorem annulus_lt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    1 / 4 < x ^ 2 + y ^ 2 ∨ x ^ 2 + y ^ 2 < 1 / 2 := by
  interval_grid (tool := none)

/-- Mixed strict and non-strict disjuncts, and a strict disjunct between two expressions. -/
theorem mixed : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    x ^ 2 + y ^ 2 ≤ 1 / 2 ∨ x ^ 2 < y ^ 2 + 1 / 8 ∨ 1 / 10 < x ^ 2 - y ^ 2 := by
  interval_grid (tool := none)

/-- Hypotheses in the context, as in the Flyspeck statements. -/
theorem hyps (x y : ℝ) (h1 : 0 ≤ x) (h1' : x ≤ 1) (h2 : 0 ≤ y) (h2' : y ≤ 1) :
    Real.arctan (x * y) - 1 < 0 := by
  interval_grid (tool := none)

end RealFP.Grid.StrictExamples

#print axioms RealFP.Grid.StrictExamples.annulus_lt
#print axioms RealFP.Grid.StrictExamples.mixed
