import RealFPGrid

/-! `|·|` has a derivative rule (`|a|' = (a / |a|)·a'` where the enclosure of `a` excludes 0;
elsewhere the side condition fails and the checker falls back to the natural enclosure), so
centred-form, second-order and monotonicity leaves work through `abs`. -/

namespace RealFP.Grid.AbsExamples

/-- Centred-form leaves through `abs` (its argument `x - 2y ≤ -1` has one sign). -/
theorem abs_centred : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (1 : ℝ) 2,
    |x - 2 * y| + x * y ≤ 5 + 1 / 64 := by
  interval_grid (taylor := true) (tool := none)

/-- Second-order leaves through `abs`. -/
theorem abs_q2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (1 : ℝ) 2,
    |x - 2 * y| + x * y ≤ 5 + 1 / 64 := by
  interval_grid (taylor := 2) (tool := none)

/-- The `abs` argument crosses 0: natural enclosures there (sound fallback). -/
theorem abs_cross : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    |x - y| + x * y ≤ 1 + 1 / 64 := by
  interval_grid (taylor := true) (tool := none)

/-- Monotonicity nodes through `abs` (format 4). -/
theorem abs_mono : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (2 : ℝ) 3,
    |x - y| + x * y ≤ 5 + 1 / 100 := by
  interval_grid (tool := none) (mono := true)

end RealFP.Grid.AbsExamples

#print axioms RealFP.Grid.AbsExamples.abs_centred
#print axioms RealFP.Grid.AbsExamples.abs_q2
#print axioms RealFP.Grid.AbsExamples.abs_mono
