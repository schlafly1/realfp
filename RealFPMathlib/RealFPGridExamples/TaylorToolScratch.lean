import RealFPGrid
set_option trace.interval true
theorem lse3_tool : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ∀ z ∈ Set.Icc (-2 : ℝ) 2,
    (109 / 100 - 1 / 256 : ℝ) ≤ Real.log (Real.exp x + Real.exp y + Real.exp z) - (x + y + z) / 3 := by
  interval_grid (taylor := true) (tool := cpu)
example : ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 1024 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (taylor := true) (tool := cpu)
example : ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 1024 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (tool := cpu)
example : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ y ∈ Set.Icc (1/2 : ℝ) 3,
    Real.sqrt x + Real.log y - x * y ≤ 5/4 := by
  interval_grid (taylor := true) (tool := cpu)
#print axioms lse3_tool
