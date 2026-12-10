import RealFPGrid

/-! `interval_grid` on disjunctions / `(mono := true)` with `realfp-grid` (format 4) end to end
(not part of any build; needs `grid/build/realfp-grid`). Run from `RealFPMathlib/`:
`lake lean ../grid/tests/DisjToolTest.lean`. Every certificate is checked by the Lean checker
(`RealFP.Grid.proveV`, `native_decide`). -/

theorem annulus_tool : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    1 / 4 ≤ x ^ 2 + y ^ 2 ∨ x ^ 2 + y ^ 2 ≤ 1 / 2 := by
  interval_grid (tool := cpu)
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    x * y - x ^ 2 ≤ 1 / 4 + 1 / 100 := by
  interval_grid (tool := cpu) (mono := true)
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    3 / 10 ≤ x^2 + y^2 + z^2 ∨ x * y * z ≤ 1 / 20 ∨ x + y ≤ 6 / 5 - z := by
  interval_grid (tool := cpu) (orders := "0 1 2")
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    1 / 4 ≤ x ^ 2 + y ^ 2 ∨ x ^ 2 + y ^ 2 ≤ 1 / 2 := by
  interval_grid (tool := cpu) (mono := false)
-- format 4c (`splitrule widest` in the problem; the tool's search and the Lean decoder split the
-- widest variable): tool certificates checked by `RealFP.Grid.proveVR`
theorem annulus_tool_widest : ∀ x ∈ Set.Icc (-4 : ℝ) 4, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    1 / 4 ≤ x ^ 2 + y ^ 2 ∨ x ^ 2 + y ^ 2 ≤ 1 / 2 + x ^ 2 := by
  interval_grid (tool := cpu) (split := widest)
example : ∀ x ∈ Set.Icc (0 : ℝ) 16, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 2,
    3 / 10 ≤ x^2 + y^2 + z^2 ∨ x * y * z ≤ 1 / 20 ∨ x + y ≤ 6 / 5 - z := by
  interval_grid (tool := cpu) (orders := "0 1 2") (split := widest)
example : ∀ x ∈ Set.Icc (0 : ℝ) 4, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    ∀ hm ∈ Set.Icc (12317544220903 / 10 ^ 13 : ℝ) (12317544220904 / 10 ^ 13),
    hm * (x * y - x ^ 2 / 4) ≤ 5 / 4 := by
  interval_grid (tool := cpu) (param := hm) (split := widest)
#print axioms annulus_tool
#print axioms annulus_tool_widest
