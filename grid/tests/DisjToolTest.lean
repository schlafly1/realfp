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
-- more than 16 variables (`gridMaxD = 32`): 18 here, the tool and the C checker
theorem annulus18_tool : ∀ x0 ∈ Set.Icc (-1 : ℝ) 1, ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x3 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x4 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x5 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x6 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x7 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x8 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x9 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x10 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x11 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x12 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x13 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x14 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x15 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x16 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x17 ∈ Set.Icc (0 : ℝ) (1 / 100),
    1 / 4 ≤ x0 ^ 2 + x1 ^ 2 + (x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17) / 1000 ∨ x0 ^ 2 + x1 ^ 2 + (x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17) / 1000 ≤ 1 / 2 := by
  interval_grid (tool := cpu) (split := widest)
-- the same certificate checked by the kernel (`(kernel := true)`, standard axioms only)
theorem annulus18_kernel : ∀ x0 ∈ Set.Icc (-1 : ℝ) 1, ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x3 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x4 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x5 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x6 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x7 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x8 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x9 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x10 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x11 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x12 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x13 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x14 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x15 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x16 ∈ Set.Icc (0 : ℝ) (1 / 100), ∀ x17 ∈ Set.Icc (0 : ℝ) (1 / 100),
    1 / 4 ≤ x0 ^ 2 + x1 ^ 2 + (x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17) / 1000 ∨ x0 ^ 2 + x1 ^ 2 + (x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17) / 1000 ≤ 1 / 2 := by
  interval_grid (tool := cpu) (split := widest) (kernel := true)
