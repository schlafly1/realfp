import RealFPGrid

/-! Examples for `interval_grid (taylor := true)`: format-2 certificates whose leaves may use the
nested mean-value (centred) form, a first-order Taylor model (`docs/TAYLOR.md`). These use the
built-in search (`tool := none`), so they need no external tool. -/

open Interval64 Interval64.KF RealFP.Grid

set_option trace.interval true

/-- Nesbitt's inequality with a margin of 1/64 on `[1, 3]³` (plain bisection needs about 9× more
boxes). -/
example : ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 64 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (taylor := true) (tool := none)

/-- Log-sum-exp is at least the mean plus `log 3`, with margin 1/64 (`log 3 > 1.09`); equality on
the whole diagonal. Plain bisection: 326905 boxes; with centred leaves: 3243. -/
theorem lse3_ge : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ∀ z ∈ Set.Icc (-2 : ℝ) 2,
    (109 / 100 - 1 / 64 : ℝ) ≤ Real.log (Real.exp x + Real.exp y + Real.exp z) - (x + y + z) / 3 := by
  interval_grid (taylor := true) (tool := none)

/-- `x (1 - x) ≤ 1/4 + 1/10000` on `[0, 1]` (the maximum 1/4 is inside the box). -/
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, x * (1 - x) ≤ 1 / 4 + 1 / 10000 := by
  interval_grid (taylor := true) (tool := none)

/-- Power means: `√a + √b + √c ≤ √(3 (a + b + c)) + 1/32` on `[1, 3]³`. -/
example : ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (3 * (a + b + c)) + 1 / 32 := by
  interval_grid (taylor := true) (tool := none)

/-- Jensen for `sin` on `[0, 3]³` with margin 1/64. -/
example : ∀ x ∈ Set.Icc (0 : ℝ) 3, ∀ y ∈ Set.Icc (0 : ℝ) 3, ∀ z ∈ Set.Icc (0 : ℝ) 3,
    Real.sin x + Real.sin y + Real.sin z - 3 * Real.sin ((x + y + z) / 3) ≤ 1 / 64 := by
  interval_grid (taylor := true) (tool := none)

#print axioms lse3_ge
