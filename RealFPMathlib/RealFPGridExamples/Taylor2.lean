import RealFPGrid

/-! Examples for `interval_grid (taylor := 2)`: format-3 certificates whose leaves may also be
second-order Taylor models `f(p) + ∇f(p)·u + ½uᵀHu`, the interval Hessian bounded by Gershgorin's
theorem (`docs/TAYLOR.md`). Built-in search (`tool := none`), so no external tool is needed. -/

open Interval64 Interval64.KF RealFP.Grid

set_option trace.interval true

/-- Nesbitt's inequality with a margin of 1/64 on `[1, 3]³` (format 2: 1477 boxes). -/
theorem nesbitt_q2 : ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 64 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (taylor := 2) (tool := none)

/-- A quadratic with a cross term, 1/1000 above its minimum ≈ −0.0031417 (second-order leaves are
exact for quadratics up to rounding and the Gershgorin bound). -/
example : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    -(3142 / 1000000 : ℝ) ≤ (x - 3 / 10) ^ 2 + 2 * (y + 1 / 10) ^ 2 + 1 / 10 * (x * y) := by
  interval_grid (taylor := 2) (tool := none)

/-- `x (1 - x) ≤ 1/4 + 1/10⁶` on `[0, 1]` (the maximum 1/4 is inside the box). -/
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, x * (1 - x) ≤ 1 / 4 + 1 / 1000000 := by
  interval_grid (taylor := 2) (tool := none)

/-- Log-sum-exp is at least the mean plus `log 3`, margin 1/256 (equality on the diagonal). -/
example : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ∀ z ∈ Set.Icc (-2 : ℝ) 2,
    (109 / 100 - 1 / 256 : ℝ) ≤ Real.log (Real.exp x + Real.exp y + Real.exp z) - (x + y + z) / 3 := by
  interval_grid (taylor := 2) (tool := none)

#print axioms nesbitt_q2
