import RealFPGrid

/-! Format-4 examples (`docs/GPU.md`, "Disjunctions and monotonicity"): disjunctions with a
per-leaf disjunct index, monotonicity nodes, per-disjunct leaf orders. Two Flyspeck
inequalities (github.com/flyspeck/flyspeck, `text_formalization/nonlinear/main_estimate_ineq.hl`;
definitions from `text_formalization/general/sphere.hl`), strict `<` tightened by a margin. -/

open Real

namespace RealFP.Grid.DisjExamples

/-- Annulus: both disjuncts needed, in different regions. -/
theorem annulus : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    1 / 4 ≤ x ^ 2 + y ^ 2 ∨ x ^ 2 + y ^ 2 ≤ 1 / 2 := by
  interval_grid (tool := none)

/-- A single inequality through monotonicity nodes (2 leaves; plain bisection: 86). -/
theorem mono_xy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    x * y - x ^ 2 ≤ 1 / 4 + 1 / 100 := by
  interval_grid (tool := none) (mono := true)

/-- Three disjuncts, one leaf order each. -/
theorem three : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    3 / 10 ≤ x ^ 2 + y ^ 2 + z ^ 2 ∨ x * y * z ≤ 1 / 20 ∨ x + y ≤ 6 / 5 - z := by
  interval_grid (tool := none) (orders := "0 1 2")

/-- Flyspeck `delta_x`. -/
noncomputable def dX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1*x4*(-x1+x2+x3-x4+x5+x6) + x2*x5*(x1-x2+x3+x4-x5+x6) + x3*x6*(x1+x2-x3+x4+x5-x6)
    - x2*x3*x4 - x1*x3*x5 - x1*x2*x6 - x4*x5*x6
/-- Flyspeck `delta_x4`. -/
noncomputable def d4X (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x2*x3 - x1*x4 + x2*x5 + x3*x6 - x5*x6 + x1*(-x1+x2+x3-x4+x5+x6)
/-- Flyspeck `dihatn_x = π/2 + atn(-Δ4/√(4 x1 Δ))`; equals `dih_x` when `Δ > 0`, `x1 > 0`
(Flyspeck `dih_x_dihatn_x`). -/
noncomputable def dihX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  π / 2 + Real.arctan (-d4X x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * dX x1 x2 x3 x4 x5 x6))

/-- Flyspeck 2485876245b: `delta4_y > 0 ∨ delta_y < 0` (margin 1/100). Both disjuncts are
used (73 and 7 leaves); without monotonicity 189014 leaves. -/
theorem flyspeck_2485876245b : ∀ y1 ∈ Set.Icc (2:ℝ) (252/100), ∀ y2 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y3 ∈ Set.Icc (2:ℝ) (252/100), ∀ y4 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y5 ∈ Set.Icc (301/100:ℝ) (504/100), ∀ y6 ∈ Set.Icc (2:ℝ) (301/100),
    1/100 ≤ d4X (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2) ∨
      dX (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2) ≤ -1/100 := by
  intro y1 h1 y2 h2 y3 h3 y4 h4 y5 h5 y6 h6
  simp only [dX, d4X]
  interval_grid (tool := none)

/-- Flyspeck 4887115291: `1.75 < dih_y y1 y2 y3 3.01 2 2` (as `1.751 ≤ dihatn`). -/
theorem flyspeck_4887115291 : ∀ y1 ∈ Set.Icc (2:ℝ) (252/100), ∀ y2 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y3 ∈ Set.Icc (2:ℝ) (252/100), 1751/1000 ≤ dihX (y1^2) (y2^2) (y3^2) ((301/100)^2) 4 4 := by
  intro y1 h1 y2 h2 y3 h3
  simp only [dihX, dX, d4X]
  interval_grid (tool := none) (mono := true)

#print axioms annulus
#print axioms mono_xy
#print axioms three
#print axioms flyspeck_2485876245b
#print axioms flyspeck_4887115291

end RealFP.Grid.DisjExamples
