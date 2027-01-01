/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel-checked 2D integral examples using `integral2_bound`.
All theorems use only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
import RealFPMathlib.Integral2DTactic

open Set MeasureTheory

namespace RealFP.Examples.Integral2D


/-- `∫₀¹ ∫₀¹ sin(x * y) dy dx ≈ 0.2398117420`. -/
theorem sin_xy_icc :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.sin (x * y)) ∈
      Set.Icc (0.239 : ℝ) 0.241 := by
  integral2_bound (order := 4)

/-- `∫₀¹ ∫₀¹ exp(-(x² + y²)) dy dx ≈ 0.5577462853`. -/
theorem gauss2_icc :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.exp (-(x ^ 2 + y ^ 2))) ∈
      Set.Icc (0.557 : ℝ) 0.5585 := by
  integral2_bound (order := 4)

/-- Product-rectangle Bochner integral (via Fubini): `∫_{[0,1]²} exp(-(x² + y²))`. -/
theorem gauss2_rect_icc :
    (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) ∈
      Set.Icc (0.557 : ℝ) 0.5585 := by
  integral2_bound (order := 4)

/-- `∫₀¹ ∫₀¹ log (1 + x + y) dy dx = (9/2) ln 3 - 4 ln 2 - 3/2 ≈ 0.671166...`. -/
theorem log_2d_icc :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.log (1 + x + y)) ∈
      Set.Icc (0.670 : ℝ) 0.6725 := by
  integral2_bound (order := 4)


end RealFP.Examples.Integral2D
