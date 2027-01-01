/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Unit tests for 2D rectangle integrals (`integral2_bound`) and improper integrals
(`improper_integral_bound`, `RealFP.ImproperIntegral`).
All theorems are kernel-checked (standard axioms only).
-/
import RealFPMathlib.Integral2DTactic
import RealFPMathlib.ImproperIntegralTactic

open Set MeasureTheory RealFP.ImproperIntegral

namespace RealFP.Integral2DImproperTests

/-! ### 2D rectangle integrals -/

/-- Polynomial 2D integral: `∫₀¹ ∫₀¹ (x^2 + y^2) = 2/3`. -/
theorem poly2_icc :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (x ^ 2 + y ^ 2)) ∈ Set.Icc (0.666 : ℝ) 0.667 := by
  integral2_bound (order := 2)

/-- Strict inequality on a 2D integral. -/
theorem poly2_lt :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x * y) < (0.26 : ℝ) := by
  integral2_bound (order := 2)

/-- Product-rectangle Bochner integral via Fubini: `∫_{[0,1]×[0,2]} x * y = 1`. -/
theorem poly2_rect_icc :
    (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2, p.1 * p.2) ∈ Set.Icc (0.999 : ℝ) 1.001 := by
  integral2_bound (order := 2)

/-- Transcendental 2D integral: `∫₀¹ ∫₀¹ cos (x * y) ≈ 0.946083`. -/
theorem cos_xy_icc :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.cos (x * y)) ∈ Set.Icc (0.94 : ℝ) 0.952 := by
  integral2_bound (order := 4)

/-! ### Improper integrals: infinite domains -/

/-- Exponential tail on `Set.Ioi`: `∫₀^∞ exp (-2 * x) = 1/2`. -/
theorem exp_neg_2x_Ioi :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-2 * x)) ∈ Set.Icc (0.499 : ℝ) 0.501 := by
  have htail := integral_Ioi_tail_of_le_exp (f := fun x : ℝ => Real.exp (-2 * x))
    (T := 6) (c := 2) (M := 1) (by norm_num)
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-2 * x)).aestronglyMeasurable)
    (fun x _ => (Real.exp_pos _).le)
    (fun x _ => by rw [one_mul])
  improper_integral_bound (cutoff := 6) (tail := htail)

/-- `Set.Ici` form with Gaussian tail: `∫ x in Ici 0, exp (-x^2) ≤ 0.887`. -/
theorem gauss_Ici_le :
    (∫ x in Set.Ici (0 : ℝ), Real.exp (-x ^ 2)) ≤ (0.887 : ℝ) := by
  improper_integral_bound (cutoff := 4) (tail := integral_gauss_Ioi_le (T := 4) (by norm_num))

/-! ### Improper integrals: endpoint singularities -/

/-- Logarithmic endpoint singularity `∫₀¹ log x ≤ -0.99`. -/
theorem log_zero_one_le :
    (∫ x in (0 : ℝ)..1, Real.log x) ≤ (-0.99 : ℝ) := by
  have hhead : IntervalIntegrable Real.log volume 0 (1 / 100 : ℝ) ∧
      ((1 / 100 : ℝ) * Real.log (1 / 100) - 1 / 100) ≤
        (∫ x in (0 : ℝ)..(1 / 100 : ℝ), Real.log x) ∧
      (∫ x in (0 : ℝ)..(1 / 100 : ℝ), Real.log x) ≤
        ((1 / 100 : ℝ) * Real.log (1 / 100) - 1 / 100) := by
    refine ⟨intervalIntegrable_log_zero _, ?_, ?_⟩ <;> rw [integral_log_zero]
  improper_integral_bound (cut := 1 / 100) (head := hhead)

/-- `x ^ (-(1/2))` desingularization: `∫₀¹ cos x * x ^ (-(1/2)) ≈ 1.809048`. -/
theorem cos_rpow_neg_half_icc :
    (∫ x in (0 : ℝ)..1, Real.cos x * x ^ (-(1 / 2 : ℝ))) ∈ Set.Icc (1.8090 : ℝ) 1.8091 := by
  have hsub := integral_mul_rpow_neg_half_eq (g := Real.cos) (r := 1) (by norm_num)
    Real.continuous_cos.continuousOn
  rw [show (1 : ℝ) ^ 2 = 1 by norm_num] at hsub
  rw [hsub]
  integral_bound

end RealFP.Integral2DImproperTests
