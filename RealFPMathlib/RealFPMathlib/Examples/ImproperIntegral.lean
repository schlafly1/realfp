/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel-checked improper-integral examples using `improper_integral_bound` and
`RealFP.ImproperIntegral` lemmas.
All theorems use only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
import RealFPMathlib.ImproperIntegralTactic

open Set MeasureTheory RealFP.ImproperIntegral

namespace RealFP.Examples.ImproperIntegral


/-- Gaussian improper integral: `∫₀^∞ exp(-x²) ≤ √π / 2 + 1/1000`, with explicit Gaussian tail
at cutoff `T = 4` (`exp(-16) / 8 < 1.5e-8`). -/
theorem gauss_Ioi_le :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2)) ≤ Real.sqrt Real.pi / 2 + 1 / 1000 := by
  improper_integral_bound (cutoff := 4) (tail := integral_gauss_Ioi_le (T := 4) (by norm_num))

/-- Gaussian improper integral to 6 digits: `∫₀^∞ exp(-x²) ∈ [0.886226, 0.886228]`
(true value `√π / 2 ≈ 0.88622692545`). -/
theorem gauss_Ioi_icc :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2)) ∈ Set.Icc (0.886226 : ℝ) 0.886228 := by
  improper_integral_bound (cutoff := 5) (tail := integral_gauss_Ioi_le (T := 5) (by norm_num))

/-- Power-law tail: `∫₀^∞ 1 / (1 + x⁴) = π / (2√2) ≈ 1.11072073`, cutoff `T = 10` with
dominating tail `1 / (1 + x⁴) ≤ x⁻⁴`. -/
theorem inv_one_add_x4_Ioi :
    (∫ x in Set.Ioi (0 : ℝ), 1 / (1 + x ^ 4)) ∈ Set.Icc (1.109 : ℝ) 1.112 := by
  have hcont : Continuous (fun x : ℝ => 1 / (1 + x ^ 4)) := by
    refine Continuous.div continuous_const (continuous_const.add (continuous_pow 4)) fun x => ?_
    change (1 : ℝ) + x ^ 4 ≠ 0
    positivity
  have htail := integral_Ioi_tail_of_le_rpow (f := fun x : ℝ => 1 / (1 + x ^ 4))
    (T := 10) (p := 4) (M := 1) (by norm_num) (by norm_num)
    hcont.aestronglyMeasurable
    (fun x _ => by positivity)
    (fun x hx => by
      have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 10) hx
      rw [one_mul, Real.rpow_neg hx0.le, ← one_div]
      norm_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith))
  improper_integral_bound (cutoff := 10) (tail := htail) (precision := 128) (order := 8)

/-- Logarithmic endpoint singularity: `∫₀¹ log x = -1`, cut at `δ = 1/100`. -/
theorem log_zero_one_icc :
    (∫ x in (0 : ℝ)..1, Real.log x) ∈ Set.Icc (-1.002 : ℝ) (-0.998) := by
  have hhead : IntervalIntegrable Real.log volume 0 (1 / 100 : ℝ) ∧
      ((1 / 100 : ℝ) * Real.log (1 / 100) - 1 / 100) ≤
        (∫ x in (0 : ℝ)..(1 / 100 : ℝ), Real.log x) ∧
      (∫ x in (0 : ℝ)..(1 / 100 : ℝ), Real.log x) ≤
        ((1 / 100 : ℝ) * Real.log (1 / 100) - 1 / 100) := by
    refine ⟨intervalIntegrable_log_zero _, ?_, ?_⟩ <;> rw [integral_log_zero]
  improper_integral_bound (cut := 1 / 100) (head := hhead)

/-- Non-elementary logarithmic singularity: `∫₀¹ log x * cos x ≈ -0.94608307`, cut at `δ = 1/100`
with dominating bound `|log x * cos x| ≤ -log x`. -/
theorem log_cos_icc :
    (∫ x in (0 : ℝ)..1, Real.log x * Real.cos x) ∈ Set.Icc (-1.01 : ℝ) (-0.83) := by
  have hcont : ContinuousOn (fun x : ℝ => Real.log x * Real.cos x) (Ioc 0 (1 / 100)) :=
    (Real.continuousOn_log.mono fun x (hx : x ∈ Ioc 0 (1 / 100)) => ne_of_gt hx.1).mul
      Real.continuous_cos.continuousOn
  have hhead := integral_zero_bounds_of_log_sing (f := fun x => Real.log x * Real.cos x)
    (δ := 1 / 100) (M := 1) (by norm_num)
    (hcont.aestronglyMeasurable measurableSet_Ioc)
    (fun x hx => by
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le (le_trans hx.2 (by norm_num))
      have hneg : 0 ≤ -Real.log x := neg_nonneg.2 hlog
      rw [abs_mul, abs_of_nonpos hlog, one_mul]
      exact mul_le_of_le_one_right hneg (Real.abs_cos_le_one x))
  improper_integral_bound (cut := 1 / 100) (head := hhead) (precision := 128) (order := 8)

/-- Endpoint singularity `∫₀¹ 1 / √x = 2`, cut at `δ = 1/16` (exact corner `2√(1/16) = 1/2`). -/
theorem inv_sqrt_icc :
    (∫ x in (0 : ℝ)..1, 1 / Real.sqrt x) ∈ Set.Icc (1.999 : ℝ) 2.001 := by
  have hcont : ContinuousOn (fun x : ℝ => 1 / Real.sqrt x) (Ioc 0 (1 / 16)) :=
    continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun x (hx : x ∈ Ioc 0 (1 / 16)) => (Real.sqrt_pos.2 hx.1).ne')
  have hhead : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt x) volume 0 (1 / 16 : ℝ) ∧
      2 * Real.sqrt (1 / 16 : ℝ) ≤ (∫ x in (0 : ℝ)..(1 / 16 : ℝ), 1 / Real.sqrt x) ∧
      (∫ x in (0 : ℝ)..(1 / 16 : ℝ), 1 / Real.sqrt x) ≤ 2 * Real.sqrt (1 / 16 : ℝ) := by
    refine ⟨?_, ?_, ?_⟩
    · exact (integral_zero_bounds_of_rpow_sing (f := fun x => 1 / Real.sqrt x)
        (δ := 1 / 16) (α := 1 / 2) (M := 1) (by norm_num) (by norm_num)
        (hcont.aestronglyMeasurable measurableSet_Ioc)
        (fun x _ => by positivity)
        (fun x hx => by
          rw [one_mul, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hx.1.le])).1
    · rw [integral_inv_sqrt_zero (by norm_num)]
    · rw [integral_inv_sqrt_zero (by norm_num)]
  improper_integral_bound (cut := 1 / 16) (head := hhead) (precision := 128) (order := 8)

/-- High-precision `1 / √x` singularity via square-root desingularization (`x = u²`):
`∫₀¹ exp(-x) / √x = √π · erf(1) ≈ 1.493648265624854` to **12 digits**. -/
theorem exp_div_sqrt_12d :
    (∫ x in (0 : ℝ)..1, Real.exp (-x) / Real.sqrt x) ∈
      Set.Icc (1.493648265624 : ℝ) 1.493648265626 := by
  have hsub := integral_div_sqrt_eq (g := fun x => Real.exp (-x)) (r := 1) (by norm_num)
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).continuousOn
  rw [show (1 : ℝ) ^ 2 = 1 by norm_num] at hsub
  rw [hsub]
  integral_bound


end RealFP.Examples.ImproperIntegral
