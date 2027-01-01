/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Examples for Mathlib's `Real.Gamma` and `RealFP.lgamma = Real.log ∘ Real.Gamma`,
checked by the Lean kernel (`RealFPMathlib/Extensions/Gamma.lean`).
-/

import RealFPMathlib.Extensions.Gamma
import RealFPMathlib.Front

/-!
All examples below use the default kernel mode. Wall-clock times for elaborating and checking
each theorem (excluding imports), measured with synchronous elaboration:

* `gamma_half`: 0.406 s
* `gamma_half_sqrt_pi`: 0.285 s
* `gamma_half_to_three`: 2.865 s
* `gamma_two_to_three`: 0.311 s
* `gamma_minimum`: 2.574 s
* `gamma_neg_half`: 0.364 s
* `gamma_neg_three_halves`: 0.360 s
* `lgamma_half`: 0.273 s
* `lgamma_thousand`: 0.190 s
* `gamma_half_rational`: 0.342 s

Timings depend on the machine and exclude loading imported modules.
-/

open Real RealFP

namespace RealFP.Examples.Gamma

/-- `Γ(1/2) = √π`, both sides enclosed independently. -/
theorem gamma_half :
    (1.772453850905 : ℝ) < Real.Gamma (1/2) ∧ Real.Gamma (1/2) < 1.772453850906 := by
  interval

theorem gamma_half_sqrt_pi :
    |Real.Gamma (1/2) - √π| < 0.00000000000002 := by
  interval

theorem gamma_half_to_three :
    ∀ x ∈ Set.Icc (0.5 : ℝ) 3, 0.88 ≤ Real.Gamma x ∧ Real.Gamma x ≤ 2.000001 := by
  interval

theorem gamma_two_to_three :
    ∀ x ∈ Set.Icc (2 : ℝ) 3, 0.999999999999 ≤ Real.Gamma x ∧ Real.Gamma x ≤ 2.000000000001 := by
  interval

/-- The minimum on `[1, 2]` is approximately `0.8856031944`, at `x ≈ 1.461632145`. -/
theorem gamma_minimum :
    ∀ x ∈ Set.Icc (1 : ℝ) 2, 0.885 ≤ Real.Gamma x := by
  interval

theorem gamma_neg_half :
    (-3.544907701812 : ℝ) < Real.Gamma (-1/2) ∧ Real.Gamma (-1/2) < -3.544907701811 := by
  interval

theorem gamma_neg_three_halves :
    (2.363271801207 : ℝ) < Real.Gamma (-3/2) ∧ Real.Gamma (-3/2) < 2.363271801208 := by
  interval

theorem lgamma_half :
    (0.572364942924 : ℝ) < lgamma (1/2) ∧ lgamma (1/2) < 0.572364942925 := by
  interval

theorem lgamma_thousand :
    (5905.220423209 : ℝ) < lgamma 1000 ∧ lgamma 1000 < 5905.220423211 := by
  interval

/-- A sharper enclosure directly from the rational kernel bounds. -/
theorem gamma_half_rational :
    (1.772453850905515 : ℝ) ≤ Real.Gamma (1/2) ∧ Real.Gamma (1/2) ≤ 1.772453850905517 := by
  have h := GammaProof.gammaPosBounds_spec (q := 1/2) (by norm_num) 64
  have hlo : (1.772453850905515 : ℚ) ≤ (Interval64.Gamma.gammaPosBounds (1/2) 64).1 := by
    decide +kernel
  have hhi : (Interval64.Gamma.gammaPosBounds (1/2) 64).2 ≤ (1.772453850905517 : ℚ) := by
    decide +kernel
  have hlo' : (1.772453850905515 : ℝ) ≤ ((Interval64.Gamma.gammaPosBounds (1/2) 64).1 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hlo
    norm_num at this ⊢
    linarith
  have hhi' : ((Interval64.Gamma.gammaPosBounds (1/2) 64).2 : ℝ) ≤ (1.772453850905517 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hhi
    norm_num at this ⊢
    linarith
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  exact ⟨hlo'.trans h.1, h.2.trans hhi'⟩

end RealFP.Examples.Gamma

#print axioms RealFP.Examples.Gamma.gamma_half
#print axioms RealFP.Examples.Gamma.gamma_half_sqrt_pi
#print axioms RealFP.Examples.Gamma.gamma_half_to_three
#print axioms RealFP.Examples.Gamma.gamma_two_to_three
#print axioms RealFP.Examples.Gamma.gamma_minimum
#print axioms RealFP.Examples.Gamma.gamma_neg_half
#print axioms RealFP.Examples.Gamma.gamma_neg_three_halves
#print axioms RealFP.Examples.Gamma.lgamma_half
#print axioms RealFP.Examples.Gamma.lgamma_thousand
#print axioms RealFP.Examples.Gamma.gamma_half_rational
