/-
`Real.sinc` examples (`RealFPMathlib/Extensions/Sinc.lean`): bounds, roots, integrals, and
optimisation — including smooth derivatives, centred forms, optimisation, and `integral_bound`
across `0`.
-/
import RealFPMathlib.Extensions.Sinc
import RealFPMathlib.Front

open Real RealFP

namespace RealFP.Examples.Sinc

/-! Bounds: `sinc 1 = sin 1 ≈ 0.8414709848`; `sinc 0 = 1`; near `0`, `sinc x ≈ 1 - x²/6` -/

example : (0.841470984 : ℝ) < sinc 1 ∧ sinc 1 < 0.841470985 := by realfp
example : (0.9999 : ℝ) < sinc 0 := by realfp
example : (0.99999999833 : ℝ) < sinc 1e-4 ∧ sinc 1e-4 < 0.99999999834 := by realfp
example : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0.45 ≤ sinc x := by realfp
example : ∀ x ∈ Set.Icc (-10 : ℝ) 10, sinc x ≤ 1 := by realfp
-- `0` inside the box: evenness, Taylor series near `0`, and smooth derivatives across `0`
example (x : ℝ) (h0 : -1 ≤ x) (h1 : x ≤ 1) : 0.84 ≤ sinc x := by interval

/-! Smooth derivative-based bounds across `0` (centred forms / monotonicity) -/

theorem sinc_ge_quad_across_zero :
    ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 1 - x ^ 2 / 5 ≤ sinc x := by realfp

theorem sinc_le_quad_across_zero :
    ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), sinc x ≤ 1 - x ^ 2 / 7 := by realfp

/-! Roots: `sinc x = 1/2` at `x ≈ 1.8954943`; the first zero is `π` -/

example : ∃ x ∈ Set.Icc (1.89549 : ℝ) 1.8955, sinc x = 1/2 := by root_exists
-- Krawczyk needs `sin`/`cos` in the kernel (~0.5 s each) on many boxes: check `∃!` natively.
example : ∃! x ∈ Set.Icc (1.8 : ℝ) 2, sinc x = 1/2 := by realfp (trust := native)
example : ∃! x ∈ Set.Icc (3 : ℝ) 3.2, sinc x = 0 := by realfp (trust := native)

/-! Integrals: `∫₁² sinc = Si 2 - Si 1 ≈ 0.6593299`, `∫₀¹ sinc = Si 1 ≈ 0.94608307`,
and `∫_{-1}^1 sinc = 2 Si 1 ≈ 1.89216614` (all kernel-checked across `0`). -/

example : (∫ x in (1 : ℝ)..2, sinc x) ∈ Set.Icc (0.655 : ℝ) 0.663 := by integral_bound

theorem sinc_integral_zero_one :
    (∫ x in (0 : ℝ)..1, sinc x) ∈ Set.Icc (0.945 : ℝ) 0.947 := by integral_bound

theorem sinc_integral_across_zero :
    (∫ x in (-1 : ℝ)..1, sinc x) ∈ Set.Icc (1.891 : ℝ) 1.893 := by integral_bound

-- One-line form shown in `docs/TUTORIAL.md`
example : (∫ x in (-1 : ℝ)..1, sinc x) ∈ Set.Icc (1.891 : ℝ) 1.893 := by integral_bound

/-! Optimisation across `0` and on `[0, 10]` -/

-- Maximum of `sinc x - x / 10` on `[-1, 1]` (attained near `x ≈ -0.303`, value `≈ 1.01507`)
theorem sinc_tilted_max_ub :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, sinc x - x / 10 ≤ 1.016 := by realfp

theorem sinc_tilted_max_lb :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, (1.015 : ℝ) ≤ sinc x - x / 10 := by realfp

-- `min_{[0, 10]} sinc ≈ -0.2172336` at the first root of `tan x = x`, `x ≈ 4.4934`
example : ∀ x ∈ Set.Icc (0 : ℝ) 10, -0.21724 ≤ sinc x := by realfp (trust := native)
example : ∃ x ∈ Set.Icc (0 : ℝ) 10, sinc x ≤ -0.21723 := by realfp

#print axioms sinc_ge_quad_across_zero
#print axioms sinc_le_quad_across_zero
#print axioms sinc_integral_zero_one
#print axioms sinc_integral_across_zero
#print axioms sinc_tilted_max_ub
#print axioms sinc_tilted_max_lb

end RealFP.Examples.Sinc
