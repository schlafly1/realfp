/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Examples for `realfp_taylor_sos`: multivariate Taylor-model + exact Putinar SOS proofs
for non-polynomial inequalities on boxes (`docs/TAYLOR_SOS.md`).

All theorems below use the default `kernel` trust tier (`decide +kernel`), depending
only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
import RealFPMathlib.TaylorSOSTactic

namespace RealFP.Examples.TaylorSOS

/-- Example 1 (2D `exp`, diagonal valley `x = y`, tight margin `10⁻⁵`).
`exp(x - y) + exp(y - x) ≥ 2` vanishes along the entire diagonal `x = y`.
Pure interval bisection must cover that diagonal with hundreds of tiny boxes;
`realfp_taylor_sos` closes `[-1/4, 1/4]²` in a single order-6 Taylor-SOS leaf (0 splits). -/
theorem exp_valley_2d :
    ∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
    ∀ y ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
      (2 - 1 / 100000 : ℝ) ≤ Real.exp (x - y) + Real.exp (y - x) := by
  realfp_taylor_sos (order := 6) (prec := 16)

/-- Example 2 (2D coupled `exp` + `cos` with linear cancellation, tight margin `10⁻⁵`).
`exp(x - y) - cos(x + y) - (x - y) = x² + y² + O(r³) ≥ 0` vanishes at `(0, 0)`.
Interval arithmetic loses the cancellation between `exp(x - y)` and `-(x - y)`;
`realfp_taylor_sos` closes `[-1/4, 1/4]²` in a single order-6 Taylor-SOS leaf (0 splits). -/
theorem exp_cos_cancel_2d :
    ∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
    ∀ y ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
      (-1 / 100000 : ℝ) ≤ Real.exp (x - y) - Real.cos (x + y) - (x - y) := by
  realfp_taylor_sos (order := 6) (prec := 16)

/-- Example 3 (2D `arctan` + `sqrt` along diagonal valley `x + y = 0`).
Near `u = x + y = 0`, `arctan(u) + √(1 + u²) - 1 - u = u²/2 - u³/3 - u⁴/8 + ... ≥ 0`.
Exercises the MVT remainder bounds for `Real.arctan` and `Real.sqrt` in a single leaf. -/
theorem atan_sqrt_2d :
    ∀ x ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5),
    ∀ y ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5),
      (-1 / 2000 : ℝ) ≤
        Real.arctan (x + y) + Real.sqrt (1 + (x + y) ^ 2) - 1 - (x + y) := by
  realfp_taylor_sos (order := 6) (prec := 16)

/-- Example 4 (3D `exp` AM-GM in log-coordinates along 1D diagonal `x = y = z`).
`exp(x - y) + exp(y - z) + exp(z - x) ≥ 3` vanishes along `x = y = z`.
3D interval bisection hits thousands of subboxes even for margin `10⁻⁴`;
`realfp_taylor_sos` closes `[-1/8, 1/8]³` in a single order-4 Taylor-SOS leaf (0 splits). -/
theorem exp_amgm_3d :
    ∀ x ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8),
    ∀ y ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8),
    ∀ z ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8),
      (3 - 1 / 10000 : ℝ) ≤ Real.exp (x - y) + Real.exp (y - z) + Real.exp (z - x) := by
  realfp_taylor_sos (order := 4) (prec := 16)

end RealFP.Examples.TaylorSOS
