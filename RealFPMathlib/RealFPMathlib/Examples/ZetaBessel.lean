/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel-checked examples for `RealFP.zeta`, `RealFP.besselJ0`, and `RealFP.besselJ1`.
Every theorem in this file uses only the standard three Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — no `sorry` and no `native_decide`.
-/
import RealFPMathlib.Extensions.Zeta
import RealFPMathlib.Extensions.Bessel
import RealFPMathlib.Front

open Real RealFP

namespace RealFP.Examples.ZetaBessel

/-! ### Riemann zeta examples -/

/-- `ζ(2)` agrees with `π² / 6` to 14 decimal places (kernel-checked). -/
theorem zeta_two_approx_pi_sq_div_six :
    |zeta 2 - π ^ 2 / 6| < (1e-14 : ℝ) := by
  interval

/-- Apéry's constant `ζ(3) ≈ 1.2020569031595942...` enclosed to 14 decimals. -/
theorem zeta_three_apery :
    (1.20205690315959 : ℝ) < zeta 3 ∧ zeta 3 < (1.20205690315960 : ℝ) := by
  interval

/-- Interval bound on `ζ(s)` over `[2, 3]` using antitonicity. -/
theorem zeta_interval_two_three :
    ∀ s ∈ Set.Icc (2 : ℝ) 3, (1.202 : ℝ) ≤ zeta s ∧ zeta s ≤ (1.645 : ℝ) := by
  interval

/-- Large-argument bound `1 ≤ ζ(s) ≤ 1 + 10⁻¹⁵` on `[64, 100]`. -/
theorem zeta_large_arg :
    ∀ s ∈ Set.Icc (64 : ℝ) 100, (1 : ℝ) ≤ zeta s ∧ zeta s ≤ (1.000000000000001 : ℝ) := by
  interval

/-! ### Bessel `J_0` and `J_1` examples -/

/-- First positive zero of `J_0` lies in `(2.404, 2.405)` (sign change: `J_0(2.404) > 0 > J_0(2.405)`). -/
theorem besselJ0_first_zero_sign_change :
    (0 : ℝ) < besselJ0 (2.404 : ℝ) ∧ besselJ0 (2.405 : ℝ) < (0 : ℝ) := by
  interval

/-- `J_0(1) ≈ 0.7651976865579666...` enclosed to 14 decimals. -/
theorem besselJ0_at_one :
    (0.76519768655796 : ℝ) < besselJ0 1 ∧ besselJ0 1 < (0.76519768655797 : ℝ) := by
  interval

/-- `J_1(1) ≈ 0.4400505857449335...` enclosed to 14 decimals. -/
theorem besselJ1_at_one :
    (0.44005058574493 : ℝ) < besselJ1 1 ∧ besselJ1 1 < (0.44005058574494 : ℝ) := by
  interval

/-- First positive zero of `J_1` lies in `(3.831, 3.832)` (sign change). -/
theorem besselJ1_first_zero_sign_change :
    (0 : ℝ) < besselJ1 (3.831 : ℝ) ∧ besselJ1 (3.832 : ℝ) < (0 : ℝ) := by
  interval

/-- Interval bound on `J_0(x)` over `[0, 1]`. -/
theorem besselJ0_on_unit_interval :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, (0.765 : ℝ) ≤ besselJ0 x ∧ besselJ0 x ≤ (1.0001 : ℝ) := by
  interval

end RealFP.Examples.ZetaBessel
