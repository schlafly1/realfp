/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGrid
import RealFPGridExamples.CampaignW.Main

/-! Examples and tests for `interval_grid (check := vpure)` (the pure-Lean format-4/4c checker,
`RealFP.Grid.VPure.proveVPureAuto`, no C grid checker `rfg_check_v` in the trust base) and
`interval_grid (use := …)` with a format-4/4c campaign theorem (`AnyHolds`). -/

open Real

namespace RealFP.Grid.VPureExamples

theorem single_vpure :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, x * y - x ^ 2 ≤ 1 / 4 := by
  interval_grid (check := vpure)

theorem disj_4c_vpure :
    ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      x ^ 2 + y ^ 2 ≤ 9 / 10 ∨ 1 / 2 ≤ x ^ 2 + y ^ 2 := by
  interval_grid (split := widest) (check := vpure)

theorem param_4c_vpure (h : ℝ) (hh : h ∈ Set.Icc (1 : ℝ) (11 / 10)) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (x * y - x ^ 2) * h ≤ 3 / 10 := by
  interval_grid (param := h) (split := widest) (check := vpure)

theorem rosen_widest_use :
    ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-1 : ℝ) 3, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      -1/1000000 ≤ (1 - x)^2 + 100*(y - x^2)^2 + z * x * y ∨ x + y ≤ -5/2 := by
  interval_grid (split := widest) (use := RealFPGridExamples.CampaignW.holds)

end RealFP.Grid.VPureExamples

namespace RealFP.Grid.TrustNameExamples

/-! The trust-tier aliases: `(check := iv)` = `(check := vpure)` (pure-Lean checker, tier
"Interval FFI" on the C interval backend), `(check := c)` = `(check := cpu)` (C grid checker,
tier "C checker"). `(check := lean)` is `iv` plus the pure-Lean interval backend, so it is only
accepted in an `IV64_BACKEND=pure` build. -/

theorem single_iv :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, x * y - x ^ 2 ≤ 1 / 4 := by
  interval_grid (check := iv)

theorem disj_4c_iv :
    ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      x ^ 2 + y ^ 2 ≤ 9 / 10 ∨ 1 / 2 ≤ x ^ 2 + y ^ 2 := by
  interval_grid (split := widest) (check := iv)

theorem disj_4c_c :
    ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      x ^ 2 + y ^ 2 ≤ 9 / 10 ∨ 1 / 2 ≤ x ^ 2 + y ^ 2 := by
  interval_grid (split := widest) (check := c)

set_option realfp.grid.check "iv" in
theorem single_opt_iv :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, x * y - x ^ 2 ≤ 1 / 4 := by
  interval_grid

end RealFP.Grid.TrustNameExamples
