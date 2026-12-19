/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGrid

/-! Examples and axiom audit for `interval_grid (check := iv-tape)` (CPU batched flat-tape
evaluator under Lean's proved `walkVFBatch` tree walker). -/

open Real

namespace RealFP.Grid.VPureBatchExamples

theorem single_iv_tape :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, x * y - x ^ 2 ≤ 1 / 4 := by
  interval_grid (check := iv-tape)

theorem disj_4c_iv_tape :
    ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      x ^ 2 + y ^ 2 ≤ 9 / 10 ∨ 1 / 2 ≤ x ^ 2 + y ^ 2 := by
  interval_grid (split := widest) (check := iv-tape)

theorem param_4c_iv_tape (h : ℝ) (hh : h ∈ Set.Icc (1 : ℝ) (11 / 10)) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (x * y - x ^ 2) * h ≤ 3 / 10 := by
  interval_grid (param := h) (split := widest) (check := iv-tape)

theorem taylor_iv_tape :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      x * y - x ^ 2 ≤ 1 / 4 := by
  interval_grid (taylor := true) (check := iv-tape)

theorem transc_iv_tape :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Real.arctan x + Real.arccos (x / 2) ≤ 3 := by
  interval_grid (taylor := true) (check := iv-tape)

set_option realfp.grid.check "iv-tape" in
theorem single_opt_iv_tape :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, x * y - x ^ 2 ≤ 1 / 4 := by
  interval_grid

#print axioms RealFP.Grid.VPure.walkVFBatch_sound
#print axioms RealFP.Grid.VPure.checkGridVPureBatchF_sound
#print axioms RealFP.Grid.VPure.proveVPureTape
#print axioms RealFP.Grid.VPure.proveVPureTapeAuto
#print axioms single_iv_tape
#print axioms disj_4c_iv_tape
#print axioms transc_iv_tape

end RealFP.Grid.VPureBatchExamples
