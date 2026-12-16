import RealFPGridXSound.WPureValid
import RealFPGridN6Tests.W
import RealFPGridX.WTapeGen

/-! # End to end: `proveWPure_valid` on a W test problem

The validator's `Bool` and the pure checker are discharged by `native_decide` on the actual data
(`PW2`, two variables on `[0, 1]²`, the tree certificate `hexW`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.WPure RealFP.N6.WTest

namespace RealFP.N6.WPureValidE2E

set_option linter.concreteInstances false

theorem pw2_valid : WV.builderValid DW2 (WV.genWits DW2) = true := by native_decide

theorem pw2_check : checkGridWPureF DW2 0 hexW ((boxes [((0 : ℚ), (1 : ℚ)), (0, 1)]).map toIC) = true := by
  native_decide

theorem pw2_holds (xs : List ℝ) (hxs : RealFP.InBoxes xs [((0 : ℚ), (1 : ℚ)), (0, 1)]) : WHolds PW2 [] xs :=
  proveWPure_valid DW2 (WV.genWits DW2) pw2_valid (by simp) (by simp) _ 0 hexW pw2_check xs hxs

#print axioms pw2_holds

end RealFP.N6.WPureValidE2E
