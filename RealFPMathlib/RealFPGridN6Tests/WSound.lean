import RealFPGridN6Tests.W
import RealFPGridXSound.W
import RealFPGridN6Tests.XSound

/-! # Test: the extended format-5 checker end to end (wip-wleaf)

From the C checker `checkGridWT` via `proveW`: the conjunctive tree (`demoConj`), single weighted
leaves on the whole box (`demoWl`, `demoWl2`), the weighted tree (`demoWTree`), the explicit cut
(`demoXcut`) and the parameter problem (`demoParam`). -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6

namespace RealFP.N6.WTest

def bsU : List (ℚ × ℚ) := [(0, 1), (0, 1)]

theorem demoConj (xs : List ℝ) (h : RealFP.InBoxes xs bsU) : WHolds PC [] xs :=
  proveW DC (by simp) (by simp) bsU 0 hexC (by native_decide) xs h

theorem demoWl (xs : List ℝ) (h : RealFP.InBoxes xs bsU) : WHolds PW [] xs :=
  proveW DWW (by simp) (by simp) bsU 0 hw1 (by native_decide) xs h

theorem demoWl2 (xs : List ℝ) (h : RealFP.InBoxes xs bsU) : WHolds PW [] xs :=
  proveW DWW (by simp) (by simp) bsU 0 hw3 (by native_decide) xs h

theorem demoWTree (xs : List ℝ) (h : RealFP.InBoxes xs bsU) : WHolds PW2 [] xs :=
  proveW DW2 (by simp) (by simp) bsU 0 hexW (by native_decide) xs h

theorem demoXcut (xs : List ℝ) (h : RealFP.InBoxes xs [(0, 1)]) : WHolds PX [] xs :=
  proveW DX (by simp) (by simp) [(0, 1)] 0 hexX (by native_decide) xs h

theorem demoParam (xs : List ℝ) (h : RealFP.InBoxes xs [(0, 1), (1, 2)]) : WHolds PP [] xs :=
  proveW DP (by simp) (by simp) [(0, 1), (1, 2)] 0 hexPP (by native_decide) xs h

/-- The format-5 demo as an extended problem (compatibility of the statements). -/
theorem demo_ofX (xs : List ℝ) (h : RealFP.InBoxes xs RealFP.N6.XTest.bsP) :
    WHolds (WProb.ofX RealFP.N6.XTest.P) RealFP.N6.XTest.Ts xs :=
  (wholds_ofX _ _ _).2 (RealFP.N6.XTest.demo xs h)

end RealFP.N6.WTest
