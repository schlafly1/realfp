/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridN6Tests.XPure
import RealFPGridN6Tests.X3
import RealFPGridN6Tests.XAuto

/-! # The pure format-5 checker against the C checker (normal build only)

Imports the C tests (`checkGridXT`), so this module is not built under `IV64_BACKEND=pure`; the pure smoke
test is `RealFPGridN6Tests/XPure.lean`. Checks that the data copies (`RealFPGridN6Tests/XPureData/`) are the
originals' certificates, and that the pure checker gives the C checker's verdict on every mutation. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.XP RealFP.N6.XPureTest

namespace RealFP.N6.XPureVsC

set_option linter.concreteInstances false

/-- The job records of campaign leaves. -/
def jobsOf (ls : List (List KI × CLeaf)) : List (Nat × String) :=
  ls.map fun p => match p.2 with | .job l h => (l, h) | .opn => (0, "")

/-- The copied certificates are the originals. -/
theorem data_same : RealFP.N6.XPD.XTest.hexP = RealFP.N6.XTest.hexP ∧
    RealFP.N6.XPD.XTest.hexP0 = RealFP.N6.XTest.hexP0 ∧ RealFP.N6.XPD.XTest2.hex2 = RealFP.N6.XTest2.hex2 ∧
    RealFP.N6.XPD.XTest3.hexT = RealFP.N6.XTest3.hexT ∧ RealFP.N6.XPD.XTest3.hexZ = RealFP.N6.XTest3.hexZ ∧
    RealFP.N6.XPD.XAuto.hexA = RealFP.N6.XAuto.hexA ∧ jobsOf RealFP.N6.XPD.XTest.lsA = jobsOf RealFP.N6.XTest.lsA ∧
    jobsOf RealFP.N6.XPD.XTest3.lsT = jobsOf RealFP.N6.XTest3.lsT := by native_decide

def disagreeC {P : XProb} {Ts : List XTab} (D : XPData P Ts) (DC : XData P Ts) (bx : List Interval64)
    (hs : List String) : Nat :=
  (hs.filter fun h => checkGridXPureF D 0 h bx != checkGridXT DC 0 h bx).length

theorem vsC_tiny : disagreeC DP RealFP.N6.XPD.XTest.D RealFP.N6.XPD.XTest.box RealFP.N6.XTest.cases = 0 := by
  native_decide
theorem vsC_120 : disagreeC DP2 RealFP.N6.XPD.XTest2.D2 RealFP.N6.XPD.XTest2.box2 RealFP.N6.XTest3.casesZ = 0 := by
  native_decide
theorem vsC_auto : disagreeC DPA RealFP.N6.XPD.XAuto.DA RealFP.N6.XPD.XTest.box RealFP.N6.XAuto.casesA = 0 := by
  native_decide

end RealFP.N6.XPureVsC
