/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridN6Tests.W
import RealFPGridN6Tests.XSound
import RealFPGridXSound.XGrid

/-! # Test: format 5 through the Extended Grid route (`RealFPGridX/XGrid.lean`)

On the format-5 test problems (`P`, `P0`, `PA`) and all their test strings (valid trees, every
one-bit mutation, random strings), `checkXGridOfXT` (C checker `rfg_check_w` on `WProb.ofX P`) and
`checkXGridOfX` give the verdict of `checkGridXT`, and some strings are accepted. -/

open Interval64 Interval64.KF RealFP.Grid

namespace RealFP.N6.XGridTest
open RealFP.N6.XTest RealFP.N6.WTest

def DX : WData (WProb.ofX P) Ts := xgridDataOfX P Ts
def DX0 : WData (WProb.ofX P0) Ts := xgridDataOfX P0 Ts
def DXA : WData (WProb.ofX RealFP.N6.XAuto.PA) Ts := xgridDataOfX RealFP.N6.XAuto.PA Ts

def agree (Q : XProb) (D : XData Q Ts) (DX : WData (WProb.ofX Q) Ts) (cs : List String) : Nat × Nat :=
  cs.foldl (fun (a, n) h =>
    let x := checkGridXT D 0 h box
    let s := checkXGridOfX Q Ts 0 h box
    let c := checkXGridOfXT DX 0 h box
    (a + (if x == s && s == c then 1 else 0), n + (if c then 1 else 0))) (0, 0)

theorem xgrid_P : (agree P D DX casesC).1 = casesC.length ∧ 0 < (agree P D DX casesC).2 := by
  native_decide
theorem xgrid_P0 : (agree P0 D0 DX0 casesC).1 = casesC.length := by native_decide
theorem xgrid_PA : (agree RealFP.N6.XAuto.PA RealFP.N6.XAuto.DA DXA casesC).1 = casesC.length := by
  native_decide

/-- The route's verdict on the produced trees. -/
theorem xgrid_tree : checkXGridOfXT DX 0 hexP box = true ∧ checkXGridOfXT DX0 0 hexP0 box = true := by
  native_decide

example (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds P Ts xs :=
  proveXGridOfX DX (fun T hT => by simp only [Ts, List.mem_singleton] at hT; subst hT; exact tiny_cert)
    (noRefs rfl) bsP 0 hexP (by native_decide) xs h

end RealFP.N6.XGridTest
