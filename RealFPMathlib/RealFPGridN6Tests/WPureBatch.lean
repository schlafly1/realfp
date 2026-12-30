/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridN6Tests.W
import RealFPGridXSound.WPureBatch
import RealFPGridXSound.XPureBatch
import RealFPGridND.CheckBatch

/-! # Differential & axiom tests: `WPureBatch` / `XPureBatch` (`iv-tape`, `iv-gpu`)

* Differential parity: `checkGridWPureTape` (and multi-batch `cap = 3`) agrees 100% with
  `checkGridWPureF` on every format-5W test suite in `RealFPGridN6Tests/W.lean` (format-5 compat,
  conjunctive atoms, weighted leaves, explicit cuts, parameters, mutations, and random strings).
* Trig (`sin`/`cos`) test: exercises `iv_trig` in `c/iv_tape_batch.c` under `XPureBatch`.
* Axiom audit: confirms 0 `sorry`, standard axioms only for `iv-tape`, and only the single
  shared GPU axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted` for `iv-gpu`. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.WPure RealFP.Grid.VPure RealFP.Grid.XP

namespace RealFP.N6.WPureBatchTest
open RealFP.N6.XTest RealFP.N6.WTest

set_option linter.concreteInstances false

def agreeTape (Q : WProb) (Ts : List XTab) (D : WData Q Ts) (bx : List Interval64) (cs : List String) :
    Nat × Nat × Nat :=
  let pt := packWData D
  cs.foldl (fun (a, nt, nf) h =>
    let p := checkGridWPureF D 0 h bx
    let t := checkGridWPureTape D pt 0 h bx
    let t3 := checkGridWPureBatchF D (fun C hc => evalLeafBatchCpu Q.cAtoms C.ats (pt.for C hc) Q.d) 3 0 h bx
    (a + (if p == t && t == t3 then 1 else 0), nt + (if t then 1 else 0), nf + (if t then 0 else 1)))
    (0, 0, 0)

theorem wp_compat_tape :
    (agreeTape WP Ts DW box casesC).1 = casesC.length ∧ 0 < (agreeTape WP Ts DW box casesC).2.1 := by
  native_decide

theorem wp0_compat_tape : (agreeTape WP0 Ts DW0 box casesC).1 = casesC.length := by native_decide
theorem wpa_compat_tape : (agreeTape WPA Ts DWA box casesC).1 = casesC.length := by native_decide

theorem conj_agree_tape :
    (agreeTape PC [] DC boxC casesConj).1 = casesConj.length ∧
    0 < (agreeTape PC [] DC boxC casesConj).2.1 ∧
    0 < (agreeTape PC [] DC boxC casesConj).2.2 := by native_decide

theorem w_agree_tape :
    (agreeTape PW2 [] DW2 boxC casesW).1 = casesW.length ∧
    0 < (agreeTape PW2 [] DW2 boxC casesW).2.1 ∧
    (agreeTape PW [] DWW boxC casesW).1 = casesW.length ∧
    0 < (agreeTape PW [] DWW boxC casesW).2.1 := by native_decide

theorem x_agree_tape :
    (agreeTape PX [] DX boxX casesX).1 = casesX.length ∧
    0 < (agreeTape PX [] DX boxX casesX).2.1 := by native_decide

theorem p_agree_tape :
    (agreeTape PP [] DP boxP casesP).1 = casesP.length ∧
    0 < (agreeTape PP [] DP boxP casesP).2.1 := by native_decide

/-! ### `sin`/`cos` format-5X test (exercises `iv_trig` in `c/iv_tape_batch.c`) -/

def trigProb : XProb where
  d := 2
  sr := 0
  as := [
    { e := .add (.mul (.sin (.var 0)) (.sin (.var 0))) (.mul (.cos (.var 0)) (.cos (.var 0))),
      upper := true, c := 2, ord := 0 },
    { e := .sub (.cos (.var 1)) (.rat 0), upper := false, c := -11 / 10, ord := 0 }
  ]

def trigData : XPDataB trigProb [] := XPDataB.build trigProb []
def trigBox : List (ℚ × ℚ) := [(0, 1), (-1, 1)]
def trigEnv : List Interval64 := (boxes trigBox).map toIC

/-- Natural leaf on atom 0: bits `0 0 0 0` = `"0"`. -/
theorem trig_iv_tape : checkGridXPureTape trigData 0 "0" trigEnv = true := by native_decide

theorem trig_iv_tape_holds (xs : List ℝ) (hxs : RealFP.InBoxes xs trigBox) :
    XHolds trigProb [] xs :=
  proveXPureTape trigData (by simp) (by simp) trigBox 0 "0" trig_iv_tape xs hxs

/-- Cross-tree `leavesOKTape` test on a list of two trig leaves. -/
def trigLeaves : List (List KI × CLeaf) :=
  [(boxes trigBox, .job 0 "0"), (boxes trigBox, .job 0 "0")]

theorem trig_leaves_tape : leavesOKTape trigData trigLeaves = true := by native_decide

/-! ### More than 16 variables (`gridMaxD` = 32)

18-, 20- and 32-variable problems: `Σᵢ (xᵢ - xᵢ²) ≤ 4d/5` on `[0, 1]^d`. The natural interval
evaluation gives `Σᵢ ([0, 1] - [0, 1]) = [-d, d]`, so the natural leaf `"0"` fails. The centred
leaf `"2"` (bits `001`) passes: with midpoints `1/2` and derivatives `1 - 2xᵢ ∈ [-1, 1]` it
encloses the sum in `d/4 + [-d/2, d/2] = [-d/4, 3d/4]`. `iv-tape` must agree with the pure checker
`checkGridWPureF` on both. (Under `iv-gpu` these leaves now go to the GPU kernel, whose
variable arrays hold `RFG_MAXD` = 32 variables.) -/

def bigSum (n : Nat) : IExpr :=
  (List.range n).foldl (fun acc i => .add acc (.sub (.var i) (.pow (.var i) 2))) (.rat 0)

def bigProb (n : Nat) : WProb :=
  WProb.ofX { d := n, sr := 0, as := [{ e := bigSum n, upper := true, c := 4 * (n : ℚ) / 5, ord := 1 }] }

def bigEnv (n : Nat) : List Interval64 := (boxes (List.replicate n ((0, 1) : ℚ × ℚ))).map toIC

/-- `(pure, iv-tape)` verdicts of the natural leaf `"0"` and the centred leaf `"2"`. -/
def bigVerdicts (n : Nat) : (Bool × Bool) × (Bool × Bool) :=
  let Q := bigProb n
  let D : WData Q [] := WData.build Q []
  let pt := packWData D
  let env := bigEnv n
  ((checkGridWPureF D 0 "0" env, checkGridWPureTape D pt 0 "0" env),
   (checkGridWPureF D 0 "2" env, checkGridWPureTape D pt 0 "2" env))

theorem big18_iv_tape : bigVerdicts 18 = ((false, false), (true, true)) := by native_decide
theorem big20_iv_tape : bigVerdicts 20 = ((false, false), (true, true)) := by native_decide
theorem big32_iv_tape : bigVerdicts 32 = ((false, false), (true, true)) := by native_decide

#print axioms big18_iv_tape
#print axioms big32_iv_tape

/-! ### Axiom audits -/

#print axioms RealFP.Grid.WPure.walkWFBatch_sound
#print axioms RealFP.Grid.WPure.checkGridWPureBatchF_sound
#print axioms RealFP.Grid.WPure.checkGridWPureTape_sound
#print axioms RealFP.Grid.WPure.checkGridWPureGpu_sound
#print axioms RealFP.Grid.WPure.proveWPureTape_valid
#print axioms RealFP.Grid.WPure.proveWPureGpu_valid
#print axioms RealFP.Grid.XP.proveXPureTape
#print axioms RealFP.Grid.XP.proveXPureGpu
#print axioms RealFP.Grid.XP.proveCampaignXTape
#print axioms RealFP.Grid.XP.proveCampaignXGpu
#print axioms RealFP.Grid.XP.ND.Tape.ndRange_sound
#print axioms RealFP.Grid.XP.ND.Tape.ndLeafRange_sound
#print axioms RealFP.Grid.XP.ND.Gpu.ndRange_sound
#print axioms RealFP.Grid.XP.ND.Gpu.ndLeafRange_sound
#print axioms trig_iv_tape_holds

end RealFP.N6.WPureBatchTest
