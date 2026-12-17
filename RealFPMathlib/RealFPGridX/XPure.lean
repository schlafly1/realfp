/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.WPureProof
import RealFPGridX.WTapeCheck
import RealFPGridX.WTapeGen
import RealFPGridX.Roots

/-! # Pure-Lean format-5 checker (choices (2) and (3), docs/PHASE3_XPURE.md)

The format-5 grid check without the hand-written C grid checker: a format-5 problem `P` is run as the
W problem `WProb.ofX P` through the pure-Lean fuel walk `checkGridWPureF` (RealFPGridX/WPureProof.lean).
The prebuilt tapes of the W data are validated once (`WV.builderValid` on the generated witnesses
`WV.genWits`); a failed validation rejects every certificate.

* `XPData P Ts`: the W data of `WProb.ofX P`, the tape witnesses and the validator verdict (evaluated
  once per process when `D` is a closed definition);
* `checkGridXPureF D l0 hex env`: validator verdict && the pure walk;
* `leafOKXP D`: a closed campaign leaf checked with `checkGridXPureF` (the pure `leafOKX`);
* `validX D`: the validator verdict alone (a cheap `native_decide` sanity check).

Under `IV64_BACKEND=pure` (choice (2)) no C code runs; in the normal build (choice (3)) only the
interval kernels are C. Soundness: RealFPGridXSound/XPure.lean. -/

open Interval64 Interval64.KF RealFP.Grid.WPure

namespace RealFP.Grid.XP

/-- The data of the pure format-5 checker for problem `P` and tables `Ts`. -/
structure XPData (P : XProb) (Ts : List XTab) where
  D : WData (WProb.ofX P) Ts
  ws : Array WV.TWit
  ok : Bool
  okEq : ok = WV.builderValid D ws

/-- Build the data: the W data of `WProb.ofX P` and its tape witnesses (the validator runs lazily, once). -/
def XPData.build [ExtTbl] (P : XProb) (Ts : List XTab) : XPData P Ts :=
  let D := WData.build (WProb.ofX P) Ts
  let ws := WV.genWits D
  ⟨D, ws, WV.builderValid D ws, rfl⟩

/-- The tape validator's verdict. -/
def validX {P : XProb} {Ts : List XTab} (D : XPData P Ts) : Bool := D.ok

/-- **The pure format-5 check** of the certificate `hex` (at level `l0`) on the box `env`. -/
def checkGridXPureF [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  D.ok && checkGridWPureF D.D l0 hex env

/-- A closed leaf: its format-5 tree on its box, with the pure checker. -/
def leafOKXP [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPData P Ts) (p : List KI × CLeaf) : Bool :=
  match p.2 with
  | .job l0 hex => checkGridXPureF D l0 hex (p.1.map toIC)
  | .opn => false

end RealFP.Grid.XP
