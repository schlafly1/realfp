/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.W
import RealFPGridX.Roots

/-! # Extended Grid (`xgrid`): format-5 problems through the extended format-5 checker

Extended Grid (`xgrid`, docs/CertificateFormats.md §1.0) is the extended format 5 (W,
`RealFPGridX/W.lean`): `WProb`, `checkGridW` (specification) and `checkGridWT` (C checker
`rfg_check_w`). Format 5 (X) is its compatible subset through `WProb.ofX`: a format-5 problem `P`
becomes the W problem `WProb.ofX P` (no `conj`, `wleaf`, `xcut`, `ds = d`), and a format-5
certificate is read unchanged.

This module gives the format-5 entry points of that route, as plain aliases (equal by `rfl`):

* `xgridDataOfX P Ts`: the `WData` of `WProb.ofX P`;
* `checkXGridOfX P Ts l0 hex env` = `checkGridW (WProb.ofX P) Ts l0 hex env` (specification);
* `checkXGridOfXT D l0 hex env` = `checkGridWT D l0 hex env` (C checker `rfg_check_w`);
* `leafOKXGrid D`: a closed campaign leaf checked by `checkXGridOfXT` (the Extended Grid `leafOKX`).

Soundness (`proveXGridOfX`, `leafOKXGrid_sound`, concluding `XHolds P`): `RealFPGridXSound/XGrid.lean`.

The older format-5 entry points (`XData`, `checkGridX`, `checkGridXT` with `rfg_check_x`,
`leafOKX`, `proveX`) are kept unchanged, so existing format-5 certificates, generated modules and
the campaign / stage / shard / ND drivers keep working as before. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- The Extended Grid data of a format-5 problem: the `WData` of `WProb.ofX P`. -/
def xgridDataOfX (P : XProb) (Ts : List XTab) : WData (WProb.ofX P) Ts :=
  WData.build (WProb.ofX P) Ts

/-- **Extended Grid check of a format-5 certificate** (specification): `checkGridW` on `WProb.ofX P`. -/
def checkXGridOfX [ExtTbl] (P : XProb) (Ts : List XTab) (l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkGridW (WProb.ofX P) Ts l0 hex env

theorem checkXGridOfX_eq [ExtTbl] (P : XProb) (Ts : List XTab) (l0 : Nat) (hex : String)
    (env : List Interval64) :
    checkXGridOfX P Ts l0 hex env = checkGridW (WProb.ofX P) Ts l0 hex env := rfl

/-- **Extended Grid check of a format-5 certificate** by the C checker `rfg_check_w`:
`checkGridWT` on the data of `WProb.ofX P`. -/
def checkXGridOfXT [ExtTbl] {P : XProb} {Ts : List XTab} (D : WData (WProb.ofX P) Ts)
    (l0 : Nat) (hex : String) (env : List Interval64) : Bool :=
  checkGridWT D l0 hex env

theorem checkXGridOfXT_eq [ExtTbl] {P : XProb} {Ts : List XTab} (D : WData (WProb.ofX P) Ts)
    (l0 : Nat) (hex : String) (env : List Interval64) :
    checkXGridOfXT D l0 hex env = checkXGridOfX P Ts l0 hex env := rfl

/-- A closed campaign leaf of a format-5 problem, checked by the Extended Grid C checker. -/
def leafOKXGrid [ExtTbl] {P : XProb} {Ts : List XTab} (D : WData (WProb.ofX P) Ts)
    (p : List KI × CLeaf) : Bool :=
  match p.2 with
  | .job l0 hex => checkXGridOfXT D l0 hex (p.1.map toIC)
  | .opn => false

end RealFP.Grid
