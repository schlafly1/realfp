/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridXSound.VPureBatch
import RealFPGridN6Tests.VPureData

/-! # Differential test: `iv-tape` (`checkGridVPureBatchF` + `evalLeafBatchCpu`) vs `iv` (`checkGridVPureF`)

Tests on the 200 N=6 pair-table cells (15 witness atoms, format 4c):
* `iv-tape` agrees with `iv` on all 200 valid cells (both with `batchCap` and with tiny `cap = 7` to
  stress multi-batch flushing);
* `iv-tape` rejects empty certificates on all 200 cells;
* `iv-tape` agrees with `iv` cell-for-cell on all 200 tampered certificates (last hex digit flipped);
* soundness theorem `cells200_iv_tape_holds` has 0 `sorry` and no GPU axiom. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.WPure RealFP.Grid.VPure
open RealFP.N6.PairTab RealFPGridN6Tests.Tab120 RealFP.N6.VPureData

namespace RealFP.N6.VPureBatchTest

set_option linter.concreteInstances false

def A : Array AT := buildATs qs 3
def Ws : Array WV.TWit := genWitsV qs 3 A
def PT : PackedFor qs A := PackedFor.build qs A

theorem qs_valid : validV qs 3 A Ws = true := by native_decide

def leafOKTape (cap : Nat) (p : List KI × CLeaf) : Bool :=
  match p.2 with
  | .job l0 hex =>
    checkGridVPureBatchF (evalLeafBatchCpu qs A PT 3) cap 3 qs A 3 l0 hex none (p.1.map toIC) 1
  | .opn => false

theorem cells200_iv_tape : (parseCells cells200).all (leafOKTape batchCap) = true := by native_decide

theorem cells200_iv_tape_cap7 : (parseCells cells200).all (leafOKTape 7) = true := by native_decide

theorem empty_rejected_iv_tape :
    (parseCells cells200).all (fun p => match p.2 with
      | .job l0 _ => !leafOKTape batchCap (p.1, .job l0 "") | .opn => true) = true := by
  native_decide

def flipLast (s : String) : String :=
  match s.toList.reverse with
  | c :: t => String.ofList ((if c == '0' then '1' else '0') :: t).reverse
  | [] => s

def tamperedCells : List (List KI × CLeaf) :=
  (parseCells cells200).filterMap fun p => match p.2 with
    | .job l0 h => some (p.1, .job l0 (flipLast h))
    | .opn => none

theorem tampered_agree_iv_vs_iv_tape :
    tamperedCells.all (fun p => leafOKTape batchCap p == leafOKRP 3 qs A 3 1 p) = true := by
  native_decide

#eval show IO Unit from do
  let rej := (tamperedCells.filter (fun p => !leafOKTape batchCap p)).length
  IO.println s!"iv-tape tampered cells rejected: {rej} of {tamperedCells.length}"

#print axioms cells200_iv_tape
#print axioms tampered_agree_iv_vs_iv_tape

end RealFP.N6.VPureBatchTest
