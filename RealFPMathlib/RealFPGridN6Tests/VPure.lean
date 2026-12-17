/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridXSound.VPure
import RealFPGridN6Tests.Tab120.Rows0
import RealFPGridN6Tests.Tab120.Rows60

/-! # Smoke test: the pure-Lean format-4c checker `checkGridVPureF` (RealFPGridX/VPure.lean)

On the N=6 pair-table test data (15 witness atoms `qs` in 3 variables, format 4c):

* `qs_valid`: the proved tape validator accepts the W builder's tapes `A` (witnesses `Ws`, untrusted generator);
* `cells200_pure`: the 200 Step-0 pilot cells (`RealFPGridN6Tests/Tapes.lean`) pass `leafOKRP`;
* `ok0_pure`, `ok60_pure`: rows 0–3 and 60–61 of the 120 × 120 test table pass `checkTabRowsP` (the same job lines
  as `Tab120.ok0`, `ok60` with the C checker);
* `tampered_rejected`: a flipped bit in a cell certificate, and an empty one, are rejected;
* `cells200_holds`, `rows0_holds`: the soundness corollaries (`leafOKRP_sound`, `rowsOK_of_checkP`).

`backend` (`#eval`) is `Interval64.Directed.backendId ()`: `2` in the pure build (`IV64_BACKEND=pure`, choice (2)),
`0` or `1` with the C interval kernels (choice (3)). Timings: `set_option profiler true` below. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.WPure RealFP.Grid.VPure
open RealFP.N6.PairTab RealFPGridN6Tests.Tab120

namespace RealFP.N6.VPureTest

set_option linter.concreteInstances false

/-- The interval backend this module runs on (`2` = pure Lean). -/
def backend : Nat := (Interval64.Directed.backendId ()).toNat

#eval s!"VPure smoke test: backendId = {backend}"

/-- The atoms' tapes (W builder, untrusted) and the validator's witnesses (untrusted). -/
def A : Array AT := buildATs qs 3
def Ws : Array WV.TWit := genWitsV qs 3 A

set_option profiler true in
theorem qs_valid : validV qs 3 A Ws = true := by native_decide

set_option profiler true in
theorem cells200_pure : (parseCells cells200).all (leafOKRP 3 qs A 3 1) = true := by native_decide

set_option profiler true in
/-- The same cells with the C checker (`Tapes.lean`), for the time ratio. -/
theorem cells200_c : (parseCells cells200).all (leafOKRT T 3 1) = true := by native_decide

set_option profiler true in
theorem ok0_pure : checkTabRowsP qs A Th tabL 0 rows0 = true := by native_decide

set_option profiler true in
/-- The same rows with the C checker (`Tab120.ok0`), for the time ratio. -/
theorem ok0_c : checkTabRows T Th tabL 0 rows0 = true := by native_decide

set_option profiler true in
theorem ok60_pure : checkTabRowsP qs A Th tabL 60 rows60 = true := by native_decide

/-- Flip the last hex digit of a certificate. -/
def flipLast (s : String) : String :=
  match s.toList.reverse with
  | c :: t => String.ofList ((if c == '0' then '1' else '0') :: t).reverse
  | [] => s

def tamperedCells : List (List KI × CLeaf) :=
  (parseCells cells200).filterMap fun p => match p.2 with
    | .job l0 h => some (p.1, .job l0 (flipLast h))
    | .opn => none

/-- Bad certificates are rejected: every cell with its last digit flipped that the C checker rejects, the pure
checker rejects too (and the two agree cell by cell); the empty certificate is rejected. -/
theorem tampered_rejected :
    tamperedCells.all (fun p => leafOKRP 3 qs A 3 1 p == leafOKRT T 3 1 p) = true ∧
    (tamperedCells.filter (fun p => !leafOKRT T 3 1 p)).length > 0 ∧
    (parseCells cells200).all (fun p => match p.2 with
      | .job l0 _ => !leafOKRP 3 qs A 3 1 (p.1, .job l0 "") | .opn => true) = true := by
  native_decide

#eval s!"tampered cells rejected: {(tamperedCells.filter (fun p => !leafOKRP 3 qs A 3 1 p)).length} of {tamperedCells.length}"

theorem hdr_ok : Th.ok = true := by native_decide

/-- Soundness corollary: every cell's box satisfies some atom (pure checker, validated tapes). -/
theorem cells200_holds : ∀ p ∈ parseCells cells200, ∀ xs, KMem p.1 xs → AnyHolds qs xs :=
  fun p hp => leafOKRP_sound qs_valid 3 1 p (List.all_eq_true.1 cells200_pure p hp)

/-- Soundness corollary: rows 0–3 of the test table are certified (`RowsOK`). -/
theorem rows0_holds : RowsOK qs Th tabL 0 (0 + rows0.length) :=
  rowsOK_of_checkP qs_valid hdr_ok rows0 0 ok0_pure

#print axioms cells200_holds
#print axioms rows0_holds

end RealFP.N6.VPureTest
