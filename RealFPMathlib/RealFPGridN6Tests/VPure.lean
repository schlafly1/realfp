/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridXSound.VPure
import RealFPGridN6Tests.VPureData

/-! # Smoke test: the pure-Lean format-4c checker `checkGridVPureF` (RealFPGridX/VPure.lean)

Runs under **both** builds: the normal build (choice (3): C interval kernels) and a pure-backend build
(`IV64_BACKEND=pure`, choice (2): no hand-written C). It imports no module that runs the C grid checker
(the data are copies, `RealFPGridN6Tests/VPureData.lean`). On the N=6 pair-table test data (15 witness atoms `qs`
in 3 variables, format 4c):

* `qs_valid`: the proved tape validator accepts the W builder's tapes `A` (witnesses `Ws`, untrusted generator);
* `cells200_pure`: the 200 Step-0 pilot cells pass `leafOKRP`;
* `ok0_pure`, `ok60_pure`: rows 0–1 and 60–61 of the 120 × 120 test table pass `checkTabRowsP` (the job lines of
  `Tab120.ok0`, `ok60`);
* `empty_rejected`: the empty certificate is rejected on every cell; the `#eval` counts the cells whose
  certificate with its last hex digit flipped is rejected (`RealFPGridN6Tests/VPureVsC.lean` checks cell by cell,
  in the C build, that the C checker gives the same verdicts);
* `cells200_holds`, `rows0_holds`: the soundness corollaries (`leafOKRP_sound`, `rowsOK_of_checkP`).

The `#eval` prints `Interval64.Directed.backendId ()`: `2` = pure Lean, `0`/`1` = C kernels. Timings:
`set_option profiler true`. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.WPure RealFP.Grid.VPure
open RealFP.N6.PairTab RealFPGridN6Tests.Tab120 RealFP.N6.VPureData

namespace RealFP.N6.VPureTest

set_option linter.concreteInstances false

#eval show IO Unit from do
  IO.println s!"VPure smoke test: interval backend {← Interval64.Directed.backendName} (backendId {← Interval64.Directed.backendId ()})"

/-- The atoms' tapes (W builder, untrusted) and the validator's witnesses (untrusted). -/
def A : Array AT := buildATs qs 3
def Ws : Array WV.TWit := genWitsV qs 3 A

set_option profiler true in
theorem qs_valid : validV qs 3 A Ws = true := by native_decide

set_option profiler true in
theorem cells200_pure : (parseCells cells200).all (leafOKRP 3 qs A 3 1) = true := by native_decide

set_option profiler true in
theorem ok0_pure : checkTabRowsP qs A Th tabL 0 rows0 = true := by native_decide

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

theorem empty_rejected :
    (parseCells cells200).all (fun p => match p.2 with
      | .job l0 _ => !leafOKRP 3 qs A 3 1 (p.1, .job l0 "") | .opn => true) = true := by
  native_decide

#eval s!"tampered cells rejected by the pure checker: {(tamperedCells.filter (fun p => !leafOKRP 3 qs A 3 1 p)).length} of {tamperedCells.length}"


/-- Wall time (ms) of `k` runs of the pure checker on the 200 cells (after one warm-up run that builds the tapes). -/
def timePure (k : Nat) : IO Nat := do
  let cs := parseCells cells200
  let _ ← IO.lazyPure fun _ => cs.all (leafOKRP 3 qs A 3 1)
  let t0 ← IO.monoMsNow
  let mut ok := true
  for i in [0:k] do
    let r ← IO.lazyPure fun _ => (cs.drop (i % 2)).all (leafOKRP 3 qs A 3 1)
    ok := ok && r
  let t1 ← IO.monoMsNow
  unless ok do throw <| IO.userError "pure check failed"
  return t1 - t0

#eval show IO Unit from do
  let ms ← timePure 10
  IO.println s!"pure checker, 10 x 200 cells: {ms} ms ({← Interval64.Directed.backendName})"

theorem hdr_ok : Th.ok = true := by native_decide

/-- Soundness corollary: every cell's box satisfies some atom (pure checker, validated tapes). -/
theorem cells200_holds : ∀ p ∈ parseCells cells200, ∀ xs, KMem p.1 xs → AnyHolds qs xs :=
  fun p hp => leafOKRP_sound qs_valid 3 1 p (List.all_eq_true.1 cells200_pure p hp)

/-- Soundness corollary: rows 0–1 of the test table are certified (`RowsOK`). -/
theorem rows0_holds : RowsOK qs Th tabL 0 (0 + rows0.length) :=
  rowsOK_of_checkP qs_valid hdr_ok rows0 0 ok0_pure

#print axioms cells200_holds
#print axioms rows0_holds

end RealFP.N6.VPureTest
