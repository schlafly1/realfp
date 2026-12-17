/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridN6Tests.VPure
import RealFPGridN6Tests.Tab120.Rows0
import RealFPGridN6Tests.Tab120.Rows60

/-! # The pure format-4c checker against the C checker (normal build only)

Not buildable by a pure-backend build (`IV64_BACKEND=pure`): it runs the C grid checker (`leafOKRT`, `checkTabRows`).

* `data_eq`: the copies in `RealFPGridN6Tests/VPureData.lean` are the original test data;
* `cells200_c`, `ok0_c`: the C checker on the same cells and rows (for the time ratio, `set_option profiler true`);
* `tampered_agree`: on every cell with its last hex digit flipped, the pure and the C checker give the same verdict,
  and some are rejected. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.VPure RealFP.N6.VPureTest

namespace RealFP.N6.VPureVsC

set_option linter.concreteInstances false

theorem data_eq : RealFP.N6.VPureData.cells200 = RealFP.N6.PairTab.cells200 ∧
    RealFP.N6.VPureData.rows0 = RealFPGridN6Tests.Tab120.rows0 ∧
    RealFP.N6.VPureData.rows60 = RealFPGridN6Tests.Tab120.rows60 := by
  native_decide

set_option profiler true in
theorem cells200_c : (RealFP.N6.PairTab.parseCells RealFP.N6.PairTab.cells200).all
    (leafOKRT RealFP.N6.PairTab.T 3 1) = true := by native_decide

set_option profiler true in
theorem ok0_c : checkTabRows RealFP.N6.PairTab.T RealFPGridN6Tests.Tab120.Th RealFPGridN6Tests.Tab120.tabL 0
    RealFPGridN6Tests.Tab120.rows0 = true := by native_decide

theorem tampered_agree :
    tamperedCells.all (fun p => leafOKRP 3 RealFP.N6.PairTab.qs A 3 1 p == leafOKRT RealFP.N6.PairTab.T 3 1 p) = true ∧
    (tamperedCells.filter (fun p => !leafOKRT RealFP.N6.PairTab.T 3 1 p)).length > 0 := by
  native_decide

/-- Wall time (ms) of `k` runs of the C checker on the 200 cells (after a warm-up run that builds the tapes). -/
def timeC (k : Nat) : IO Nat := do
  let cs := RealFP.N6.PairTab.parseCells RealFP.N6.PairTab.cells200
  let _ ← IO.lazyPure fun _ => cs.all (leafOKRT RealFP.N6.PairTab.T 3 1)
  let t0 ← IO.monoMsNow
  let mut ok := true
  for i in [0:k] do
    let r ← IO.lazyPure fun _ => (cs.drop (i % 2)).all (leafOKRT RealFP.N6.PairTab.T 3 1)
    ok := ok && r
  let t1 ← IO.monoMsNow
  unless ok do throw <| IO.userError "C check failed"
  return t1 - t0

#eval show IO Unit from do
  let c ← timeC 10
  let p ← timePure 10
  IO.println s!"10 x 200 cells: C checker {c} ms, pure checker {p} ms"

end RealFP.N6.VPureVsC
