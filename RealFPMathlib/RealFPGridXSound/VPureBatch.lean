/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridXSound.VPure
import RealFPGridX.VPureBatch

/-! # Soundness of the batched format-4 / 4c checkers (`iv-tape` and `iv-gpu`)

* `proveVPureTape` / `proveVPureTapeAuto`: sorry-free soundness for `iv-tape` (standard axioms only;
  invocations via `native_decide` add `Lean.ofReduceBool` / `Lean.trustCompiler`);
* `proveVPureGpu` / `proveVPureGpuAuto`: soundness for `iv-gpu` (adds the explicit GPU axiom
  `RealFP.Grid.VPure.gpu_tape_batch_trusted`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.WPure

namespace RealFP.Grid.VPure

set_option linter.concreteInstances false

theorem checkGridVPureBatchF_holds {as : List GAtom} {n : Nat} {A : Array AT} {ws : Array WV.TWit}
    {evalBatch : Array LeafTask → Bool}
    (hBatch : ∀ b, evalBatch b = true → evalLeafBatchSpec as A b = true)
    (hV : validV as n A ws = true) {cap d l0 : Nat} {hex : String} {act : Option Nat}
    {env : List KI} {sr : Nat}
    (h : checkGridVPureBatchF evalBatch cap n as A d l0 hex act (env.map toIC) sr = true)
    (hw : ∀ X ∈ env, WF X) (xs : List ℝ)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) : AnyHolds as xs := by
  obtain ⟨t, ht⟩ := checkGridVPureBatchF_sound hBatch hV h
  obtain ⟨j, a, hj, -, hh⟩ := checkV_sound as t act env xs hw hxs ht
  exact anyHolds_of_mem hj hh

/-- **`iv-tape`** disjunction theorem on rational boxes (with prebuilt validated tapes). -/
theorem proveVPureTape (as : List GAtom) (A : Array AT) (ws : Array WV.TWit) (pt : PackedFor as A)
    (bs : List (ℚ × ℚ)) (hV : validV as bs.length A ws = true) (d sr : Nat) (hex : String)
    (h : checkGridVPureBatchF (evalLeafBatchCpu as A pt bs.length) batchCap bs.length as A d 0
      hex none ((boxes bs).map toIC) sr = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs :=
  checkGridVPureBatchF_holds
    (fun b hb => by simpa [evalLeafBatchCpu_eq] using hb)
    hV h (boxes_wf bs) xs (RealFP.boxes_mem hxs)

/-- One-shot **`iv-tape`** proof of a format-4 (`sr = 0`) or format-4c (`sr = 1`) certificate
on rational boxes (for `interval_grid (check := iv-tape)`). -/
theorem proveVPureTapeAuto (as : List GAtom) (bs : List (ℚ × ℚ)) (d sr : Nat) (hex : String)
    (h : checkGridVPureTape bs.length as d sr hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs := by
  simp only [checkGridVPureTape, Bool.and_eq_true] at h
  exact proveVPureTape as (buildATs as bs.length) (genWitsV as bs.length (buildATs as bs.length))
    (PackedFor.build as (buildATs as bs.length)) bs h.1 d sr hex h.2 xs hxs

/-- **`iv-gpu`** disjunction theorem on rational boxes (uses `gpu_tape_batch_trusted`). -/
theorem proveVPureGpu (as : List GAtom) (A : Array AT) (ws : Array WV.TWit) (pt : PackedFor as A)
    (bs : List (ℚ × ℚ)) (hV : validV as bs.length A ws = true) (d sr : Nat) (hex : String)
    (h : checkGridVPureBatchF (evalLeafBatchGpu as A pt bs.length) batchCap bs.length as A d 0
      hex none ((boxes bs).map toIC) sr = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs :=
  checkGridVPureBatchF_holds
    (fun b hb => gpu_tape_batch_trusted as A pt bs.length b hb)
    hV h (boxes_wf bs) xs (RealFP.boxes_mem hxs)

/-- One-shot **`iv-gpu`** proof of a format-4 (`sr = 0`) or format-4c (`sr = 1`) certificate
on rational boxes (for `interval_grid (check := iv-gpu)`). -/
theorem proveVPureGpuAuto (as : List GAtom) (bs : List (ℚ × ℚ)) (d sr : Nat) (hex : String)
    (h : checkGridVPureGpu bs.length as d sr hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs := by
  simp only [checkGridVPureGpu, Bool.and_eq_true] at h
  exact proveVPureGpu as (buildATs as bs.length) (genWitsV as bs.length (buildATs as bs.length))
    (PackedFor.build as (buildATs as bs.length)) bs h.1 d sr hex h.2 xs hxs

end RealFP.Grid.VPure
