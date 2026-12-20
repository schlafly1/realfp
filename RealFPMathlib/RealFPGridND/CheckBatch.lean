/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridND.CheckPure
import RealFPGridX.XPureBatch

/-! # Batched ND campaign check (`iv-tape`, `iv-gpu`)

Mathlib-free, precompiled ND campaign drivers that batch leaves across all trees in a leaf range
(`ndLeafRange`) or across all roots in a root range (`ndRange`), plus Mathlib-free soundness
lemmas reducing directly to `XP.ND.ndLeafRange` and `XP.ND.ndRange`.

* `RealFP.Grid.XP.ND.Tape`: `iv-tape` (multithreaded CPU flat-tape evaluator; standard axioms only).
* `RealFP.Grid.XP.ND.Gpu`: `iv-gpu` (CUDA/NVRTC GPU flat-tape evaluator; uses only
  `RealFP.Grid.VPure.gpu_tape_batch_trusted`). -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.ND RealFP.Grid.XP

namespace RealFP.Grid.XP.ND

/-- Collect all closed leaves for roots in `is`, returning `none` if any root fails to parse or
chain. Collecting them into one list lets `leavesOKTape` / `leavesOKGpu` saturate 65,536-leaf
GPU/CPU batches across multiple small roots. -/
def collectRangeLeaves (P : XProb) (Ts : List XTab)
    (rs : List (Nat × List KI)) (gs : List (List String)) :
    List Nat → Option (List (List KI × CLeaf))
  | [] => some []
  | i :: rest =>
    match ndChain P Ts rs gs i with
    | some (r, ps) =>
      match chainOpenN splitOK kLower kUpper CLeaf.isOpen ps [r.2] with
      | some (ls, _) =>
        match collectRangeLeaves P Ts rs gs rest with
        | some lrest => some (ls ++ lrest)
        | none => none
      | none => none
    | none => none

private theorem collectRangeLeaves_sound [ExtTbl] {P : XProb} {Ts : List XTab}
    (D : XPData P Ts) (rs : List (Nat × List KI)) (gs : List (List String)) :
    ∀ (is : List Nat) (ls : List (List KI × CLeaf)),
      collectRangeLeaves P Ts rs gs is = some ls →
      ls.all (leafOKXP D) = true →
      is.all (fun i => match ndChain P Ts rs gs i with
        | some (r, ps) => XP.ND.rootChainOKN D r ps
        | none => false) = true
  | [], _, _, _ => rfl
  | i :: rest, ls, hc, hall => by
    unfold collectRangeLeaves at hc
    split at hc
    · rename_i r ps hch
      split at hc
      · rename_i ls1 os1 hco
        split at hc
        · rename_i lrest hcr
          cases hc
          rw [List.all_append, Bool.and_eq_true] at hall
          simp only [List.all_cons, hch, Bool.and_eq_true]
          refine ⟨?_, collectRangeLeaves_sound D rs gs rest lrest hcr hall.2⟩
          simp only [XP.ND.rootChainOKN, hco, hall.1]
        · cases hc
      · cases hc
    · cases hc

namespace Tape

/-- Cross-root `iv-tape` check of roots `a … b-1`. -/
def ndRange [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (rootsTxt blob : String) (a b : Nat) : Bool :=
  let rs := ndRoots P.d rootsTxt
  let gs := ndGroups blob
  match collectRangeLeaves P Ts rs gs (List.range' a (b - a)) with
  | some ls => leavesOKTape D ls
  | none => false

/-- Cross-tree `iv-tape` check of closed leaves `a … b-1` of root `i`. -/
def ndLeafRange [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (rootsTxt blob : String) (i a b : Nat) : Bool :=
  match ndRootLeaves P Ts rootsTxt blob i with
  | some (ls, _) => leavesOKTape D ((ls.drop a).take (b - a))
  | none => false

theorem ndRange_sound [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (rootsTxt blob : String) (a b : Nat)
    (h : Tape.ndRange D rootsTxt blob a b = true) :
    XP.ND.ndRange D.base rootsTxt blob a b = true := by
  unfold Tape.ndRange at h
  unfold XP.ND.ndRange
  dsimp only at h ⊢
  generalize ndRoots P.d rootsTxt = rs at h ⊢
  generalize ndGroups blob = gs at h ⊢
  split at h
  · rename_i ls hc
    exact collectRangeLeaves_sound D.base rs gs (List.range' a (b - a)) ls hc (leavesOKTape_sound D ls h)
  · simp at h

theorem ndLeafRange_sound [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (rootsTxt blob : String) (i a b : Nat)
    (h : Tape.ndLeafRange D rootsTxt blob i a b = true) :
    XP.ND.ndLeafRange D.base rootsTxt blob i a b = true := by
  unfold Tape.ndLeafRange at h
  unfold XP.ND.ndLeafRange
  split at h
  · rename_i ls os hr
    simp only [hr]
    exact leavesOKTape_sound D _ h
  · simp at h

end Tape

namespace Gpu

/-- Cross-root `iv-gpu` check of roots `a … b-1`. -/
def ndRange [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (rootsTxt blob : String) (a b : Nat) : Bool :=
  let rs := ndRoots P.d rootsTxt
  let gs := ndGroups blob
  match collectRangeLeaves P Ts rs gs (List.range' a (b - a)) with
  | some ls => leavesOKGpu D ls
  | none => false

/-- Cross-tree `iv-gpu` check of closed leaves `a … b-1` of root `i`. -/
def ndLeafRange [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (rootsTxt blob : String) (i a b : Nat) : Bool :=
  match ndRootLeaves P Ts rootsTxt blob i with
  | some (ls, _) => leavesOKGpu D ((ls.drop a).take (b - a))
  | none => false

theorem ndRange_sound [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (rootsTxt blob : String) (a b : Nat)
    (h : Gpu.ndRange D rootsTxt blob a b = true) :
    XP.ND.ndRange D.base rootsTxt blob a b = true := by
  unfold Gpu.ndRange at h
  unfold XP.ND.ndRange
  dsimp only at h ⊢
  generalize ndRoots P.d rootsTxt = rs at h ⊢
  generalize ndGroups blob = gs at h ⊢
  split at h
  · rename_i ls hc
    exact collectRangeLeaves_sound D.base rs gs (List.range' a (b - a)) ls hc (leavesOKGpu_sound D ls h)
  · simp at h

theorem ndLeafRange_sound [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (rootsTxt blob : String) (i a b : Nat)
    (h : Gpu.ndLeafRange D rootsTxt blob i a b = true) :
    XP.ND.ndLeafRange D.base rootsTxt blob i a b = true := by
  unfold Gpu.ndLeafRange at h
  unfold XP.ND.ndLeafRange
  split at h
  · rename_i ls os hr
    simp only [hr]
    exact leavesOKGpu_sound D _ h
  · simp at h

end Gpu

end RealFP.Grid.XP.ND
