/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.XPure
import RealFPGridX.WPureBatch

/-! # Batched format-5X checker (`iv-tape`, `iv-gpu`)

Extends `XPData P Ts` with precomputed packed tapes (`PackedW`) (`XPDataB P Ts`) and provides:
* `checkGridXPureTape` / `checkGridXPureGpu`: single-tree `iv-tape` and `iv-gpu` checks;
* `leavesOKBatch` / `leavesOKTape` / `leavesOKGpu`: cross-tree batched checking of a list of
  `(box, CLeaf)` pairs, threading a single `Array LeafTask` (cap `batchCap = 65536`) across all
  trees in the list so small trees still form large GPU/CPU batches.

Soundness theorems (`checkGridXPureTape_sound`, `checkGridXPureGpu_sound`, `leavesOKTape_sound`,
`leavesOKGpu_sound`) are Mathlib-free and reduce directly to `checkGridXPureF` / `leafOKXP`.
`iv-gpu` reuses the single GPU axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted`. -/

open Interval64 Interval64.KF RealFP.Grid.WPure RealFP.Grid.VPure

namespace RealFP.Grid.XP

/-- `XPData P Ts` together with prepacked flat tapes for `iv-tape` / `iv-gpu`. -/
structure XPDataB (P : XProb) (Ts : List XTab) where
  base : XPData P Ts
  pt : PackedW base.D

/-- Build `XPDataB` once per problem. -/
def XPDataB.build [ExtTbl] (P : XProb) (Ts : List XTab) : XPDataB P Ts :=
  let base := XPData.build P Ts
  ⟨base, packWData base.D⟩

/-- Single-tree `iv-tape` format-5X check. -/
def checkGridXPureTape [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (l0 : Nat) (hex : String) (env : List Interval64) : Bool :=
  D.base.ok && checkGridWPureTape D.base.D D.pt l0 hex env

/-- Single-tree `iv-gpu` format-5X check. -/
def checkGridXPureGpu [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (l0 : Nat) (hex : String) (env : List Interval64) : Bool :=
  D.base.ok && checkGridWPureGpu D.base.D D.pt l0 hex env

theorem checkGridXPureTape_sound [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (l0 : Nat) (hex : String) (env : List Interval64)
    (h : checkGridXPureTape D l0 hex env = true) :
    checkGridXPureF D.base l0 hex env = true := by
  simp only [checkGridXPureTape, checkGridXPureF, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, checkGridWPureTape_sound D.base.D D.pt l0 hex env h.2⟩

theorem checkGridXPureGpu_sound [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (l0 : Nat) (hex : String) (env : List Interval64)
    (h : checkGridXPureGpu D l0 hex env = true) :
    checkGridXPureF D.base l0 hex env = true := by
  simp only [checkGridXPureGpu, checkGridXPureF, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, checkGridWPureGpu_sound D.base.D D.pt l0 hex env h.2⟩

/-! ### Cross-tree batched leaf checking (`leavesOKBatch`) -/

/-- Walk a list of `(box, CLeaf)` pairs, threading one `Array LeafTask` batch across all trees. -/
def walkLeavesBatch [ExtTbl] {P : XProb} {Ts : List XTab}
    (evalBatch : Array LeafTask → Bool) (cap : Nat)
    (D : WData (WProb.ofX P) Ts) (C : Ctx) :
    List (List KI × CLeaf) → Array LeafTask → Bool × Array LeafTask
  | [], batch => (true, batch)
  | (box, leaf) :: rest, batch =>
    match leaf with
    | .opn => (false, batch)
    | .job l0 hex =>
      let env := box.map toIC
      if env.length == (WProb.ofX P).d then
        let (ok1, _, b1) := walkWFBatch evalBatch cap (WProb.ofX P) Ts C hex.toUTF8
          (4 * hex.utf8ByteSize + 2) l0 env.toArray 0 batch
        if !ok1 then (false, b1)
        else walkLeavesBatch evalBatch cap D C rest b1
      else (false, batch)

/-- Cross-tree batched check of a list of `(box, CLeaf)` pairs. -/
def leavesOKBatch [ExtTbl] {P : XProb} {Ts : List XTab}
    (D : XPDataB P Ts) (evalBatch : (C : Ctx) → ctxOf D.base.D = some C → Array LeafTask → Bool)
    (cap : Nat) (ls : List (List KI × CLeaf)) : Bool :=
  if D.base.ok && D.base.D.ok && (WProb.ofX P).valid then
    match hc : ctxOf D.base.D with
    | some C =>
      let (ok, rem) := walkLeavesBatch (evalBatch C hc) cap D.base.D C ls (Array.mkEmpty cap)
      ok && (rem.isEmpty || evalBatch C hc rem)
    | none => ls.all (leafOKXP D.base)
  else ls.isEmpty

private theorem ctxOf_fieldsX {P : WProb} {Ts : List XTab} {D : WData P Ts} {C : Ctx}
    (h : ctxOf D = some C) :
    C.sl = (P.xas.map XAtom.slot).toArray ∧
    C.firstIdx = (Array.range P.xas.length).map (firstIdxF P) := by
  unfold ctxOf at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

private theorem walkLeavesBatch_sound [ExtTbl] {P : XProb} {Ts : List XTab}
    {evalBatch : Array LeafTask → Bool} {cap : Nat}
    {D : XPData P Ts} {C : Ctx}
    (hDok : D.ok = true) (hWDok : D.D.ok = true) (hPv : (WProb.ofX P).valid = true)
    (hc : ctxOf D.D = some C)
    (hBatch : ∀ b, evalBatch b = true → evalLeafBatchSpec (WProb.ofX P).cAtoms C.ats b = true) :
    ∀ (ls : List (List KI × CLeaf)) (batch : Array LeafTask),
      (walkLeavesBatch evalBatch cap D.D C ls batch).1 = true →
      evalLeafBatchSpec (WProb.ofX P).cAtoms C.ats
        (walkLeavesBatch evalBatch cap D.D C ls batch).2 = true →
      ls.all (leafOKXP D) = true ∧
      evalLeafBatchSpec (WProb.ofX P).cAtoms C.ats batch = true
  | [], batch, _, h2 => ⟨rfl, h2⟩
  | (box, leaf) :: rest, batch, h1, h2 => by
    unfold walkLeavesBatch at h1 h2
    cases leaf with
    | opn => simp at h1
    | job l0 hex =>
      simp only at h1 h2
      split at h1
      next hlen =>
        simp only [hlen, ↓reduceIte] at h2
        rcases hw : walkWFBatch evalBatch cap (WProb.ofX P) Ts C hex.toUTF8
            (4 * hex.utf8ByteSize + 2) l0 (box.map toIC).toArray 0 batch with ⟨ok1, pos1, b1⟩
        rw [hw] at h1 h2
        cases ok1
        · simp at h1
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2
          have ⟨hrest, hb1⟩ := walkLeavesBatch_sound hDok hWDok hPv hc hBatch rest b1 h1 h2
          have ⟨hsl, hfi⟩ := ctxOf_fieldsX hc
          have ⟨hw1, _, hb⟩ := walkWFBatch_sound (Ts := Ts) hsl hfi hBatch cap hex.toUTF8
            (4 * hex.utf8ByteSize + 2) l0 (box.map toIC).toArray 0 batch
            (by rw [hw]) (by rw [hw]; exact hb1)
          refine ⟨?_, hb⟩
          simp only [List.all_cons, Bool.and_eq_true]
          refine ⟨?_, hrest⟩
          simp only [leafOKXP, checkGridXPureF, checkGridWPureF, hDok, hWDok, hPv, hlen,
            Bool.and_true, ↓reduceIte, hc]
          exact hw1
      next => simp at h1

theorem leavesOKBatch_sound [ExtTbl] {P : XProb} {Ts : List XTab}
    {D : XPDataB P Ts} {evalBatch : (C : Ctx) → ctxOf D.base.D = some C → Array LeafTask → Bool}
    (hBatch : ∀ C hc b, evalBatch C hc b = true → evalLeafBatchSpec (WProb.ofX P).cAtoms C.ats b = true)
    {cap : Nat} {ls : List (List KI × CLeaf)}
    (h : leavesOKBatch D evalBatch cap ls = true) :
    ls.all (leafOKXP D.base) = true := by
  unfold leavesOKBatch at h
  split at h
  next hg =>
    simp only [Bool.and_eq_true] at hg
    split at h
    · rename_i C hc
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      have hrem : evalLeafBatchSpec (WProb.ofX P).cAtoms C.ats
          (walkLeavesBatch (evalBatch C hc) cap D.base.D C ls (Array.mkEmpty cap)).2 = true := by
        rcases h.2 with hemp | hev
        · rw [Array.isEmpty_iff.mp hemp]; simp [evalLeafBatchSpec]
        · exact hBatch C hc _ hev
      exact (walkLeavesBatch_sound hg.1.1 hg.1.2 hg.2 hc (hBatch C hc) ls
        (Array.mkEmpty cap) h.1 hrem).1
    · exact h
  next =>
    cases ls with
    | nil => rfl
    | cons _ _ => simp at h

/-- Cross-tree `iv-tape` leaf-list checker. -/
def leavesOKTape [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (ls : List (List KI × CLeaf)) : Bool :=
  leavesOKBatch D
    (fun C hc => evalLeafBatchCpu (WProb.ofX P).cAtoms C.ats (D.pt.for C hc) (WProb.ofX P).d)
    batchCap ls

/-- Cross-tree `iv-gpu` leaf-list checker. -/
def leavesOKGpu [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (ls : List (List KI × CLeaf)) : Bool :=
  leavesOKBatch D
    (fun C hc => evalLeafBatchGpu (WProb.ofX P).cAtoms C.ats (D.pt.for C hc) (WProb.ofX P).d)
    batchCap ls

theorem leavesOKTape_sound [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (ls : List (List KI × CLeaf)) (h : leavesOKTape D ls = true) :
    ls.all (leafOKXP D.base) = true :=
  leavesOKBatch_sound (fun _ _ _ hb => hb) h

theorem leavesOKGpu_sound [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (ls : List (List KI × CLeaf)) (h : leavesOKGpu D ls = true) :
    ls.all (leafOKXP D.base) = true :=
  leavesOKBatch_sound
    (fun C hc b hb =>
      gpu_tape_batch_trusted (WProb.ofX P).cAtoms C.ats (D.pt.for C hc) (WProb.ofX P).d b hb) h

end RealFP.Grid.XP
