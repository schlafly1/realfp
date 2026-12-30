/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.VPure

/-! # Batched leaf evaluation under Lean's proved format-4 / 4c tree walker (`iv-tape`, `iv-gpu`)

All certificate bit-decoding, tree-walking, box-splitting, monotonicity-face reduction, and tape
validation (`validV`) stay in Lean with a sorry-free soundness proof (`walkVFBatch_sound`,
`checkGridVPureBatchF_sound`) reducing to `checkGridVPureF` / `checkV`.

Instead of evaluating each natural or centred leaf immediately in Lean, `walkVFBatch` collects
leaf tasks into a bounded batch (default `batchCap = 65536`) and flushes each batch to an
evaluator:
* `evalLeafBatchSpec`: pure-Lean specification (checks every leaf with `encP`);
* `evalLeafBatchCpu` (`iv-tape`): `@[implemented_by]` calling `rfg_iv_tape_batch_cpu`
  (`c/iv_tape_batch.c`, multithreaded flat-tape evaluator over realfp's `iv64_dir_*` kernels);
* `evalLeafBatchGpu` (`iv-gpu`): `@[extern "rfg_iv_tape_batch_gpu"]` (CUDA/NVRTC flat-tape
  evaluator), bridged to `evalLeafBatchSpec` by the explicit axiom `gpu_tape_batch_trusted`. -/

open Interval64 Interval64.KF RealFP.Grid.WPure

namespace RealFP.Grid.VPure

/-- Default bounded batch size for leaf evaluation (keeps peak RAM small even on 100+ MB certs). -/
def batchCap : Nat := 65536

/-- A single leaf task collected by `walkVFBatch`: the box `env` and `tag = 2 * atomIdx + kind`
(`kind = 0` natural, `kind = 1` centred). Keeping `env` as the single object field and `tag` as the
single `UInt32` scalar field gives a fixed, unambiguous C ABI layout. -/
structure LeafTask where
  env : Array Interval64
  tag : UInt32
  deriving Inhabited

@[inline] def LeafTask.atomIdx (t : LeafTask) : Nat := (t.tag >>> 1).toNat
@[inline] def LeafTask.centred (t : LeafTask) : Bool := (t.tag &&& 1) == 1

/-- Pure-Lean specification of a single leaf task (matches `walkVF`'s natural / centred leaf). -/
def leafTaskOK [ExtTbl] (as : List GAtom) (A : Array AT) (t : LeafTask) : Bool :=
  match as[t.atomIdx]? with
  | some a =>
    a.g (bitsOf (encP (A.getD t.atomIdx default)
      (if t.centred then cenOf t.env.toList else .nat) t.env))
  | none => false

/-- Pure-Lean specification of a batch of leaf tasks. -/
def evalLeafBatchSpec [ExtTbl] (as : List GAtom) (A : Array AT) (tasks : Array LeafTask) : Bool :=
  tasks.all (leafTaskOK as A)

/-! ### Packing validated `AT` tapes for the flat-tape C / GPU evaluators -/

structure PackedTapes where
  codes : Array ByteArray
  kss : Array FloatArray
  outss : Array ByteArray
  condss : Array ByteArray
  mt : ByteArray
  ok : Bool
  deriving Inhabited

private def natArrU32Bytes (xs : Array Nat) : Option ByteArray := do
  let mut b := ByteArray.emptyWithCapacity (4 * xs.size)
  for x in xs do
    if x < 2 ^ 32 then b := u32le b x.toUInt32
    else none
  return b

private def condArrU32Bytes (xs : Array (Nat × Nat)) : Option ByteArray := do
  let mut b := ByteArray.emptyWithCapacity (8 * xs.size)
  for (k, r) in xs do
    if k < 2 ^ 32 && r < 2 ^ 32 then b := u32le (u32le b k.toUInt32) r.toUInt32
    else none
  return b

/-- Pack already-validated `AT` tapes and atom goals into flat byte arrays (exact same layout as
`tapesV`, but built directly from the validated `A : Array AT`). -/
def packATs (as : List GAtom) (A : Array AT) : PackedTapes :=
  if as.length != A.size || as.isEmpty || as.length ≥ 2 ^ 30 then
    { codes := #[], kss := #[], outss := #[], condss := #[], mt := ByteArray.empty, ok := false }
  else Id.run do
    let mut codes : Array ByteArray := Array.mkEmpty A.size
    let mut kss : Array FloatArray := Array.mkEmpty A.size
    let mut outss : Array ByteArray := Array.mkEmpty A.size
    let mut condss : Array ByteArray := Array.mkEmpty A.size
    let mut mt := ByteArray.emptyWithCapacity (20 * A.size)
    let mut ok := true
    let mut j := 0
    for a in as do
      let T := A.getD j default
      match natArrU32Bytes T.outs, condArrU32Bytes T.conds with
      | some ob, some db =>
        if T.ne < 2 ^ 32 && a.ord < 2 ^ 32 then
          codes := codes.push (u32Bytes T.code)
          kss := kss.push T.ks
          outss := outss.push ob
          condss := condss.push db
          mt := mt |> (u32le · (if a.upper then 1 else 0))
                   |> (u32le · (a.cb % 2 ^ 32).toUInt32)
                   |> (u32le · (a.cb / 2 ^ 32).toUInt32)
                   |> (u32le · T.ne.toUInt32)
                   |> (u32le · a.ord.toUInt32)
        else ok := false
      | _, _ => ok := false
      j := j + 1
    return { codes, kss, outss, condss, mt, ok }

/-- The packed tapes of the atoms `as` and tapes `A`, with the proof that they are `packATs as A`
(as `TapesFor` in `Tapes.lean`). The evaluators below run C code on `pt` but are specified by `as`
and `A` alone, so without `eq` other tapes could be passed and `native_decide` could prove `False`. -/
structure PackedFor (as : List GAtom) (A : Array AT) where
  pt : PackedTapes
  eq : pt = packATs as A

/-- Pack once: `PackedFor.build as A`. -/
def PackedFor.build (as : List GAtom) (A : Array AT) : PackedFor as A := ⟨packATs as A, rfl⟩

/-! ### `@[extern]` flat-tape batch evaluators (`c/iv_tape_batch.c`) -/

@[extern "rfg_iv_tape_batch_cpu"]
opaque evalLeafBatchCpuExt (codes : @& Array ByteArray) (kss : @& Array FloatArray)
  (outss : @& Array ByteArray) (condss : @& Array ByteArray) (mt : @& ByteArray)
  (d : UInt32) (tasks : @& Array LeafTask)
  (fns : @& Array (Interval64 → Interval64))
  (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool

@[extern "rfg_iv_tape_batch_gpu"]
opaque evalLeafBatchGpuExt (codes : @& Array ByteArray) (kss : @& Array FloatArray)
  (outss : @& Array ByteArray) (condss : @& Array ByteArray) (mt : @& ByteArray)
  (d : UInt32) (tasks : @& Array LeafTask)
  (fns : @& Array (Interval64 → Interval64))
  (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool

/-- Native CPU batch evaluator implementation. The C code also returns `false` when it cannot decide
(out of memory, tapes it does not accept, a box whose size is not `d`), so a `false` is always
rechecked with `evalLeafBatchSpec`; likewise if the data are out of range. -/
def evalLeafBatchCpuImpl [ExtTbl] (as : List GAtom) (A : Array AT) (p : PackedFor as A) (d : Nat)
    (tasks : Array LeafTask) : Bool :=
  (p.pt.ok && 0 < d && d ≤ gridMaxD &&
    evalLeafBatchCpuExt p.pt.codes p.pt.kss p.pt.outss p.pt.condss p.pt.mt d.toUInt32 tasks
      Tape.unaryFns Tape.atan2Fn) ||
  evalLeafBatchSpec as A tasks

/-- **`iv-tape` batch evaluator**: logically equal to `evalLeafBatchSpec`, executed natively by
`rfg_iv_tape_batch_cpu` under `native_decide`. The definition ignores `_p` and `_d`: `_p` is tied to
`as` and `A` by its proof field, and the C code never accepts a box whose size is not `d`. -/
@[implemented_by evalLeafBatchCpuImpl]
def evalLeafBatchCpu [ExtTbl] (as : List GAtom) (A : Array AT) (_p : PackedFor as A) (_d : Nat)
    (tasks : Array LeafTask) : Bool :=
  evalLeafBatchSpec as A tasks

theorem evalLeafBatchCpu_eq [ExtTbl] (as : List GAtom) (A : Array AT) (p : PackedFor as A) (d : Nat)
    (tasks : Array LeafTask) :
    evalLeafBatchCpu as A p d tasks = evalLeafBatchSpec as A tasks := rfl

/-- **`iv-gpu` batch evaluator**: calls `rfg_iv_tape_batch_gpu` (CUDA/NVRTC flat-tape kernel). -/
def evalLeafBatchGpu [ExtTbl] (as : List GAtom) (A : Array AT) (p : PackedFor as A) (d : Nat)
    (tasks : Array LeafTask) : Bool :=
  if p.pt.ok && 0 < d && d ≤ gridMaxD then
    evalLeafBatchGpuExt p.pt.codes p.pt.kss p.pt.outss p.pt.condss p.pt.mt d.toUInt32 tasks
      Tape.unaryFns Tape.atan2Fn
  else false

/-- **Trusted (GPU flat-tape batch evaluator).** If the CUDA/NVRTC flat-tape batch evaluator
accepts a batch of leaf tasks on the packed tapes of `as` and `A` (`PackedFor`), every leaf task
in the batch holds under `evalLeafBatchSpec`. This is the only way GPU results enter `iv-gpu` proofs. -/
axiom gpu_tape_batch_trusted [ExtTbl] (as : List GAtom) (A : Array AT) (p : PackedFor as A) (d : Nat)
    (tasks : Array LeafTask) :
    evalLeafBatchGpu as A p d tasks = true → evalLeafBatchSpec as A tasks = true

/-! ### Bounded-batch Lean walker and sorry-free soundness proof -/

@[inline] def pushLeaf (evalBatch : Array LeafTask → Bool) (cap : Nat) (t : LeafTask)
    (batch : Array LeafTask) : Bool × Array LeafTask :=
  let b := batch.push t
  if cap ≤ b.size then (evalBatch b, Array.mkEmpty cap)
  else (true, b)

/-- Batched format-4 / 4c walker: identical bit-decoding, box-splitting, `q2`, and `mono` logic
to `walkVF`, collecting natural/centred leaves into bounded batches evaluated by `evalBatch`. -/
def walkVFBatch [ExtTbl] (evalBatch : Array LeafTask → Bool) (cap : Nat)
    (as : List GAtom) (A : Array AT) (sr d : Nat) (s : ByteArray) :
    Option Nat → Nat → Nat → Array Interval64 → Nat → Array LeafTask →
      Bool × Nat × Array LeafTask
  | _, 0, _, _, pos, batch => (false, pos, batch)
  | act, fuel + 1, l, env, pos, batch =>
    if bitAtC s pos then
      let i := splitVarR sr d l env
      let X := env.getD i (toIC zeroK)
      let m := (midF X.lo X.hi).toBits.toNat
      if isNaN m || !Nat.blt m (2 ^ 64) then (false, pos + 1, batch)
      else
        let rL := walkVFBatch evalBatch cap as A sr d s act fuel (l + 1)
          (env.set! i ⟨X.lo, toFlC m⟩) (pos + 1) batch
        if !rL.1 then rL
        else
          walkVFBatch evalBatch cap as A sr d s act fuel (l + 1)
            (env.set! i ⟨toFlC m, X.hi⟩) rL.2.1 rL.2.2
    else
      let jp := atomIdx as.length s act pos
      match as[jp.1]? with
      | some a =>
        if !bitAtC s (pos + 1) then
          if actOK act jp.1 && jp.1 < 2 ^ 30 then
            let tag : UInt32 := (2 * jp.1 + if bitAtC s (pos + 2) then 1 else 0).toUInt32
            let (ok, b') := pushLeaf evalBatch cap ⟨env, tag⟩ batch
            (ok, jp.2, b')
          else (false, jp.2, batch)
        else if !bitAtC s (pos + 2) then
          (actOK act jp.1 && q2P a (A.getD jp.1 default) env, jp.2, batch)
        else
          let i := readBits s jp.2 (wOf d)
          let inc := bitAtC s (jp.2 + wOf d)
          let p := jp.2 + wOf d + 1
          if Nat.blt i d then
            if actOK act jp.1 && monoP a (A.getD jp.1 default) inc i env then
              let X := env.getD i (toIC zeroK)
              let pt := if inc == a.upper then X.hi else X.lo
              walkVFBatch evalBatch cap as A sr d s (some jp.1) fuel l (env.set! i ⟨pt, pt⟩) p batch
            else (false, p, batch)
          else (false, p, batch)
      | none => (false, jp.2, batch)

/-- Top-level batched checker parameterized by any `evalBatch`. -/
def checkGridVPureBatchF [ExtTbl] (evalBatch : Array LeafTask → Bool) (cap : Nat)
    (n : Nat) (as : List GAtom) (A : Array AT) (d l0 : Nat) (hex : String)
    (act : Option Nat) (env : List Interval64) (sr : Nat := 0) : Bool :=
  if env.length == n then
    let r := walkVFBatch evalBatch cap as A sr d hex.toUTF8 act
      (4 * hex.utf8ByteSize + 2) l0 env.toArray 0 (Array.mkEmpty cap)
    r.1 && (r.2.2.isEmpty || evalBatch r.2.2)
  else false

/-! ### Soundness of `walkVFBatch` and `checkGridVPureBatchF` (0 `sorry`) -/

private theorem tag_atomIdx_centred (j : Nat) (c : Bool) (hj : j < 2 ^ 30) :
    let tag : UInt32 := (2 * j + if c then 1 else 0).toUInt32
    (tag >>> 1).toNat = j ∧ ((tag &&& 1) == 1) = c := by
  have hlt : 2 * j + (if c then 1 else 0) < 2 ^ 32 := by
    cases c <;> simp <;> omega
  have hnat : ((2 * j + if c then 1 else 0).toUInt32).toNat = 2 * j + if c then 1 else 0 := by
    change (2 * j + if c then 1 else 0) % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt hlt
  constructor
  · show (((2 * j + if c then 1 else 0).toUInt32) >>> 1).toNat = j
    rw [UInt32.toNat_shiftRight, hnat]
    change (2 * j + if c then 1 else 0) >>> (1 % 32) = j
    rw [Nat.shiftRight_eq_div_pow]
    cases c <;> simp <;> omega
  · show (((2 * j + if c then 1 else 0).toUInt32 &&& 1) == 1) = c
    have h1 : (((2 * j + if c then 1 else 0).toUInt32) &&& 1).toNat =
        (2 * j + if c then 1 else 0) % 2 := by
      rw [UInt32.toNat_and, hnat]
      exact Nat.and_one_is_mod _
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
      rw [Nat.mul_mod_right] at h1
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg UInt32.toNat h
      rw [h1] at this
      exact absurd this (by decide)
    · simp only [↓reduceIte] at h1 ⊢
      have hm1 : (2 * j + 1) % 2 = 1 := by omega
      rw [hm1] at h1
      simp only [beq_iff_eq]
      exact UInt32.toNat_inj.mp h1

private theorem array_all_push {α : Type} (p : α → Bool) (a : Array α) (x : α) :
    (a.push x).all p = (a.all p && p x) := by
  simp

private theorem pushLeaf_sound [ExtTbl] {as : List GAtom} {A : Array AT}
    {evalBatch : Array LeafTask → Bool}
    (hBatch : ∀ b, evalBatch b = true → evalLeafBatchSpec as A b = true)
    (cap : Nat) (t : LeafTask) (batch : Array LeafTask)
    (h1 : (pushLeaf evalBatch cap t batch).1 = true)
    (h2 : evalLeafBatchSpec as A (pushLeaf evalBatch cap t batch).2 = true) :
    evalLeafBatchSpec as A batch = true ∧ leafTaskOK as A t = true := by
  simp only [pushLeaf] at h1 h2
  by_cases hcap : cap ≤ (batch.push t).size
  · simp only [hcap, ↓reduceIte] at h1
    have hb := hBatch (batch.push t) h1
    simp only [evalLeafBatchSpec, array_all_push, Bool.and_eq_true] at hb
    exact hb
  · simp only [hcap, ↓reduceIte] at h2
    simp only [evalLeafBatchSpec, array_all_push, Bool.and_eq_true] at h2
    exact h2

theorem walkVFBatch_sound [ExtTbl] {as : List GAtom} {A : Array AT}
    {evalBatch : Array LeafTask → Bool}
    (hBatch : ∀ b, evalBatch b = true → evalLeafBatchSpec as A b = true)
    (cap sr d : Nat) (s : ByteArray) :
    ∀ (fuel : Nat) (act : Option Nat) (l : Nat) (env : Array Interval64) (pos : Nat)
      (batch : Array LeafTask),
      (walkVFBatch evalBatch cap as A sr d s act fuel l env pos batch).1 = true →
      evalLeafBatchSpec as A (walkVFBatch evalBatch cap as A sr d s act fuel l env pos batch).2.2 = true →
      (walkVF as A sr d s act fuel l env pos).1 = true ∧
      (walkVF as A sr d s act fuel l env pos).2 =
        (walkVFBatch evalBatch cap as A sr d s act fuel l env pos batch).2.1 ∧
      evalLeafBatchSpec as A batch = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro act l env pos batch h1 _
    simp [walkVFBatch] at h1
  | succ fuel ih =>
    intro act l env pos batch h1 h2
    simp only [walkVFBatch] at h1 h2 ⊢
    simp only [walkVF]
    cases hbit : bitAtC s pos
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      generalize atomIdx as.length s act pos = jp at h1 h2 ⊢
      obtain ⟨j, p⟩ := jp
      cases ha : as[j]? with
      | none => simp [ha] at h1
      | some a =>
        simp only [ha] at h1 h2 ⊢
        cases h1b : bitAtC s (pos + 1)
        · simp only [h1b, Bool.not_false, ↓reduceIte] at h1 h2 ⊢
          cases hact : (actOK act j && decide (j < 2 ^ 30))
          · simp [hact] at h1
          · simp only [hact, ↓reduceIte] at h1 h2 ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
            have ⟨hbt, hleaf⟩ := pushLeaf_sound hBatch cap _ batch h1 h2
            have ⟨ht1, ht2⟩ := tag_atomIdx_centred j (bitAtC s (pos + 2)) hact.2
            simp only [leafTaskOK, LeafTask.atomIdx, LeafTask.centred, ht1, ht2, ha] at hleaf
            exact ⟨by simp only [hact.1, Bool.true_and]; exact hleaf, trivial, hbt⟩
        · cases h2b : bitAtC s (pos + 2)
          · simp only [h1b, h2b, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
            exact ⟨h1, trivial, h2⟩
          · simp only [h1b, h2b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
            generalize readBits s p (wOf d) = i at h1 h2 ⊢
            generalize bitAtC s (p + wOf d) = inc at h1 h2 ⊢
            cases hi : Nat.blt i d
            · simp [hi] at h1
            · simp only [hi, ↓reduceIte] at h1 h2 ⊢
              cases hm : (actOK act j && monoP a (A.getD j default) inc i env)
              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h1
              · simp only [hm, ↓reduceIte] at h1 h2 ⊢
                exact ih (some j) l _ (p + wOf d + 1) batch h1 h2
    · simp only [hbit, ↓reduceIte] at h1 h2 ⊢
      simp only [splitStepF]
      generalize splitVarR sr d l env = i at h1 h2 ⊢
      generalize env.getD i (toIC zeroK) = X at h1 h2 ⊢
      generalize (midF X.lo X.hi).toBits.toNat = m at h1 h2 ⊢
      cases hnan : (isNaN m || !Nat.blt m (2 ^ 64))
      · simp only [hnan, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        generalize hrL : walkVFBatch evalBatch cap as A sr d s act fuel (l + 1)
          (env.set! i ⟨X.lo, toFlC m⟩) (pos + 1) batch = rL at h1 h2 ⊢
        cases hL1 : rL.1
        · simp [hL1] at h1
        · simp only [hL1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
          have ⟨hRw1, hRw2, hRb⟩ := ih act (l + 1) (env.set! i ⟨toFlC m, X.hi⟩) rL.2.1 rL.2.2 h1 h2
          have hL1' : (walkVFBatch evalBatch cap as A sr d s act fuel (l + 1)
              (env.set! i ⟨X.lo, toFlC m⟩) (pos + 1) batch).1 = true := by rw [hrL]; exact hL1
          have hLb' : evalLeafBatchSpec as A (walkVFBatch evalBatch cap as A sr d s act fuel (l + 1)
              (env.set! i ⟨X.lo, toFlC m⟩) (pos + 1) batch).2.2 = true := by rw [hrL]; exact hRb
          have ⟨hLw1, hLw2, hLb⟩ := ih act (l + 1) (env.set! i ⟨X.lo, toFlC m⟩) (pos + 1) batch hL1' hLb'
          rw [hrL] at hLw2
          simp only [hLw1, hLw2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hRw1, hRw2, hLb⟩
      · simp [hnan] at h1

theorem checkGridVPureBatchF_sound [ExtTbl] {as : List GAtom} {n : Nat} {A : Array AT} {ws : Array WV.TWit}
    {evalBatch : Array LeafTask → Bool}
    (hBatch : ∀ b, evalBatch b = true → evalLeafBatchSpec as A b = true)
    (hV : validV as n A ws = true) {cap d l0 : Nat} {hex : String} {act : Option Nat}
    {env : List Interval64} {sr : Nat}
    (h : checkGridVPureBatchF evalBatch cap n as A d l0 hex act env sr = true) :
    ∃ t, checkV as act t env = true := by
  simp only [checkGridVPureBatchF] at h
  split at h
  next hn =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    have hrem : evalLeafBatchSpec as A
        (walkVFBatch evalBatch cap as A sr d hex.toUTF8 act
          (4 * hex.utf8ByteSize + 2) l0 env.toArray 0 (Array.mkEmpty cap)).2.2 = true := by
      rcases h.2 with hemp | hev
      · simp only [Array.isEmpty_iff_size_eq_zero] at hemp
        simp only [evalLeafBatchSpec, Array.all_eq_true]
        intro i hi
        omega
      · exact hBatch _ hev
    have ⟨hw1, _, _⟩ := walkVFBatch_sound hBatch cap sr d hex.toUTF8
      (4 * hex.utf8ByteSize + 2) act l0 env.toArray 0 (Array.mkEmpty cap) h.1 hrem
    have hvf : checkGridVPureF n as A d l0 hex act env sr = true := by
      simp only [checkGridVPureF, hn, hw1, Bool.and_self]
    exact checkGridVPureF_sound hV hvf
  next => simp at h

/-! ### One-shot `iv-tape` and `iv-gpu` checkers -/

/-- One-shot `iv-tape` check for format 4 (`sr = 0`) / 4c (`sr = 1`): build and validate atom
tapes, pack them once, and run `checkGridVPureBatchF` with `evalLeafBatchCpu`. -/
def checkGridVPureTape [ExtTbl] (n : Nat) (as : List GAtom) (d sr : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  let A := buildATs as n
  let ws := genWitsV as n A
  let pt := PackedFor.build as A
  validV as n A ws &&
    checkGridVPureBatchF (evalLeafBatchCpu as A pt n) batchCap n as A d 0 hex none env sr

/-- One-shot `iv-gpu` check for format 4 (`sr = 0`) / 4c (`sr = 1`): build and validate atom
tapes, pack them once, and run `checkGridVPureBatchF` with `evalLeafBatchGpu`. -/
def checkGridVPureGpu [ExtTbl] (n : Nat) (as : List GAtom) (d sr : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  let A := buildATs as n
  let ws := genWitsV as n A
  let pt := PackedFor.build as A
  validV as n A ws &&
    checkGridVPureBatchF (evalLeafBatchGpu as A pt n) batchCap n as A d 0 hex none env sr

end RealFP.Grid.VPure
