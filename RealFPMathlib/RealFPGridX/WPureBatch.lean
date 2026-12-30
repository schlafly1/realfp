/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.WPureProof
import RealFPGridX.VPureBatch

/-! # Batched leaf evaluation under Lean's proved format-5W/5X tree walker (`iv-tape`, `iv-gpu`)

All certificate bit-decoding, tree-walking, box-splitting, monotonicity-face reduction, tape
validation (`WV.builderValid`), table/fine/family/wleaf/q2 checks stay in Lean with a sorry-free
soundness proof (`walkWFBatch_sound`, `checkGridWPureBatchF_sound`) reducing directly to
`checkGridWPureF`.

Natural and centred leaves (on plain `.one` atoms, inside monotonicity `.mono` subtrees, and on
`.conj` component atoms) are collected into a bounded `Array LeafTask` (default `batchCap = 65536`)
and flushed to `evalLeafBatchCpu` (`iv-tape`) or `evalLeafBatchGpu` (`iv-gpu`, sharing the single
GPU axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted`). -/

open Interval64 Interval64.KF RealFP.Grid.VPure

namespace RealFP.Grid.WPure

/-! ### Alignment of `P.cAtoms` with `C.sl` and `C.firstIdx` -/

private theorem convs_eq_cAtoms_fn :
    (fun xa : XAtom => match xa with | .conj cs => cs | .one _ => []) = convs := by
  funext xa; cases xa <;> rfl

private theorem lt_length_of_getElem?_some {α : Type} {l : List α} {j : Nat} {a : α}
    (h : l[j]? = some a) : j < l.length :=
  match Nat.lt_or_ge j l.length with
  | .inl hlt => hlt
  | .inr hge => by rw [List.getElem?_eq_none hge] at h; cases h

theorem cAtoms_getElem?_slot (P : WProb) {j : Nat} (hj : j < P.xas.length) :
    P.cAtoms[j]? = some (XAtom.slot P.xas[j]) := by
  unfold WProb.cAtoms
  rw [List.getElem?_append_left (by simp [hj])]
  simp [hj]

theorem cAtoms_getElem?_of_sl (P : WProb) {j : Nat} {a : GAtom}
    (h : (P.xas.map XAtom.slot)[j]? = some a) :
    P.cAtoms[j]? = some a := by
  unfold WProb.cAtoms
  have hj : j < (P.xas.map XAtom.slot).length := lt_length_of_getElem?_some h
  rw [List.getElem?_append_left hj, h]

theorem cAtoms_getElem?_conj (P : WProb) {j : Nat} {cs : List GAtom}
    (hj : P.xas[j]? = some (.conj cs)) {i : Nat} (hi : i < cs.length) :
    P.cAtoms[firstIdxF P j + i]? = some cs[i] := by
  have hjlt : j < P.xas.length := lt_length_of_getElem?_some hj
  have hfi : firstIdxF P j = P.xas.length + ((P.xas.take j).flatMap convs).length := by
    simp [firstIdxF, hj]
  rw [hfi, Nat.add_assoc]
  unfold WProb.cAtoms
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  have hconvs : (P.xas.flatMap fun xa => match xa with | .conj cs => cs | .one _ => []) = P.xas.flatMap convs := by
    congr 1
  change (P.xas.flatMap fun xa => match xa with | .conj cs => cs | .one _ => [])[_]? = _
  rw [hconvs]
  have hxj : P.xas[j] = .conj cs := by
    rw [List.getElem?_eq_getElem hjlt] at hj
    exact Option.some.inj hj
  have hfm : P.xas.flatMap convs =
      (P.xas.take j).flatMap convs ++ (cs ++ (P.xas.drop (j + 1)).flatMap convs) := by
    have hsplit : P.xas.take j ++ P.xas[j] :: P.xas.drop (j + 1) = P.xas := by
      rw [← List.drop_eq_getElem_cons hjlt, List.take_append_drop]
    calc P.xas.flatMap convs
        = (P.xas.take j ++ P.xas[j] :: P.xas.drop (j + 1)).flatMap convs := by rw [hsplit]
      _ = (P.xas.take j).flatMap convs ++ (cs ++ (P.xas.drop (j + 1)).flatMap convs) := by
          rw [List.flatMap_append, List.flatMap_cons, hxj]; rfl
  rw [hfm, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

/-! ### Helper lemmas for `LeafTask` and `pushLeaf` / `pushConj` -/

private theorem tag_toNat_of_lt {j : Nat} (hj : j < 2 ^ 31) (b : Bool) :
    ((j.toUInt32 <<< 1) ||| (if b then 1 else 0)).toNat = 2 * j + (if b then 1 else 0) := by
  have hsh : (j.toUInt32 <<< 1).toNat = 2 * j := by
    rw [UInt32.toNat_shiftLeft]
    have h1 : j.toUInt32.toNat = j := by
      change j % 4294967296 = j; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show (1 : UInt32).toNat % 32 = 1 by rfl, Nat.shiftLeft_eq]
    have h2 : j * 2 ^ 1 = 2 * j := by omega
    rw [h2]; exact Nat.mod_eq_of_lt (by omega)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [UInt32.toNat_or, hsh]
    change (2 * j ||| 0) = 2 * j
    simp
  · simp only [↓reduceIte]
    rw [UInt32.toNat_or, hsh]
    change (2 * j ||| 1) = 2 * j + 1
    have : 2 * j ||| 1 = 2 * j + 1 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_or]
      cases k with
      | zero =>
        simp only [Nat.testBit_zero, Nat.mul_mod_right]
        have : (2 * j + 1) % 2 = 1 := by omega
        simp [this]
      | succ k =>
        simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 by rfl, Nat.zero_testBit, Bool.or_false]
        have hdiv1 : (2 * j) / 2 = j := by omega
        have hdiv2 : (2 * j + 1) / 2 = j := by omega
        rw [hdiv1, hdiv2]
    exact this

private theorem tag_atomIdx_of_lt (env : Array Interval64) {j : Nat} (hj : j < 2 ^ 31) (b : Bool) :
    (LeafTask.mk env ((j.toUInt32 <<< 1) ||| (if b then 1 else 0))).atomIdx = j := by
  simp only [LeafTask.atomIdx, UInt32.toNat_shiftRight, tag_toNat_of_lt hj b]
  change (2 * j + if b = true then 1 else 0) >>> 1 = j
  rw [Nat.shiftRight_eq_div_pow]
  cases b <;> simp <;> omega

private theorem tag_centred_of_lt (env : Array Interval64) {j : Nat} (hj : j < 2 ^ 31) (b : Bool) :
    (LeafTask.mk env ((j.toUInt32 <<< 1) ||| (if b then 1 else 0))).centred = b := by
  simp only [LeafTask.centred]
  have h1 : (((j.toUInt32 <<< 1) ||| (if b then 1 else 0)) &&& 1).toNat = (if b then 1 else 0) := by
    rw [UInt32.toNat_and, tag_toNat_of_lt hj b]
    change (2 * j + if b = true then 1 else 0) &&& 1 = if b = true then 1 else 0
    rw [Nat.and_one_is_mod]
    cases b <;> simp <;> omega
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases hc : (((j.toUInt32 <<< 1) ||| 0) &&& 1 == 1)
    · rfl
    · have heq := beq_iff_eq.mp hc
      rw [heq] at h1; exact absurd h1 (by decide)
  · simp only [↓reduceIte] at h1 ⊢
    apply beq_iff_eq.mpr
    exact UInt32.toNat_inj.mp h1

private theorem pushLeaf_soundW [ExtTbl] {as : List GAtom} {A : Array AT}
    {evalBatch : Array LeafTask → Bool}
    (hBatch : ∀ b, evalBatch b = true → evalLeafBatchSpec as A b = true)
    (cap : Nat) (t : LeafTask) (batch : Array LeafTask)
    (h1 : (pushLeaf evalBatch cap t batch).1 = true)
    (h2 : evalLeafBatchSpec as A (pushLeaf evalBatch cap t batch).2 = true) :
    leafTaskOK as A t = true ∧ evalLeafBatchSpec as A batch = true := by
  unfold pushLeaf at h1 h2
  dsimp only at h1 h2
  split at h1
  · have hall := hBatch _ h1
    simp only [evalLeafBatchSpec, Array.all_eq_true] at hall ⊢
    refine ⟨?_, ?_⟩
    · have hlast := hall batch.size (by rw [Array.size_push]; exact Nat.lt_succ_self _)
      simpa [Array.getElem_push_eq] using hlast
    · intro i hi
      have h' := hall i (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi)
      simpa [Array.getElem_push_lt hi] using h'
  next hlt =>
    simp only [hlt, ↓reduceIte] at h2
    simp only [evalLeafBatchSpec, Array.all_eq_true] at h2 ⊢
    refine ⟨?_, ?_⟩
    · have hlast := h2 batch.size (by rw [Array.size_push]; exact Nat.lt_succ_self _)
      simpa [Array.getElem_push_eq] using hlast
    · intro i hi
      have h' := h2 i (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi)
      simpa [Array.getElem_push_lt hi] using h'

/-- Push `n` consecutive component leaves `base + 0, ..., base + (n - 1)` into the batch. -/
def pushConj (evalBatch : Array LeafTask → Bool) (cap : Nat) (base : Nat) (b2 : Bool)
    (env : Array Interval64) : Nat → Array LeafTask → Bool × Array LeafTask
  | 0, batch => (true, batch)
  | n + 1, batch =>
    let (ok1, b1) := pushConj evalBatch cap base b2 env n batch
    if !ok1 then (false, b1)
    else
      let idx := base + n
      if idx < 2 ^ 31 then
        pushLeaf evalBatch cap ⟨env, (idx.toUInt32 <<< 1) ||| (if b2 then 1 else 0)⟩ b1
      else (false, b1)

private theorem pushConj_sound [ExtTbl] {as : List GAtom} {A : Array AT}
    {evalBatch : Array LeafTask → Bool}
    (hBatch : ∀ b, evalBatch b = true → evalLeafBatchSpec as A b = true)
    (cap base : Nat) (b2 : Bool) (env : Array Interval64) :
    ∀ (n : Nat) (batch : Array LeafTask),
      (pushConj evalBatch cap base b2 env n batch).1 = true →
      evalLeafBatchSpec as A (pushConj evalBatch cap base b2 env n batch).2 = true →
      (∀ i < n, ∃ (_hidx : base + i < 2 ^ 31),
        leafTaskOK as A ⟨env, ((base + i).toUInt32 <<< 1) ||| (if b2 then 1 else 0)⟩ = true) ∧
      evalLeafBatchSpec as A batch = true
  | 0, batch, _, h2 => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), h2⟩
  | n + 1, batch, h1, h2 => by
    unfold pushConj at h1 h2
    dsimp only at h1 h2
    rcases hr : pushConj evalBatch cap base b2 env n batch with ⟨ok1, b1⟩
    rw [hr] at h1 h2
    cases ok1
    · simp at h1
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2
      split at h1
      next hlt =>
        simp only [hlt, ↓reduceIte] at h2
        have ⟨ht, hb1⟩ := pushLeaf_soundW hBatch cap _ b1 h1 h2
        have ⟨hprev, hbatch⟩ := pushConj_sound hBatch cap base b2 env n batch
          (by rw [hr]) (by rw [hr]; exact hb1)
        refine ⟨fun i hi => ?_, hbatch⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
        · exact hprev i hlt'
        · exact ⟨hlt, ht⟩
      next => simp at h1

/-! ### Batched walkers `walkWVFBatch` and `walkWFBatch` -/

/-- Split step threading a leaf batch. -/
@[inline] def splitStepFBatch (i m : Nat) (env : Array Interval64) (pos : Nat)
    (batch : Array LeafTask)
    (k : Array Interval64 → Nat → Array LeafTask → Bool × Nat × Array LeafTask) :
    Bool × Nat × Array LeafTask :=
  if isNaN m || !Nat.blt m (2 ^ 64) then (false, pos, batch) else
  let X := env.getD i (toIC zeroK)
  let (ok1, p1, b1) := k (env.set! i ⟨X.lo, toFlC m⟩) pos batch
  if !ok1 then (false, p1, b1) else
  k (env.set! i ⟨toFlC m, X.hi⟩) p1 b1

/-- Batched walk inside a monotonicity node on atom `j`, mirroring `walkWVF`. -/
def walkWVFBatch [ExtTbl] (evalBatch : Array LeafTask → Bool) (cap : Nat)
    (P : WProb) (Ts : List XTab) (C : Ctx) (s : ByteArray) (j : Nat) (a : GAtom) (T : AT) :
    Nat → Nat → Array Interval64 → Nat → Array LeafTask → Bool × Nat × Array LeafTask
  | 0, _, _, pos, batch => (false, pos, batch)
  | fuel + 1, l, env, pos, batch =>
    if bitAtC s pos then
      let i := splitVarX P.sr C.ws P.ds l env
      let X := env.getD i (toIC zeroK)
      let m := (midF X.lo X.hi).toBits.toNat
      splitStepFBatch i m env (pos + 1) batch fun env' p b =>
        walkWVFBatch evalBatch cap P Ts C s j a T fuel (l + 1) env' p b
    else
      let b1 := bitAtC s (pos + 1)
      let b2 := bitAtC s (pos + 2)
      if !b1 then
        if j < 2 ^ 31 then
          let (ok, b') := pushLeaf evalBatch cap ⟨env, (j.toUInt32 <<< 1) ||| (if b2 then 1 else 0)⟩ batch
          (ok, pos + 3, b')
        else
          (a.g (bitsOf (encP T (if b2 then cenOf env.toList else .nat) env)), pos + 3, batch)
      else if !b2 then (q2P a T env, pos + 3, batch)
      else if bitAtC s (pos + 3) then
        if bitAtC s (pos + 4) && bitAtC s (pos + 5) then
          match readCutW P Ts s env (pos + 6) with
          | (some (i, q), p) =>
            splitStepFBatch i q.toBits.toNat env p batch fun env' p' b =>
              walkWVFBatch evalBatch cap P Ts C s j a T fuel (l + 1) env' p' b
          | (none, p) => (false, p, batch)
        else (false, pos + 4, batch)
      else
        let p := pos + 4
        let i := readBits s p (wOf P.ds)
        let inc := bitAtC s (p + wOf P.ds)
        let p := p + wOf P.ds + 1
        if i < P.ds then
          let X := env.getD i (toIC zeroK)
          let pt := if inc == a.upper then X.hi else X.lo
          if monoP a T inc i env then
            walkWVFBatch evalBatch cap P Ts C s j a T fuel l (env.set! i ⟨pt, pt⟩) p batch
          else (false, p, batch)
        else (false, p, batch)

/-- Batched extended format-5 walk, mirroring `walkWF`. Natural and centred leaves (plain,
monotonicity-leaf, and conjunctive components) are collected into `batch` and evaluated by
`evalBatch` whenever `batch.size ≥ cap`. -/
def walkWFBatch [ExtTbl] (evalBatch : Array LeafTask → Bool) (cap : Nat)
    (P : WProb) (Ts : List XTab) (C : Ctx) (s : ByteArray) :
    Nat → Nat → Array Interval64 → Nat → Array LeafTask → Bool × Nat × Array LeafTask
  | 0, _, _, pos, batch => (false, pos, batch)
  | fuel + 1, l, env, pos, batch =>
    let wk := wOf P.xas.length
    if bitAtC s pos then
      let i := splitVarX P.sr C.ws P.ds l env
      let X := env.getD i (toIC zeroK)
      let m := (midF X.lo X.hi).toBits.toNat
      splitStepFBatch i m env (pos + 1) batch fun env' p b =>
        walkWFBatch evalBatch cap P Ts C s fuel (l + 1) env' p b
    else
      let b1 := bitAtC s (pos + 1)
      let b2 := bitAtC s (pos + 2)
      if P.auto && b1 && !b2 then (autoP P Ts C env, pos + 3, batch)
      else if !b1 || !b2 then
        let j := readBits s (pos + 3) wk
        let p := pos + 3 + wk
        match P.xas[j]? with
        | some (.conj cs) =>
          if !b1 then
            let base := C.firstIdx.getD j 0
            if base + cs.length < 2 ^ 31 then
              if b2 && !(cs.all fun c => Nat.ble 1 c.ord) then (false, p, batch)
              else
                let (ok, b') := pushConj evalBatch cap base b2 env cs.length batch
                (ok, p, b')
            else (conjP P C j (if b2 then 1 else 0) env, p, batch)
          else (conjP P C j 2 env, p, batch)
        | _ =>
          match C.sl[j]? with
          | some a =>
            if !b1 then
              if j < 2 ^ 31 then
                let (ok, b') := pushLeaf evalBatch cap ⟨env, (j.toUInt32 <<< 1) ||| (if b2 then 1 else 0)⟩ batch
                (ok, p, b')
              else (a.g (bitsOf (encP (C.ats.getD j default) (if b2 then cenOf env.toList else .nat) env)), p, batch)
            else (q2P a (C.ats.getD j default) env, p, batch)
          | none => (false, p, batch)
      else if !bitAtC s (pos + 3) then
        let j := readBits s (pos + 4) wk
        let p := pos + 4 + wk
        let i := readBits s p (wOf P.ds)
        let inc := bitAtC s (p + wOf P.ds)
        let p := p + wOf P.ds + 1
        match P.xas[j]? with
        | some (.one a) =>
          if i < P.ds then
            let X := env.getD i (toIC zeroK)
            let pt := if inc == a.upper then X.hi else X.lo
            let T := C.ats.getD j default
            if monoP a T inc i env then
              walkWVFBatch evalBatch cap P Ts C s j a T fuel l (env.set! i ⟨pt, pt⟩) p batch
            else (false, p, batch)
          else (false, p, batch)
        | _ => (false, p, batch)
      else if !bitAtC s (pos + 4) then
        let wt := wOf P.tabs.length
        let t := readBits s (pos + 5) wt
        if t + 1 == 2 ^ wt && P.tabs.length < 2 ^ wt then
          (fineOK P.toX Ts (readBits s (pos + 5 + wt) wt) env.toList, pos + 5 + 2 * wt, batch)
        else (tabOK P.toX Ts t env.toList, pos + 5 + wt, batch)
      else if !bitAtC s (pos + 5) then
        if P.wleaf && bitAtC s (pos + 6) then
          let o := bitAtC s (pos + 7)
          let M := readBits s (pos + 8) 5 + 1
          match readTerms P s M (pos + 13) [] with
          | (some ts, p) => (wleafP P C o ts env, p, batch)
          | (none, p) => (false, p, batch)
        else
          let q := if P.wleaf then pos + 7 else pos + 6
          let wf := wOf P.fams.length
          let f := readBits s q wf
          let K := match P.fams[f]? with | some F => F.rows.size | none => 0
          (famOK P.toX f (readBits s (q + wf) (wOf K)) env.toList, q + wf + wOf K, batch)
      else
        match readCutW P Ts s env (pos + 6) with
        | (some (i, q), p) =>
          splitStepFBatch i q.toBits.toNat env p batch fun env' p' b =>
            walkWFBatch evalBatch cap P Ts C s fuel (l + 1) env' p' b
        | (none, p) => (false, p, batch)

/-! ### Soundness proofs (`walkWVFBatch_sound`, `walkWFBatch_sound`, `checkGridWPureBatchF_sound`) -/

private theorem splitStepFBatch_sound [ExtTbl] {as : List GAtom} {A : Array AT}
    {i m : Nat} {env : Array Interval64} {pos : Nat} {batch : Array LeafTask}
    {kb : Array Interval64 → Nat → Array LeafTask → Bool × Nat × Array LeafTask}
    {ks : Array Interval64 → Nat → Bool × Nat}
    (hk : ∀ env' p b,
      (kb env' p b).1 = true →
      evalLeafBatchSpec as A (kb env' p b).2.2 = true →
      (ks env' p).1 = true ∧ (ks env' p).2 = (kb env' p b).2.1 ∧ evalLeafBatchSpec as A b = true)
    (h1 : (splitStepFBatch i m env pos batch kb).1 = true)
    (h2 : evalLeafBatchSpec as A (splitStepFBatch i m env pos batch kb).2.2 = true) :
    (splitStepF i m env pos ks).1 = true ∧
    (splitStepF i m env pos ks).2 = (splitStepFBatch i m env pos batch kb).2.1 ∧
    evalLeafBatchSpec as A batch = true := by
  unfold splitStepFBatch at h1 h2 ⊢
  unfold splitStepF
  dsimp only at h1 h2 ⊢
  cases hbad : (isNaN m || !Nat.blt m (2 ^ 64))
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    rcases hrL : kb (env.set! i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) pos batch with ⟨ok1, p1, b1⟩
    simp only [hrL] at h1 h2 ⊢
    cases ok1
    · simp at h1
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      have ⟨hRw1, hRw2, hRb1⟩ := hk (env.set! i ⟨toFlC m, (env.getD i (toIC zeroK)).hi⟩) p1 b1 h1 h2
      have ⟨hLw1, hLw2, hLb⟩ := hk (env.set! i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) pos batch
        (by rw [hrL]) (by rw [hrL]; exact hRb1)
      have hLw2' : (ks (env.set! i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) pos).2 = p1 := by
        rw [hLw2, hrL]
      simp only [hLw1, hLw2', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hRw1, hRw2, hLb⟩
  · simp [hbad] at h1

theorem walkWVFBatch_sound [ExtTbl] {P : WProb} {Ts : List XTab} {C : Ctx}
    {evalBatch : Array LeafTask → Bool}
    (hBatch : ∀ b, evalBatch b = true → evalLeafBatchSpec P.cAtoms C.ats b = true)
    (cap : Nat) (s : ByteArray) {j : Nat} {a : GAtom} {T : AT}
    (hja : P.cAtoms[j]? = some a) (hT : C.ats.getD j default = T) :
    ∀ (fuel l : Nat) (env : Array Interval64) (pos : Nat) (batch : Array LeafTask),
      (walkWVFBatch evalBatch cap P Ts C s j a T fuel l env pos batch).1 = true →
      evalLeafBatchSpec P.cAtoms C.ats
        (walkWVFBatch evalBatch cap P Ts C s j a T fuel l env pos batch).2.2 = true →
      (walkWVF P Ts C s a T fuel l env pos).1 = true ∧
      (walkWVF P Ts C s a T fuel l env pos).2 =
        (walkWVFBatch evalBatch cap P Ts C s j a T fuel l env pos batch).2.1 ∧
      evalLeafBatchSpec P.cAtoms C.ats batch = true
  | 0, _, _, _, _, h1, _ => by simp [walkWVFBatch] at h1
  | fuel + 1, l, env, pos, batch, h1, h2 => by
    unfold walkWVFBatch at h1 h2 ⊢
    unfold walkWVF
    dsimp only at h1 h2 ⊢
    cases h0 : bitAtC s pos
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      cases hb1 : bitAtC s (pos + 1)
      · simp only [hb1, Bool.not_false, ↓reduceIte] at h1 h2 ⊢
        split at h1
        next hj =>
          simp only [hj, ↓reduceIte] at h2 ⊢
          have ⟨ht, hb⟩ := pushLeaf_soundW hBatch cap _ batch h1 h2
          unfold leafTaskOK at ht
          rw [tag_atomIdx_of_lt env hj, tag_centred_of_lt env hj, hja, hT] at ht
          exact ⟨ht, trivial, hb⟩
        next hj =>
          simp only [hj, ↓reduceIte] at h2 ⊢
          exact ⟨h1, trivial, h2⟩
      · simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        cases hb2 : bitAtC s (pos + 2)
        · simp only [hb2, Bool.not_false, ↓reduceIte] at h1 h2 ⊢
          exact ⟨h1, trivial, h2⟩
        · simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
          cases hb3 : bitAtC s (pos + 3)
          · simp only [hb3, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
            split at h1
            next hi =>
              simp only [hi, ↓reduceIte] at h2 ⊢
              split at h1
              next hmo =>
                simp only [hmo, ↓reduceIte] at h2 ⊢
                exact walkWVFBatch_sound hBatch cap s hja hT fuel l _ _ batch h1 h2
              next => simp at h1
            next => simp at h1
          · simp only [hb3, ↓reduceIte] at h1 h2 ⊢
            cases h45 : (bitAtC s (pos + 4) && bitAtC s (pos + 5))
            · simp [h45] at h1
            · simp only [h45, ↓reduceIte] at h1 h2 ⊢
              split at h1
              · next i q p hcut =>
                simp only [hcut] at h2 ⊢
                exact splitStepFBatch_sound
                  (fun env' p' b => walkWVFBatch_sound hBatch cap s hja hT fuel (l + 1) env' p' b)
                  h1 h2
              · simp at h1
    · simp only [h0, ↓reduceIte] at h1 h2 ⊢
      exact splitStepFBatch_sound
        (fun env' p' b => walkWVFBatch_sound hBatch cap s hja hT fuel (l + 1) env' p' b)
        h1 h2

theorem walkWFBatch_sound [ExtTbl] {P : WProb} {Ts : List XTab} {C : Ctx}
    (hsl : C.sl = (P.xas.map XAtom.slot).toArray)
    (hfi : C.firstIdx = (Array.range P.xas.length).map (firstIdxF P))
    {evalBatch : Array LeafTask → Bool}
    (hBatch : ∀ b, evalBatch b = true → evalLeafBatchSpec P.cAtoms C.ats b = true)
    (cap : Nat) (s : ByteArray) :
    ∀ (fuel l : Nat) (env : Array Interval64) (pos : Nat) (batch : Array LeafTask),
      (walkWFBatch evalBatch cap P Ts C s fuel l env pos batch).1 = true →
      evalLeafBatchSpec P.cAtoms C.ats
        (walkWFBatch evalBatch cap P Ts C s fuel l env pos batch).2.2 = true →
      (walkWF P Ts C s fuel l env pos).1 = true ∧
      (walkWF P Ts C s fuel l env pos).2 =
        (walkWFBatch evalBatch cap P Ts C s fuel l env pos batch).2.1 ∧
      evalLeafBatchSpec P.cAtoms C.ats batch = true
  | 0, _, _, _, _, h1, _ => by simp [walkWFBatch] at h1
  | fuel + 1, l, env, pos, batch, h1, h2 => by
    unfold walkWFBatch at h1 h2 ⊢
    unfold walkWF
    dsimp only at h1 h2 ⊢
    cases h0 : bitAtC s pos
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      cases hauto : (P.auto && bitAtC s (pos + 1) && !bitAtC s (pos + 2))
      · simp only [hauto, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        cases h12 : (!bitAtC s (pos + 1) || !bitAtC s (pos + 2))
        · simp only [h12, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
          cases hb3 : bitAtC s (pos + 3)
          · simp only [hb3, Bool.not_false, ↓reduceIte] at h1 h2 ⊢
            generalize readBits s (pos + 4) (wOf P.xas.length) = j at h1 h2 ⊢
            rcases hxj : P.xas[j]? with _ | xa
            · simp [hxj] at h1
            · cases xa with
              | conj cs => simp [hxj] at h1
              | one a =>
                simp only [hxj] at h1 h2 ⊢
                split at h1
                next hi =>
                  simp only [hi, ↓reduceIte] at h2 ⊢
                  split at h1
                  next hmo =>
                    simp only [hmo, ↓reduceIte] at h2 ⊢
                    have hjlt : j < P.xas.length := lt_length_of_getElem?_some hxj
                    have hja : P.cAtoms[j]? = some a := by
                      rw [cAtoms_getElem?_slot P hjlt]
                      rw [List.getElem?_eq_getElem hjlt] at hxj
                      have hxe : P.xas[j] = .one a := Option.some.inj hxj
                      simp [hxe, XAtom.slot]
                    exact walkWVFBatch_sound hBatch cap s hja rfl fuel l _ _ batch h1 h2
                  next => simp at h1
                next => simp at h1
          · simp only [hb3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
            cases hb4 : bitAtC s (pos + 4)
            · simp only [hb4, Bool.not_false, ↓reduceIte] at h1 h2 ⊢
              split at h1
              next hfin => simp only [hfin, ↓reduceIte] at h2 ⊢; exact ⟨h1, trivial, h2⟩
              next hfin => simp only [hfin] at h2 ⊢; exact ⟨h1, rfl, h2⟩
            · simp only [hb4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
              cases hb5 : bitAtC s (pos + 5)
              · simp only [hb5, Bool.not_false, ↓reduceIte] at h1 h2 ⊢
                split at h1
                next hwl =>
                  simp only [hwl, ↓reduceIte] at h2 ⊢
                  split at h1
                  · next ts p hrt =>
                    simp only [hrt] at h2 ⊢
                    exact ⟨h1, trivial, h2⟩
                  · simp at h1
                next hwl =>
                  simp only [hwl] at h2 ⊢
                  exact ⟨h1, rfl, h2⟩
              · simp only [hb5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
                split at h1
                · next i q p hcut =>
                  simp only [hcut] at h2 ⊢
                  exact splitStepFBatch_sound
                    (fun env' p' b => walkWFBatch_sound hsl hfi hBatch cap s fuel (l + 1) env' p' b)
                    h1 h2
                · simp at h1
        · simp only [h12, ↓reduceIte] at h1 h2 ⊢
          generalize readBits s (pos + 3) (wOf P.xas.length) = j at h1 h2 ⊢
          rcases hxj : P.xas[j]? with _ | xa
          · simp only [hxj] at h1 h2 ⊢
            rcases hcs : C.sl[j]? with _ | a
            · simp [hcs] at h1
            · simp only [hcs] at h1 h2 ⊢
              cases hb1 : bitAtC s (pos + 1)
              · simp only [hb1, Bool.not_false, ↓reduceIte] at h1 h2 ⊢
                split at h1
                next hj =>
                  simp only [hj, ↓reduceIte] at h2 ⊢
                  have ⟨ht, hb⟩ := pushLeaf_soundW hBatch cap _ batch h1 h2
                  have hja : P.cAtoms[j]? = some a := by
                    apply cAtoms_getElem?_of_sl P
                    rw [hsl] at hcs
                    simpa using hcs
                  unfold leafTaskOK at ht
                  rw [tag_atomIdx_of_lt env hj, tag_centred_of_lt env hj, hja] at ht
                  exact ⟨ht, trivial, hb⟩
                next hj =>
                  simp only [hj, ↓reduceIte] at h2 ⊢
                  exact ⟨h1, trivial, h2⟩
              · simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
                exact ⟨h1, trivial, h2⟩
          · cases xa with
            | one a0 =>
              simp only [hxj] at h1 h2 ⊢
              rcases hcs : C.sl[j]? with _ | a
              · simp [hcs] at h1
              · simp only [hcs] at h1 h2 ⊢
                cases hb1 : bitAtC s (pos + 1)
                · simp only [hb1, Bool.not_false, ↓reduceIte] at h1 h2 ⊢
                  split at h1
                  next hj =>
                    simp only [hj, ↓reduceIte] at h2 ⊢
                    have ⟨ht, hb⟩ := pushLeaf_soundW hBatch cap _ batch h1 h2
                    have hja : P.cAtoms[j]? = some a := by
                      apply cAtoms_getElem?_of_sl P
                      rw [hsl] at hcs
                      simpa using hcs
                    unfold leafTaskOK at ht
                    rw [tag_atomIdx_of_lt env hj, tag_centred_of_lt env hj, hja] at ht
                    exact ⟨ht, trivial, hb⟩
                  next hj =>
                    simp only [hj, ↓reduceIte] at h2 ⊢
                    exact ⟨h1, trivial, h2⟩
                · simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
                  exact ⟨h1, trivial, h2⟩
            | conj cs =>
              simp only [hxj] at h1 h2 ⊢
              cases hb1 : bitAtC s (pos + 1)
              · simp only [hb1, Bool.not_false, ↓reduceIte] at h1 h2 ⊢
                split at h1
                next hlt =>
                  simp only [hlt, ↓reduceIte] at h2 ⊢
                  split at h1
                  next => simp at h1
                  next hord =>
                    simp only [hord, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                    have ⟨hcomp, hb⟩ := pushConj_sound hBatch cap (C.firstIdx.getD j 0)
                      (bitAtC s (pos + 2)) env cs.length batch h1 h2
                    refine ⟨?_, trivial, hb⟩
                    unfold conjP
                    rw [hxj, List.all_eq_true]
                    intro i hi
                    simp only [List.mem_range] at hi
                    have hjlt : j < P.xas.length := lt_length_of_getElem?_some hxj
                    have hbase : C.firstIdx.getD j 0 = firstIdxF P j := by
                      simp [hfi, Array.getD, hjlt]
                    have ⟨hidx, htok⟩ := hcomp i hi
                    unfold leafTaskOK at htok
                    rw [tag_atomIdx_of_lt env hidx, tag_centred_of_lt env hidx] at htok
                    have hca : P.cAtoms[C.firstIdx.getD j 0 + i]? = some cs[i] := by
                      rw [hbase]; exact cAtoms_getElem?_conj P hxj hi
                    rw [hca] at htok
                    have hcsd : cs.getD i default = cs[i] := by simp [List.getD, hi]
                    rw [hcsd]
                    cases hb2 : bitAtC s (pos + 2)
                    · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at htok ⊢
                      exact htok
                    · simp only [hb2, ↓reduceIte, Bool.true_and, Bool.not_eq_true',
                        Bool.not_eq_false] at hord htok ⊢
                      have hord_i : Nat.ble 1 cs[i].ord = true := by
                        rw [List.all_eq_true] at hord
                        exact hord cs[i] (List.getElem_mem hi)
                      simp only [compOKP, show (1 == 0) = false by rfl, show (1 == 1) = true by rfl,
                        Bool.false_eq_true, ↓reduceIte, hord_i, Bool.true_and]
                      exact htok
                next hlt =>
                  simp only [hlt, ↓reduceIte] at h2 ⊢
                  exact ⟨h1, trivial, h2⟩
              · simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
                exact ⟨h1, trivial, h2⟩
      · simp only [hauto, ↓reduceIte] at h1 h2 ⊢
        exact ⟨h1, trivial, h2⟩
    · simp only [h0, ↓reduceIte] at h1 h2 ⊢
      exact splitStepFBatch_sound
        (fun env' p' b => walkWFBatch_sound hsl hfi hBatch cap s fuel (l + 1) env' p' b)
        h1 h2

/-! ### Checker wrappers (`checkGridWPureBatchF`, `iv-tape`, `iv-gpu`) -/

/-- The packed tapes of a `WData`, with the proof that they are those of its context. -/
structure PackedW {P : WProb} {Ts : List XTab} (D : WData P Ts) where
  pt : PackedTapes
  eq : ∀ C, ctxOf D = some C → pt = packATs P.cAtoms C.ats

/-- The packed tapes for the context `C` of `D`, as the leaf evaluators take them. -/
@[inline] def PackedW.for {P : WProb} {Ts : List XTab} {D : WData P Ts} (p : PackedW D) (C : Ctx)
    (h : ctxOf D = some C) : PackedFor P.cAtoms C.ats := ⟨p.pt, p.eq C h⟩

/-- Pack the tapes of a `WData` once for `evalLeafBatchCpu` / `evalLeafBatchGpu`. -/
def packWData {P : WProb} {Ts : List XTab} (D : WData P Ts) : PackedW D :=
  match h : ctxOf D with
  | some C => ⟨packATs P.cAtoms C.ats, fun C' h' => by rw [h] at h'; cases h'; rfl⟩
  | none => ⟨{ codes := #[], kss := #[], outss := #[], condss := #[], mt := ByteArray.empty, ok := false },
      fun C' h' => by rw [h] at h'; cases h'⟩

/-- Batched extended format-5 checker parameterized by the leaf-batch evaluator `evalBatch` (which gets
the context of `D` and the proof that it is). -/
def checkGridWPureBatchF [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts)
    (evalBatch : (C : Ctx) → ctxOf D = some C → Array LeafTask → Bool) (cap : Nat)
    (l0 : Nat) (hex : String) (env : List Interval64) : Bool :=
  if D.ok && P.valid && env.length == P.d then
    match hc : ctxOf D with
    | some C =>
      let (ok, _, rem) := walkWFBatch (evalBatch C hc) cap P Ts C hex.toUTF8
        (4 * hex.utf8ByteSize + 2) l0 env.toArray 0 (Array.mkEmpty cap)
      ok && (rem.isEmpty || evalBatch C hc rem)
    | none => checkGridW P Ts l0 hex env
  else false

private theorem ctxOf_fields {P : WProb} {Ts : List XTab} {D : WData P Ts} {C : Ctx}
    (h : ctxOf D = some C) :
    C.sl = (P.xas.map XAtom.slot).toArray ∧
    C.firstIdx = (Array.range P.xas.length).map (firstIdxF P) := by
  unfold ctxOf at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem checkGridWPureBatchF_sound [ExtTbl] {P : WProb} {Ts : List XTab}
    {D : WData P Ts} {evalBatch : (C : Ctx) → ctxOf D = some C → Array LeafTask → Bool}
    (hBatch : ∀ C hc b, evalBatch C hc b = true → evalLeafBatchSpec P.cAtoms C.ats b = true)
    {cap : Nat} {l0 : Nat} {hex : String} {env : List Interval64}
    (h : checkGridWPureBatchF D evalBatch cap l0 hex env = true) :
    checkGridWPureF D l0 hex env = true := by
  unfold checkGridWPureBatchF at h
  unfold checkGridWPureF
  split at h
  · rename_i hg
    simp only [hg, ↓reduceIte]
    split at h
    · rename_i C hc
      simp only [hc]
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      have hrem : evalLeafBatchSpec P.cAtoms C.ats
          (walkWFBatch (evalBatch C hc) cap P Ts C hex.toUTF8
            (4 * hex.utf8ByteSize + 2) l0 env.toArray 0 (Array.mkEmpty cap)).2.2 = true := by
        rcases h.2 with hemp | hev
        · rw [Array.isEmpty_iff.mp hemp]; simp [evalLeafBatchSpec]
        · exact hBatch C hc _ hev
      have ⟨hsl, hfi⟩ := ctxOf_fields hc
      have ⟨hw1, _, _⟩ := walkWFBatch_sound hsl hfi (hBatch C hc) cap hex.toUTF8
        (4 * hex.utf8ByteSize + 2) l0 env.toArray 0 (Array.mkEmpty cap) h.1 hrem
      exact hw1
    · rename_i hc
      simp only [hc]; exact h
  · simp at h

/-- **`iv-tape` extended format-5 checker**: Lean's proved tree walker + multithreaded CPU flat-tape
leaf evaluator (`evalLeafBatchCpu`). -/
def checkGridWPureTape [ExtTbl] {P : WProb} {Ts : List XTab}
    (D : WData P Ts) (pt : PackedW D) (l0 : Nat) (hex : String) (env : List Interval64) : Bool :=
  checkGridWPureBatchF D (fun C hc => evalLeafBatchCpu P.cAtoms C.ats (pt.for C hc) P.d) batchCap l0 hex env

/-- **`iv-gpu` extended format-5 checker**: Lean's proved tree walker + CUDA/NVRTC GPU flat-tape
leaf evaluator (`evalLeafBatchGpu`). -/
def checkGridWPureGpu [ExtTbl] {P : WProb} {Ts : List XTab}
    (D : WData P Ts) (pt : PackedW D) (l0 : Nat) (hex : String) (env : List Interval64) : Bool :=
  checkGridWPureBatchF D (fun C hc => evalLeafBatchGpu P.cAtoms C.ats (pt.for C hc) P.d) batchCap l0 hex env

theorem checkGridWPureTape_sound [ExtTbl] {P : WProb} {Ts : List XTab}
    (D : WData P Ts) (pt : PackedW D) (l0 : Nat) (hex : String) (env : List Interval64)
    (h : checkGridWPureTape D pt l0 hex env = true) :
    checkGridWPureF D l0 hex env = true :=
  checkGridWPureBatchF_sound (fun _ _ _ hb => hb) h

theorem checkGridWPureGpu_sound [ExtTbl] {P : WProb} {Ts : List XTab}
    (D : WData P Ts) (pt : PackedW D) (l0 : Nat) (hex : String) (env : List Interval64)
    (h : checkGridWPureGpu D pt l0 hex env = true) :
    checkGridWPureF D l0 hex env = true :=
  checkGridWPureBatchF_sound
    (fun C hc b hb => gpu_tape_batch_trusted P.cAtoms C.ats (pt.for C hc) P.d b hb) h

end RealFP.Grid.WPure
