import RealFPGridX.WPure

/-! # Proof of the walk (wip-purecheck): the fused walk is decode-then-check

`decW`, `decWV`, `walkW`, `walkWV` are `partial def`s, which are opaque to Lean: nothing can be proved about
them. This file adds **fuel versions** alongside (`decWF`, `decWVF`, `walkWF`, `walkWVF`: the same
branches, a splitting variable and point as the partial ones) and proves, by induction on the fuel, that the walk is
the specification's `checkW` / `checkV` of the decoded tree (`walkWF_spec`), **given** that the pure leaf
functions agree with the specification's (`LeafFaith`: one equation per kind of leaf). The decoder is *new* code:
the relation of `decWF` to the opaque `decW` cannot be proved in Lean (it can only be tested), and the soundness
statement does not need it: `checkW_sound` holds for **every** tree. -/

open Interval64 Interval64.KF

namespace RealFP.Grid.WPure

/-- A split of variable `i` at the point with bits `m` (as `checkW`/`checkV` read it): not NaN, then the left and the
right subtree, decoded one after the other from `pos`. -/
@[inline] def splitStepF (i m : Nat) (env : Array Interval64) (pos : Nat)
    (k : Array Interval64 → Nat → Bool × Nat) : Bool × Nat :=
  if isNaN m || !Nat.blt m (2 ^ 64) then (false, pos) else
  let X := env.getD i (toIC zeroK)
  let (ok1, p1) := k (env.set! i ⟨X.lo, toFlC m⟩) pos
  if !ok1 then (false, p1) else
  k (env.set! i ⟨toFlC m, X.hi⟩) p1

/-- The tree of a split (decoder side). -/
@[inline] def splitDecF {α : Type} (i m : Nat) (env : Array Interval64) (pos : Nat) (mk : Nat → Nat → α → α → α)
    (k : Array Interval64 → Nat → α × Nat) : α × Nat :=
  let X := env.getD i (toIC zeroK)
  let (L, p1) := k (env.set! i ⟨X.lo, toFlC m⟩) pos
  let (R, p2) := k (env.set! i ⟨toFlC m, X.hi⟩) p1
  (mk i m L R, p2)

/-- Decoder inside a monotonicity node (`decWV`), with fuel. -/
def decWVF (P : WProb) (Ts : List XTab) (ws : Array SrW) (s : ByteArray) (j : Nat) (up : Bool) :
    Nat → Nat → Array Interval64 → Nat → VCert × Nat
  | 0, _, _, pos => (.bad, pos)
  | fuel + 1, l, env, pos =>
    if bitAtC s pos then
      let i := splitVarX P.sr ws P.ds l env
      let X := env.getD i (toIC zeroK)
      let m := (midF X.lo X.hi).toBits.toNat
      splitDecF i m env (pos + 1) VCert.split fun env' p => decWVF P Ts ws s j up fuel (l + 1) env' p
    else
      let b1 := bitAtC s (pos + 1)
      let b2 := bitAtC s (pos + 2)
      if !b1 then (.leaf j (if b2 then cenOf env.toList else .nat), pos + 3)
      else if !b2 then (.q2 j, pos + 3)
      else if bitAtC s (pos + 3) then
        if bitAtC s (pos + 4) && bitAtC s (pos + 5) then
          match readCutW P Ts s env (pos + 6) with
          | (some (i, q), p) =>
            splitDecF i q.toBits.toNat env p VCert.split fun env' p' => decWVF P Ts ws s j up fuel (l + 1) env' p'
          | (none, p) => (.bad, p)
        else (.bad, pos + 4)
      else
        let p := pos + 4
        let i := readBits s p (wOf P.ds)
        let inc := bitAtC s (p + wOf P.ds)
        let p := p + wOf P.ds + 1
        if i < P.ds then
          let X := env.getD i (toIC zeroK)
          let pt := if inc == up then X.hi else X.lo
          let (c, p') := decWVF P Ts ws s j up fuel l (env.set! i ⟨pt, pt⟩) p
          (.mono j i inc c, p')
        else (.bad, p)

/-- Walk inside a monotonicity node (`walkWV`), with fuel. -/
def walkWVF [ExtTbl] (P : WProb) (Ts : List XTab) (C : Ctx) (s : ByteArray) (a : GAtom) (T : AT) :
    Nat → Nat → Array Interval64 → Nat → Bool × Nat
  | 0, _, _, pos => (false, pos)
  | fuel + 1, l, env, pos =>
    if bitAtC s pos then
      let i := splitVarX P.sr C.ws P.ds l env
      let X := env.getD i (toIC zeroK)
      let m := (midF X.lo X.hi).toBits.toNat
      splitStepF i m env (pos + 1) fun env' p => walkWVF P Ts C s a T fuel (l + 1) env' p
    else
      let b1 := bitAtC s (pos + 1)
      let b2 := bitAtC s (pos + 2)
      if !b1 then (a.g (bitsOf (encP T (if b2 then cenOf env.toList else .nat) env)), pos + 3)
      else if !b2 then (q2P a T env, pos + 3)
      else if bitAtC s (pos + 3) then
        if bitAtC s (pos + 4) && bitAtC s (pos + 5) then
          match readCutW P Ts s env (pos + 6) with
          | (some (i, q), p) =>
            splitStepF i q.toBits.toNat env p fun env' p' => walkWVF P Ts C s a T fuel (l + 1) env' p'
          | (none, p) => (false, p)
        else (false, pos + 4)
      else
        let p := pos + 4
        let i := readBits s p (wOf P.ds)
        let inc := bitAtC s (p + wOf P.ds)
        let p := p + wOf P.ds + 1
        if i < P.ds then
          let X := env.getD i (toIC zeroK)
          let pt := if inc == a.upper then X.hi else X.lo
          if monoP a T inc i env then walkWVF P Ts C s a T fuel l (env.set! i ⟨pt, pt⟩) p else (false, p)
        else (false, p)

/-- Decoder of the extended format 5 (`decW`), with fuel; the tree is the specification's `WCert`. -/
def decWF (P : WProb) (Ts : List XTab) (ws : Array SrW) (s : ByteArray) :
    Nat → Nat → Array Interval64 → Nat → WCert × Nat
  | 0, _, _, pos => (.bad, pos)
  | fuel + 1, l, env, pos =>
    let wk := wOf P.xas.length
    if bitAtC s pos then
      let i := splitVarX P.sr ws P.ds l env
      let X := env.getD i (toIC zeroK)
      let m := (midF X.lo X.hi).toBits.toNat
      splitDecF i m env (pos + 1) WCert.split fun env' p => decWF P Ts ws s fuel (l + 1) env' p
    else
      let b1 := bitAtC s (pos + 1)
      let b2 := bitAtC s (pos + 2)
      if P.auto && b1 && !b2 then (.auto, pos + 3)
      else if !b1 || !b2 then
        let j := readBits s (pos + 3) wk
        let p := pos + 3 + wk
        match P.xas[j]? with
        | some (.conj _) => (.conj j (if !b1 then (if b2 then 1 else 0) else 2), p)
        | _ =>
          if !b1 then (.plain (.leaf j (if b2 then cenOf env.toList else .nat)), p)
          else (.plain (.q2 j), p)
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
            let (c, p') := decWVF P Ts ws s j a.upper fuel l (env.set! i ⟨pt, pt⟩) p
            (.plain (.mono j i inc c), p')
          else (.bad, p)
        | _ => (.bad, p)
      else if !bitAtC s (pos + 4) then
        let wt := wOf P.tabs.length
        let t := readBits s (pos + 5) wt
        if t + 1 == 2 ^ wt && P.tabs.length < 2 ^ wt then
          (.fine (readBits s (pos + 5 + wt) wt), pos + 5 + 2 * wt)
        else (.tab t, pos + 5 + wt)
      else if !bitAtC s (pos + 5) then
        if P.wleaf && bitAtC s (pos + 6) then
          let o := bitAtC s (pos + 7)
          let M := readBits s (pos + 8) 5 + 1
          match readTerms P s M (pos + 13) [] with
          | (some ts, p) => (.wl o ts, p)
          | (none, p) => (.bad, p)
        else
          let q := if P.wleaf then pos + 7 else pos + 6
          let wf := wOf P.fams.length
          let f := readBits s q wf
          let K := match P.fams[f]? with | some F => F.rows.size | none => 0
          (.fam f (readBits s (q + wf) (wOf K)), q + wf + wOf K)
      else
        match readCutW P Ts s env (pos + 6) with
        | (some (i, q), p) =>
          splitDecF i q.toBits.toNat env p WCert.split fun env' p' => decWF P Ts ws s fuel (l + 1) env' p'
        | (none, p) => (.bad, p)

/-- The walk of the extended format 5 (`walkW`), with fuel. -/
def walkWF [ExtTbl] (P : WProb) (Ts : List XTab) (C : Ctx) (s : ByteArray) :
    Nat → Nat → Array Interval64 → Nat → Bool × Nat
  | 0, _, _, pos => (false, pos)
  | fuel + 1, l, env, pos =>
    let wk := wOf P.xas.length
    if bitAtC s pos then
      let i := splitVarX P.sr C.ws P.ds l env
      let X := env.getD i (toIC zeroK)
      let m := (midF X.lo X.hi).toBits.toNat
      splitStepF i m env (pos + 1) fun env' p => walkWF P Ts C s fuel (l + 1) env' p
    else
      let b1 := bitAtC s (pos + 1)
      let b2 := bitAtC s (pos + 2)
      if P.auto && b1 && !b2 then (autoP P Ts C env, pos + 3)
      else if !b1 || !b2 then
        let j := readBits s (pos + 3) wk
        let p := pos + 3 + wk
        match P.xas[j]? with
        | some (.conj _) => (conjP P C j (if !b1 then (if b2 then 1 else 0) else 2) env, p)
        | _ =>
          match C.sl[j]? with
          | some a =>
            if !b1 then (a.g (bitsOf (encP (C.ats.getD j default) (if b2 then cenOf env.toList else .nat) env)), p)
            else (q2P a (C.ats.getD j default) env, p)
          | none => (false, p)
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
            if monoP a T inc i env then walkWVF P Ts C s a T fuel l (env.set! i ⟨pt, pt⟩) p else (false, p)
          else (false, p)
        | _ => (false, p)
      else if !bitAtC s (pos + 4) then
        let wt := wOf P.tabs.length
        let t := readBits s (pos + 5) wt
        if t + 1 == 2 ^ wt && P.tabs.length < 2 ^ wt then
          (fineOK P.toX Ts (readBits s (pos + 5 + wt) wt) env.toList, pos + 5 + 2 * wt)
        else (tabOK P.toX Ts t env.toList, pos + 5 + wt)
      else if !bitAtC s (pos + 5) then
        if P.wleaf && bitAtC s (pos + 6) then
          let o := bitAtC s (pos + 7)
          let M := readBits s (pos + 8) 5 + 1
          match readTerms P s M (pos + 13) [] with
          | (some ts, p) => (wleafP P C o ts env, p)
          | (none, p) => (false, p)
        else
          let q := if P.wleaf then pos + 7 else pos + 6
          let wf := wOf P.fams.length
          let f := readBits s q wf
          let K := match P.fams[f]? with | some F => F.rows.size | none => 0
          (famOK P.toX f (readBits s (q + wf) (wOf K)) env.toList, q + wf + wOf K)
      else
        match readCutW P Ts s env (pos + 6) with
        | (some (i, q), p) => splitStepF i q.toBits.toNat env p fun env' p' => walkWF P Ts C s fuel (l + 1) env' p'
        | (none, p) => (false, p)


theorem arr_getD {α : Type} (a : Array α) (i : Nat) (d : α) : a.getD i d = a.toList.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem arr_set {α : Type} (a : Array α) (i : Nat) (x : α) : (a.set! i x).toList = a.toList.set i x :=
  Array.toList_set!

theorem split_gen {α : Type} (chk : α → List Interval64 → Bool) (mk : Nat → Nat → α → α → α) (i m : Nat)
    (env : Array Interval64) (pos : Nat) (kb : Array Interval64 → Nat → Bool × Nat)
    (kd : Array Interval64 → Nat → α × Nat)
    (hchk : ∀ (L R : α) (e : List Interval64), chk (mk i m L R) e =
      (!isNaN m && Nat.blt m (2 ^ 64) && chk L (e.set i ⟨(e.getD i (toIC zeroK)).lo, toFlC m⟩) &&
        chk R (e.set i ⟨toFlC m, (e.getD i (toIC zeroK)).hi⟩)))
    (hk : ∀ (env' : Array Interval64) (p : Nat), env'.size = env.size → (kb env' p).1 = chk (kd env' p).1 env'.toList ∧
      ((kb env' p).1 = true → (kb env' p).2 = (kd env' p).2)) :
    (splitStepF i m env pos kb).1 = chk (splitDecF i m env pos mk kd).1 env.toList ∧
      ((splitStepF i m env pos kb).1 = true → (splitStepF i m env pos kb).2 = (splitDecF i m env pos mk kd).2) := by
  unfold splitStepF splitDecF
  rw [hchk]
  by_cases hn : (isNaN m || !Nat.blt m (2 ^ 64)) = true
  · have hn' : (!isNaN m && Nat.blt m (2 ^ 64)) = false := by
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hn
      rcases hn with h | h <;> simp [h]
    simp [hn, hn']
  · have hn' : (!isNaN m && Nat.blt m (2 ^ 64)) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hn
      simp [hn.1, hn.2]
    simp only [hn, hn', Bool.true_and]
    have e1 := hk (env.set! i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) pos (by simp)
    rcases hb : kb (env.set! i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) pos with ⟨ok1, p1⟩
    rcases hd : kd (env.set! i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) pos with ⟨L, q1⟩
    rw [hb, hd] at e1
    simp only [arr_set, arr_getD] at e1
    cases ok1
    · have e1a : chk L (env.toList.set i ⟨(env.toList.getD i (toIC zeroK)).lo, toFlC m⟩) = false := e1.1.symm
      dsimp only
      simp only [e1a, Bool.false_and, Bool.not_false, ite_false, Bool.false_eq_true, ↓reduceIte, true_implies, and_self, Bool.true_eq_false, false_implies]
    · have e1a : chk L (env.toList.set i ⟨(env.toList.getD i (toIC zeroK)).lo, toFlC m⟩) = true := e1.1.symm
      have hp : p1 = q1 := e1.2 rfl
      subst hp
      have e2 := hk (env.set! i ⟨toFlC m, (env.getD i (toIC zeroK)).hi⟩) p1 (by simp)
      simp only [arr_set] at e2
      dsimp only
      simp only [e1a, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_false]
      simp only [← arr_getD]
      exact e2


/-- The agreement of the pure leaf functions with the specification's, one equation per kind of leaf.
These are the obligations that remain after the structural part (the walk) is proved: they are what the
tape evaluation (tape = tree), the deduplicated conditions and the leaf rules must give. -/
structure LeafFaith [ExtTbl] (P : WProb) (Ts : List XTab) (C : Ctx) : Prop where
  sl : C.sl.toList = P.toX.as
  enc : ∀ (j : Nat) (a : GAtom) (k : CenF) (env : Array Interval64), env.size = P.d → C.sl[j]? = some a →
    a.g (bitsOf (encP (C.ats.getD j default) k env)) = a.g (bitsOf (encF a.e k env.toList))
  q2 : ∀ (j : Nat) (a : GAtom) (env : Array Interval64), env.size = P.d → C.sl[j]? = some a →
    q2P a (C.ats.getD j default) env = (Nat.ble 2 a.ord && q2F a.e a.upper a.g env.toList)
  mono : ∀ (j : Nat) (a : GAtom) (inc : Bool) (i : Nat) (env : Array Interval64), env.size = P.d → C.sl[j]? = some a →
    monoP a (C.ats.getD j default) inc i env = monoOK a.e a.upper inc i env.toList
  conj : ∀ (j k : Nat) (env : Array Interval64), env.size = P.d → conjP P C j k env = conjOK P j k env.toList
  auto : ∀ (env : Array Interval64), env.size = P.d → autoP P Ts C env = autoOKW P Ts env.toList
  wl : ∀ (o : Bool) (ts : List WTerm) (env : Array Interval64), env.size = P.d → wleafP P C o ts env = wleafOK P o ts env.toList

theorem walkWVF_spec [ExtTbl] {P : WProb} {Ts : List XTab} {C : Ctx} (hF : LeafFaith P Ts C) (s : ByteArray)
    (j : Nat) (a : GAtom) (hj : C.sl[j]? = some a) :
    ∀ (fuel l : Nat) (env : Array Interval64) (pos : Nat), env.size = P.d →
      (walkWVF P Ts C s a (C.ats.getD j default) fuel l env pos).1 =
        checkV P.toX.as (some j) (decWVF P Ts C.ws s j a.upper fuel l env pos).1 env.toList ∧
      ((walkWVF P Ts C s a (C.ats.getD j default) fuel l env pos).1 = true →
        (walkWVF P Ts C s a (C.ats.getD j default) fuel l env pos).2 =
          (decWVF P Ts C.ws s j a.upper fuel l env pos).2) := by
  have hj' : P.toX.as[j]? = some a := by
    rw [← hF.sl]; simpa [Array.getElem?_toList] using hj
  intro fuel
  induction fuel with
  | zero => intro l env pos _; simp [walkWVF, decWVF, checkV]
  | succ fuel ih =>
    intro l env pos hs
    simp only [walkWVF, decWVF]
    cases h0 : bitAtC s pos
    · cases h1 : bitAtC s (pos + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ite_true]
        refine ⟨?_, fun _ => trivial⟩
        simp only [checkV, actOK, beq_self_eq_true, Bool.true_and, hj']
        exact hF.enc j a _ env hs hj
      · cases h2 : bitAtC s (pos + 2)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, ite_true, ite_false]
          refine ⟨?_, fun _ => trivial⟩
          simp only [checkV, actOK, beq_self_eq_true, Bool.true_and, hj']
          exact hF.q2 j a env hs hj
        · cases h3 : bitAtC s (pos + 3)
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, ite_true, ite_false]
            generalize readBits s (pos + 4) (wOf P.ds) = i
            generalize bitAtC s (pos + 4 + wOf P.ds) = inc
            by_cases hi : i < P.ds
            · simp only [hi, ↓reduceIte]
              by_cases hm : monoP a (C.ats.getD j default) inc i env = true
              · simp only [hm, ↓reduceIte]
                have ihh := ih l (env.set! i ⟨(if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo),
                  (if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo)⟩) (pos + 4 + wOf P.ds + 1) (by simp [hs])
                rcases hd : decWVF P Ts C.ws s j a.upper fuel l
                  (env.set! i ⟨(if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo),
                    (if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo)⟩) (pos + 4 + wOf P.ds + 1) with ⟨c, p'⟩
                rw [hd] at ihh
                have hmo : monoOK a.e a.upper inc i env.toList = true := by rw [← hF.mono j a inc i env hs hj]; exact hm
                have hpt : monoPt a.upper inc env.toList i = (if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo) := by
                  simp [monoPt, arr_getD]
                simp only [checkV, actOK, beq_self_eq_true, Bool.true_and, hj', hmo, hpt]
                simp only [arr_set] at ihh
                exact ihh
              · have hm' : monoP a (C.ats.getD j default) inc i env = false := by simpa using hm
                simp only [hm', Bool.false_eq_true, ↓reduceIte]
                refine ⟨?_, fun h => absurd h (by simp)⟩
                rcases hd : decWVF P Ts C.ws s j a.upper fuel l
                  (env.set! i ⟨(if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo),
                    (if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo)⟩) (pos + 4 + wOf P.ds + 1) with ⟨c, p'⟩
                have hmo : monoOK a.e a.upper inc i env.toList = false := by rw [← hF.mono j a inc i env hs hj]; exact hm'
                simp only [checkV, actOK, beq_self_eq_true, Bool.true_and, hj', hmo, Bool.false_and]
            · simp only [hi, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, fun h => absurd h (by simp)⟩
              simp only [checkV]
          · cases h45 : (bitAtC s (pos + 4) && bitAtC s (pos + 5))
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, ite_true, ite_false, h45]
              refine ⟨?_, fun h => absurd h (by simp)⟩
              simp only [checkV]
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, ite_true, ite_false, h45]
              rcases hc : readCutW P Ts s env (pos + 6) with ⟨o, p⟩
              cases o with
              | none =>
                simp only [hc]
                refine ⟨?_, fun h => absurd h (by simp)⟩
                simp only [checkV]
              | some ip =>
                obtain ⟨i, q⟩ := ip
                simp only [hc]
                exact split_gen (checkV P.toX.as (some j)) VCert.split _ _ env p _ _
                  (fun L R e => by simp only [checkV]) (fun env' p' he => ih (l + 1) env' p' (he.trans hs))
    · simp only [↓reduceIte]
      exact split_gen (checkV P.toX.as (some j)) VCert.split _ _ env (pos + 1) _ _
        (fun L R e => by simp only [checkV]) (fun env' p he => ih (l + 1) env' p (he.trans hs))


/-- The walk agrees with the decoded tree's check: the verdict always, the position when it passes. -/
def Rel [ExtTbl] (P : WProb) (Ts : List XTab) (env : List Interval64) (w : Bool × Nat) (d : WCert × Nat) : Prop :=
  w.1 = checkW P Ts d.1 env ∧ (w.1 = true → w.2 = d.2)

theorem Rel_ite [ExtTbl] {P : WProb} {Ts : List XTab} {env : List Interval64} {c : Prop} [Decidable c]
    {w1 w2 : Bool × Nat} {d1 d2 : WCert × Nat} (h1 : c → Rel P Ts env w1 d1) (h2 : ¬ c → Rel P Ts env w2 d2) :
    Rel P Ts env (if c then w1 else w2) (if c then d1 else d2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1 hc
  · simp only [hc, ↓reduceIte]; exact h2 hc

theorem Rel_ite_w [ExtTbl] {P : WProb} {Ts : List XTab} {env : List Interval64} {c : Prop} [Decidable c]
    {w1 w2 : Bool × Nat} {d : WCert × Nat} (h1 : c → Rel P Ts env w1 d) (h2 : ¬ c → Rel P Ts env w2 d) :
    Rel P Ts env (if c then w1 else w2) d := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1 hc
  · simp only [hc, ↓reduceIte]; exact h2 hc

theorem Rel_bad [ExtTbl] (P : WProb) (Ts : List XTab) (env : List Interval64) (p q : Nat) :
    Rel P Ts env (false, p) (WCert.bad, q) := ⟨by simp [checkW], fun h => absurd h (by simp)⟩

theorem Rel_other [ExtTbl] {P : WProb} {Ts : List XTab} {C : Ctx} (hF : LeafFaith P Ts C) (j p : Nat)
    (lf : GAtom → Bool) (v : VCert) (env : Array Interval64)
    (hl : ∀ a, C.sl[j]? = some a → lf a = checkV P.toX.as none v env.toList)
    (hn : P.toX.as[j]? = none → checkV P.toX.as none v env.toList = false) :
    Rel P Ts env.toList (match C.sl[j]? with | some a => (lf a, p) | none => (false, p)) (WCert.plain v, p) := by
  have hsl : C.sl[j]? = P.toX.as[j]? := by rw [← hF.sl]; simp [Array.getElem?_toList]
  rcases hy : C.sl[j]? with _ | a
  · have hy' : P.toX.as[j]? = none := by rw [← hsl]; exact hy
    refine ⟨?_, fun h => absurd h (by simp)⟩
    simp only [checkW]
    exact (hn hy').symm
  · have hy' : P.toX.as[j]? = some a := by rw [← hsl]; exact hy
    refine ⟨?_, fun _ => rfl⟩
    exact hl a hy

theorem Rel_leaf3 [ExtTbl] {P : WProb} {Ts : List XTab} {C : Ctx} (hF : LeafFaith P Ts C) (j p k : Nat)
    (lf : GAtom → Bool) (v : VCert) (env : Array Interval64) (hs : env.size = P.d)
    (hl : ∀ a, C.sl[j]? = some a → lf a = checkV P.toX.as none v env.toList)
    (hn : P.toX.as[j]? = none → checkV P.toX.as none v env.toList = false) :
    Rel P Ts env.toList
      (match P.xas[j]? with
        | some (XAtom.conj _) => (conjP P C j k env, p)
        | _ => match C.sl[j]? with | some a => (lf a, p) | none => (false, p))
      (match P.xas[j]? with
        | some (XAtom.conj _) => (WCert.conj j k, p)
        | _ => (WCert.plain v, p)) := by
  rcases hx : P.xas[j]? with _ | xa
  · exact Rel_other hF j p lf v env hl hn
  · cases xa with
    | one a => exact Rel_other hF j p lf v env hl hn
    | conj cs =>
      refine ⟨?_, fun _ => rfl⟩
      simp only [checkW]
      exact hF.conj j k env hs

theorem walkWF_spec [ExtTbl] {P : WProb} {Ts : List XTab} {C : Ctx} (hF : LeafFaith P Ts C) (s : ByteArray) :
    ∀ (fuel l : Nat) (env : Array Interval64) (pos : Nat), env.size = P.d →
      Rel P Ts env.toList (walkWF P Ts C s fuel l env pos) (decWF P Ts C.ws s fuel l env pos) := by
  have hsl : ∀ j : Nat, C.sl[j]? = P.toX.as[j]? := by
    intro j; rw [← hF.sl]; simp [Array.getElem?_toList]
  intro fuel
  induction fuel with
  | zero => intro l env pos _; exact ⟨by simp [walkWF, decWF, checkW], fun h => absurd h (by simp [walkWF])⟩
  | succ fuel ih =>
    intro l env pos hs
    simp only [walkWF, decWF]
    cases h0 : bitAtC s pos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h1 : bitAtC s (pos + 1) <;> cases h2 : bitAtC s (pos + 2)
      all_goals simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]
      · generalize readBits s (pos + 3) (wOf P.xas.length) = j
        generalize pos + 3 + wOf P.xas.length = p
        refine Rel_leaf3 hF j p 0 (fun a => a.g (bitsOf (encP (C.ats.getD j default) CenF.nat env))) (.leaf j .nat) env hs ?_ ?_
        · intro a ha
          have h := (hsl j).symm.trans ha
          simp only [checkV, actOK, Bool.true_and, h]
          exact hF.enc j a _ env hs ha
        · intro h; simp [checkV, actOK, h]
      · generalize readBits s (pos + 3) (wOf P.xas.length) = j
        generalize pos + 3 + wOf P.xas.length = p
        refine Rel_leaf3 hF j p 1 (fun a => a.g (bitsOf (encP (C.ats.getD j default) (cenOf env.toList) env))) (.leaf j (cenOf env.toList)) env hs ?_ ?_
        · intro a ha
          have h := (hsl j).symm.trans ha
          simp only [checkV, actOK, Bool.true_and, h]
          exact hF.enc j a _ env hs ha
        · intro h; simp [checkV, actOK, h]
      · refine Rel_ite (fun _ => ?_) (fun _ => ?_)
        · exact ⟨by simp only [checkW]; exact hF.auto env hs, fun _ => rfl⟩
        · generalize readBits s (pos + 3) (wOf P.xas.length) = j
          generalize pos + 3 + wOf P.xas.length = p
          refine Rel_leaf3 hF j p 2 (fun a => q2P a (C.ats.getD j default) env) (.q2 j) env hs ?_ ?_
          · intro a ha
            have h := (hsl j).symm.trans ha
            simp only [checkV, actOK, Bool.true_and, h]
            exact hF.q2 j a env hs ha
          · intro h; simp [checkV, actOK, h]
      · refine Rel_ite (fun h3 => ?_) (fun h3 => ?_)
        · generalize readBits s (pos + 4) (wOf P.xas.length) = j
          generalize readBits s (pos + 4 + wOf P.xas.length) (wOf P.ds) = i
          generalize bitAtC s (pos + 4 + wOf P.xas.length + wOf P.ds) = inc
          generalize pos + 4 + wOf P.xas.length + wOf P.ds + 1 = p
          rcases hx : P.xas[j]? with _ | xa
          · simp only [hx]; exact Rel_bad P Ts _ _ _
          · cases xa with
            | conj cs => simp only [hx]; exact Rel_bad P Ts _ _ _
            | one a =>
              simp only [hx]
              refine Rel_ite (fun hi => ?_) (fun hi => Rel_bad P Ts _ _ _)
              have hy' : P.toX.as[j]? = some a := by simp [WProb.toX, hx, XAtom.slot]
              have hja : C.sl[j]? = some a := (hsl j).trans hy'
              refine Rel_ite_w (fun hm => ?_) (fun hm => ?_)
              · have ihh := walkWVF_spec hF s j a hja fuel l
                  (env.set! i ⟨(if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo),
                    (if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo)⟩) p (by simp [hs])
                have hmo : monoOK a.e a.upper inc i env.toList = true := by rw [← hF.mono j a inc i env hs hja]; exact hm
                have hpt : monoPt a.upper inc env.toList i = (if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo) := by
                  simp [monoPt, arr_getD]
                simp only [arr_set] at ihh
                unfold Rel
                simp only [checkW, checkV, actOK, beq_self_eq_true, Bool.true_and, hy', hmo, hpt]
                exact ihh
              · have hm' : monoP a (C.ats.getD j default) inc i env = false := by simpa using hm
                have hmo : monoOK a.e a.upper inc i env.toList = false := by rw [← hF.mono j a inc i env hs hja]; exact hm'
                refine ⟨?_, fun h => absurd h (by simp)⟩
                simp only [checkW, checkV, actOK, beq_self_eq_true, Bool.true_and, hy', hmo, Bool.false_and]
        · refine Rel_ite (fun h4 => ?_) (fun h4 => ?_)
          · refine Rel_ite (fun _ => ?_) (fun _ => ?_)
            · exact ⟨by simp only [checkW], fun _ => rfl⟩
            · exact ⟨by simp only [checkW], fun _ => rfl⟩
          · refine Rel_ite (fun h5 => ?_) (fun h5 => ?_)
            · refine Rel_ite (fun _ => ?_) (fun _ => ?_)
              · rcases hrt : readTerms P s (readBits s (pos + 8) 5 + 1) (pos + 13) [] with ⟨o', p'⟩
                cases o' with
                | none => exact Rel_bad P Ts _ _ _
                | some ts =>
                  exact ⟨by simp only [checkW]; exact hF.wl _ ts env hs, fun _ => rfl⟩
              · exact ⟨by simp only [checkW], fun _ => rfl⟩
            · rcases hc : readCutW P Ts s env (pos + 6) with ⟨o, p⟩
              cases o with
              | none => exact Rel_bad P Ts _ _ _
              | some ip =>
                obtain ⟨i, q⟩ := ip
                exact split_gen (checkW P Ts) WCert.split _ _ env p _ _
                  (fun L R e => by simp only [checkW]) (fun env' p' he => ih (l + 1) env' p' (he.trans hs))
    · simp only [↓reduceIte]
      exact split_gen (checkW P Ts) WCert.split _ _ env (pos + 1) _ _
        (fun L R e => by simp only [checkW]) (fun env' p he => ih (l + 1) env' p (he.trans hs))


/-! ### The checker with fuel, and what an acceptance gives -/

/-! ### The context with the component indices in closed form (what the proof reads) -/

def convs : XAtom → List GAtom
  | .conj cs => cs
  | .one _ => []

/-- The tape of component 0 of slot `j`: `j` for a single atom, `nslots + (components before it)` for a conjunction. -/
def firstIdxF (P : WProb) (j : Nat) : Nat :=
  match P.xas[j]? with
  | some (.one _) => j
  | some (.conj _) => P.xas.length + ((P.xas.take j).flatMap convs).length
  | none => 0

/-- `mkCtx` with the component indices in closed form (same values; the proof reads this one). -/
def mkCtxF (P : WProb) (cs : Array ByteArray) (ks : Array FloatArray) (os ds : Array ByteArray)
    (mt : ByteArray) : Ctx :=
  { ats := (Array.range cs.size).map fun j => AT.ofData cs[j]! ks[j]! os[j]! ds[j]! (u32at mt (5 * j + 3)).toNat,
    sl := (P.xas.map XAtom.slot).toArray,
    firstIdx := (Array.range P.xas.length).map (firstIdxF P),
    ws := P.weights.toArray }

/-- The context of the pure checker from the prebuilt data (none when the data do not fit the problem:
the specification is then used). -/
def ctxOf {P : WProb} {Ts : List XTab} (D : WData P Ts) : Option Ctx :=
  match D.tp with
  | some (((cs, ks, os, ds, mt), _), _) =>
    if cs.size == P.cAtoms.length && ks.size == cs.size && os.size == cs.size && ds.size == cs.size then
      some (mkCtxF P cs ks os ds mt)
    else none
  | none => none

/-- checkGridWPure with the fuel walk (the one the proof is about): the fuel is the number of bits of the
certificate plus 2 (every node reads at least one bit, so it never runs out on a valid certificate). -/
def checkGridWPureF [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  if D.ok && P.valid && env.length == P.d then
    match ctxOf D with
    | some C => (walkWF P Ts C hex.toUTF8 (4 * hex.utf8ByteSize + 2) l0 env.toArray 0).1
    | none => checkGridW P Ts l0 hex env
  else false

/-- An accepted run gives the guards, and either an accepted specification (the fallback) or a tree that
the specification's checkW accepts. -/
theorem checkGridWPureF_true [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts)
    (hF : ∀ C, ctxOf D = some C → LeafFaith P Ts C) (l0 : Nat) (hex : String) (env : List Interval64)
    (h : checkGridWPureF D l0 hex env = true) :
    D.ok = true ∧ P.valid = true ∧ env.length = P.d ∧
      (checkGridW P Ts l0 hex env = true ∨ ∃ c : WCert, checkW P Ts c env = true) := by
  unfold checkGridWPureF at h
  by_cases hg : (D.ok && P.valid && env.length == P.d) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hg
    refine ⟨hg.1.1, hg.1.2, hg.2, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, hg, and_self, ↓reduceIte] at h
    rcases hc : ctxOf D with _ | C
    · rw [hc] at h; exact Or.inl h
    · rw [hc] at h
      right
      have hr := walkWF_spec (hF C hc) hex.toUTF8 (4 * hex.utf8ByteSize + 2) l0 env.toArray 0 (by simpa using hg.2)
      simp only [List.toList_toArray] at hr
      exact ⟨(decWF P Ts C.ws hex.toUTF8 (4 * hex.utf8ByteSize + 2) l0 env.toArray 0).1, by rw [← hr.1]; exact h⟩
  · simp [hg] at h

end RealFP.Grid.WPure
