/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.WTapeGen

/-! # A pure-Lean checker for format 4 / 4c (`checkGridV`), with a proved tape validator

`checkGridVPureF` checks the same certificates as `checkGridV` / `checkGridVT` (format 4, and format 4c with
`sr = 1`) with **no C grid code**: no `@[extern]`, no `implemented_by`. It follows the conventions of the W pure
checker (`checkGridWPureF`, RealFPGridX/WPureProof.lean) and reuses its pieces unchanged:

* every atom's expression, gradient, Hessian and side conditions are evaluated on a **prebuilt tape** (`WPure.AT`,
  run by `WPure.evalTo`), with the W leaf rules `WPure.encP`, `WPure.q2P`, `WPure.monoP`;
* decoding and checking are **one walk with fuel** (`walkVF`), next to a fuel decoder (`decVF`) of the format-4
  bits (as `decV`, RealFPGridNative/Disj.lean). `walkVF_spec`: the walk's verdict is `checkV` of the decoded tree,
  given that every atom's tape is `TapeFull` (RealFPGridX/WPureTape.lean);
* the tapes are built by the untrusted W builder (`buildATs`, from `tapesVW true`) and **validated** by the proved
  W tape validator `WV.tapeValid` (`validV`, a `Bool` for `native_decide`) with untrusted witnesses
  (`genWitsV`, from `WV.genWit`).

`checkGridVPureF_sound`: if `validV as n A ws = true` and `checkGridVPureF n as A d l0 hex act env sr = true`, then
`checkV as act t env = true` for some tree `t`. `checkV_sound` (RealFPGrid/DisjSound.lean) holds for every tree,
so the conclusions of the C-checker theorems follow (RealFPGridXSound/VPure.lean). No `sorry`.

**Trust.** Under the normal build, the interval operations run in realfp's C interval kernels (choice (3): Lean
kernel + `native_decide` + C interval primitives); with `IV64_BACKEND=pure` they are pure Lean too (choice (2):
Lean kernel + `native_decide`, no hand-written C). The certificate format is unchanged. -/

open Interval64 Interval64.KF RealFP.Grid.WPure

namespace RealFP.Grid.VPure

/-! ### Prebuilt tapes and their validator -/

/-- The atom tapes for `as` on `n` variables, from the W builder (`tapesVW true`: shared graph, deduplicated
side conditions). **Untrusted**: `validV` checks them. `#[]` when the builder fails. -/
def buildATs (as : List GAtom) (n : Nat) : Array AT :=
  match tapesVW true as n with
  | some (cs, ks, os, ds, mt) =>
    (Array.range cs.size).map fun j => AT.ofData cs[j]! ks[j]! os[j]! ds[j]! (u32at mt (5 * j + 3)).toNat
  | none => #[]

/-- Validator witnesses for `buildATs` (untrusted, as `WV.genWits`). -/
def genWitsV [ExtTbl] (as : List GAtom) (n : Nat) (A : Array AT) : Array WV.TWit :=
  ((List.range as.length).map fun j =>
    match as[j]? with
    | some a => WV.genWit n (A.getD j default) a.e (Nat.ble 2 a.ord)
    | none => default).toArray

/-- **The tape validator** for format 4: every atom's tape `A[j]` is accepted by `WV.tapeValid` (with the Hessian
when `ord ≥ 2`). -/
def validV [ExtTbl] (as : List GAtom) (n : Nat) (A : Array AT) (ws : Array WV.TWit) : Bool :=
  (List.range as.length).all fun j =>
    match as[j]? with
    | some a => WV.tapeValid n (A.getD j default) a.e (Nat.ble 2 a.ord) (ws.getD j default)
    | none => true

/-- What the walk needs from the tapes. -/
def TapesOK [ExtTbl] (as : List GAtom) (n : Nat) (A : Array AT) : Prop :=
  ∀ j a, as[j]? = some a → TapeFull n (A.getD j default) a

theorem tapesOK_of_valid [ExtTbl] {as : List GAtom} {n : Nat} {A : Array AT} {ws : Array WV.TWit}
    (h : validV as n A ws = true) : TapesOK as n A := by
  intro j a ha
  have hj : j < as.length := (List.getElem?_eq_some_iff.1 ha).1
  have := List.all_eq_true.1 h j (List.mem_range.2 hj)
  rw [ha] at this
  exact WV.tapeFull_of_valid this

/-! ### Decoder and walk with fuel -/

/-- The atom index of a node at `pos` (bits `pos + 3 …`): read (`wOf k` bits) when `act = none`, else `act`'s. -/
def atomIdx (k : Nat) (s : ByteArray) (act : Option Nat) (pos : Nat) : Nat × Nat :=
  match act with
  | some j => (j, pos + 3)
  | none => (readBits s (pos + 3) (wOf k), pos + 3 + wOf k)

/-- The format-4 decoder (`decV`), with fuel: the same bits, split variable `splitVarR sr d l` and midpoint. -/
def decVF (as : List GAtom) (sr d : Nat) (s : ByteArray) :
    Option Nat → Nat → Nat → Array Interval64 → Nat → VCert × Nat
  | _, 0, _, _, pos => (.bad, pos)
  | act, fuel + 1, l, env, pos =>
    if bitAtC s pos then
      let i := splitVarR sr d l env
      let X := env.getD i (toIC zeroK)
      let m := (midF X.lo X.hi).toBits.toNat
      splitDecF i m env (pos + 1) VCert.split fun env' p => decVF as sr d s act fuel (l + 1) env' p
    else
      let jp := atomIdx as.length s act pos
      if !bitAtC s (pos + 1) then (.leaf jp.1 (if bitAtC s (pos + 2) then cenOf env.toList else .nat), jp.2)
      else if !bitAtC s (pos + 2) then (.q2 jp.1, jp.2)
      else
        let i := readBits s jp.2 (wOf d)
        let inc := bitAtC s (jp.2 + wOf d)
        let p := jp.2 + wOf d + 1
        match as[jp.1]? with
        | some a =>
          if Nat.blt i d then
            let X := env.getD i (toIC zeroK)
            let pt := if inc == a.upper then X.hi else X.lo
            let r := decVF as sr d s (some jp.1) fuel l (env.set! i ⟨pt, pt⟩) p
            (.mono jp.1 i inc r.1, r.2)
          else (.bad, p)
        | none => (.bad, p)

/-- The fused walk: decode and check in one pass (`checkV` node by node), leaves on the tapes `A`. -/
def walkVF [ExtTbl] (as : List GAtom) (A : Array AT) (sr d : Nat) (s : ByteArray) :
    Option Nat → Nat → Nat → Array Interval64 → Nat → Bool × Nat
  | _, 0, _, _, pos => (false, pos)
  | act, fuel + 1, l, env, pos =>
    if bitAtC s pos then
      let i := splitVarR sr d l env
      let X := env.getD i (toIC zeroK)
      let m := (midF X.lo X.hi).toBits.toNat
      splitStepF i m env (pos + 1) fun env' p => walkVF as A sr d s act fuel (l + 1) env' p
    else
      let jp := atomIdx as.length s act pos
      match as[jp.1]? with
      | some a =>
        if !bitAtC s (pos + 1) then
          (actOK act jp.1 && a.g (bitsOf (encP (A.getD jp.1 default)
            (if bitAtC s (pos + 2) then cenOf env.toList else .nat) env)), jp.2)
        else if !bitAtC s (pos + 2) then (actOK act jp.1 && q2P a (A.getD jp.1 default) env, jp.2)
        else
          let i := readBits s jp.2 (wOf d)
          let inc := bitAtC s (jp.2 + wOf d)
          let p := jp.2 + wOf d + 1
          if Nat.blt i d then
            if actOK act jp.1 && monoP a (A.getD jp.1 default) inc i env then
              let X := env.getD i (toIC zeroK)
              let pt := if inc == a.upper then X.hi else X.lo
              walkVF as A sr d s (some jp.1) fuel l (env.set! i ⟨pt, pt⟩) p
            else (false, p)
          else (false, p)
      | none => (false, jp.2)

/-- **The pure-Lean format-4 / 4c checker** (the signature of `checkGridV` plus the dimension `n` and the tapes
`A`): the subtree `hex` rooted at depth `l0` on the box `env` (`env.length = n`). Fuel: 4 bits per hex digit
plus 2 (every node reads at least one bit). -/
def checkGridVPureF [ExtTbl] (n : Nat) (as : List GAtom) (A : Array AT) (d l0 : Nat) (hex : String)
    (act : Option Nat) (env : List Interval64) (sr : Nat := 0) : Bool :=
  env.length == n && (walkVF as A sr d hex.toUTF8 act (4 * hex.utf8ByteSize + 2) l0 env.toArray 0).1

/-- One-shot pure-Lean check for format 4 (`sr = 0`) / 4c (`sr = 1`): build the atom tapes,
validate them with `validV`, and run `checkGridVPureF` in a single `native_decide`. -/
def checkGridVPure [ExtTbl] (n : Nat) (as : List GAtom) (d sr : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  let A := buildATs as n
  let ws := genWitsV as n A
  validV as n A ws && checkGridVPureF n as A d 0 hex none env sr

/-! ### The walk is decode-then-check -/

theorem walkVF_spec [ExtTbl] {as : List GAtom} {n : Nat} {A : Array AT} (hA : TapesOK as n A) (sr d : Nat)
    (s : ByteArray) :
    ∀ (fuel : Nat) (act : Option Nat) (l : Nat) (env : Array Interval64) (pos : Nat), env.size = n →
      (walkVF as A sr d s act fuel l env pos).1 = checkV as act (decVF as sr d s act fuel l env pos).1 env.toList ∧
      ((walkVF as A sr d s act fuel l env pos).1 = true →
        (walkVF as A sr d s act fuel l env pos).2 = (decVF as sr d s act fuel l env pos).2) := by
  intro fuel
  induction fuel with
  | zero => intro act l env pos _; simp [walkVF, decVF, checkV]
  | succ fuel ih =>
    intro act l env pos hs
    simp only [walkVF, decVF]
    cases h0 : bitAtC s pos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      generalize atomIdx as.length s act pos = jp
      obtain ⟨j, p⟩ := jp
      cases ha : as[j]? with
      | none =>
        cases h1 : bitAtC s (pos + 1) <;> cases h2 : bitAtC s (pos + 2) <;>
          simp [checkV, ha]
      | some a =>
        have hT := hA j a ha
        cases h1 : bitAtC s (pos + 1)
        · simp only [Bool.not_false, ↓reduceIte]
          refine ⟨?_, fun _ => trivial⟩
          simp only [checkV, ha, encP_eq hT.1 _ env hs]
        · cases h2 : bitAtC s (pos + 2)
          · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, fun _ => trivial⟩
            simp only [checkV, ha, q2P_eq hT.1 a rfl hT.2 env hs]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            generalize readBits s p (wOf d) = i
            generalize bitAtC s (p + wOf d) = inc
            cases hi : Nat.blt i d
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨by simp [checkV], fun h => absurd h (by simp)⟩
            · simp only [↓reduceIte]
              have hmo := monoP_eq hT.1 a rfl inc i env hs
              have hpt : monoPt a.upper inc env.toList i =
                  (if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo) := by
                simp [monoPt]
              have ihh := ih (some j) l (env.set! i ⟨(if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi
                  else (env.getD i (toIC zeroK)).lo), (if (inc == a.upper) = true then (env.getD i (toIC zeroK)).hi
                  else (env.getD i (toIC zeroK)).lo)⟩) (p + wOf d + 1) (by simp [hs])
              simp only [arr_set] at ihh
              cases hm : (actOK act j && monoP a (A.getD j default) inc i env)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨?_, fun h => absurd h (by simp)⟩
                rw [hmo] at hm
                simp only [checkV, ha, hpt]
                rw [← Bool.and_assoc, hm, Bool.false_and]
              · simp only [↓reduceIte]
                rw [hmo] at hm
                simp only [checkV, ha, hpt]
                rw [← Bool.and_assoc, hm, Bool.true_and]
                exact ihh
    · simp only [↓reduceIte]
      exact split_gen (checkV as act) VCert.split _ _ env (pos + 1) _ _
        (fun L R e => by simp only [checkV]) (fun env' p he => ih act (l + 1) env' p (he.trans hs))

/-- **What an accepted pure check gives**: with validated tapes, a tree that the specification's `checkV` accepts
on the box. -/
theorem checkGridVPureF_sound [ExtTbl] {as : List GAtom} {n : Nat} {A : Array AT} {ws : Array WV.TWit}
    (hV : validV as n A ws = true) {d l0 : Nat} {hex : String} {act : Option Nat} {env : List Interval64}
    {sr : Nat} (h : checkGridVPureF n as A d l0 hex act env sr = true) :
    ∃ t, checkV as act t env = true := by
  simp only [checkGridVPureF, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hn, h⟩ := h
  refine ⟨(decVF as sr d hex.toUTF8 act (4 * hex.utf8ByteSize + 2) l0 env.toArray 0).1, ?_⟩
  have := (walkVF_spec (tapesOK_of_valid hV) sr d hex.toUTF8 (4 * hex.utf8ByteSize + 2) act l0 env.toArray 0
    (by simp [hn])).1
  rw [h] at this
  simpa using this.symm

/-! ### Campaign leaves (`leafOKR` with the pure checker) -/

/-- `leafOKR` (RealFPGridNative/Campaign.lean) with the pure checker; the box has `n` variables. -/
def leafOKRP [ExtTbl] (n : Nat) (as : List GAtom) (A : Array AT) (d sr : Nat) (p : List KI × CLeaf) : Bool :=
  match p.2 with
  | .job l0 hex => checkGridVPureF n as A d l0 hex none (p.1.map toIC) sr
  | .opn => false

end RealFP.Grid.VPure
