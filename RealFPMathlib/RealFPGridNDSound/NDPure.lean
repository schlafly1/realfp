/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridNDSound.ND
import RealFPGridND.CheckPure
import RealFPGridXSound.XPure

/-! # Soundness of the pure-Lean ND campaign check

Copies of the D-dependent theorems of RealFPGridNDSound/ND.lean for the pure drivers
(RealFPGridND/CheckPure.lean): `rootChainOKN_eq`, `ndRange_trans`, `nd_sound`, `nd_sound_opens`,
`nd_sound_closed`, `ndLeafRange_trans`, `ndRange_of_leaves`, `nd_sound_sub`. The D-free results
(`ndCampaign`, `ndLinkOK`, ...) are those of `RealFP.Grid.ND`. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.ND RealFP.Grid.XP

set_option linter.concreteInstances false

namespace RealFP.Grid.XP.ND

theorem rootChainOKN_eq {P : XProb} {Ts : List XTab} (D : XPData P Ts) (r : Nat × List KI)
    (ps : List (List PTree)) : XP.ND.rootChainOKN D r ps = XP.rootChainOK D r ps := by
  rw [XP.ND.rootChainOKN, XP.rootChainOK, chainOpenN_eq]
  cases chainOpen splitOK kLower kUpper CLeaf.isOpen ps [r.2] <;> rfl


/-- Adjacent accepted ranges combine. -/
theorem ndRange_trans {P : XProb} {Ts : List XTab} (D : XPData P Ts) (rootsTxt blob : String)
    {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : XP.ND.ndRange D rootsTxt blob a b = true) (h2 : XP.ND.ndRange D rootsTxt blob b c = true) :
    XP.ND.ndRange D rootsTxt blob a c = true := by
  simp only [XP.ND.ndRange] at *
  rw [← range'_split hab hbc, List.all_append, h1, h2, Bool.and_self]


/-- **Soundness of the embedded-data check**: all roots accepted ⇒ every point of every root satisfies
`XHolds P Ts` or lies in an open box of `ndOpens`. -/
theorem nd_sound {P : XProb} {Ts : List XTab} (D : XPData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L)
    (hR : ∀ T ∈ Ts, RefCertO T) (rootsTxt blob : String) (n : Nat) (hn : (ndRoots P.d rootsTxt).length = n)
    (h : XP.ND.ndRange D rootsTxt blob 0 n = true) :
    ∀ r ∈ ndRoots P.d rootsTxt, ∀ xs, KMem r.2 xs → XHolds P Ts xs ∨ ∃ o ∈ ndOpens P Ts rootsTxt blob, KMem o xs := by
  intro r hr xs hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  simp only [XP.ND.ndRange, List.all_eq_true, List.mem_range'_1] at h
  have hi' := h i ⟨Nat.zero_le _, by omega⟩
  unfold ndChain at hi'
  rw [List.getElem?_eq_getElem hi] at hi'
  cases hg : (ndGroups blob)[i]? with
  | none => rw [hg] at hi'; simp at hi'
  | some g =>
    rw [hg] at hi'
    simp only [XP.ND.rootChainOKN_eq] at hi'
    rcases RealFP.Grid.XP.rootChainOK_sound D hT hR _ _ hi' xs hx with h1 | ⟨o, ho, hox⟩
    · exact Or.inl h1
    · refine Or.inr ⟨o, ?_, hox⟩
      simp only [ndOpens, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩
      unfold ndChain
      rw [List.getElem?_eq_getElem hi, hg]
      simp only [rootChainOpensN_eq]
      exact ho


/-- With `ndOpensOK`: the open boxes are those of the expected root list `expTxt`. -/
theorem nd_sound_opens {P : XProb} {Ts : List XTab} (D : XPData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (rootsTxt blob : String) (n : Nat)
    (expTxt : String) (ho : ndOpensOK P Ts rootsTxt blob n expTxt = true)
    (h : XP.ND.ndRange D rootsTxt blob 0 n = true) :
    ∀ r ∈ ndRoots P.d rootsTxt, ∀ xs, KMem r.2 xs →
      XHolds P Ts xs ∨ ∃ o ∈ (ndRoots P.d expTxt).map Prod.snd, KMem o xs := by
  simp only [ndOpensOK, Bool.and_eq_true, beq_iff_eq] at ho
  rw [← ho.2]
  exact XP.ND.nd_sound D hT hR rootsTxt blob n ho.1 h


/-- No open box (`ndClosedOK`): `XHolds` on every root. -/
theorem nd_sound_closed {P : XProb} {Ts : List XTab} (D : XPData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (rootsTxt blob : String) (n : Nat)
    (ho : ndClosedOK P Ts rootsTxt blob n = true) (h : XP.ND.ndRange D rootsTxt blob 0 n = true) :
    ∀ r ∈ ndRoots P.d rootsTxt, ∀ xs, KMem r.2 xs → XHolds P Ts xs := by
  simp only [ndClosedOK, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at ho
  intro r hr xs hx
  rcases XP.ND.nd_sound D hT hR rootsTxt blob n ho.1 h r hr xs hx with h1 | ⟨o, hmem, _⟩
  · exact h1
  · rw [ho.2] at hmem; simp at hmem


/-- Adjacent accepted leaf ranges of a root combine. -/
theorem ndLeafRange_trans {P : XProb} {Ts : List XTab} (D : XPData P Ts) (rootsTxt blob : String) (i : Nat)
    {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : XP.ND.ndLeafRange D rootsTxt blob i a b = true) (h2 : XP.ND.ndLeafRange D rootsTxt blob i b c = true) :
    XP.ND.ndLeafRange D rootsTxt blob i a c = true := by
  unfold XP.ND.ndLeafRange at *
  cases h : ndRootLeaves P Ts rootsTxt blob i with
  | none => simp only [h] at h1; simp at h1
  | some p =>
    obtain ⟨ls, os⟩ := p
    simp only [h] at h1 h2
    dsimp only
    have e : (ls.drop a).take (c - a) = (ls.drop a).take (b - a) ++ (ls.drop b).take (c - b) := by
      rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop]
      simp only [Nat.add_sub_cancel' hab]
    rw [e, List.all_append, h1, h2, Bool.and_self]


/-- **A big root from its leaf ranges**: all closed leaves accepted (by ranges) and the leaf count give
`XP.ND.ndRange` for that one root. -/
theorem ndRange_of_leaves {P : XProb} {Ts : List XTab} (D : XPData P Ts) (rootsTxt blob : String) (i n : Nat)
    (hc : ndLeafCount P Ts rootsTxt blob i n = true) (hl : XP.ND.ndLeafRange D rootsTxt blob i 0 n = true) :
    XP.ND.ndRange D rootsTxt blob i (i + 1) = true := by
  simp only [XP.ND.ndRange, Nat.add_sub_cancel_left, List.range'_one, List.all_cons, List.all_nil, Bool.and_true]
  unfold ndLeafCount ndRootLeaves at hc
  unfold XP.ND.ndLeafRange ndRootLeaves at hl
  cases h : ndChain P Ts (ndRoots P.d rootsTxt) (ndGroups blob) i with
  | none => simp only [h] at hc; simp at hc
  | some p =>
    obtain ⟨r, ps⟩ := p
    simp only [h] at hc hl
    dsimp only
    unfold XP.ND.rootChainOKN
    cases h2 : chainOpenN splitOK kLower kUpper CLeaf.isOpen ps [r.2] with
    | none => simp only [h2] at hc; simp at hc
    | some q =>
      obtain ⟨ls, os⟩ := q
      simp only [h2, beq_iff_eq, List.drop_zero, Nat.sub_zero] at hc hl
      dsimp only
      rw [← hc, List.take_length] at hl
      exact hl


/-- With `ndOpensSubOK`: every open box left is a box of the root list `expTxt`. -/
theorem nd_sound_sub {P : XProb} {Ts : List XTab} (D : XPData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (rootsTxt blob : String) (n : Nat)
    (expTxt : String) (ho : ndOpensSubOK P Ts rootsTxt blob n expTxt = true)
    (h : XP.ND.ndRange D rootsTxt blob 0 n = true) :
    ∀ r ∈ ndRoots P.d rootsTxt, ∀ xs, KMem r.2 xs →
      XHolds P Ts xs ∨ ∃ o ∈ (ndRoots P.d expTxt).map Prod.snd, KMem o xs := by
  simp only [ndOpensSubOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ho
  intro r hr xs hx
  rcases XP.ND.nd_sound D hT hR rootsTxt blob n ho.1 h r hr xs hx with h1 | ⟨o, hom, hox⟩
  · exact Or.inl h1
  · exact Or.inr ⟨o, ho.2 o hom, hox⟩


end RealFP.Grid.XP.ND
