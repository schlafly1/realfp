import RealFPGridN6Sound.Shards
import RealFPGridN6ND.Check

/-! # Campaign data as `native_decide` theorems: soundness (DRAFT, wip-n6-ndpilot)

Generic (any format-5 problem `P`, tables `Ts`). `RealFPGridN6ND/Check.lean` evaluates, on embedded chunk
data, copies of `chainOpen` / `rootChainOK` / `rootChainOpens` in the precompiled library; here they are
shown equal to the originals, and an accepted `ndRange` (all roots) gives, through
`RealFP.N6.rootChainOK_sound`, every point of every root: `XHolds P Ts` or in an open box of `ndOpens`.
`nd_sound_opens`: with `ndOpensOK` the open boxes are those of an expected root list (empty: no open box).
Standard axioms only. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.N6

set_option linter.concreteInstances false

namespace RealFP.Grid.ND

theorem chainOpenN_eq {ι μ L B : Type} (ok : ι → μ → Bool) (lower upper : B → ι → μ → B) (isOpen : L → Bool) :
    ∀ (passes : List (List (CTree ι μ L))) (roots : List B),
      chainOpenN ok lower upper isOpen passes roots = chainOpen ok lower upper isOpen passes roots
  | [], _ => rfl
  | ts :: rest, roots => by
    simp only [chainOpenN, chainOpen, chainOpenN_eq ok lower upper isOpen rest]
    cases leavesAll ok lower upper roots ts with
    | none => rfl
    | some lv =>
      dsimp only
      cases chainOpen ok lower upper isOpen rest ((lv.filter (fun p => isOpen p.2)).map (·.1)) <;> rfl

theorem rootChainOKN_eq {P : XProb} {Ts : List XTab} (D : XData P Ts) (r : Nat × List KI)
    (ps : List (List PTree)) : rootChainOKN D r ps = rootChainOK D r ps := by
  rw [rootChainOKN, rootChainOK, chainOpenN_eq]
  cases chainOpen splitOK kLower kUpper CLeaf.isOpen ps [r.2] <;> rfl

theorem rootChainOpensN_eq (r : Nat × List KI) (ps : List (List PTree)) :
    rootChainOpensN r ps = rootChainOpens r ps := by
  rw [rootChainOpensN, rootChainOpens, chainOpenN_eq]
  cases chainOpen splitOK kLower kUpper CLeaf.isOpen ps [r.2] <;> rfl

theorem range'_split {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    List.range' a (b - a) ++ List.range' b (c - b) = List.range' a (c - a) := by
  have h := List.range'_append (s := a) (m := b - a) (n := c - b) (step := 1)
  rw [show a + 1 * (b - a) = b by omega, show b - a + (c - b) = c - a by omega] at h
  exact h

/-- Adjacent accepted ranges combine. -/
theorem ndRange_trans {P : XProb} {Ts : List XTab} (D : XData P Ts) (rootsTxt blob : String)
    {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ndRange D rootsTxt blob a b = true) (h2 : ndRange D rootsTxt blob b c = true) :
    ndRange D rootsTxt blob a c = true := by
  simp only [ndRange] at *
  rw [← range'_split hab hbc, List.all_append, h1, h2, Bool.and_self]

/-- **Soundness of the embedded-data check**: all roots accepted ⇒ every point of every root satisfies
`XHolds P Ts` or lies in an open box of `ndOpens`. -/
theorem nd_sound {P : XProb} {Ts : List XTab} (D : XData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L)
    (hR : ∀ T ∈ Ts, RefCertO T) (rootsTxt blob : String) (n : Nat) (hn : (ndRoots P.d rootsTxt).length = n)
    (h : ndRange D rootsTxt blob 0 n = true) :
    ∀ r ∈ ndRoots P.d rootsTxt, ∀ xs, KMem r.2 xs → XHolds P Ts xs ∨ ∃ o ∈ ndOpens P Ts rootsTxt blob, KMem o xs := by
  intro r hr xs hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  simp only [ndRange, List.all_eq_true, List.mem_range'_1] at h
  have hi' := h i ⟨Nat.zero_le _, by omega⟩
  unfold ndChain at hi'
  rw [List.getElem?_eq_getElem hi] at hi'
  cases hg : (ndGroups blob)[i]? with
  | none => rw [hg] at hi'; simp at hi'
  | some g =>
    rw [hg] at hi'
    simp only [rootChainOKN_eq] at hi'
    rcases RealFP.N6.rootChainOK_sound D hT hR _ _ hi' xs hx with h1 | ⟨o, ho, hox⟩
    · exact Or.inl h1
    · refine Or.inr ⟨o, ?_, hox⟩
      simp only [ndOpens, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩
      unfold ndChain
      rw [List.getElem?_eq_getElem hi, hg]
      simp only [rootChainOpensN_eq]
      exact ho

/-- With `ndOpensOK`: the open boxes are those of the expected root list `expTxt`. -/
theorem nd_sound_opens {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (rootsTxt blob : String) (n : Nat)
    (expTxt : String) (ho : ndOpensOK P Ts rootsTxt blob n expTxt = true)
    (h : ndRange D rootsTxt blob 0 n = true) :
    ∀ r ∈ ndRoots P.d rootsTxt, ∀ xs, KMem r.2 xs →
      XHolds P Ts xs ∨ ∃ o ∈ (ndRoots P.d expTxt).map Prod.snd, KMem o xs := by
  simp only [ndOpensOK, Bool.and_eq_true, beq_iff_eq] at ho
  rw [← ho.2]
  exact nd_sound D hT hR rootsTxt blob n ho.1 h

/-- No open box (`ndClosedOK`): `XHolds` on every root. -/
theorem nd_sound_closed {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (rootsTxt blob : String) (n : Nat)
    (ho : ndClosedOK P Ts rootsTxt blob n = true) (h : ndRange D rootsTxt blob 0 n = true) :
    ∀ r ∈ ndRoots P.d rootsTxt, ∀ xs, KMem r.2 xs → XHolds P Ts xs := by
  simp only [ndClosedOK, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at ho
  intro r hr xs hx
  rcases nd_sound D hT hR rootsTxt blob n ho.1 h r hr xs hx with h1 | ⟨o, hmem, _⟩
  · exact h1
  · rw [ho.2] at hmem; simp at hmem

/-! ### wip-n6-ndfull: leaf ranges, open boxes inside a list, the campaign composition -/

/-- Adjacent accepted leaf ranges of a root combine. -/
theorem ndLeafRange_trans {P : XProb} {Ts : List XTab} (D : XData P Ts) (rootsTxt blob : String) (i : Nat)
    {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ndLeafRange D rootsTxt blob i a b = true) (h2 : ndLeafRange D rootsTxt blob i b c = true) :
    ndLeafRange D rootsTxt blob i a c = true := by
  unfold ndLeafRange at *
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
`ndRange` for that one root. -/
theorem ndRange_of_leaves {P : XProb} {Ts : List XTab} (D : XData P Ts) (rootsTxt blob : String) (i n : Nat)
    (hc : ndLeafCount P Ts rootsTxt blob i n = true) (hl : ndLeafRange D rootsTxt blob i 0 n = true) :
    ndRange D rootsTxt blob i (i + 1) = true := by
  simp only [ndRange, Nat.add_sub_cancel_left, List.range'_one, List.all_cons, List.all_nil, Bool.and_true]
  unfold ndLeafCount ndRootLeaves at hc
  unfold ndLeafRange ndRootLeaves at hl
  cases h : ndChain P Ts (ndRoots P.d rootsTxt) (ndGroups blob) i with
  | none => simp only [h] at hc; simp at hc
  | some p =>
    obtain ⟨r, ps⟩ := p
    simp only [h] at hc hl
    dsimp only
    unfold rootChainOKN
    cases h2 : chainOpenN splitOK kLower kUpper CLeaf.isOpen ps [r.2] with
    | none => simp only [h2] at hc; simp at hc
    | some q =>
      obtain ⟨ls, os⟩ := q
      simp only [h2, beq_iff_eq, List.drop_zero, Nat.sub_zero] at hc hl
      dsimp only
      rw [← hc, List.take_length] at hl
      exact hl

/-- With `ndOpensSubOK`: every open box left is a box of the root list `expTxt`. -/
theorem nd_sound_sub {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (rootsTxt blob : String) (n : Nat)
    (expTxt : String) (ho : ndOpensSubOK P Ts rootsTxt blob n expTxt = true)
    (h : ndRange D rootsTxt blob 0 n = true) :
    ∀ r ∈ ndRoots P.d rootsTxt, ∀ xs, KMem r.2 xs →
      XHolds P Ts xs ∨ ∃ o ∈ (ndRoots P.d expTxt).map Prod.snd, KMem o xs := by
  simp only [ndOpensSubOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ho
  intro r hr xs hx
  rcases nd_sound D hT hR rootsTxt blob n ho.1 h r hr xs hx with h1 | ⟨o, hom, hox⟩
  · exact Or.inl h1
  · exact Or.inr ⟨o, ho.2 o hom, hox⟩

/-- A predicate on every element of a literal list (built with nested `⟨_, _⟩`). -/
def AllP (p : String → Prop) : List String → Prop
  | [] => True
  | s :: ss => p s ∧ AllP p ss

theorem AllP.mem {p : String → Prop} : ∀ {l : List String}, AllP p l → ∀ s ∈ l, p s
  | [], _, s, hs => by simp at hs
  | x :: xs, h, s, hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h.1
    · exact AllP.mem h.2 s hs

/-- **The campaign composition** (stage 0 on `box` → bulk shards → last stage): stage 0 leaves exactly the
root list `rootsAll`, which the bulk shards cover; the bulk shards leave only boxes of `stage2`, which the
last stage's shards cover and close. Then `Q` holds on `box`. -/
theorem ndCampaign {P1 P2 : XProb} {Ts1 Ts2 : List XTab} (Q : List ℝ → Prop)
    (h1 : ∀ xs, XHolds P1 Ts1 xs → Q xs) (h2 : ∀ xs, XHolds P2 Ts2 xs → Q xs)
    (d : Nat) (box : List KI) (txt0 rootsAll stage2 : String) (bulk fine : List String)
    (hlink : ndLinkOK d box txt0 rootsAll stage2 bulk fine = true)
    (h0 : ∀ r ∈ ndRoots d txt0, ∀ xs, KMem r.2 xs →
      XHolds P1 Ts1 xs ∨ ∃ o ∈ (ndRoots d rootsAll).map Prod.snd, KMem o xs)
    (hb : ∀ s ∈ bulk, ∀ r ∈ ndRoots d s, ∀ xs, KMem r.2 xs →
      XHolds P1 Ts1 xs ∨ ∃ o ∈ (ndRoots d stage2).map Prod.snd, KMem o xs)
    (hf : ∀ s ∈ fine, ∀ r ∈ ndRoots d s, ∀ xs, KMem r.2 xs → XHolds P2 Ts2 xs) :
    ∀ xs, KMem box xs → Q xs := by
  simp only [ndLinkOK, Bool.and_eq_true, beq_iff_eq] at hlink
  obtain ⟨⟨hbox, hall⟩, hst⟩ := hlink
  intro xs hx
  have hb0 : box ∈ (ndRoots d txt0).map Prod.snd := by rw [hbox]; exact List.mem_singleton_self _
  obtain ⟨r0, hr0, hr0e⟩ := List.mem_map.1 hb0
  rcases h0 r0 hr0 xs (hr0e ▸ hx) with hq | ⟨o, ho, hox⟩
  · exact h1 xs hq
  · obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 ho
    rw [hall, List.mem_flatMap] at hr1
    obtain ⟨s, hs, hr1s⟩ := hr1
    rcases hb s hs r1 hr1s xs hox with hq | ⟨o2, ho2, hox2⟩
    · exact h1 xs hq
    · obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 ho2
      rw [hst, List.mem_flatMap] at hr2
      obtain ⟨s2, hs2, hr2s⟩ := hr2
      exact h2 xs (hf s2 hs2 r2 hr2s xs hox2)

end RealFP.Grid.ND
