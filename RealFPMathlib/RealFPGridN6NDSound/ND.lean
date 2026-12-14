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

end RealFP.Grid.ND
