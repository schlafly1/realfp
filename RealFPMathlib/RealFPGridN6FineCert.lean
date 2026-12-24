import RealFPGridN6TabCert
import RealFPGridN6FineGen.Assemble

/-! # DRAFT (wip-n6-fine): the N=6 pair table with its refinement (fine leaf)

The refinement is math's `data/fine/tab_fine_v2.refine` (body sha256
`42be4b53b893f8972d5a7f0525b7605d9541e3ed7f674f8b435fca7c4a11a491`, base = `tab_d2`, sub 4, fine axes 4800).
Its literal is in the generated module `RealFPGridN6FineGen.Data`, written by `sphere-packing/n6/realfp/gen_finecert.py`
(which checks the sha256 first); the generated modules are gitignored. `tab_d2f` is the `XTab` to pass as the
table list `[tab_d2f]` to `XData.build`, `proveX`, `proveCampaignX` and the shard / stage theorems;
`tab_d2f_hT` and `tab_d2f_hR` discharge their table hypotheses.

native_decide: only in the generated `RealFPGridN6FineGen.Recs*` (one `checkRefRecs … = true` per module)
and `RealFPGridN6FineGen.Hdr` (the fine header check), and (from `tab_d2_cert`) in
`RealFPGridN6TabGen.Rows*` / `Hdr`. This file and `Assemble` add none. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6 RealFP.N6.TabCertD2

namespace RealFP.N6.FineCertD2

/-- The N=6 pair table with the refinement attached. -/
def tab_d2f : XTab := { tab_d2 with ref := some RealFPGridN6FineGen.Rf }

/-- The refinement certificate, for `tab_d2`'s witness atoms and header. -/
theorem fine_cert : RefCert tab_d2.qs tab_d2.hdr RealFPGridN6FineGen.Rf := RealFPGridN6FineGen.cert

theorem tab_d2f_hTok : ∀ T ∈ [tab_d2f], T.hdr.ok = true ∧ TabCert T.qs T.hdr T.L := by
  intro T hT
  simp only [List.mem_singleton] at hT
  subst hT
  exact tab_d2_cert

/-- The table hypothesis for `[tab_d2f]` (the same table data as `tab_d2`). -/
theorem tab_d2f_hT : ∀ T ∈ [tab_d2f], TabCert T.qs T.hdr T.L :=
  fun T hT => (tab_d2f_hTok T hT).2

/-- The refinement hypothesis for `[tab_d2f]`. -/
theorem tab_d2f_hR : ∀ T ∈ [tab_d2f], RefCertO T := by
  intro T hT
  simp only [List.mem_singleton] at hT
  subst hT
  intro Rf h
  have h' : RealFPGridN6FineGen.Rf = Rf := Option.some.inj h
  subst h'
  exact fine_cert

/-- `proveX` for `[tab_d2f]` (trees may use fine leaves). -/
theorem proveX_d2f {P : XProb} (D : XData P [tab_d2f]) (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkGridXT D l0 hex ((boxes bs).map toIC) = true) (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) :
    XHolds P [tab_d2f] xs :=
  proveX D tab_d2f_hT tab_d2f_hR bs l0 hex h xs hxs

/-- `proveCampaignX` for `[tab_d2f]`. -/
theorem proveCampaignX_d2f {P : XProb} (D : XData P [tab_d2f]) (bs : List (ℚ × ℚ))
    (passes : List (List PTree)) (ls : List (List KI × CLeaf))
    (hc : campaignLeaves passes (boxes bs) = some ls) (hl : ls.all (leafOKX D) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P [tab_d2f] xs :=
  proveCampaignX D tab_d2f_hT tab_d2f_hR bs passes ls hc hl xs hxs

/-- The fine leaf proves what a tab leaf proves: `XHolds P [tab_d2f]` and `XHolds P [tab_d2]` are
the same statement (`TabAtomHolds` uses only the table's witness atoms and header). -/
theorem xHolds_d2f_iff (P : XProb) (xs : List ℝ) : XHolds P [tab_d2f] xs ↔ XHolds P [tab_d2] xs := by
  have key : ∀ (ta : TabAtom) (T T' T0 : XTab), [T'][ta.tab]? = some T → [T0][ta.tab]? = some T0 := by
    intro ta T T' T0 h
    simp only [List.getElem?_singleton] at h ⊢
    split at h
    · rename_i h0; rw [if_pos h0]
    · cases h
  have val : ∀ (ta : TabAtom) (T T' : XTab), [T'][ta.tab]? = some T → T = T' := by
    intro ta T T' h
    simp only [List.getElem?_singleton] at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  have hold : ∀ ta : TabAtom, TabAtomHolds ta tab_d2f xs ↔ TabAtomHolds ta tab_d2 xs := fun ta => Iff.rfl
  constructor
  · rintro (h | ⟨ta, hta, T, hT, hh⟩ | h)
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨ta, hta, tab_d2, key ta T tab_d2f tab_d2 hT, ?_⟩)
      rw [val ta T tab_d2f hT] at hh
      exact (hold ta).1 hh
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨ta, hta, T, hT, hh⟩ | h)
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨ta, hta, tab_d2f, key ta T tab_d2 tab_d2f hT, ?_⟩)
      rw [val ta T tab_d2 hT] at hh
      exact (hold ta).2 hh
    · exact Or.inr (Or.inr h)

end RealFP.N6.FineCertD2
