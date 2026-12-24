import RealFPGridN6TabGen.Assemble
import RealFPGridN6.Problem6
import RealFPGridXSound.Roots

/-! # DRAFT (wip-n6-tabcert): the formal certificate of the N=6 pair table

The table is math's `data/tab_d2.table` (format sha256 `9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa`).
Its header and L literal are in the generated module `RealFPGridN6TabGen.Data`, written by
`sphere-packing/n6/realfp/gen_tabcert.py` (which checks the sha256 first); the generated modules are gitignored.
`tab_d2` is the `XTab` to pass as the table list `[tab_d2]` to `XData.build`, `proveX` and
`proveCampaignX`; `tab_d2_hT` discharges their table hypothesis.

native_decide: only in the generated `RealFPGridN6TabGen.Rows*` (one `checkTabRows … = true` per
module) and `RealFPGridN6TabGen.Hdr` (`Th.ok = true`). This file and `Assemble` add none. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6

namespace RealFP.N6.TabCertD2

/-- The table's header is the N=6 header `hdr6` of `Problem6`. -/
theorem Th_eq : RealFPGridN6TabGen.Th = RealFP.N6.P6.hdr6 := rfl

/-- The N=6 pair table, with its witness atoms. -/
def tab_d2 : XTab :=
  { qs := RealFP.N6.PairTab.qs, hdr := RealFP.N6.P6.hdr6, L := RealFPGridN6TabGen.tabL,
    sha := "9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa" }

/-- **The table certificate**: header check and `TabCert`. -/
theorem tab_d2_cert : tab_d2.hdr.ok = true ∧ TabCert tab_d2.qs tab_d2.hdr tab_d2.L := by
  refine ⟨?_, ?_⟩
  · show RealFP.N6.P6.hdr6.ok = true
    rw [← Th_eq]; exact RealFPGridN6TabGen.Th_ok
  · show TabCert RealFP.N6.PairTab.qs RealFP.N6.P6.hdr6 RealFPGridN6TabGen.tabL
    rw [← Th_eq]; exact RealFPGridN6TabGen.cert

/-- The table hypothesis of `tabOK_sound` for the table list `[tab_d2]`. -/
theorem tab_d2_hTok : ∀ T ∈ [tab_d2], T.hdr.ok = true ∧ TabCert T.qs T.hdr T.L := by
  intro T hT
  simp only [List.mem_singleton] at hT
  subst hT
  exact tab_d2_cert

/-- The table hypothesis of `proveX`, `campaign_soundX`, `proveCampaignX` for `[tab_d2]`. -/
theorem tab_d2_hT : ∀ T ∈ [tab_d2], TabCert T.qs T.hdr T.L :=
  fun T hT => (tab_d2_hTok T hT).2

/-- `tab_d2` has no refinement (wip-n6-fine: the refinement hypothesis of `proveX` and the
campaign theorems). -/
theorem tab_d2_hR : ∀ T ∈ [tab_d2], RefCertO T := noRefs rfl

/-- `proveX` with the table hypothesis discharged. -/
theorem proveX_d2 {P : XProb} (D : XData P [tab_d2]) (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkGridXT D l0 hex ((boxes bs).map toIC) = true) (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) :
    XHolds P [tab_d2] xs :=
  proveX D tab_d2_hT tab_d2_hR bs l0 hex h xs hxs

/-- `proveCampaignX` with the table hypothesis discharged. -/
theorem proveCampaignX_d2 {P : XProb} (D : XData P [tab_d2]) (bs : List (ℚ × ℚ))
    (passes : List (List PTree)) (ls : List (List KI × CLeaf))
    (hc : campaignLeaves passes (boxes bs) = some ls) (hl : ls.all (leafOKX D) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P [tab_d2] xs :=
  proveCampaignX D tab_d2_hT tab_d2_hR bs passes ls hc hl xs hxs

end RealFP.N6.TabCertD2
