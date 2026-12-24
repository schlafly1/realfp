/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridN6TabGenPure.Assemble
import RealFPGridN6.Problem6
import RealFPGridXSound.Roots
import RealFPGridXSound.XPure

/-! # The N=6 pair table certified by the pure-Lean table check (opt-in; choices (2) and (3))

The pure counterpart of `RealFPGridN6TabCert.lean`. The table literal and its certificate are in the generated,
gitignored modules `RealFPGridN6TabGenPure.*`, written by `sphere-packing/n6/realfp/gen_tabcert.py --pure` (which checks the
table's sha256 first). Its rows are checked by `checkTabRowsP` (RealFPGridX/VPureTab.lean) with the tapes
validated by `A_valid` (`validV`), and assembled by `rowsOK_of_checkP`; no module here imports a C grid
checker.

`tab_d2_pure` has the same witness atoms and header as `tab_d2` (`tab_d2_pure_qs`, `tab_d2_pure_hdr`, by `rfl`),
so lean-n6's `global_rows` / `a5_near` accept it directly. Not a default target; nothing in realfp imports it.

native_decide: only in the generated `RealFPGridN6TabGenPure.Witness` (`A_valid`), `Rows*` and `Hdr`. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6

namespace RealFP.N6.TabCertD2Pure

/-- The table's header is the N=6 header `hdr6` of `Problem6`. -/
theorem Th_eq : RealFPGridN6TabGenPure.Th = RealFP.N6.P6.hdr6 := rfl

/-- The N=6 pair table, with its witness atoms (the `--pure` modules' literal). -/
def tab_d2_pure : XTab :=
  { qs := RealFP.N6.PairTab.qs, hdr := RealFP.N6.P6.hdr6, L := RealFPGridN6TabGenPure.tabL,
    sha := "9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa" }

theorem tab_d2_pure_qs : tab_d2_pure.qs = RealFP.N6.PairTab.qs := rfl
theorem tab_d2_pure_hdr : tab_d2_pure.hdr = RealFP.N6.P6.hdr6 := rfl

/-- **The table certificate** (pure table check): header check and `TabCert`. -/
theorem tab_d2_cert : tab_d2_pure.hdr.ok = true ∧ TabCert tab_d2_pure.qs tab_d2_pure.hdr tab_d2_pure.L := by
  refine ⟨?_, ?_⟩
  · show RealFP.N6.P6.hdr6.ok = true
    rw [← Th_eq]; exact RealFPGridN6TabGenPure.Th_ok
  · show TabCert RealFP.N6.PairTab.qs RealFP.N6.P6.hdr6 RealFPGridN6TabGenPure.tabL
    rw [← Th_eq]; exact RealFPGridN6TabGenPure.cert

theorem tab_d2_hTok : ∀ T ∈ [tab_d2_pure], T.hdr.ok = true ∧ TabCert T.qs T.hdr T.L := by
  intro T hT
  simp only [List.mem_singleton] at hT
  subst hT
  exact tab_d2_cert

/-- The table hypothesis of `proveXPure`, the campaign and ND theorems for `[tab_d2_pure]`. -/
theorem tab_d2_hT : ∀ T ∈ [tab_d2_pure], TabCert T.qs T.hdr T.L :=
  fun T hT => (tab_d2_hTok T hT).2

/-- `tab_d2_pure` has no refinement. -/
theorem tab_d2_hR : ∀ T ∈ [tab_d2_pure], RefCertO T := noRefs rfl

/-- `proveXPure` with the table hypothesis discharged. -/
theorem proveXPure_d2 {P : XProb} (D : XP.XPData P [tab_d2_pure]) (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : XP.checkGridXPureF D l0 hex ((boxes bs).map toIC) = true) (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) :
    XHolds P [tab_d2_pure] xs :=
  XP.proveXPure D tab_d2_hT tab_d2_hR bs l0 hex h xs hxs

/-- The pure `proveCampaignX` with the table hypothesis discharged. -/
theorem proveCampaignXP_d2 {P : XProb} (D : XP.XPData P [tab_d2_pure]) (bs : List (ℚ × ℚ))
    (passes : List (List PTree)) (ls : List (List KI × CLeaf))
    (hc : campaignLeaves passes (boxes bs) = some ls) (hl : ls.all (XP.leafOKXP D) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P [tab_d2_pure] xs :=
  XP.proveCampaignX D tab_d2_hT tab_d2_hR bs passes ls hc hl xs hxs

end RealFP.N6.TabCertD2Pure
