/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridN6TabCertPure
import RealFPGridN6FineGenPure.Assemble

/-! # The N=6 pair table with its refinement, certified by the pure-Lean check (opt-in; choices (2) and (3))

The pure counterpart of `RealFPGridN6FineCert.lean`. The refinement literal and certificate are in the generated,
gitignored modules `RealFPGridN6FineGenPure.*` (`sphere-packing/n6/realfp/gen_finecert.py --pure`, which checks the sha256 first),
checked by `checkRefRecsP` with validated tapes and assembled by `refRecsOK_of_checkP`. No module here imports a C
grid checker. Not a default target.

native_decide: only in the generated `RealFPGridN6FineGenPure.Witness`, `Recs*`, `Hdr`, and (from
`tab_d2_cert`) `RealFPGridN6TabGenPure.Witness`, `Rows*`, `Hdr`. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6 RealFP.N6.TabCertD2Pure

namespace RealFP.N6.FineCertD2Pure

/-- The N=6 pair table (pure literal) with the refinement attached. -/
def tab_d2f_pure : XTab := { tab_d2_pure with ref := some RealFPGridN6FineGenPure.Rf }

/-- The refinement certificate, for `tab_d2_pure`'s witness atoms and header. -/
theorem fine_cert : RefCert tab_d2_pure.qs tab_d2_pure.hdr RealFPGridN6FineGenPure.Rf := RealFPGridN6FineGenPure.cert

theorem tab_d2f_hTok : ∀ T ∈ [tab_d2f_pure], T.hdr.ok = true ∧ TabCert T.qs T.hdr T.L := by
  intro T hT
  simp only [List.mem_singleton] at hT
  subst hT
  exact tab_d2_cert

/-- The table hypothesis for `[tab_d2f_pure]`. -/
theorem tab_d2f_hT : ∀ T ∈ [tab_d2f_pure], TabCert T.qs T.hdr T.L :=
  fun T hT => (tab_d2f_hTok T hT).2

/-- The refinement hypothesis for `[tab_d2f_pure]`. -/
theorem tab_d2f_hR : ∀ T ∈ [tab_d2f_pure], RefCertO T := by
  intro T hT
  simp only [List.mem_singleton] at hT
  subst hT
  intro Rf h
  have h' : RealFPGridN6FineGenPure.Rf = Rf := Option.some.inj h
  subst h'
  exact fine_cert

/-- `proveXPure` for `[tab_d2f_pure]` (trees may use fine leaves). -/
theorem proveXPure_d2f {P : XProb} (D : XP.XPData P [tab_d2f_pure]) (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : XP.checkGridXPureF D l0 hex ((boxes bs).map toIC) = true) (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) :
    XHolds P [tab_d2f_pure] xs :=
  XP.proveXPure D tab_d2f_hT tab_d2f_hR bs l0 hex h xs hxs

/-- The fine leaf proves what a tab leaf proves: `XHolds P [tab_d2f_pure]` and `XHolds P [tab_d2_pure]` are the
same statement. -/
theorem xHolds_d2f_iff (P : XProb) (xs : List ℝ) : XHolds P [tab_d2f_pure] xs ↔ XHolds P [tab_d2_pure] xs := by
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
  have hold : ∀ ta : TabAtom, TabAtomHolds ta tab_d2f_pure xs ↔ TabAtomHolds ta tab_d2_pure xs := fun ta => Iff.rfl
  constructor
  · rintro (h | ⟨ta, hta, T, hT, hh⟩ | h)
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨ta, hta, tab_d2_pure, key ta T tab_d2f_pure tab_d2_pure hT, ?_⟩)
      rw [val ta T tab_d2f_pure hT] at hh
      exact (hold ta).1 hh
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨ta, hta, T, hT, hh⟩ | h)
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨ta, hta, tab_d2f_pure, key ta T tab_d2_pure tab_d2f_pure hT, ?_⟩)
      rw [val ta T tab_d2_pure hT] at hh
      exact (hold ta).2 hh
    · exact Or.inr (Or.inr h)

end RealFP.N6.FineCertD2Pure
