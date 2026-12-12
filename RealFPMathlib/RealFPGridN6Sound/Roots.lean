import RealFPGridN6Sound.X
import RealFPGrid.Campaign
import RealFPGridN6.Roots

/-! # Soundness of format-5 campaigns (DRAFT, docs/N6-draft.md §6)

`campaign_soundX`: a chain of passes over a root list whose closed leaves all pass `leafOKX`
proves `XHolds` on every root (mode B); `proveCampaignX`: on the rational box0 (mode A, roots
`[box0]`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid

namespace RealFP.N6

set_option linter.concreteInstances false

theorem leafOKX_sound {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (p : List KI × CLeaf) (h : leafOKX D p = true) :
    ∀ xs, KMem p.1 xs → XHolds P Ts xs := by
  intro xs ⟨hw, hxs⟩
  obtain ⟨env, k⟩ := p
  cases k with
  | opn => simp [leafOKX] at h
  | job l0 hex =>
    simp only [leafOKX, checkGridXT_eq, checkGridX, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hok, -⟩, hc⟩ := h
    refine checkX_sound P Ts (fun T hTm => ⟨?_, hT T hTm⟩) _ env xs hw hxs hc
    have := hok T hTm
    simp only [XTab.ok, Bool.and_eq_true] at this
    exact this.1.1

/-- **Format-5 campaign over a root list** (mode B): `XHolds` on every root. -/
theorem campaign_soundX {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (passes : List (List PTree)) (roots : List (List KI))
    (ls : List (List KI × CLeaf)) (hc : campaignLeavesN passes roots = some ls)
    (hl : ls.all (leafOKX D) = true) :
    ∀ env ∈ roots, ∀ xs, KMem env xs → XHolds P Ts xs := by
  intro env henv xs hx
  refine chain_sound kiSys CLeaf.isOpen (XHolds P Ts) passes roots ls hc ?_ env henv xs hx
  intro p hp ys hy
  exact leafOKX_sound D hT p (List.all_eq_true.1 hl p hp) ys hy

/-- **Format-5 campaign on the rational box0** (mode A: pass 0 is the above tree). -/
theorem proveCampaignX {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (bs : List (ℚ × ℚ)) (passes : List (List PTree))
    (ls : List (List KI × CLeaf)) (hc : campaignLeaves passes (boxes bs) = some ls)
    (hl : ls.all (leafOKX D) = true) (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  campaign_soundX D hT passes [boxes bs] ls hc hl _ (List.mem_singleton_self _) xs
    ⟨boxes_wf bs, RealFP.boxes_mem hxs⟩

end RealFP.N6
