import RealFPGridXSound.X
import RealFPGrid.Campaign
import RealFPGridX.Roots

/-! # Soundness of format-5 campaigns (docs/CertificateFormats.md §2.9.7)

`campaign_soundX`: a chain of passes over a root list whose closed leaves all pass `leafOKX`
proves `XHolds` on every root (mode B); `proveCampaignX`: on the rational box0 (mode A, roots
`[box0]`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid

namespace RealFP.Grid

set_option linter.concreteInstances false

theorem leafOKX_sound {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (p : List KI × CLeaf) (h : leafOKX D p = true) :
    ∀ xs, KMem p.1 xs → XHolds P Ts xs := by
  intro xs ⟨hw, hxs⟩
  obtain ⟨env, k⟩ := p
  cases k with
  | opn => simp [leafOKX] at h
  | job l0 hex =>
    simp only [leafOKX, checkGridXT_eq, checkGridX, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hok, -⟩, -⟩, hc⟩ := h
    refine checkX_sound P Ts (fun T hTm => ⟨?_, hT T hTm⟩) hR _ env xs hw hxs hc
    have := hok T hTm
    exact XTab.ok_hdr this

/-- **Format-5 campaign over a root list** (mode B): `XHolds` on every root. -/
theorem campaign_soundX {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (passes : List (List PTree)) (roots : List (List KI))
    (ls : List (List KI × CLeaf)) (hc : campaignLeavesN passes roots = some ls)
    (hl : ls.all (leafOKX D) = true) :
    ∀ env ∈ roots, ∀ xs, KMem env xs → XHolds P Ts xs := by
  intro env henv xs hx
  refine chain_sound kiSys CLeaf.isOpen (XHolds P Ts) passes roots ls hc ?_ env henv xs hx
  intro p hp ys hy
  exact leafOKX_sound D hT hR p (List.all_eq_true.1 hl p hp) ys hy

/-- **Format-5 campaign on the rational box0** (mode A: pass 0 is the above tree). -/
theorem proveCampaignX {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (bs : List (ℚ × ℚ)) (passes : List (List PTree))
    (ls : List (List KI × CLeaf)) (hc : campaignLeaves passes (boxes bs) = some ls)
    (hl : ls.all (leafOKX D) = true) (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  campaign_soundX D hT hR passes [boxes bs] ls hc hl _ (List.mem_singleton_self _) xs
    ⟨boxes_wf bs, RealFP.boxes_mem hxs⟩

/-! ### [D4] Per-root depths -/

/-- `leavesD` is `CTree.leaves` with depths added. -/
theorem leavesD_map (t : PTree) : ∀ (l : Nat) (env : List KI),
    (leavesD t l env).map (·.map fun p => (p.2.1, p.2.2)) = t.leaves splitOK kLower kUpper env := by
  induction t with
  | leaf k => intro l env; rfl
  | split i m a b iha ihb =>
    intro l env
    simp only [leavesD, CTree.leaves]
    split
    · rw [← iha (l + 1), ← ihb (l + 1)]
      cases leavesD a (l + 1) (kLower env i m) <;> cases leavesD b (l + 1) (kUpper env i m) <;> simp
    · rfl

/-- The boxes of `openRootsD` are `openRoots`. -/
theorem openRootsD_boxes (t : PTree) (l0 : Nat) (env0 : List KI) :
    (openRootsD t l0 env0).map (·.map Prod.snd) = openRoots t env0 := by
  unfold openRootsD openRoots
  rw [← leavesD_map t l0 env0]
  cases leavesD t l0 env0 with
  | none => rfl
  | some lv =>
    simp only [Option.map_some]
    congr 1
    induction lv with
    | nil => rfl
    | cons p lv ih =>
      by_cases hp : p.2.2.isOpen = true
      · simp [hp, ih]
      · simp [hp, ih]

/-- **[D4] Campaign over depth-annotated roots**: `XHolds` on every root. -/
theorem campaign_soundXD {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (passes : List (List PTree)) (roots : List (Nat × List KI))
    (ls : List (List KI × CLeaf)) (hc : campaignLeavesD passes roots = some ls)
    (hl : ls.all (leafOKX D) = true) :
    ∀ r ∈ roots, ∀ xs, KMem r.2 xs → XHolds P Ts xs := by
  intro r hr xs hx
  exact campaign_soundX D hT hR passes (roots.map Prod.snd) ls hc hl r.2 (List.mem_map_of_mem hr) xs hx

end RealFP.Grid
