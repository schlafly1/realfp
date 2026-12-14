import RealFPGridN6Sound.Stages
import RealFPGridN6.Problem6

/-! # N=6 stages: a wider collar weakens the claim (docs/stages.md)

The N=6 problem `n6Prob g` with a smaller collar constant (a wider collar, e.g. 2.5° instead of
2°: `cos` decreases) has a weaker claim: same plain and tab atoms, and each family atom
`cos(dist_k) ≥ c` with a smaller `c`. So a stage with `collar = c1` followed by a stage with
`collar = c2 ≤ c1` composes to the claim of `n6Prob { g with collar := c2 }`
(`n6_twoStages`). The auto flag does not enter the claim. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6

namespace RealFP.N6.P6

set_option linter.concreteInstances false

/-- A smaller collar constant gives a weaker collar family. -/
theorem collarFam_weaker (g : Goals) (c2 : ℚ) (h : c2 ≤ g.collar) :
    FamWeaker (collarFam g) (collarFam { g with collar := c2 }) := by
  refine ⟨rfl, ?_⟩
  intro a' ha'
  simp only [collarFam, List.mem_map, List.mem_range] at ha'
  obtain ⟨k, hk, rfl⟩ := ha'
  refine ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, fun xs ha => ?_⟩
  exact GAtom.Holds_weaken _ c2 (by exact h) ha

/-- **The N=6 claim weakens with the collar**: `XHolds` for collar `g.collar` (any auto flag)
implies `XHolds` for any collar `c2 ≤ g.collar` (any auto flag), with the same tables. -/
theorem n6_claim_weaken (g : Goals) (c2 : ℚ) (h : c2 ≤ g.collar) (a1 a2 : Bool) (Ts : List XTab)
    {xs : List ℝ} : XHolds (n6Prob g a1) Ts xs → XHolds (n6Prob { g with collar := c2 } a2) Ts xs :=
  XHolds_weaken_fams (P := n6Prob g a1) (P' := n6Prob { g with collar := c2 } a2) rfl rfl (by
    intro F hF
    change F ∈ [collarFam g] at hF
    rw [List.mem_singleton] at hF
    subst hF
    exact ⟨_, List.mem_singleton_self _, collarFam_weaker g c2 h⟩)

/-- **N=6 in two stages** (template for the campaign): stage 1 with collar `g.collar` on roots
containing box0 leaves `opens1`, each a root of stage 2 with collar `c2 ≤ g.collar`, which closes
everything; then the collar-`c2` claim holds on all of box0. -/
theorem n6_twoStages {g : Goals} {c2 : ℚ} (hc : c2 ≤ g.collar) {a1 a2 : Bool} {Ts : List XTab}
    (D1 : XData (n6Prob g a1) Ts) (D2 : XData (n6Prob { g with collar := c2 } a2) Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (passes1 : List (List PTree)) (roots1 : List (Nat × List KI)) (ls1 : List (List KI × CLeaf))
    (opens1 : List (List KI)) (hc1 : campaignOpenD passes1 roots1 = some (ls1, opens1))
    (hl1 : ls1.all (leafOKX D1) = true)
    (passes2 : List (List PTree)) (roots2 : List (Nat × List KI)) (ls2 : List (List KI × CLeaf))
    (hc2 : campaignOpenD passes2 roots2 = some (ls2, [])) (hl2 : ls2.all (leafOKX D2) = true)
    (hlink : opens1.all (fun o => (roots2.map Prod.snd).contains o) = true)
    (bs : List (ℚ × ℚ)) (h0 : boxes bs ∈ roots1.map Prod.snd)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds (n6Prob { g with collar := c2 } a2) Ts xs :=
  proveTwoStagesX D1 D2 hT hR hT hR _ (fun _ h => n6_claim_weaken g c2 hc a1 a2 Ts h) (fun _ h => h)
    passes1 roots1 ls1 opens1 hc1 hl1 passes2 roots2 ls2 hc2 hl2 hlink bs h0 xs hxs

end RealFP.N6.P6
