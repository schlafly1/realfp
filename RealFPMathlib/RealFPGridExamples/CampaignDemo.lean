import RealFPGridExamples.Campaign.Main
import RealFPGridExamples.CampaignW.Main

/-! A campaign certificate end to end (`docs/Campaign.md`): the goal below was exported with
`interval_grid (export := "rosen.problem") (mono := true)`, proved by a 3-pass
`realfp-grid campaign` with tiny box budgets (so that every pass has open leaves:
`grid/tests/campaign_test.sh`), and turned into Lean by `grid/campaign_lean.py`
(`RealFPGridExamples/Campaign/`: 16 chunks, 14 sub-certificates in 4 group files).
`Campaign.holds` is `AnyHolds as xs`; here it is unfolded to the statement. -/

open Real

namespace RealFP.Grid.CampaignExamples

theorem rosen : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-1 : ℝ) 3, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    -1/1000000 ≤ (1 - x)^2 + 100*(y - x^2)^2 + z * x * y ∨ x + y ≤ -5/2 := by
  intro x hx y hy z hz
  have h := RealFPGridExamples.Campaign.holds [x, y, z] (by
    simp only [RealFP.InBoxes, RealFPGridExamples.Campaign.bs]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)) <;>
      simp only [Set.mem_Icc] at hx hy hz <;> constructor <;> push_cast <;> linarith)
  simp only [RealFPGridExamples.Campaign.as, AnyHolds, GAtom.Holds, GAtom.P, Interval64.KF.IExpr.denote] at h
  norm_num at h ⊢
  rcases h with h | h
  · left; linarith
  · right; linarith

/-- The same goal from a format-4c campaign (problem with `splitrule widest`, as written by
`interval_grid (split := widest) (export := …)`): the sub-certificates are read with the widest
split rule (`leafOKR … 1`, `proveCampaignR`); 2 passes instead of 3
(`RealFPGridExamples/CampaignW/`, `grid/tests/campaign_test.sh`). -/
theorem rosen_widest : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-1 : ℝ) 3, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    -1/1000000 ≤ (1 - x)^2 + 100*(y - x^2)^2 + z * x * y ∨ x + y ≤ -5/2 := by
  intro x hx y hy z hz
  have h := RealFPGridExamples.CampaignW.holds [x, y, z] (by
    simp only [RealFP.InBoxes, RealFPGridExamples.CampaignW.bs]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)) <;>
      simp only [Set.mem_Icc] at hx hy hz <;> constructor <;> push_cast <;> linarith)
  simp only [RealFPGridExamples.CampaignW.as, AnyHolds, GAtom.Holds, GAtom.P, Interval64.KF.IExpr.denote] at h
  norm_num at h ⊢
  rcases h with h | h
  · left; linarith
  · right; linarith

end RealFP.Grid.CampaignExamples
