import RealFPGrid.AnyHolds
import RealFPGridExamples.Campaign.Main

/-! Tests of `realfp_any_holds` (`RealFPGrid/AnyHolds.lean`): from `h : AnyHolds as xs` to the
disjunction of the atoms as ordinary propositions. -/

open RealFP.Grid

namespace RealFP.Grid.AnyHoldsTacticTests

/-- Two atoms: `x ≤ 1` and `1 ≤ x * y`. -/
def atoms : List GAtom := [⟨.var 0, true, 1, 0⟩, ⟨.mul (.var 0) (.var 1), false, 1, 0⟩]

example (xs : List ℝ) (h : AnyHolds atoms xs) : xs.getD 0 0 ≤ 1 ∨ 1 ≤ xs.getD 0 0 * xs.getD 1 0 := by
  realfp_any_holds h

/-- One atom: the disjunction is the inequality itself. -/
example (xs : List ℝ) (h : AnyHolds [⟨.var 0, true, 1, 0⟩] xs) : xs.getD 0 0 ≤ 1 := by
  realfp_any_holds h

/-- Three atoms, a lower bound in the middle. -/
example (xs : List ℝ) (h : AnyHolds (atoms ++ [⟨.add (.var 0) (.var 1), true, 3, 0⟩]) xs) :
    xs.getD 0 0 ≤ 1 ∨ 1 ≤ xs.getD 0 0 * xs.getD 1 0 ∨ xs.getD 0 0 + xs.getD 1 0 ≤ 3 := by
  realfp_any_holds h

/-- Binders in front of the hypothesis (as for a campaign's `holds`). -/
theorem fromBinders : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (1 : ℝ) 2,
    AnyHolds atoms [x, y] → x ≤ 1 ∨ 1 ≤ x * y := by
  intro x _ y _ h
  realfp_any_holds h

/-- A campaign's `holds` (`RealFPGridExamples/Campaign`), closed by the tactic instead of the
manual `simp` / `rcases` of `RealFPGridExamples/CampaignDemo.lean`. -/
theorem rosen_by_tactic : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-1 : ℝ) 3, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    -1/1000000 ≤ (1 - x)^2 + 100*(y - x^2)^2 + z * x * y ∨ x + y ≤ -5/2 := by
  intro x hx y hy z hz
  have h := RealFPGridExamples.Campaign.holds [x, y, z] (by
    simp only [RealFP.InBoxes, RealFPGridExamples.Campaign.bs]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)) <;>
      simp only [Set.mem_Icc] at hx hy hz <;> constructor <;> push_cast <;> linarith)
  realfp_any_holds h

end RealFP.Grid.AnyHoldsTacticTests

