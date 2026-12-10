import RealFPGrid.AnyHolds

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

end RealFP.Grid.AnyHoldsTacticTests
