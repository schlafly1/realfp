import RealFPGridN6Tests.XSound
import RealFPGridN6Sound.Roots

/-! # Test: format-5 campaigns and the root list (DRAFT)

The problem of `RealFPGridN6Tests/X.lean` as a two-pass campaign: pass 0 (the above tree) splits
x0 at 1/2, the lower half open, the upper half a job; pass 1 closes the lower half. Mode A
(`demoA`, on box0) and mode B (`demoB`, on the root list of the two halves), the root-list text
round trip, and the mode-A cross-check (the root list = the above tree's open leaves). -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6

namespace RealFP.N6.XTest

def box0K : List KI := boxes bsP
def mHalf : Nat := (0.5 : Float).toBits.toNat
def lowK : List KI := kLower box0K 0 mHalf
def highK : List KI := kUpper box0K 0 mHalf

def jobAt (b : List KI) : CLeaf :=
  .job 1 (toHex ((prodX P Ts 1 30 (b.map toIC).toArray).getD []))

def above : PTree := .split 0 mHalf (.leaf .opn) (.leaf (jobAt highK))
def passesA : List (List PTree) := [[above], [.leaf (jobAt lowK)]]
def lsA : List (List KI × CLeaf) := (campaignLeaves passesA box0K).getD []

theorem chainA : campaignLeaves passesA (boxes bsP) = some lsA := by
  have h : (campaignLeaves passesA box0K).isSome = true := by native_decide
  show campaignLeaves passesA box0K = some ((campaignLeaves passesA box0K).getD [])
  revert h; cases campaignLeaves passesA box0K <;> simp
theorem leavesA : lsA.length = 2 ∧ lsA.all (leafOKX D) = true := by native_decide

/-- Mode A: the campaign proves the problem on box0. -/
theorem demoA (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds P Ts xs :=
  proveCampaignX D (fun T hT => by simp only [Ts, List.mem_singleton] at hT; subst hT; exact tiny_cert) (noRefs rfl)
    bsP passesA lsA chainA leavesA.2 xs h

def rootsB : List (List KI) := [lowK, highK]
def passesB : List (List PTree) := [[.leaf (jobAt lowK), .leaf (jobAt highK)]]
def lsB : List (List KI × CLeaf) := (campaignLeavesN passesB rootsB).getD []

theorem chainB : campaignLeavesN passesB rootsB = some lsB := by
  have h : (campaignLeavesN passesB rootsB).isSome = true := by native_decide
  show campaignLeavesN passesB rootsB = some ((campaignLeavesN passesB rootsB).getD [])
  revert h; cases campaignLeavesN passesB rootsB <;> simp
theorem leavesB : lsB.all (leafOKX D) = true := by native_decide

/-- Mode B: the problem on every root of the list. -/
theorem demoB : ∀ env ∈ rootsB, ∀ xs, KMem env xs → XHolds P Ts xs :=
  campaign_soundX D (fun T hT => by simp only [Ts, List.mem_singleton] at hT; subst hT; exact tiny_cert) (noRefs rfl)
    passesB rootsB lsB chainB leavesB

/-- Root list text round trip. -/
theorem roots_roundtrip :
    parseRoots (rootsText "0123456789abcdef" 2 rootsB) = some ("0123456789abcdef", 2, rootsB) := by
  native_decide

/-- Mode-A cross-check: the above tree's open leaves are the root list `[lowK]`. -/
theorem roots_are_open : openRoots above box0K = some [lowK] := by native_decide

/-! [D4] Per-root depths (roots `draft 2`). -/

def rootsD : List (Nat × List KI) := [(1, lowK), (1, highK)]
def lsD : List (List KI × CLeaf) := (campaignLeavesD passesB rootsD).getD []

theorem chainD : campaignLeavesD passesB rootsD = some lsD := by
  unfold lsD; cases h : campaignLeavesD passesB rootsD with
  | none => exact absurd h (by native_decide)
  | some l => rfl

theorem leavesD_ok : lsD.all (leafOKX D) = true := by native_decide

theorem demoD : ∀ r ∈ rootsD, ∀ xs, KMem r.2 xs → XHolds P Ts xs :=
  campaign_soundXD D (fun T hT => by simp only [Ts, List.mem_singleton] at hT; subst hT; exact tiny_cert) (noRefs rfl)
    passesB rootsD lsD chainD leavesD_ok

theorem rootsD_roundtrip :
    parseRootsD (rootsTextD "0123456789abcdef" 2 ((23, lowK) :: (86, highK) :: rootsD)) =
      some ("0123456789abcdef", 2, (23, lowK) :: (86, highK) :: rootsD) := by
  native_decide

/-- Draft-1 and draft-2 parsers do not accept each other's files. -/
theorem roots_drafts_distinct :
    parseRoots (rootsTextD "0123456789abcdef" 2 rootsD) = none ∧
      parseRootsD (rootsText "0123456789abcdef" 2 rootsB) = none := by native_decide

/-- Mode-A cross-check with depths: the open leaf of `above` (root depth 0) is `lowK` at depth 1. -/
theorem roots_are_openD : openRootsD above 0 box0K = some [(1, lowK)] := by native_decide

end RealFP.N6.XTest
