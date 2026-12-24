/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridXSound.XPure
import RealFPGridXSound.VPure
import RealFPGridN6Tests.XPureData.X3
import RealFPGridN6Tests.XPureData.XAuto

/-! # Smoke test: the pure-Lean format-5 checker `checkGridXPureF` (RealFPGridX/XPure.lean)

Runs under **both** builds: the normal build (choice (3): C interval kernels) and a pure-backend build
(`IV64_BACKEND=pure`, choice (2): no hand-written C). It imports no module that runs a C grid checker: the
problems and certificates are definition-only copies (`RealFPGridN6Tests/XPureData/`) of the format-5 tests
`X`, `X2`, `X3`, `XAuto`, `XSound`, `Roots` (whose certificates the C checker accepts there).

Format-5 node kinds covered: tab (tiny 6 × 6 table and the 120 × 120 pair table), fam, plain, split rule
`sr = 2` with weights and the cyclic rule, cut (on a table, inside a mono subtree, in a chunk top), auto
(and an invalid auto problem rejected), mono; campaigns (mode A, a chunk top with a cut) through `leafOKXP`;
one-bit mutations and random strings get the same verdict as the specification `checkGridX`.
The table certificate of the tiny table comes from the pure table check (`checkTabRowsP`, Phase 2), so the
corollaries `demoP`, `demoCutP`, `demoAutoP`, `demoCampP`, `demoTopP` use no C at all under choice (2).
Fine (refined-table) leaves: no local test data (the format-5 fine tests are the generated N=6 modules). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.WPure RealFP.Grid.VPure RealFP.Grid.XP
open RealFP.N6.XPD.XTest RealFP.N6.XPD.XTest2
open RealFP.N6.XPD.XTest3 (hexT hexZ casesZ PM boxM hexM1 hexM2 hexM3 hexM4 hexM5 passesT lsT)
open RealFP.N6.XPD.XAuto (PA hexA PB)

namespace RealFP.N6.XPureTest

set_option linter.concreteInstances false

#eval show IO Unit from do
  IO.println s!"XPure smoke test: interval backend {← Interval64.Directed.backendName} (backendId {← Interval64.Directed.backendId ()})"

def DP : XPData P Ts := XPData.build P Ts
def DP0 : XPData P0 Ts := XPData.build P0 Ts
def DP2 : XPData P2 Ts2 := XPData.build P2 Ts2
def DPA : XPData PA Ts := XPData.build PA Ts
def DPM : XPData PM [] := XPData.build PM []

/-- The tape validator accepts the builder's tapes of every problem. -/
theorem valid_all : validX DP = true ∧ validX DP0 = true ∧ validX DP2 = true ∧ validX DPA = true ∧
    validX DPM = true := by native_decide

/-- tab (tiny table) + fam + plain leaves; split rule 2 with weights, and the cyclic rule. -/
theorem tab_fam_plain : checkGridXPureF DP 0 hexP box = true ∧ checkGridXPureF DP0 0 hexP0 box = true := by
  native_decide

/-- The 120 × 120 pair table. -/
theorem tab120 : checkGridXPureF DP2 0 hex2 box2 = true := by native_decide

/-- Cuts: on the tiny table, and on the 120 × 120 table. -/
theorem cuts : checkGridXPureF DP 0 hexT ((boxes bsP).map toIC) = true ∧
    checkGridXPureF DP2 0 hexZ box2 = true := by native_decide

/-- Auto leaves; an invalid auto problem (an `ord = 2` atom) is rejected. -/
theorem auto : checkGridXPureF DPA 0 hexA box = true ∧ checkGridXPureF (XPData.build PB Ts) 0 hexA box = false := by
  native_decide

/-- Cuts inside a mono subtree: the verdicts of `RealFPGridN6Tests/X3.lean` (`mono_cuts`). -/
theorem mono_cuts : [hexM1, hexM2, hexM3, hexM4, hexM5].map (fun h => checkGridXPureF DPM 0 h boxM) =
    [true, false, false, true, false] := by native_decide

/-- Mutations and random strings: the pure checker and the specification agree (number of disagreements). -/
def disagree {P : XProb} {Ts : List XTab} (D : XPData P Ts) (bx : List Interval64) (hs : List String) : Nat :=
  (hs.filter fun h => checkGridXPureF D 0 h bx != checkGridX P Ts 0 h bx).length

theorem agree_tiny : disagree DP box cases = 0 := by native_decide
theorem agree_120 : disagree DP2 box2 (casesZ.take 200) = 0 := by native_decide

/-! ### Soundness corollaries (no C under choice (2)) -/

def At : Array AT := buildATs qsT 3
def Wt : Array WV.TWit := genWitsV qsT 3 At

theorem tiny_valid : validV qsT 3 At Wt = true := by native_decide
theorem tiny_rows : checkTabRowsP qsT At ThT LT 0 rowsT = true := by native_decide
theorem ThT_ok : ThT.ok = true := by native_decide

/-- The tiny table's certificate from the pure table check. -/
theorem tiny_certP : TabCert qsT ThT LT := by
  have h := rowsOK_of_checkP tiny_valid ThT_ok rowsT 0 tiny_rows
  have hl : 0 + rowsT.length = ThT.ax0.n := by decide
  rw [hl] at h
  exact h

theorem hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L := fun T hT => by
  simp only [Ts, List.mem_singleton] at hT; subst hT; exact tiny_certP

theorem checkBP : checkGridXPureF DP 0 hexP ((boxes bsP).map toIC) = true := by native_decide
theorem checkTP : checkGridXPureF DP 0 hexT ((boxes bsP).map toIC) = true := cuts.1
theorem checkAP : checkGridXPureF DPA 0 hexA ((boxes bsP).map toIC) = true := by native_decide

/-- **End to end** (tab, fam, plain): the problem on `[0, 1] × [0, 3]`. -/
theorem demoP (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds P Ts xs :=
  proveXPure DP hT (noRefs rfl) bsP 0 hexP checkBP xs h

/-- With cuts. -/
theorem demoCutP (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds P Ts xs :=
  proveXPure DP hT (noRefs rfl) bsP 0 hexT checkTP xs h

/-- Auto. -/
theorem demoAutoP (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds PA Ts xs :=
  proveXPure DPA hT (noRefs rfl) bsP 0 hexA checkAP xs h

theorem chainA : campaignLeaves passesA (boxes bsP) = some lsA := by
  have h : (campaignLeaves passesA box0K).isSome = true := by native_decide
  show campaignLeaves passesA box0K = some ((campaignLeaves passesA box0K).getD [])
  revert h; cases campaignLeaves passesA box0K <;> simp
theorem leavesA : lsA.length = 2 ∧ lsA.all (leafOKXP DP) = true := by native_decide

/-- **Campaign, mode A** (`leafOKXP`). -/
theorem demoCampP (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds P Ts xs :=
  XP.proveCampaignX DP hT (noRefs rfl) bsP passesA lsA chainA leavesA.2 xs h

theorem chainT : campaignLeaves passesT (boxes bsP) = some lsT := by
  have h : (campaignLeaves passesT box0K).isSome = true := by native_decide
  show campaignLeaves passesT box0K = some ((campaignLeaves passesT box0K).getD [])
  revert h; cases campaignLeaves passesT box0K <;> simp
theorem leavesT : lsT.length = 3 ∧ lsT.all (leafOKXP DP) = true := by native_decide

/-- **Campaign with a cut in the chunk top**. -/
theorem demoTopP (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds P Ts xs :=
  XP.proveCampaignX DP hT (noRefs rfl) bsP passesT lsT chainT leavesT.2 xs h

#print axioms demoP
#print axioms demoCutP
#print axioms demoAutoP
#print axioms demoCampP
#print axioms demoTopP

end RealFP.N6.XPureTest
