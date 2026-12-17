/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridN6Tests.XPure
import RealFPGridNDSound.NDPure

/-! # Smoke test: the pure ND campaign drivers (RealFPGridND/CheckPure.lean)

A tiny embedded-data stage on the format-5 test problem (`RealFPGridN6Tests/XPure.lean`), built in Lean in the
chunk text format `v5` (`draft 2` roots): root 0 = box0 with the chunk top with a cut of
`RealFPGridN6Tests/X3.lean` (three job records); root 1 = the upper half, one job; root 2 = the lower half, pass 1
an open record and pass 2 one job. Checked by `XP.ND.ndRange` / `XP.ND.ndLeafRange` (pure checker, no C under
choice (2)); `nd_closedP` (`XP.ND.nd_sound_closed`) and, without the pass-2 chunk, `nd_opensP`
(`XP.ND.nd_sound_opens`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.ND RealFP.Grid.XP RealFP.N6.XPureTest
open RealFP.N6.XPD.XTest
open RealFP.N6.XPD.XTest3 (topBits recsTop)

namespace RealFP.N6.XPureNDTest

set_option linter.concreteInstances false

def words (b : List KI) : String := " ".intercalate (b.flatMap fun X => [hex16 X.lo, hex16 X.hi])

def recLine : CLeaf → String
  | .job l h => s!"job {l} {h}"
  | .opn => "open 1"

def chunk (root : String) (b : List KI) (top : String) (recs : List CLeaf) : String :=
  chunkMagic ++ "# draft 2\n# problem fnv test\n# campaign pass 1 index 0\n" ++ s!"root {root}\nbox {words b}\ntop {top}\n" ++
    String.join (recs.map fun r => recLine r ++ "\n") ++ s!"end {recs.length} 0\n"

def rootsTxt : String := s!"0 {words box0K}\n1 {words highK}\n1 {words lowK}\n"
def blob1 : String :=
  chunk "#0" box0K topBits recsTop ++ chunk "#1" highK "0" [jobAt highK] ++ chunk "#2" lowK "0" [.opn]
def blob : String := blob1 ++ chunk "p2" lowK "0" [jobAt lowK]
def expTxt : String := s!"1 {words lowK}\n"

def blobBad : String := blob1 ++ chunk "p2" lowK "0" [.job 1 "0"]
/-- A wrong pass-2 record is rejected. -/
theorem nd_bad : XP.ND.ndRange DP rootsTxt blobBad 0 3 = false := by native_decide

theorem nd_range : XP.ND.ndRange DP rootsTxt blob 0 3 = true := by native_decide
theorem nd_closed : ndClosedOK P Ts rootsTxt blob 3 = true := by native_decide
theorem nd_range1 : XP.ND.ndRange DP rootsTxt blob1 0 3 = true := by native_decide
theorem nd_opens : ndOpensOK P Ts rootsTxt blob1 3 expTxt = true := by native_decide
theorem nd_leaves : XP.ND.ndLeafRange DP rootsTxt blob 0 0 3 = true ∧ ndLeafCount P Ts rootsTxt blob 0 3 = true := by
  native_decide

/-- **The stage closes**: `XHolds` at every point of every root. -/
theorem nd_closedP : ∀ r ∈ ndRoots P.d rootsTxt, ∀ xs, KMem r.2 xs → XHolds P Ts xs :=
  XP.ND.nd_sound_closed DP hT (noRefs rfl) rootsTxt blob 3 nd_closed nd_range

/-- **Without the pass-2 chunk**: `XHolds`, or the point is in the open lower half. -/
theorem nd_opensP : ∀ r ∈ ndRoots P.d rootsTxt, ∀ xs, KMem r.2 xs →
    XHolds P Ts xs ∨ ∃ o ∈ (ndRoots P.d expTxt).map Prod.snd, KMem o xs :=
  XP.ND.nd_sound_opens DP hT (noRefs rfl) rootsTxt blob1 3 expTxt nd_opens nd_range1

#print axioms nd_closedP
#print axioms nd_opensP

end RealFP.N6.XPureNDTest
