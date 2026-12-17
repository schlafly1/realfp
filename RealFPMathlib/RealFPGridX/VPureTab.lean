/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.VPure
import RealFPGridX.Refine

/-! # Pair tables and refinements with the pure-Lean format-4c checker (opt-in)

`checkTabRowsP` / `checkRefRecsP` are `checkTabRows` / `checkRefRecs` (RealFPGridX/Tab.lean, Refine.lean) with
`checkGridVT T 3 0 hx none box 1` replaced by the pure checker `checkGridVPureF 3 qs A 3 0 hx none box 1`
(RealFPGridX/VPure.lean); the tapes `A` are validated once (`validV qs 3 A ws`). The job lists and the certificate
format are those of the C checker, unchanged. Soundness: RealFPGridXSound/VPure.lean (`rowsOK_of_checkP`,
`refRecsOK_of_checkP`). The C-checker definitions and theorems are not touched. -/

open Interval64 Interval64.KF RealFP.Grid.WPure

namespace RealFP.Grid.VPure

/-- `checkTabRowAux` with the pure checker. -/
def checkTabRowAuxP [ExtTbl] (qs : List GAtom) (A : Array AT) (Th : TabHdr) (L : String)
    (i : Nat) : Nat → List String → Bool
  | j, [] => j == Th.ax1.n
  | j, hx :: t =>
    (if fb Th.zlo < tabEntry Th L i j then checkGridVPureF 3 qs A 3 0 hx none ((cellBox Th L i j).map toIC) 1
     else hx == "-") && checkTabRowAuxP qs A Th L i (j + 1) t

/-- `checkTabRows` with the pure checker. -/
def checkTabRowsP [ExtTbl] (qs : List GAtom) (A : Array AT) (Th : TabHdr) (L : String) :
    Nat → List String → Bool
  | _, [] => true
  | i, r :: t => checkTabRowAuxP qs A Th L i 0 (r.splitOn " ") && checkTabRowsP qs A Th L (i + 1) t

/-- `checkRefRecAux` with the pure checker. -/
def checkRefRecAuxP [ExtTbl] (qs : List GAtom) (A : Array AT) (Thf : TabHdr) (Rf : XRef) (k : Nat) :
    Nat → List String → Bool
  | t, [] => t == Rf.sub * Rf.sub
  | t, hx :: rest =>
    (if fb Thf.zlo < fb (Rf.entry k (t / Rf.sub) (t % Rf.sub)) then
      checkGridVPureF 3 qs A 3 0 hx none ((refBox Thf Rf k (t / Rf.sub) (t % Rf.sub)).map toIC) 1
     else hx == "-") && checkRefRecAuxP qs A Thf Rf k (t + 1) rest

/-- `checkRefRecs` with the pure checker. -/
def checkRefRecsP [ExtTbl] (qs : List GAtom) (A : Array AT) (Thf : TabHdr) (Rf : XRef) :
    Nat → List String → Bool
  | _, [] => true
  | k, r :: t => checkRefRecAuxP qs A Thf Rf k 0 (r.splitOn " ") && checkRefRecsP qs A Thf Rf (k + 1) t

end RealFP.Grid.VPure
