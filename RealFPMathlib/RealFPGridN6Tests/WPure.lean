import RealFPGridN6Tests.W
import RealFPGridX.WPure

/-! # Test: the pure-Lean checker `checkGridWPure` (prototype, wip-purecheck)

On every test problem and tree of `RealFPGridN6Tests/W.lean` (format-5 compatibility, conjunctive atoms,
weighted leaves, explicit cuts, parameters; the trees, all their one-bit mutations and random strings), the
C checker `checkGridWT`, the specification `checkGridW` and `checkGridWPure` give the same verdict.
Nothing here proves the pure checker (`WPure.checkGridWPure_eq` is unproved); it is a differential test. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.WPure

namespace RealFP.N6.WPureTest
open RealFP.N6.XTest RealFP.N6.WTest

/-- (cases where C = spec = pure, cases accepted by the pure checker, cases rejected). -/
def agree3 (Q : WProb) (Ts : List XTab) (D : WData Q Ts) (bx : List Interval64) (cs : List String) :
    Nat × Nat × Nat :=
  cs.foldl (fun (a, nt, nf) h =>
    let c := checkGridWT D 0 h bx
    let s := checkGridW Q Ts 0 h bx
    let p := checkGridWPure D 0 h bx
    (a + (if c == s && s == p then 1 else 0), nt + (if p then 1 else 0), nf + (if p then 0 else 1)))
    (0, 0, 0)

/-! ### Format-5 problems (with tables): the same strings as `compat` -/

theorem p_compat : (agree3 WP Ts DW box casesC).1 = casesC.length ∧ 0 < (agree3 WP Ts DW box casesC).2.1 := by
  native_decide
theorem p0_compat : (agree3 WP0 Ts DW0 box casesC).1 = casesC.length := by native_decide
theorem pa_compat : (agree3 WPA Ts DWA box casesC).1 = casesC.length := by native_decide

/-! ### Conjunctive atoms, weighted leaves, cuts, parameters -/

theorem conj_agree3 : (agree3 PC [] DC boxC casesConj).1 = casesConj.length ∧
    0 < (agree3 PC [] DC boxC casesConj).2.1 ∧ 0 < (agree3 PC [] DC boxC casesConj).2.2 := by native_decide
theorem w_agree3 : (agree3 PW2 [] DW2 boxC casesW).1 = casesW.length ∧
    0 < (agree3 PW2 [] DW2 boxC casesW).2.1 ∧
    (agree3 PW [] DWW boxC casesW).1 = casesW.length ∧ 0 < (agree3 PW [] DWW boxC casesW).2.1 := by native_decide
theorem x_agree3 : (agree3 PX [] DX boxX casesX).1 = casesX.length ∧ 0 < (agree3 PX [] DX boxX casesX).2.1 := by
  native_decide
theorem p_agree3 : (agree3 PP [] DP boxP casesP).1 = casesP.length ∧ 0 < (agree3 PP [] DP boxP casesP).2.1 := by
  native_decide

/-- The explicit weighted-leaf cases (accepted: hw1 … hw4; rejected: hn1 … hn6, the infinite slack, the flag off). -/
theorem wl_cases :
    checkGridWPure DWW 0 hw1 boxC = true ∧ checkGridWPure DWW 0 hw2 boxC = true ∧
    checkGridWPure DWW 0 hw3 boxC = true ∧ checkGridWPure DWW 0 hw4 boxC = true ∧
    checkGridWPure DWW 0 hn1 boxC = false ∧ checkGridWPure DWW 0 hn2 boxC = false ∧
    checkGridWPure DWW 0 hn3 boxC = false ∧ checkGridWPure DWW 0 hn4 boxC = false ∧
    checkGridWPure DWW 0 hn5 boxC = false ∧ checkGridWPure DWW 0 hn6 boxC = false ∧
    checkGridWPure (WData.build PWi []) 0 hni boxC = false ∧
    checkGridWPure (WData.build PWoff []) 0 hw1 boxC = false := by native_decide

theorem conj_cases : checkGridWPure DC 0 hexC boxC = true ∧ checkGridWPure DC 0 "0" boxC = false ∧
    checkGridWPure DC 0 "60" boxC = false := by native_decide
theorem tree_cases : checkGridWPure DW2 0 hexW boxC = true ∧ checkGridWPure DX 0 hexX boxX = true ∧
    checkGridWPure DP 0 hexPP boxP = true := by native_decide

end RealFP.N6.WPureTest
