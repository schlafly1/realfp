import RealFPGridN6Tests.W
import RealFPGridX.WPureProof

/-! # Test: the fuel-based pure checker `checkGridWPureF` (the one `proveWPure` is about)

Same cases as `RealFPGridN6Tests/WPure.lean`: C checker `checkGridWT`, the specification `checkGridW` and
`checkGridWPureF` give the same verdict. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.WPure

namespace RealFP.N6.WPureFTest
open RealFP.N6.XTest RealFP.N6.WTest

/-- (cases where C = spec = pure, cases accepted by the pure checker, cases rejected). -/
def agree3 (Q : WProb) (Ts : List XTab) (D : WData Q Ts) (bx : List Interval64) (cs : List String) :
    Nat × Nat × Nat :=
  cs.foldl (fun (a, nt, nf) h =>
    let c := checkGridWT D 0 h bx
    let s := checkGridW Q Ts 0 h bx
    let p := checkGridWPureF D 0 h bx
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
    checkGridWPureF DWW 0 hw1 boxC = true ∧ checkGridWPureF DWW 0 hw2 boxC = true ∧
    checkGridWPureF DWW 0 hw3 boxC = true ∧ checkGridWPureF DWW 0 hw4 boxC = true ∧
    checkGridWPureF DWW 0 hn1 boxC = false ∧ checkGridWPureF DWW 0 hn2 boxC = false ∧
    checkGridWPureF DWW 0 hn3 boxC = false ∧ checkGridWPureF DWW 0 hn4 boxC = false ∧
    checkGridWPureF DWW 0 hn5 boxC = false ∧ checkGridWPureF DWW 0 hn6 boxC = false ∧
    checkGridWPureF (WData.build PWi []) 0 hni boxC = false ∧
    checkGridWPureF (WData.build PWoff []) 0 hw1 boxC = false := by native_decide

theorem conj_cases : checkGridWPureF DC 0 hexC boxC = true ∧ checkGridWPureF DC 0 "0" boxC = false ∧
    checkGridWPureF DC 0 "60" boxC = false := by native_decide
theorem tree_cases : checkGridWPureF DW2 0 hexW boxC = true ∧ checkGridWPureF DX 0 hexX boxX = true ∧
    checkGridWPureF DP 0 hexPP boxP = true := by native_decide

end RealFP.N6.WPureFTest
