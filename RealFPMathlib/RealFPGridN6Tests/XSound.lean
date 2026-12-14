import RealFPGridN6Tests.X
import RealFPGridN6Sound.X

/-! # Test: format 5 end to end (DRAFT)

The tiny table's certificate (`TabCert`, from its per-cell jobs), and the problem of
`RealFPGridN6Tests/X.lean` proved on its whole box from the C check: `demo`. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6

namespace RealFP.N6.XTest

theorem ThT_ok : ThT.ok = true := by native_decide

theorem tiny_cert : TabCert qsT ThT LT := by
  have h := rowsOK_of_check TT ThT_ok rowsT 0 tiny_rows_ok
  have hl : 0 + rowsT.length = ThT.ax0.n := by decide
  rw [hl] at h
  exact h

def bsP : List (ℚ × ℚ) := [(0, 1), (0, 3)]

theorem checkB : checkGridXT D 0 hexP ((boxes bsP).map toIC) = true := by native_decide

/-- **End to end**: at every point of `[0, 1] × [0, 3]` one of the problem's statements holds
(a plain atom, the tab atom's `TabHolds` for the tiny table, or the family's). -/
theorem demo (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds P Ts xs :=
  proveX D (fun T hT => by simp only [Ts, List.mem_singleton] at hT; subst hT; exact tiny_cert) (noRefs rfl)
    bsP 0 hexP checkB xs h

end RealFP.N6.XTest
