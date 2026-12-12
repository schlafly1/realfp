/-
Interval LP data (`docs/LP.md`, "Interval data"): one binary64 Farkas vector proves that every
real LP whose coefficients and right-hand sides lie in given rational intervals is infeasible.

* `intlp20`: 20 variables, 32 rows with decimal data widened by `1e-12` relative
  (`lp/widen_lp.py`); the certificate was computed for the point (decimal) LP.
* `piLP`: a hand example instantiated with the real coefficient `π`.
-/
import RealFPMathlib.LP.BatchTactic
import RealFPMathlib.Front

namespace RealFP.Examples.LPInterval

open RealFP.LP.F

/-! ### Widened decimal data, the same certificate -/

def intlp20 : IntLP := IntLP.parse (include_str "lpdata/intlp20.lp")

/-- The checker directly. -/
theorem intlp20_check : intlp20.checkInf (certFloats (include_str "lpdata/intlp20.cert")) = true := by
  native_decide

theorem intlp20_inf : ∀ a b, intlp20.Encl a b → ¬ ∃ x, intlp20.inBox x ∧ intlp20.feasibleWith a b x :=
  IntLP.not_exists_of_checkInf intlp20_check

/-- The tactic (certificate file relative to this file). -/
theorem intlp20_tac : ∀ a b, intlp20.Encl a b → ¬ ∃ x, intlp20.inBox x ∧ intlp20.feasibleWith a b x := by
  realfp_lp (cert := "lpdata/intlp20.cert")

/-! ### A real coefficient: `π`

`π x ≥ 7` and `x ≤ 2` are incompatible (`2π < 7`). The data encloses `-π` in
`[-3.141593, -3.141592]`; the theorem is then instantiated with the real LP whose coefficient is
`-π` itself. -/

def piLP : IntLP where
  n := 1
  rows := #[[(0, -3141593 / 1000000, -3141592 / 1000000)], [(0, 1, 1)]]
  rhs := #[(-7, -7), (2, 2)]
  isEq := #[false, false]
  lo := #[0]
  hi := #[10]

theorem piLP_inf : ∀ a b, piLP.Encl a b → ¬ ∃ x, piLP.inBox x ∧ piLP.feasibleWith a b x := by
  realfp_lp (cert := "y 3fd45f307e7f67e7 3ff0000000000000")

theorem pi_bounds6 : (3.141592 : ℝ) ≤ Real.pi ∧ Real.pi ≤ 3.141593 := by
  constructor <;> realfp

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- The statement about `π` itself. -/
theorem no_x_pi : ¬ ∃ x : ℝ, 0 ≤ x ∧ x ≤ 10 ∧ 7 ≤ Real.pi * x ∧ x ≤ 2 := by
  rintro ⟨x, h0, h10, h7, h2⟩
  have hpi := pi_bounds6
  refine piLP_inf (fun i _ => if i = 0 then -Real.pi else 1) (fun i => if i = 0 then -7 else 2)
    ?_ ⟨fun _ => x, ?_, ?_⟩
  · intro i hi
    have : i < 2 := hi
    interval_cases i <;>
      simp [piLP, IntLP.row, IntLP.bLo, IntLP.bHi, EnclRow] <;> norm_num at hpi ⊢ <;>
      constructor <;> linarith [hpi.1, hpi.2]
  · unfold IntLP.inBox
    intro j hj
    have : j < 1 := hj
    interval_cases j
    simp [piLP, IntLP.l, IntLP.u]; constructor <;> linarith
  · unfold IntLP.feasibleWith
    intro i hi
    have : i < 2 := hi
    interval_cases i <;> simp [piLP, IntLP.row, IntLP.eq, linA] <;> linarith

end RealFP.Examples.LPInterval
