/-
Tests for the floating-point LP certificates (`RealFPMathlib.LP.Float`, `docs/LP.md` phase 2):
goal shapes, equality rows with signed multipliers, duplicates, rejection of bad certificates,
and the parsers. Certificates are inline (no tool needed). The checks use `native_decide`, so
the tests live under `RealFP.Examples` (the axiom audit allows compiler trust only there).
-/
import RealFPMathlib.LP.FloatTactic

namespace RealFP.Examples.LPFloatTests

open RealFP.LP.F

/-- `max 6x₀+6x₁+3x₂+9x₃+8x₄` over `[0,10]⁵` with `8x₀ ≤ 20`, `x₁+x₄ ≤ 35`, `3x₄ ≤ 88`,
    `4x₃ ≤ 92`: optimum 275 (`y₀ = 3/4`). -/
def D4 : RatLP := randomLP 4 5 2 1

def y4 : String := "y 3fe8000000000000 0000000000000000 0000000000000000 0000000000000000"

theorem d4_le : ∀ x, D4.inBox x → D4.feasible x → D4.objVal x ≤ 275 := by
  realfp_lp (cert := "y 3fe8000000000000 0000000000000000 0000000000000000 0000000000000000")
theorem d4_lt : ∀ x, D4.inBox x → D4.feasible x → D4.objVal x < 275.001 := by
  realfp_lp (cert := "y 3fe8000000000000 0000000000000000 0000000000000000 0000000000000000")
theorem d4_le_q : ∀ x, D4.inBox x → D4.feasible x → D4.objVal x ≤ ((275 : ℚ) : ℝ) := by
  realfp_lpf (cert := "y 3fe8000000000000 0000000000000000 0000000000000000 0000000000000000")
theorem d4_ge : ∀ x, D4.inBox x → D4.feasible x → 0 ≤ D4.objVal x := by
  realfp_lp (cert := "y 0000000000000000 0000000000000000 0000000000000000 0000000000000000")

-- the checker directly
theorem d4_check : check D4 (certFloats y4) 275 = true := by native_decide
example (x : ℕ → ℝ) (hb : D4.inBox x) (hf : D4.feasible x) : D4.objVal x ≤ (275 : ℚ) :=
  le_of_check d4_check hb hf

/-- An equality row `x₀ + x₁ = 1`, box `[0, 1]`, objective `x₀ + 2x₁` (stated twice: duplicates
    add up). Max 2 (`y = 2`), min 1 (`y = -1` on the equality: negative multipliers allowed). -/
def Deq : RatLP := parse "realfp-lp-data 1
vars 2
boxall 0 1
row eq 1 0:1 1:1
obj 0:1 1:1 1:1
"

theorem deq_le : ∀ x, Deq.inBox x → Deq.feasible x → Deq.objVal x ≤ 2 := by
  realfp_lp (cert := "y 4000000000000000")
theorem deq_ge : ∀ x, Deq.inBox x → Deq.feasible x → 1 ≤ Deq.objVal x := by
  realfp_lp (cert := "y bff0000000000000")

/-- Infeasible: `x₀ + x₁ ≥ 1/2` and `x₀ + x₁ ≤ 1/3` (`y = (1, 1)`). -/
def Dinf : RatLP := parse "realfp-lp-data 1
vars 2
boxall 0 1
row le -1/2 0:-1 1:-1
row le 1/3 0:1 1:1
"

theorem dinf : ¬ ∃ x, Dinf.inBox x ∧ Dinf.feasible x := by
  realfp_lp (cert := "y 3ff0000000000000 3ff0000000000000")

-- rejected certificates
#guard !check D4 (certFloats y4) 274                                  -- bound too low
#guard !check D4 (parseFloats "bfe8000000000000 0 0 0") 275           -- (bad hex: parse error)
#guard !check D4 (parseFloats "bfe8000000000000 0000000000000000 0000000000000000 0000000000000000") 1000
                                                                      -- negative y on a `≤` row
#guard !check D4 (parseFloats "7ff8000000000000 0000000000000000 0000000000000000 0000000000000000") 1000
                                                                      -- NaN multiplier
#guard !check D4 (parseFloats "7ff0000000000000 0000000000000000 0000000000000000 0000000000000000") 1000
                                                                      -- infinite multiplier
#guard check D4 (FloatArray.emptyWithCapacity 0) 320                  -- missing y = 0: Σ 10 cⱼ
#guard !check { D4 with obj := [(7, 1)] } (certFloats y4) 1000       -- index out of range
#guard !checkInf Dinf (parseFloats "3ff0000000000000 0000000000000000") -- not a Farkas vector
#guard !checkLt D4 (certFloats y4) 275                                -- strict needs slack

-- the tactic reports a failing certificate
example : True := by
  fail_if_success
    have : ∀ x, D4.inBox x → D4.feasible x → D4.objVal x ≤ 274 := by
      realfp_lp (cert := "y 3fe8000000000000 0000000000000000 0000000000000000 0000000000000000")
  trivial

-- parsers
#guard parseRat? "12" == some 12
#guard parseRat? "-3/4" == some (-3/4)
#guard parseRat? "1.25e1" == some (25/2)
#guard parseRat? "-0.125" == some (-1/8)
#guard parseRat? "2E-3" == some (1/500)
#guard parseRat? "1/0" == none
#guard parseRat? "x" == none
#guard parseHexFloat? "3ff0000000000000" == some 1.0
#guard (parse "realfp-lp-data 1\nvars 2\nbox 0 -1 2\nrow le 3 0:1 1:-2.5\nobj 1:1\n").stats == (2, 1, 2)
#guard (parse "vars 2\n").stats == (0, 0, 0)                         -- no header: empty LP
#guard (parse? "realfp-lp-data 1\nvars 1\nrow ge 1 0:1\n").toOption.isNone
#guard (parse (D4.toText)).toText == D4.toText

end RealFP.Examples.LPFloatTests
