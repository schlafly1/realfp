/-
Tests for interval LP data (`IntLP`), batch infeasibility and linear split trees
(`docs/LP.md`, "Interval data, batches and split trees"): parsing, accepted and rejected
certificates. `native_decide` tests live in `RealFP.Examples.LPKeplerTests` (the axiom audits
allow `native_decide` only under `RealFP.Examples`).
-/
import RealFPMathlib.LP.BatchTactic

open RealFP.LP.F

namespace RealFP.Examples.LPKeplerTests

/-! ### `IntLP`: parsing -/

def piTxt : String := "realfp-lp-data 1
vars 1
box 0 [0,1/2] [9,10]
# pi x >= 7, x <= 2
row le -7 0:[-3.141593,-3.141592]
row le [2,2] 0:1
obj 0:1
"

def piP : IntLP := IntLP.parse piTxt

example : piP.n = 1 ∧ piP.m = 2 ∧ piP.l 0 = 0 ∧ piP.u 0 = 10 := by native_decide
example : piP.row 0 = [(0, -3141593 / 1000000, -3141592 / 1000000)] := by native_decide
example : piP.bLo 0 = -7 ∧ piP.bHi 0 = -7 ∧ piP.bLo 1 = 2 ∧ piP.eq 1 = false := by native_decide
/-- Round trip through `toText`. -/
example : (IntLP.parse piP.toText).row 0 = piP.row 0 := by native_decide
/-- Infinite bounds are rejected by the interval parser; the point parser rejects intervals
    (existing `RatLP` files keep their meaning; interval files are not `RatLP` data). -/
example : (match IntLP.parse? "realfp-lp-data 1\nvars 1\nbox 0 0 inf\n" with
    | .ok _ => false | .error _ => true) = true := by native_decide
example : (match parse? piTxt with | .ok _ => false | .error _ => true) = true := by native_decide
/-- A point file is interval data with point intervals. -/
example : (IntLP.parse "realfp-lp-data 1\nvars 2\nboxall 0 1\nrow eq 1.5 0:1 1:-0.25\n").row 0 =
    [(0, 1, 1), (1, -1/4, -1/4)] := by native_decide

/-! ### `IntLP`: certificates -/

def yPi : FloatArray := parseFloats "3fd45f307e7f67e7 3ff0000000000000"

example : piP.checkInf yPi = true := by native_decide
/-- Too wide: `[-3.6, -3.4]` admits `π' = 3.6 > 3.5`, which makes `x = 2` feasible. -/
example : (IntLP.parse "realfp-lp-data 1\nvars 1\nbox 0 0 10\nrow le -7 0:[-3.6,-3.4]\nrow le 2 0:1\n").checkInf
    yPi = false := by native_decide
/-- A negative multiplier on a `≤` row is rejected. -/
example : piP.checkInf (parseFloats "bfd45f307e7f67e7 3ff0000000000000") = false := by native_decide
/-- Too few multipliers (the missing one reads as `0`) do not give a negative bound. -/
example : piP.checkInf (parseFloats "3fd45f307e7f67e7") = false := by native_decide
/-- An index out of range is rejected. -/
example : (IntLP.parse "realfp-lp-data 1\nvars 1\nbox 0 0 1\nrow le -1 3:1\n").checkInf
    (parseFloats "3ff0000000000000") = false := by native_decide
/-- Equality rows take multipliers of either sign: `x = [1,1.0001]`, `x ≤ 1/2`. -/
example : (IntLP.parse "realfp-lp-data 1\nvars 1\nbox 0 0 2\nrow eq [1,1.0001] 0:1\nrow le 0.5 0:1\n").checkInf
    (parseFloats "bff0000000000000 3ff0000000000000") = true := by native_decide
example : (IntLP.parse "realfp-lp-data 1\nvars 1\nbox 0 0 2\nrow eq [-1.0001,-1] 0:-1\nrow le 0.5 0:1\n").checkInf
    (parseFloats "3ff0000000000000 3ff0000000000000") = true := by native_decide

/-- An existing finite-box `RatLP` checks as point interval data with its own certificate. -/
def infeas60 : RatLP := parse (include_str "../Examples/lpdata/infeas60.lp")

example : (IntLP.ofRatLP infeas60).checkInf (certFloats (include_str "../Examples/lpdata/infeas60.cert")) =
    true := by native_decide

end RealFP.Examples.LPKeplerTests
