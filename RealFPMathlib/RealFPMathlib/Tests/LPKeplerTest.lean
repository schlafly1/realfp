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

namespace RealFP.Examples.LPKeplerTests

/-! ### Batches -/

def two : String := "realfp-lp-data 1
vars 1
box 0 0 1
row le -1 0:1
# second LP
realfp-lp-data 1
vars 2
boxall 0 1
row le -3 0:-1 1:-1
row le -1 0:-1
"

example : (parseMany two).size = 2 ∧ ((parseMany two).map (·.m)) = #[1, 2] := by native_decide
/-- Text before the first header is ignored. -/
example : (parseMany ("# comment\n" ++ two)).size = 2 := by native_decide
example : (IntLP.parseMany two).size = 2 := by native_decide

def twoCerts : String := "realfp-lpf-cert 1
sense inf
y 3ff0000000000000
realfp-lpf-cert 1
y 3ff0000000000000 0000000000000000
"

example : (certsOf twoCerts).size = 2 := by native_decide
example : checkInfAll (parseMany two) (certsOf twoCerts) = true := by native_decide
example : IntLP.checkInfAll (IntLP.parseMany two) (certsOf twoCerts) = true := by native_decide
/-- Too few certificates, or a wrong one: rejected; `firstFail` names the index. -/
example : checkInfAll (parseMany two) ((certsOf twoCerts).extract 0 1) = false := by native_decide
example : firstFail (parseMany two) (certsOf twoCerts) = none := by native_decide
example : firstFail (parseMany two) #[parseFloats "3ff0000000000000", parseFloats "0000000000000000 3ff0000000000000"] =
    some 1 := by native_decide
example : (infBounds (parseMany two) (certsOf twoCerts)).all (· < 0) = true := by native_decide

theorem two_inf : ∀ D ∈ parseMany two, ¬ ∃ x, D.inBox x ∧ D.feasible x := by
  realfp_lp (cert := "y 3ff0000000000000\ny 3ff0000000000000 0000000000000000")

/-! ### The lazy block splitter and the streaming batch check (wip-kepler2-mem) -/

/-- The previous `splitBlocks` (kept in `experimental/lp-split-old/`): lists all lines. -/
def splitBlocksOld (header : String) (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : Array String := #[]
  let mut inBlock := false
  for line in s.splitOn "\n" do
    if line.trimAscii.toString == header then
      if inBlock then out := out.push ("\n".intercalate cur.toList)
      cur := #[line]
      inBlock := true
    else if inBlock then
      cur := cur.push line
  if inBlock then out := out.push ("\n".intercalate cur.toList)
  return out

def splitSamples : List String :=
  ["", "H", "H\n", "junk\nH\nvars 2\n\n  H  \nrow x\nH\n", "H\nH\n\n", "αβ\nH\nαβγ\nH\nδ",
   "no header here\nat all", "H\r\nrow\r\nH\r\n", two, "# c\n" ++ two ++ two]

example : splitSamples.all (fun s => splitBlocks "H" s == splitBlocksOld "H" s) = true := by native_decide
example : splitSamples.all (fun s => splitBlocks "realfp-lp-data 1" s == splitBlocksOld "realfp-lp-data 1" s) =
    true := by native_decide

/-- The streaming checks agree with the array checks (accepting and rejecting). -/
example : checkInfAllText two (certsOf twoCerts) = true := by native_decide
example : IntLP.checkInfAllText two (certsOf twoCerts) = true := by native_decide
example : checkInfAllText two ((certsOf twoCerts).extract 0 1) = false := by native_decide
example : IntLP.checkInfAllText two ((certsOf twoCerts).extract 0 1) = false := by native_decide
example : checkInfAllText two #[parseFloats "3ff0000000000000", parseFloats "0000000000000000 3ff0000000000000"] =
    false := by native_decide
example : checkInfAllText "" #[] = true := by native_decide
example : infBoundsText two (certsOf twoCerts) = infBounds (parseMany two) (certsOf twoCerts) := by native_decide
example : IntLP.boundsAllText two (certsOf twoCerts) = IntLP.boundsAll (IntLP.parseMany two) (certsOf twoCerts) := by
  native_decide

theorem two_inf_text : ∀ D ∈ parseMany two, ¬ ∃ x, D.inBox x ∧ D.feasible x :=
  not_exists_of_checkInfAllText (ys := certsOf twoCerts) (by native_decide)

theorem two_inf_int_text : ∀ D ∈ IntLP.parseMany two, ∀ a b, D.Encl a b →
    ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x :=
  IntLP.not_exists_of_checkInfAllText (ys := certsOf twoCerts) (by native_decide)

/-- The tactic takes the streaming path for `parseMany s` with a literal `s` (also through
    definitions) and the array path otherwise (here: `two ++ ""` is not a literal). -/
def twoL : Array IntLP := IntLP.parseMany two
theorem twoL_inf : ∀ D ∈ twoL, ∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x := by
  realfp_lp (bound := true) (cert := "y 3ff0000000000000\ny 3ff0000000000000 0000000000000000")
theorem twoApp_inf : ∀ D ∈ parseMany (two ++ ""), ¬ ∃ x, D.inBox x ∧ D.feasible x := by
  realfp_lp (bound := true) (cert := "y 3ff0000000000000\ny 3ff0000000000000 0000000000000000")

end RealFP.Examples.LPKeplerTests

namespace RealFP.Examples.LPKeplerTests

/-! ### Linear split trees -/

def tri : RatLP := parse "realfp-lp-data 1
vars 2
boxall 0 1
row le 1 0:1 1:2
row le 1 0:2 1:1
row le -0.9 0:-1 1:-1
"

def lY : String := "y 3fe5555555555555 0000000000000000 3ff0000000000000 3fd5555555555555"
def rY : String := "y 0000000000000000 3fe5555555555555 3ff0000000000000 3fd5555555555555"

example : (parseTree? ("realfp-lpt-cert 1\nsplit 0 0:1 1:-1\n" ++ lY ++ "\n" ++ rY)).isSome = true := by
  native_decide
example : (parseTree ("split 0 0:1 1:-1\n" ++ lY ++ "\n" ++ rY)).leaves = 2 := by native_decide
/-- Truncated or trailing input is rejected. -/
example : (parseTree? ("split 0 0:1 1:-1\n" ++ lY)).isNone = true := by native_decide
example : (parseTree? (lY ++ "\n" ++ rY)).isNone = true := by native_decide
/-- Round trip. -/
example : (parseTree? (parseTree ("split 0 0:1 1:-1\n" ++ lY ++ "\n" ++ rY)).toText).isSome = true := by
  native_decide
/-- Swapped leaves fail; `treeFail` names the first failing leaf. -/
example : checkTree tri (parseTree ("split 0 0:1 1:-1\n" ++ rY ++ "\n" ++ lY)) = false := by native_decide
example : (treeFail tri (parseTree ("split 0 0:1 1:-1\n" ++ rY ++ "\n" ++ lY))).map (·.1) = some 0 := by
  native_decide
/-- With `t = 4/5` the left leaf no longer closes (bound `2/3 - 0.9 + 4/15 > 0`). -/
example : checkTree tri (parseTree ("split 4/5 0:1 1:-1\n" ++ lY ++ "\n" ++ rY)) = false := by native_decide
/-- A depth-2 tree (a variable split under the linear one); leaves have 4 and 5 multipliers. -/
example : checkTree tri (parseTree ("split 0 0:1 1:-1\nsplit 1/2 0:1\n" ++ lY ++ " 0000000000000000\n" ++
    lY ++ " 0000000000000000\n" ++ rY)) = true := by native_decide

end RealFP.Examples.LPKeplerTests

namespace RealFP.Examples.LPKeplerTests

/-! ### Checked bounds (`#eval`-able) and `(bound := true)` -/

def small : RatLP := parse "realfp-lp-data 1
vars 2
boxall 0 10
row le 4 0:1
row le 12 1:2
row le 18 0:3 1:2
obj 0:3 1:5
"

def ySmall : FloatArray := parseFloats "0000000000000000 3ff8000000000000 3ff0000000000000"

example : leBound small ySmall = 36 := by native_decide
example : infBound (parseMany two)[0]! (parseFloats "3ff0000000000000") < 0 := by native_decide

theorem small_le : ∀ x, small.inBox x → small.feasible x → small.objVal x ≤ 36.0000001 := by
  realfp_lp (bound := true) (cert := "y 0000000000000000 3ff8000000000000 3ff0000000000000")

theorem two0_inf : ¬ ∃ x, (parseMany two)[0]!.inBox x ∧ (parseMany two)[0]!.feasible x := by
  realfp_lp (bound := true) (cert := "y 3ff0000000000000")

end RealFP.Examples.LPKeplerTests
