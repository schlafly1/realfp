/-
Tests for the output formats of `Interval64/FloatFormat.lean` (`hexOfFloat`, `parseHex?`,
`shortestOfFloat`, `exactDecimal?`, `exactOrElse`, `formatFloat`, `toStringWith`, `parseFloat?`).

Proved in `RealFPMathlib/FloatFormat.lean`: hex read-back (bit equality), the shortest decimal is in the
round-to-nearest interval (so the double is the nearest one), the exact form is exact. Tested here:
the strings (read back exactly with `ratOfDecimal?` and compared with the proved numbers), read-back
through `parseFloat?` and through Lean's own `Float.ofScientific`, minimality of the shortest form
(one digit fewer, rounded down or up, never reads back), fixed expected strings (C `%a` / Python
`float.hex` / Python `repr` conventions), all powers of two, subnormals, and random bit patterns.
`#guard` only: no axioms.
-/
import RealFPMathlib.FloatFormat
import RealFPMathlib.Tests.DecimalOutTest

open Interval64 Interval64.FloatFormat
open RealFP.Tests.DecimalOut (ratOfDecimal? lcg)

namespace RealFP.Tests.FloatFormat

/-- Lean's core reader: `Float.ofScientific` of the decimal text (independent of `parseFloat?`). -/
def leanRead? (s : String) : Option Float := do
  let cs := s.toList
  let (neg, cs) := match cs with | '-' :: r => (true, r) | r => (false, r)
  let (mant, ex) := match cs.splitOn 'e' with
    | [m] => (m, [])
    | [m, x] => (m, x)
    | _ => ([], [])
  let (exNeg, exd) := match ex with | '-' :: r => (true, r) | r => (false, r)
  let exv : Int := (String.ofList exd).toNat?.getD 0
  let exv := if exNeg then -exv else exv
  let (ip, fp) := match mant.splitOn '.' with
    | [i] => (i, [])
    | [i, f] => (i, f)
    | _ => ([], [])
  let digits ← (String.ofList (ip ++ fp)).toNat?
  let e := exv - fp.length
  let v : Float := if e < 0 then Float.ofScientific digits true e.natAbs else Float.ofScientific digits false e.toNat
  return (if neg then -v else v)

def bitsOf? (o : Option Float) : Option UInt64 := o.map Float.toBits

/-! ### Fixed strings -/

#guard hexOfFloat 1.0 == "0x1p+0"
#guard hexOfFloat 1.25 == "0x1.4p+0"
#guard hexOfFloat (-0.1) == "-0x1.999999999999ap-4"
#guard hexOfFloat 0.1 true == "0x1.999999999999ap-4"
#guard hexOfFloat 1.25 true == "0x1.4000000000000p+0"      -- Python float.hex
#guard hexOfFloat 0.0 == "0x0p+0"                           -- C printf("%a", 0.0)
#guard hexOfFloat 0.0 true == "0x0.0p+0"                    -- Python
#guard hexOfFloat (-0.0) == "-0x0p+0"
#guard hexOfFloat 5e-324 == "0x0.0000000000001p-1022"
#guard hexOfFloat 2.2250738585072009e-308 == "0x0.fffffffffffffp-1022"
#guard hexOfFloat 2.2250738585072014e-308 == "0x1p-1022"
#guard hexOfFloat 1.7976931348623157e308 == "0x1.fffffffffffffp+1023"
#guard hexOfFloat (1.0 / 0.0) == "inf"
#guard hexOfFloat (-1.0 / 0.0) == "-inf"
#guard hexOfFloat (0.0 / 0.0) == "NaN"
#guard hexOfFloat 3.0 == "0x1.8p+1"
#guard hexOfFloat 0.5 == "0x1p-1"

#guard shortestOfFloat 1.25 == "1.25"
#guard shortestOfFloat 3.0 == "3"
#guard shortestOfFloat 0.1 == "0.1"
#guard shortestOfFloat (-0.1) == "-0.1"
#guard shortestOfFloat 100.0 == "100"
#guard shortestOfFloat 1e23 == "1e23"
#guard shortestOfFloat 1e22 == "1e22"
#guard shortestOfFloat 5e-324 == "5e-324"
#guard shortestOfFloat 2.2250738585072014e-308 == "2.2250738585072014e-308"
#guard shortestOfFloat 2.2250738585072009e-308 == "2.225073858507201e-308"
#guard shortestOfFloat 1.7976931348623157e308 == "1.7976931348623157e308"
#guard shortestOfFloat 3.141592653589793 == "3.141592653589793"
#guard shortestOfFloat 0.0001 == "0.0001"
#guard shortestOfFloat 0.00001 == "0.00001"
#guard shortestOfFloat 0.000001 == "1e-6"
#guard exactDecimal? (2.0 ^ 70) 30 == some "1.180591620717411303424e21"
#guard exactDecimal? (2.0 ^ 55) == some "36028797018963968"
#guard shortestOfFloat 9007199254740993.0 == "9007199254740992"
#guard shortestOfFloat (0.1 + 0.2) == "0.30000000000000004"
#guard shortestOfFloat 0.0 == "0"
#guard shortestOfFloat (-0.0) == "-0"
#guard shortestOfFloat (1.0 / 0.0) == "inf"
#guard shortestOfFloat (0.0 / 0.0) == "NaN"

#guard exactDecimal? 1.25 == some "1.25"
#guard exactDecimal? 0.1 == none
#guard exactDecimal? 0.1 55 == some "0.1000000000000000055511151231257827021181583404541015625"
#guard exactDecimal? 1e22 == some "1e22"
#guard exactDecimal? 1e23 == none
#guard exactDecimal? 1e23 24 == some "9.9999999999999991611392e22"
#guard exactDecimal? (-0.0) == some "-0"
#guard exactDecimal? (1.0 / 0.0) == none
#guard exactDecimal? 5e-324 == none
#guard exactOrElse 0.1 == "0.10000000000000001"
#guard exactOrElse 0.1 17 .shortest == "0.1"
#guard exactOrElse 0.1 17 .hex == "0x1.999999999999ap-4"
#guard exactOrElse (1.0 / 0.0) == "inf"
#guard exactOrElse 1.5 == "1.5"

#guard (0.1 : Interval64).toStringWith .dec17 == (0.1 : Interval64).toString
#guard (0.1 : Interval64).toStringWith .shortest == "[0.09999999999999999, 0.1]"
#guard (0.1 : Interval64).toStringWith (.exact 17 .hex) == "[0x1.9999999999999p-4, 0x1.999999999999ap-4]"
#guard (0.1 : Interval64).toStringWith .hex == "[0x1.9999999999999p-4, 0x1.999999999999ap-4]"
#guard (Interval64.mk 1 2).toStringWith .exact == "[1, 2]"

/-! ### Hex input -/

def hexIn (s : String) : Option String := (parseHexBits? s).map (hexOfBits ·)

#guard hexIn "0x1.8p1" == some "0x1.8p+1"
#guard hexIn "0X1.8P+1" == some "0x1.8p+1"
#guard hexIn "+0x1.4000000000000p+0" == some "0x1.4p+0"
#guard hexIn "-0x.8p0" == some "-0x1p-1"
#guard hexIn "0x10" == some "0x1p+4"
#guard hexIn "0x1.p0" == some "0x1p+0"
#guard hexIn "0x0.0p+0" == some "0x0p+0"
#guard hexIn "-0x0p+0" == some "-0x0p+0"
#guard hexIn "0x1p-1074" == some "0x0.0000000000001p-1022"
#guard hexIn "0x1p-1075" == some "0x0p+0"                      -- tie: to even (0)
#guard hexIn "0x1.8p-1074" == some "0x0.0000000000002p-1022"    -- tie: to even (2)
#guard hexIn "0x1.0000000000000801p0" == some "0x1.0000000000001p+0"
#guard hexIn "0x1.00000000000008p0" == some "0x1p+0"            -- tie: to even
#guard hexIn "0x1.00000000000018p0" == some "0x1.0000000000002p+0"
#guard hexIn "0x1.fffffffffffff8p1023" == some "inf"           -- rounds past the largest
#guard hexIn "0x1p1024" == some "inf"
#guard hexIn "0x1.fffffffffffff7p1023" == some "0x1.fffffffffffffp+1023"
#guard hexIn "0x1.ffffffffffffffp-1023" == some "0x1p-1022"    -- subnormal carries to normal
#guard hexIn "inf" == some "inf"
#guard hexIn "-Infinity" == some "-inf"
#guard hexIn "nan" == some "NaN"
#guard hexIn "0xp1" == none
#guard hexIn "0x1q" == none
#guard hexIn "1.5" == none
#guard hexIn "0x1p" == none

/-! ### Reading decimals with `parseFloat?` -/

#guard bitsOf? (parseFloat? "0.1") == some (0.1 : Float).toBits
#guard bitsOf? (parseFloat? "-0") == some (-0.0 : Float).toBits
#guard bitsOf? (parseFloat? "1e23") == some (1e23 : Float).toBits
#guard bitsOf? (parseFloat? "2.4703282292062328e-324") == some (5e-324 : Float).toBits  -- just above the tie
#guard bitsOf? (parseFloat? "2.4703282292062327e-324") == some (0.0 : Float).toBits     -- just below
#guard bitsOf? (parseFloat? "1.7976931348623158e308") == some (1.7976931348623157e308 : Float).toBits
#guard bitsOf? (parseFloat? "1.7976931348623159e308") == some (1.0 / 0.0 : Float).toBits
#guard bitsOf? (parseFloat? "0x1.4p+0") == some (1.25 : Float).toBits
#guard bitsOf? (parseFloat? "inf") == some (1.0 / 0.0 : Float).toBits
#guard (parseFloat? "abc").isNone
#guard (parseFloat? "1.2.3").isNone

/-! ### Checks on one double -/

/-- Everything we can check for one bit pattern. -/
def checkBits (b : UInt64) : Bool :=
  let f := Float.ofBits b
  let b := f.toBits   -- canonical NaN
  let nan := expField b == 2047 && fracField b != 0
  let fin := expField b != 2047
  -- dec17 is the old default, unchanged
  formatFloat .dec17 f == decimalOfFloat f &&
  -- hex: both styles read back to the same bits (NaN to the canonical NaN)
  (nan || (parseHexBits? (hexOfBits b) == some b && parseHexBits? (hexOfBits b true) == some b)) &&
  (!fin || magIndex b == 0 ||
    -- shortest: the string is the proved number, reads back (both readers), and is minimal
    (let p := shortestParts b
     let s := shortestOfFloat f
     ratOfDecimal? s == some (partsVal p) &&
     bitsOf? (parseFloat? s) == some b &&
     bitsOf? (leanRead? s) == some b &&
     p.2.2.2 ≤ 17 &&
     (p.2.2.2 == 1 ||
       (bitsOf? (parseFloat? (decimalOfFloatDown f (p.2.2.2 - 1))) != some b &&
        bitsOf? (parseFloat? (decimalOfFloatUp f (p.2.2.2 - 1))) != some b)) &&
     -- exact: the string is the exact value; there when it has at most 17 digits
     (let q := exactParts b
      let ex := Spec.bitsToRat? b
      match exactDecimal? f 800 with
      | some t => ratOfDecimal? t == ex && partsVal q == ex.getD 0 &&
          ((exactDecimal? f).isSome == decide (q.2.2.2 ≤ 17)) &&
          (q.2.2.2 ≤ 17 || exactOrElse f == decimalOfFloat f)
      | none => false)))

def randomBits (cnt : Nat) (seed : UInt64) : Bool := Id.run do
  let mut s := seed
  for _ in [0:cnt] do
    s := lcg s
    if !checkBits (s ^^^ (s >>> 29)) then return false
  return true

#guard randomBits 2000 2026

/-- Small exponents (subnormals and near-normal), large exponents, all powers of two, ±0, ±inf,
NaN, the largest and smallest doubles, and their neighbours. -/
def edgeBits : List UInt64 :=
  [0, 1, 2, 3, 0xFFFFFFFFFFFFF, 0x10000000000000, 0x10000000000001, 0x7FEFFFFFFFFFFFFF,
   0x7FEFFFFFFFFFFFFE, 0x7FF0000000000000, 0x7FF8000000000000, 0x8000000000000000,
   0x8000000000000001, 0xFFEFFFFFFFFFFFFF, 0xFFF0000000000000, 0x3FF0000000000000,
   0x3FEFFFFFFFFFFFFF, 0x3FF0000000000001, 0x3FB999999999999A, 0x44B52D02C7E14AF6,
   0x4340000000000001, 0x0000000000000400]

#guard edgeBits.all checkBits
#guard (List.range 2046).all fun e => checkBits (UInt64.ofNat ((e + 1) * 2 ^ 52))   -- 2^-1022 … 2^1023
#guard (List.range 52).all fun k => checkBits (UInt64.ofNat (2 ^ k))                  -- subnormal powers
#guard (List.range 300).all fun k => checkBits (UInt64.ofNat (k * 7919 + 1))           -- small subnormals

end RealFP.Tests.FloatFormat
