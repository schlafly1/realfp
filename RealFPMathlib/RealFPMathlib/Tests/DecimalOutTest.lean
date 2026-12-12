/-
Tests for the directed decimal output (`Interval64/Display.lean`: `decimalOfRatDir`,
`decimalOfFloatDown/Up`, `toStringOutward`, `commonDecimal`, `toStringCommon`).

The numeric core is proved in `RealFPMathlib/DecimalOut.lean` (`decVal_down_le`, `decVal_up_ge`,
`toSet_subset_outward`); the formatting of the triple `(neg, m, e)` into a string is **tested** here
by reading each string back exactly (`ratOfDecimal?`, an independent parser) and comparing it with
the exact rational, on fixed examples and on pseudo-random rationals and doubles (all bit patterns,
so subnormals, huge and tiny values are included). `#guard` only: no axioms.
-/
import RealFPMathlib.DecimalOut

open Interval64

namespace RealFP.Tests.DecimalOut

/-- Exact value of a decimal string `[-]ddd[.ddd][e[-]ddd]` (independent of the formatter). -/
def ratOfDecimal? (s : String) : Option Rat := do
  let cs := s.toList
  let (neg, cs) := match cs with | '-' :: r => (true, r) | r => (false, r)
  let (mant, ex) := match cs.splitOn 'e' with
    | [m] => (m, [])
    | [m, x] => (m, if x.isEmpty then ['x'] else x)
    | _ => ([], ['x'])
  let (exNeg, exd) := match ex with | '-' :: r => (true, r) | r => (false, r)
  if !exd.all Char.isDigit then none else
  let exv : Int := (String.ofList exd).toNat?.getD 0
  let exv := if exNeg then -exv else exv
  let (ip, fp) := match mant.splitOn '.' with
    | [i] => (i, [])
    | [i, f] => (i, f)
    | _ => ([], ['x'])
  if ip.isEmpty || !(ip ++ fp).all Char.isDigit then none else
  let digits := (String.ofList (ip ++ fp)).toNat?.getD 0
  let v : Rat := (digits : Rat) * (10 : Rat) ^ (exv - fp.length)
  return (if neg then -v else v)

#guard ratOfDecimal? "0" == some 0
#guard ratOfDecimal? "-0.25" == some (-1 / 4)
#guard ratOfDecimal? "1.5e3" == some 1500
#guard ratOfDecimal? "-7e-9" == some (-7 / 10 ^ 9)
#guard ratOfDecimal? "0.0001" == some (1 / 10 ^ 4)
#guard ratOfDecimal? "1e" == none
#guard ratOfDecimal? "inf" == none

/-- For a rational: both directed strings are exactly the value of the proved triple, are on the right
side, and (if `q` is not representable) are at most one unit of the last digit apart. -/
def checkQ (q : Rat) (sig : Nat) : Bool :=
  let dn := decimalOfRatDir q sig false
  let up := decimalOfRatDir q sig true
  match ratOfDecimal? dn, ratOfDecimal? up with
  | some a, some b =>
    a == decVal sig (decParts q sig (dirRnd false)) && b == decVal sig (decParts q sig (dirRnd true)) &&
    a ≤ q && q ≤ b &&
    -- tight: the gap is at most 10^(1-sig) relative
    (b - a ≤ (10 : Rat) ^ (1 - (max sig 1 : Int)) * (if q < 0 then -q else q))
  | _, _ => false

def fixedQs : List Rat :=
  [0, 1, -1, 1 / 3, -1 / 3, 2 / 3, -2 / 3, 1 / 10, -1 / 10, 9 / 10, 99 / 100, 999999 / 1000000,
   -(999999 / 1000000), 123456789 / 1000, 10 ^ 20, -(10 ^ 20), 10 ^ 25 + 1, 1 / 10 ^ 6, 1 / 10 ^ 7,
   -(7 / 10 ^ 9), 3141592653589793 / 10 ^ 15, 10 ^ 300, 1 / 10 ^ 320, 1 / 2 ^ 1074, -(1 / 2 ^ 1074),
   5 / 2, 25 / 100, 995 / 1000, 9995 / 10000]

#guard fixedQs.all fun q => [1, 2, 3, 5, 10, 17, 20].all (checkQ q ·)
#guard checkQ (1 / 3) 0  -- sig = 0 is treated as 1

-- documented values
#guard decimalOfRatDir (1 / 3) 3 false == "0.333"
#guard decimalOfRatDir (1 / 3) 3 true == "0.334"
#guard decimalOfRatDir (-(1 / 3)) 3 false == "-0.334"
#guard decimalOfRatDir (-(1 / 3)) 3 true == "-0.333"
#guard decimalOfRatDir (1 / 10) 3 false == "0.1"
#guard decimalOfRatDir (1 / 10) 3 true == "0.1"
#guard decimalOfRatDir (99 / 100) 1 true == "1"       -- carry: 0.99 → 1
#guard decimalOfRatDir (99 / 100) 1 false == "0.9"
#guard decimalOfRatDir (-(99 / 100)) 1 false == "-1"
#guard decimalOfRatDir (123456789 / 1000) 3 true == "1.24e5"
#guard decimalOfRatDir 0 5 true == "0"
#guard decimalOfRat (1 / 3) 3 == "0.333"
#guard decimalOfRat (2 / 3) 3 == "0.667"
#guard decimalOfRat (5 / 2) 1 == "3"          -- half up, unchanged

/-- Pseudo-random 64-bit generator. -/
def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Random rational (up to ~90-bit numerator / denominator, either sign). -/
def rndQ (s : UInt64) : Rat × UInt64 :=
  let s1 := lcg s
  let s2 := lcg s1
  let s3 := lcg s2
  let nb := (s1 >>> 40).toNat % 90 + 1
  let n : Int := ((s2.toNat * s3.toNat) % (2 ^ nb) : Nat)
  let db := (s1 >>> 20).toNat % 90
  let d : Nat := (s3.toNat % (2 ^ db)) + 1
  let sgn : Int := if s1 % 2 == 0 then 1 else -1
  (((sgn * n : Int) : Rat) / (d : Rat), s3)

def randomQs (cnt : Nat) (seed : UInt64) : Bool := Id.run do
  let mut s := seed
  for _ in [0:cnt] do
    let (q, s') := rndQ s
    s := s'
    for sig in [1, 2, 3, 6, 17] do
      if !checkQ q sig then return false
  return true

#guard randomQs 1500 12345

/-- Doubles: strings from `decimalOfFloatDown/Up` bracket the exact value of the double. -/
def checkF (f : Float) (sig : Nat) : Bool :=
  match Spec.bitsToRat? f.toBits with
  | none => decimalOfFloatDown f sig == decimalOfFloat f sig && decimalOfFloatUp f sig == decimalOfFloat f sig
  | some q =>
    match ratOfDecimal? (decimalOfFloatDown f sig), ratOfDecimal? (decimalOfFloatUp f sig) with
    | some a, some b => a ≤ q && q ≤ b && (a == q || b == q || a < b)
    | _, _ => false

def randomFloats (cnt : Nat) (seed : UInt64) : Bool := Id.run do
  let mut s := seed
  for _ in [0:cnt] do
    s := lcg s
    let f := Float.ofBits (s ^^^ (s >>> 29))
    -- NaN / ±inf are part of the sample space (about 1 in 2048 each): they must print as themselves
    for sig in [1, 4, 9, 17] do
      if !checkF f sig then return false
  return true

#guard randomFloats 3000 99

/-- Intervals from two random doubles: the outward strings enclose the exact endpoints, and the common
string (when there is one) is the nearest-rounded value of both endpoints at its digit count, and
there is no longer common prefix. -/
def checkI (X : Interval64) : Bool :=
  let out :=
    match Spec.bitsToRat? X.lo.toBits, Spec.bitsToRat? X.hi.toBits with
    | some l, some h =>
      let s := X.toStringOutward 17
      s == s!"[{decimalOfFloatDown X.lo 17}, {decimalOfFloatUp X.hi 17}]" &&
      (ratOfDecimal? (decimalOfFloatDown X.lo 17)).any (· ≤ l) &&
      (ratOfDecimal? (decimalOfFloatUp X.hi 17)).any (h ≤ ·)
    | _, _ => true
  let com :=
    match X.commonDecimal with
    | some (s, k) =>
      decimalOfFloatZ X.lo k == s && decimalOfFloatZ X.hi k == s && 1 ≤ k && k ≤ 17 &&
      (k == 17 || decimalOfFloatZ X.lo (k + 1) != decimalOfFloatZ X.hi (k + 1)) &&
      X.toStringCommon == s
    | none =>
      X.toStringCommon == X.toStringOutward 17 &&
      (List.range 17).all fun i => decimalOfFloatZ X.lo (i + 1) != decimalOfFloatZ X.hi (i + 1)
  out && com

def randomIntervals (cnt : Nat) (seed : UInt64) : Bool := Id.run do
  let mut s := seed
  for _ in [0:cnt] do
    s := lcg s
    let a := Float.ofBits (s ^^^ (s >>> 29))
    s := lcg s
    -- b near a (shares leading digits) half of the time
    let b := if s % 2 == 0 then Float.ofBits (a.toBits + (s >>> 50)) else Float.ofBits (s ^^^ (s >>> 29))
    let X : Interval64 := if a ≤ b || a.isNaN || b.isNaN then ⟨a, b⟩ else ⟨b, a⟩
    if !checkI X then return false
  return true

#guard randomIntervals 3000 7

-- examples
#guard (0.1 : Interval64).toStringOutward == "[0.099999999999999991, 0.10000000000000001]"
#guard (0.1 : Interval64).toStringOutward 6 == "[0.0999999, 0.100001]"
#guard (0.1 : Interval64).toStringCommon == "0.1"
#guard (0.1 : Interval64).commonDecimal == some ("0.1", 15)
#guard (Interval64.mk 3.14159 3.1416).toStringCommon == "3.1416"
#guard (Interval64.mk 0.5 0.5).toStringCommon == "0.5"
#guard (Interval64.mk 0.1 0.1).toStringCommon == "0.10000000000000001"
#guard (Interval64.mk 1 2).toStringCommon == "[1, 2]"
#guard (Interval64.mk (-1e-10) 2e-10).toStringCommon == "[-1.0000000000000001e-10, 2.0000000000000001e-10]"
#guard (Interval64.mk (-0.0) 0.0).toStringCommon == "0"
#guard (Interval64.mk (-0.0) 0.0).toStringOutward == "[-0, 0]"
#guard (Interval64.mk 0.9999999999999999 1.0000000000000002).toStringCommon == "1"
#guard (Interval64.mk (-1.0 / 0.0) 3).toStringOutward == "[-inf, 3]"
#guard (Interval64.mk (-1.0 / 0.0) 3).toStringCommon == "[-inf, 3]"
#guard (Interval64.mk 1 (1.0 / 0.0)).toStringOutward == "[1, inf]"
#guard Interval64.invalid.toStringOutward == "[NaN, NaN]"
#guard Interval64.invalid.toStringCommon == "[NaN, NaN]"
#guard (Interval64.mk 5e-324 5e-324).toStringOutward == "[4.9406564584124654e-324, 4.9406564584124655e-324]"
#guard decimalOfFloatDown (-0.1) 5 == "-0.10001"
#guard decimalOfFloatUp (-0.1) 5 == "-0.1"
#guard decimalOfFloatDown 0.1 == "0.1"
#guard decimalOfFloatUp 0.1 == "0.10000000000000001"

end RealFP.Tests.DecimalOut
