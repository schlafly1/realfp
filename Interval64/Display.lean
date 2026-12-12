/-
Readable, full-precision display of `Interval64` values.

`#eval X` prints `[lo, hi]` with each endpoint rounded to nearest at 17 significant digits,
which is enough for the decimal to read back as exactly the same double (so the two ends of
`(0.1 : Interval64)` print differently). For exact values use `X.exact` (endpoints as
rationals) and `X.widthRat`. Display only: nothing here is used by the arithmetic or proofs.

Decimal output with a direction:
* `decimalOfRatDir q sig up`, `decimalOfFloatDown f sig`, `decimalOfFloatUp f sig`: the decimal
  with `sig` significant digits rounded toward −∞ / +∞ (so the string is ≤ / ≥ the exact value).
* `X.toStringOutward sig`: `[lo↓, hi↑]`, a decimal interval that encloses `X`.
* `X.toStringCommon`: one string, the most significant digits on which `lo` and `hi` (each
  rounded to nearest) agree. A rounded value, **not** an enclosure.
The numeric core (the `(neg, mantissa, exponent)` triple before formatting) is proved sound in
`RealFPMathlib/DecimalOut.lean`; the string formatting is tested.

More formats (hex, shortest round-trip, exact when short; `FloatFormat`, `formatFloat`): see
`Interval64/FloatFormat.lean`.
-/
import Interval64.Interval

namespace Interval64

/-- `⌊log₁₀ (n/d)⌋` for `n, d > 0`: start from the digit counts, then correct. -/
def decExp (n d : Nat) : Int := Id.run do
  let mut e : Int := ((toString n).length : Int) - ((toString d).length : Int)
  let ge (k : Int) : Bool :=  -- n/d ≥ 10^k
    if k ≥ 0 then n ≥ d * 10 ^ k.toNat else n * 10 ^ (-k).toNat ≥ d
  for _ in [0:4] do
    if !ge e then e := e - 1
  for _ in [0:4] do
    if ge (e + 1) then e := e + 1
  return e

/-- Integer rounding of `num/den` to nearest, ties up (used by `decimalOfRat`). -/
def divRoundHalfUp (num den : Nat) : Nat := (2 * num + den) / (2 * den)
/-- `⌊num/den⌋`. -/
def divFloor (num den : Nat) : Nat := num / den
/-- `⌈num/den⌉` (for `den > 0`). -/
def divCeil (num den : Nat) : Nat := (num + den - 1) / den

/-- Scale `n/d` to `sig` digits at decimal exponent `e` (`10^e ≤ n/d < 10^(e+1)` for the usual
`e = decExp n d`) and round the scaled value to an integer with `rnd`: returns `(m, e')` with
`m ≈ (n/d)·10^(sig-1-e')`, `10^(sig-1) ≤ m < 10^sig`. If rounding carries to `10^sig`, the
mantissa is rounded again by `rnd m 10` (exact in that case) and the exponent goes up by one.
Soundness of the directed versions does not depend on `e` (see `DecimalOut.lean`). -/
def decMant (n d sig : Nat) (e : Int) (rnd : Nat → Nat → Nat) : Nat × Int :=
  let k : Int := (sig : Int) - 1 - e
  let (num, den) := if k ≥ 0 then (n * 10 ^ k.toNat, d) else (n, d * 10 ^ (-k).toNat)
  let m := rnd num den
  if m ≥ 10 ^ sig then (rnd m 10, e + 1) else (m, e)

/-- `(neg, m, e)`: `q ≈ (-1)^neg · m · 10^(e-(sig-1))`, `sig` digits (at least 1), the magnitude
rounded by `rnd neg` (which gets the sign so that directed modes can flip). For `q = 0` the
triple is `(false, 0, 0)`. -/
def decParts (q : Rat) (sig : Nat) (rnd : Bool → Nat → Nat → Nat) : Bool × Nat × Int :=
  if q == 0 then (false, 0, 0) else
  let sig := max sig 1
  let neg := q < 0
  let a := if neg then -q else q
  let n := a.num.natAbs
  let d := a.den
  let (m, e) := decMant n d sig (decExp n d) (rnd neg)
  (neg, m, e)

/-- The rational value of the triple `(neg, m, e)` printed with `sig` digits. -/
def decVal (sig : Nat) (p : Bool × Nat × Int) : Rat :=
  (if p.1 then -1 else 1) * (p.2.1 : Rat) * (10 : Rat) ^ (p.2.2 - ((max sig 1 : Nat) - 1 : Int))

/-- Format `(neg, m, e)` (`m` with `sig` digits): fixed notation for exponents `-5 ≤ e < sig`,
`d.ddde±x` otherwise, trailing zeros dropped. -/
def decFmt (neg : Bool) (m : Nat) (e : Int) (sig : Nat) : String :=
  let s := toString m
  let strip (t : String) : String := String.ofList (t.toList.reverse.dropWhile (· == '0')).reverse
  let body :=
    if -5 ≤ e ∧ e < sig then
      if e ≥ 0 then
        let ip := String.ofList (s.toList.take (e.toNat + 1))
        let fp := strip (String.ofList (s.toList.drop (e.toNat + 1)))
        if fp.isEmpty then ip else ip ++ "." ++ fp
      else
        "0." ++ "".pushn '0' ((-e).toNat - 1) ++ strip s
    else
      let fp := strip (String.ofList (s.toList.drop 1))
      String.ofList (s.toList.take 1) ++ (if fp.isEmpty then "" else "." ++ fp) ++ "e" ++
        (if e < 0 then "-" else "") ++ toString e.natAbs
  (if neg then "-" else "") ++ body

/-- Decimal string of a rational with `sig` significant digits, magnitude rounded by `rnd`. -/
def decimalOfRatWith (q : Rat) (sig : Nat) (rnd : Bool → Nat → Nat → Nat) : String :=
  if q == 0 then "0" else
  let (neg, m, e) := decParts q sig rnd
  decFmt neg m e (max sig 1)

/-- Decimal string of a rational with `sig` significant digits (round half up), in fixed
notation for exponents `-5 ≤ e < sig` and `d.ddde±x` otherwise; trailing zeros are dropped. -/
def decimalOfRat (q : Rat) (sig : Nat := 17) : String :=
  decimalOfRatWith q sig (fun _ => divRoundHalfUp)

/-- The rounding of the magnitude that rounds the signed value toward +∞ (`up`) or −∞. -/
def dirRnd (up : Bool) (neg : Bool) : Nat → Nat → Nat :=
  if up != neg then divCeil else divFloor

/-- Decimal string of a rational with `sig` significant digits rounded **toward −∞** (`up = false`)
or **toward +∞** (`up = true`): the printed number is ≤ (resp. ≥) `q`, for negative `q` too. It is
the closest such decimal, equal to `q` when `q` has at most `sig` digits. Same format as
`decimalOfRat`. -/
def decimalOfRatDir (q : Rat) (sig : Nat) (up : Bool) : String :=
  decimalOfRatWith q sig (dirRnd up)

/-- A double as a decimal with `sig` significant digits (17 by default: reads back exactly);
`NaN`, `inf`, `-inf`, `-0` for the special values. -/
def decimalOfFloat (f : Float) (sig : Nat := 17) : String :=
  if f.isNaN then "NaN"
  else if f.isInf then (if f < 0 then "-inf" else "inf")
  else match Spec.bitsToRat? f.toBits with
    | some q => if q == 0 && f.toBits ≥ 0x8000000000000000 then "-0" else decimalOfRat q sig
    | none => "NaN"

/-- A double rounded to `sig` digits toward −∞ (`up = false`) or +∞. Special values print as
themselves, whatever the direction: `NaN`, `inf`, `-inf` (so `lo = -inf` stays `-inf`), and
`-0` stays `-0` (it equals `0`); every finite nonzero value gives a decimal on the right side. -/
def decimalOfFloatDir (f : Float) (sig : Nat) (up : Bool) : String :=
  if f.isNaN then "NaN"
  else if f.isInf then (if f < 0 then "-inf" else "inf")
  else match Spec.bitsToRat? f.toBits with
    | some q => if q == 0 && f.toBits ≥ 0x8000000000000000 then "-0" else decimalOfRatDir q sig up
    | none => "NaN"

/-- `f` rounded **down** (toward −∞) to `sig` significant digits: the decimal is ≤ `f`. -/
def decimalOfFloatDown (f : Float) (sig : Nat := 17) : String := decimalOfFloatDir f sig false
/-- `f` rounded **up** (toward +∞) to `sig` significant digits: the decimal is ≥ `f`. -/
def decimalOfFloatUp (f : Float) (sig : Nat := 17) : String := decimalOfFloatDir f sig true

/-- `[lo, hi]` with 17 significant digits per endpoint. -/
protected def toString (X : Interval64) : String := s!"[{decimalOfFloat X.lo}, {decimalOfFloat X.hi}]"

/-- `[lo↓, hi↑]`: `lo` rounded down and `hi` rounded up to `sig` significant digits (17 by
default), so the printed decimal interval encloses `X` (`↓`/`↑` are not printed). `lo = -inf`
prints `-inf`, `hi = inf` prints `inf`, `-0` prints `-0`, an invalid interval prints
`[NaN, NaN]`. -/
def toStringOutward (X : Interval64) (sig : Nat := 17) : String :=
  s!"[{decimalOfFloatDown X.lo sig}, {decimalOfFloatUp X.hi sig}]"

/-- `decimalOfFloat` with `-0` printed as `0` (used to compare the two ends). -/
def decimalOfFloatZ (f : Float) (sig : Nat) : String :=
  let s := decimalOfFloat f sig
  if s == "-0" then "0" else s

/-- The common decimal of `X`: the **largest** `s ≤ maxSig` (default 17) such that `lo` and `hi`,
each rounded to nearest at `s` significant digits, print as the same string (`±0` count as equal);
returns the string and `s`. `none` if they never agree (even at 1 digit), or an endpoint is NaN. -/
def commonDecimal (X : Interval64) (maxSig : Nat := 17) : Option (String × Nat) :=
  if X.lo.isNaN || X.hi.isNaN then none else
  (List.range maxSig).findSome? fun i =>
    let s := maxSig - i
    let a := decimalOfFloatZ X.lo s
    if a == decimalOfFloatZ X.hi s then some (a, s) else none

/-- One decimal string for `X`: the most significant digits on which `lo` and `hi` agree (see
`commonDecimal`); a point interval prints its full 17-digit value (trailing zeros dropped). If they
never agree it falls back to the outward form `[lo↓, hi↑]` at `maxSig` digits. This is a *rounded
value* (each endpoint rounded to nearest), not an enclosure: use `toStringOutward` for that. -/
def toStringCommon (X : Interval64) (maxSig : Nat := 17) : String :=
  match commonDecimal X maxSig with
  | some (s, _) => s
  | none => X.toStringOutward maxSig

/-- Exact endpoints as rationals (`none` for an infinite or NaN endpoint). -/
def exact (X : Interval64) : Option Rat × Option Rat :=
  (Spec.bitsToRat? X.lo.toBits, Spec.bitsToRat? X.hi.toBits)

/-- Exact width `hi - lo` as a rational (`none` if an endpoint is infinite or NaN). -/
def widthRat (X : Interval64) : Option Rat :=
  match X.exact with
  | (some l, some h) => some (h - l)
  | _ => none

instance (priority := high) : Repr Interval64 := ⟨fun X _ => .text X.toString⟩
instance : ToString Interval64 := ⟨Interval64.toString⟩

end Interval64
