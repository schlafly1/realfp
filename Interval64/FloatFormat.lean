/-
Choice of double → text formats, beside the 17-digit `decimalOfFloat` of `Interval64/Display.lean`
(which stays the default `#eval`/`toString` format; nothing here changes existing output).

* `hexOfFloat f (pad := false)`: C99 `%a` hex float, e.g. `0x1.4p+0`, `-0x1.999999999999ap-4`,
  `0x0.0000000000001p-1022` (subnormals, as glibc and Python), `0x0p+0`, `-0x0p+0`. Exact: the text
  is the bits. `pad := true` gives Python's `float.hex` form (`0x1.4000000000000p+0`, `0x0.0p+0`).
  `NaN`, `inf`, `-inf` as in `decimalOfFloat`.
* `parseHex? s` / `parseHexBits? s`: reads hex floats (both styles, any number of hex digits, upper
  or lower case, optional sign, optional `p` exponent; round to nearest even if there are more than 53
  significant bits) and `inf`/`infinity`/`nan`. Proved (`RealFPMathlib/FloatFormat.lean`):
  `parseHexBits? (hexOfBits b pad) = some b` for every non-NaN, non-infinite bit pattern `b`
  (bit equality, so `-0` stays `-0`).
* `shortestOfFloat f`: the shortest decimal that reads back (round to nearest even) as `f`, like Python
  `repr` / Ryu: `1.25`, `3`, `0.1`, `5e-324`; among the shortest, the one nearest `f`. Proved: the
  value lies in the round-to-nearest interval of `f`, so `f` is the nearest double to it.
* `exactDecimal? f maxDigits`: the exact value of `f` when its decimal expansion has at most
  `maxDigits` significant digits (default 17), e.g. `1.25`; `none` otherwise (`0.1` has 55 digits).
  `exactOrElse f maxDigits fallback` falls back to 17 digits, shortest or hex. Proved: the exact form
  equals `f`.
* `FloatFormat` (`dec17 | shortest | exact maxDigits fallback | hex pad`), `formatFloat fmt f`, and
  `Interval64.toStringWith fmt X` (`[lo, hi]`). For intervals: the `hex` and `exact` forms are the
  exact endpoints (so the printed interval is `X`); `dec17` and `shortest` endpoints are rounded to
  nearest and are **not** an enclosure (use `toStringOutward` for that).
* `parseFloat? s`: reads a decimal (`[-]ddd[.ddd][e[±]ddd]`) or hex float, rounding to nearest even
  (`ofRatNearestBits`). Tested, not proved.

The decimal formats share `decFmt` (fixed notation for decimal exponents `-5 ≤ e < 17`, else
`d.ddde±x`), so `100` prints `100`, `1e20` prints `1e20`, `0.0001` prints `0.0001`. Speed: `hex` is
linear in the bits; `shortest` tries 1, 2, … 17 digits with exact rational arithmetic (two candidates
per digit count), much slower than Ryu but fine for files of moderate size.
-/
import Interval64.Display

namespace Interval64

namespace FloatFormat

/-! ### Bit fields (on `b.toNat`) -/

/-- Biased exponent field (11 bits). -/
def expField (b : UInt64) : Nat := b.toNat / 2 ^ 52 % 2048
/-- Fraction field (52 bits). -/
def fracField (b : UInt64) : Nat := b.toNat % 2 ^ 52
/-- Sign bit. -/
def signBit (b : UInt64) : Bool := decide (2 ^ 63 ≤ b.toNat)
/-- The low 63 bits: the bits of `|b|`; increasing in the value for non-NaN `b`. -/
def magIndex (b : UInt64) : Nat := b.toNat % 2 ^ 63

/-! ### Hex output -/

/-- Lower-case hex digit of `d < 16`. -/
def hexDigitChar (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- Value of a hex digit (either case). -/
def hexCharVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def isHexChar (c : Char) : Bool := (hexCharVal? c).isSome

/-- The `k` low base-16 digits of `m`, most significant first. -/
def nibbles : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, m => nibbles k (m / 16) ++ [m % 16]

/-- Drop trailing zeros of a digit list. -/
def dropTrailingZeros (l : List Nat) : List Nat := (l.reverse.dropWhile (· == 0)).reverse

/-- `p` exponent: sign always printed, as C and Python (`+0`, `-1022`). -/
def expChars (e : Int) : List Char := (if e < 0 then '-' else '+') :: Nat.toDigits 10 e.natAbs

/-- Characters of the hex form of a finite (or zero) bit pattern. -/
def hexCharsFinite (b : UInt64) (pad : Bool) : List Char :=
  let sgn := if signBit b then ['-'] else []
  let E := expField b
  let M := fracField b
  if E = 0 ∧ M = 0 then
    sgn ++ ['0', 'x', '0'] ++ (if pad then ['.', '0'] else []) ++ ['p'] ++ expChars 0
  else
    let lead := if E = 0 then '0' else '1'
    let e : Int := if E = 0 then -1022 else (E : Int) - 1023
    let ds := if pad then nibbles 13 M else dropTrailingZeros (nibbles 13 M)
    let frac := if ds.isEmpty then [] else '.' :: ds.map hexDigitChar
    sgn ++ ['0', 'x', lead] ++ frac ++ ['p'] ++ expChars e

end FloatFormat

open FloatFormat in
/-- Hex float text of a bit pattern (see `hexOfFloat`). -/
def hexOfBits (b : UInt64) (pad : Bool := false) : String :=
  if expField b = 2047 then
    (if fracField b ≠ 0 then "NaN" else if signBit b then "-inf" else "inf")
  else String.ofList (hexCharsFinite b pad)

/-- C99 `%a` hex float: `0x1.4p+0`, `-0x1.999999999999ap-4`, `0x0.0000000000001p-1022`,
`0x0p+0`; `pad := true` gives Python's `float.hex` (13 hex digits, `0x0.0p+0`). Exact. -/
def hexOfFloat (f : Float) (pad : Bool := false) : String := hexOfBits f.toBits pad

/-! ### Hex input and round-to-nearest-even encoding -/

namespace FloatFormat

/-- Value of a list of hex digit characters. -/
def hexListVal (l : List Char) : Nat := l.foldl (fun acc c => 16 * acc + (hexCharVal? c).getD 0) 0

/-- Value of a list of decimal digit characters. -/
def decListVal (l : List Char) : Nat := l.foldl (fun acc c => 10 * acc + (c.toNat - 48)) 0

/-- A non-empty list of decimal digits. -/
def parseDecNat? (l : List Char) : Option Nat :=
  if !l.isEmpty && l.all Char.isDigit then some (decListVal l) else none

/-- `[±]ddd` as an integer. -/
def parseExp? : List Char → Option Int
  | '+' :: ds => (parseDecNat? ds).map Int.ofNat
  | '-' :: ds => (parseDecNat? ds).map fun n => -(n : Int)
  | ds => (parseDecNat? ds).map Int.ofNat

/-- `⌊n / 2^k⌉`, ties to even. -/
def rshiftRN (n k : Nat) : Nat :=
  if k = 0 then n
  else if k > n.log2 + 1 then 0
  else
    let q := n / 2 ^ k
    let r := n % 2 ^ k
    let h := 2 ^ (k - 1)
    if r > h ∨ (r = h ∧ q % 2 = 1) then q + 1 else q

/-- The magnitude bits (low 63 bits) of the binary64 nearest to `n·2^x` (ties to even; overflow to
`inf`). The significand may carry to `2^53`, which the sum turns into the next exponent. -/
def encodeMag (n : Nat) (x : Int) : Nat :=
  if n = 0 then 0 else
  let L := n.log2
  let lsb : Int := max (x + L - 52) (-1074)
  let mant := if lsb ≤ x then n * 2 ^ (x - lsb).toNat else rshiftRN n (lsb - x).toNat
  let r := (lsb + 1074).toNat * 2 ^ 52 + mant
  if r ≥ 2047 * 2 ^ 52 then 2047 * 2 ^ 52 else r

/-- Bits from sign and magnitude bits. -/
def signedBits (neg : Bool) (mag : Nat) : UInt64 := UInt64.ofNat (if neg then 2 ^ 63 + mag else mag)

/-- After `0x`: `hhh[.hhh][(p|P)[±]ddd]`. -/
def parseHexBody? (neg : Bool) (r : List Char) : Option UInt64 :=
  let ip := r.takeWhile isHexChar
  let r1 := r.dropWhile isHexChar
  let fr : List Char × List Char := match r1 with
    | '.' :: t => (t.takeWhile isHexChar, t.dropWhile isHexChar)
    | t => ([], t)
  if ip.isEmpty && fr.1.isEmpty then none else
  let ex? : Option Int := match fr.2 with
    | [] => some 0
    | p :: t => if p = 'p' ∨ p = 'P' then parseExp? t else none
  ex?.map fun ex => signedBits neg (encodeMag (hexListVal (ip ++ fr.1)) (ex - 4 * (fr.1.length : Int)))

/-- `inf`, `infinity`, `nan` (any case). -/
def specialBits? (neg : Bool) (cs : List Char) : Option UInt64 :=
  let l := String.ofList (cs.map Char.toLower)
  if l = "inf" ∨ l = "infinity" then some (if neg then Spec.negInf else Spec.posInf)
  else if l = "nan" then some Spec.qNaN
  else none

/-- Optional sign. -/
def splitSign (cs : List Char) : Bool × List Char :=
  match cs with
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

end FloatFormat

open FloatFormat in
/-- Bits of a hex float string (`[±]0xhhh[.hhh][p[±]ddd]`, either case, C or Python style) or of
`inf`/`infinity`/`nan`; rounds to nearest even when needed. `none` if malformed. -/
def parseHexBits? (s : String) : Option UInt64 :=
  let p := splitSign s.toList
  match p.2 with
  | '0' :: x :: r => if x = 'x' ∨ x = 'X' then parseHexBody? p.1 r else none
  | cs => specialBits? p.1 cs

/-- `parseHexBits?` as a `Float`. -/
def parseHex? (s : String) : Option Float := (parseHexBits? s).map Float.ofBits

/-! ### Values, the round-to-nearest interval, shortest and exact decimals -/

namespace FloatFormat

/-- Value of the non-negative double with magnitude bits `n` (`n < 2047·2^52`; at `n = 2047·2^52`
the formula gives `2^1024`, the "next value" after the largest double). -/
def magVal (n : Nat) : Rat :=
  ((if n / 2 ^ 52 = 0 then n % 2 ^ 52 else 2 ^ 52 + n % 2 ^ 52 : Nat) : Rat) *
    Spec.pow2 (((max (n / 2 ^ 52) 1 : Nat) : Int) - 1075)

/-- Lower end of the round-to-nearest interval of magnitude bits `n ≥ 1`: the midpoint with the
next smaller double. -/
def rnLo (n : Nat) : Rat := (magVal (n - 1) + magVal n) / 2
/-- Upper end: the midpoint with the next larger double (`2^1024` above the largest). -/
def rnHi (n : Nat) : Rat := (magVal n + magVal (n + 1)) / 2

/-- `d` reads back (round to nearest, ties to even) as the double with magnitude bits `n`: inside
`(rnLo n, rnHi n)`, ends included when the significand (so `n`) is even. -/
def inRN (n : Nat) (d : Rat) : Bool :=
  (decide (rnLo n < d) || (n % 2 == 0 && rnLo n == d)) &&
    (decide (d < rnHi n) || (n % 2 == 0 && d == rnHi n))

/-- Strip trailing decimal zeros: `(m, k)` ↦ `(m', k')` with `m'·10^(-k') = m·10^(-k)`. -/
def stripTen : Nat → Nat → Int → Nat × Int
  | 0, m, k => (m, k)
  | fuel + 1, m, k => if m ≠ 0 ∧ m % 10 = 0 then stripTen fuel (m / 10) (k - 1) else (m, k)

/-- `(m, k)` with `magVal n = m·10^(-k)` before stripping. -/
def exactMK (n : Nat) : Nat × Int :=
  let S : Nat := if n / 2 ^ 52 = 0 then n % 2 ^ 52 else 2 ^ 52 + n % 2 ^ 52
  let x : Int := ((max (n / 2 ^ 52) 1 : Nat) : Int) - 1075
  if 0 ≤ x then (S * 2 ^ x.toNat, 0) else (S * 5 ^ (-x).toNat, -x)

/-- `(m, e, s)` with `magVal n = m·10^(e-(s-1))` exactly, `m` without trailing zeros, `s` its
digit count. (A double is `S·2^x`; for `x < 0` that is `S·5^(-x) / 10^(-x)`.) -/
def exactMag (n : Nat) : Nat × Int × Nat :=
  let p := exactMK n
  let q := stripTen ((toString p.1).length) p.1 p.2
  let s := max (toString q.1).length 1
  (q.1, (s : Int) - 1 - q.2, s)

/-- The candidate(s) with `s` significant digits: `v` rounded down and up at `s` digits, kept if
it reads back as `n`; the nearer one if both do (ties: even last digit). -/
def shortestCand (n a d : Nat) (e10 : Int) (s : Nat) : Option (Nat × Int × Nat) :=
  let p1 := decMant a d s e10 divFloor
  let p2 := decMant a d s e10 divCeil
  let v := magVal n
  let v1 := decVal s (false, p1.1, p1.2)
  let v2 := decVal s (false, p2.1, p2.2)
  let ok1 := inRN n v1
  let ok2 := inRN n v2
  if ok1 && ok2 then
    (if decide (v - v1 < v2 - v) || (v - v1 == v2 - v && p1.1 % 2 == 0) then some (p1.1, p1.2, s)
     else some (p2.1, p2.2, s))
  else if ok1 then some (p1.1, p1.2, s)
  else if ok2 then some (p2.1, p2.2, s)
  else none

/-- `(m, e, s)`: the shortest decimal `m·10^(e-(s-1))` (`s` digits) that reads back as the
double with magnitude bits `n ≥ 1`. Tries `s = 1 … 17`; the exact value is a fallback that
never happens (17 digits always suffice) but keeps the function total and provably correct. -/
def shortestMag (n : Nat) : Nat × Int × Nat :=
  let v := magVal n
  let a := v.num.natAbs
  let d := v.den
  let e10 := decExp a d
  match (List.range 17).findSome? (fun i => shortestCand n a d e10 (i + 1)) with
  | some t => t
  | none => exactMag n

/-- `d.ddde±x` for `m` (all its digits, trailing zeros dropped) with leading exponent `e`. -/
def sciFmt (neg : Bool) (m : Nat) (e : Int) : String :=
  let t := (toString m).toList
  let fp := (t.drop 1).reverse.dropWhile (· == '0') |>.reverse
  (if neg then "-" else "") ++ String.ofList (t.take 1) ++
    (if fp.isEmpty then "" else "." ++ String.ofList fp) ++ "e" ++
    (if e < 0 then "-" else "") ++ toString e.natAbs

/-- Format `±m·10^(e-(s-1))` like `decimalOfFloat`: fixed notation for `-5 ≤ e < 17`, else
`d.ddde±x` (also when `m` has more than 17 digits, as long exact forms can). -/
def fmtParts (neg : Bool) (m : Nat) (e : Int) (s : Nat) : String :=
  if s ≤ 17 then decFmt neg (m * 10 ^ (17 - s)) e 17
  else if e < 17 then decFmt neg m e s
  else sciFmt neg m e

/-- Value of a decimal `(neg, m, e, s)`. -/
def partsVal (p : Bool × Nat × Int × Nat) : Rat := decVal p.2.2.2 (p.1, p.2.1, p.2.2.1)

/-- Shortest round-trip decimal of finite nonzero bits as `(neg, m, e, s)`. -/
def shortestParts (b : UInt64) : Bool × Nat × Int × Nat :=
  let t := shortestMag (magIndex b)
  (signBit b, t.1, t.2.1, t.2.2)

/-- Exact decimal of finite bits as `(neg, m, e, s)`. -/
def exactParts (b : UInt64) : Bool × Nat × Int × Nat :=
  let t := exactMag (magIndex b)
  (signBit b, t.1, t.2.1, t.2.2)

/-- Special values as in `decimalOfFloat`: `NaN`, `inf`, `-inf`, `0`, `-0`. -/
def specialStr? (b : UInt64) : Option String :=
  if expField b = 2047 then
    some (if fracField b ≠ 0 then "NaN" else if signBit b then "-inf" else "inf")
  else if magIndex b = 0 then some (if signBit b then "-0" else "0")
  else none

/-- Trailing zero bits of `m > 0` (at most `fuel`). -/
def twoAdic : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => if m ≠ 0 ∧ m % 2 = 0 then twoAdic fuel (m / 2) + 1 else 0

/-- A quick sufficient test that the exact decimal of magnitude bits `n` has more than `k`
digits: the value is `S'·5^j / 10^j` with `S'` odd, so it has at least as many digits as `5^j`.
Only a shortcut for `exactDecimal?`; `false` means "not decided". -/
def exactTooLong (n k : Nat) : Bool :=
  let S : Nat := if n / 2 ^ 52 = 0 then n % 2 ^ 52 else 2 ^ 52 + n % 2 ^ 52
  let x : Int := ((max (n / 2 ^ 52) 1 : Nat) : Int) - 1075
  let j : Int := -(x + (twoAdic 60 S : Int))
  decide (0 < j) && decide (10 ^ k ≤ 5 ^ j.toNat)

end FloatFormat

open FloatFormat in
/-- Shortest decimal that reads back (round to nearest even) as `f`: `1.25`, `3`, `0.1`,
`100`, `1e23`, `5e-324`. Specials as `decimalOfFloat`. -/
def shortestOfFloat (f : Float) : String :=
  match specialStr? f.toBits with
  | some s => s
  | none =>
    let p := shortestParts f.toBits
    fmtParts p.1 p.2.1 p.2.2.1 p.2.2.2

open FloatFormat in
/-- The exact decimal value of `f` if it has at most `maxDigits` significant digits, else `none`.
`±0` give `0`/`-0`; `NaN`/`inf` give `none`. -/
def exactDecimal? (f : Float) (maxDigits : Nat := 17) : Option String :=
  if expField f.toBits = 2047 then none else
  match specialStr? f.toBits with
  | some s => some s
  | none =>
    if exactTooLong (magIndex f.toBits) maxDigits then none else
    let p := exactParts f.toBits
    if p.2.2.2 ≤ maxDigits then some (fmtParts p.1 p.2.1 p.2.2.1 p.2.2.2) else none

/-- What `exactOrElse` prints when the exact decimal is too long. -/
inductive ExactFallback where
  | dec17
  | shortest
  | hex
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The exact decimal when it has at most `maxDigits` digits, else `fallback` (17 digits by
default). Special values print as in `decimalOfFloat`. -/
def exactOrElse (f : Float) (maxDigits : Nat := 17) (fallback : ExactFallback := .dec17) : String :=
  match exactDecimal? f maxDigits with
  | some s => s
  | none =>
    match fallback with
    | .dec17 => decimalOfFloat f
    | .shortest => shortestOfFloat f
    | .hex => hexOfFloat f

/-- A double output format. -/
inductive FloatFormat where
  /-- 17 significant digits, round to nearest (`decimalOfFloat`, the default). -/
  | dec17
  /-- Shortest round-trip decimal (`shortestOfFloat`). -/
  | shortest
  /-- Exact decimal if at most `maxDigits` digits, else `fallback` (`exactOrElse`). -/
  | exact (maxDigits : Nat := 17) (fallback : ExactFallback := .dec17)
  /-- Hex float (`hexOfFloat`; `pad` for Python's 13-digit form). -/
  | hex (pad : Bool := false)
  deriving Repr, BEq, Inhabited

/-- Format a double. `formatFloat .dec17 = decimalOfFloat` (with its default 17 digits). -/
def formatFloat (fmt : FloatFormat) (f : Float) : String :=
  match fmt with
  | .dec17 => decimalOfFloat f
  | .shortest => shortestOfFloat f
  | .exact k fb => exactOrElse f k fb
  | .hex pad => hexOfFloat f pad

/-- `[lo, hi]` with both endpoints in format `fmt`. With `hex` (and `exact` when it does not fall
back to a rounded form) the text is exactly `X`; with `dec17`/`shortest` each end is rounded to
nearest, which is **not** an enclosure (`toStringOutward` is). -/
def toStringWith (fmt : FloatFormat) (X : Interval64) : String :=
  s!"[{formatFloat fmt X.lo}, {formatFloat fmt X.hi}]"

/-! ### Reading decimals (round to nearest even; tested) -/

namespace FloatFormat

/-- `⌊log₂ (a/d)⌋` for `a, d > 0` (bit-length estimate, then corrected). -/
def log2Rat (a d : Nat) : Int := Id.run do
  let mut e : Int := (a.log2 : Int) - (d.log2 : Int)
  let ge (k : Int) : Bool :=  -- a/d ≥ 2^k
    if k ≥ 0 then a ≥ d * 2 ^ k.toNat else a * 2 ^ (-k).toNat ≥ d
  for _ in [0:3] do
    if !ge e then e := e - 1
  for _ in [0:3] do
    if ge (e + 1) then e := e + 1
  return e

/-- `⌊num/den⌉`, ties to even (`den > 0`). -/
def divRNE (num den : Nat) : Nat :=
  let q := num / den
  let r := num % den
  if 2 * r > den ∨ (2 * r = den ∧ q % 2 = 1) then q + 1 else q

/-- Magnitude bits of the double nearest to `q ≥ 0` (ties to even, overflow to `inf`). -/
def ratMagBits (q : Rat) : Nat :=
  if q ≤ 0 then 0 else
  let a := q.num.natAbs
  let d := q.den
  let L := log2Rat a d
  let lsb : Int := max (L - 52) (-1074)
  let mant := if lsb ≥ 0 then divRNE a (d * 2 ^ lsb.toNat) else divRNE (a * 2 ^ (-lsb).toNat) d
  let r := (lsb + 1074).toNat * 2 ^ 52 + mant
  if r ≥ 2047 * 2 ^ 52 then 2047 * 2 ^ 52 else r

/-- Exact value of `[±]ddd[.ddd][(e|E)[±]ddd]` (sign, magnitude). -/
def ratOfDecimalChars? (cs : List Char) : Option (Bool × Rat) :=
  let sp := splitSign cs
  let ip := sp.2.takeWhile Char.isDigit
  let r1 := sp.2.dropWhile Char.isDigit
  let fr : List Char × List Char := match r1 with
    | '.' :: t => (t.takeWhile Char.isDigit, t.dropWhile Char.isDigit)
    | t => ([], t)
  if ip.isEmpty && fr.1.isEmpty then none else
  let ex? : Option Int := match fr.2 with
    | [] => some 0
    | c :: t => if c = 'e' ∨ c = 'E' then parseExp? t else none
  ex?.map fun ex =>
    (sp.1, ((decListVal (ip ++ fr.1) : Nat) : Rat) * (10 : Rat) ^ (ex - (fr.1.length : Int)))

end FloatFormat

open FloatFormat in
/-- The bits of the double nearest (ties to even) to the rational `q`. `ofRatNearestBits 0 = +0`. -/
def ofRatNearestBits (q : Rat) : UInt64 :=
  signedBits (decide (q < 0)) (ratMagBits (if q < 0 then -q else q))

open FloatFormat in
/-- Read a decimal (`-1.25e-3`, `0.1`, `-0`), a hex float or `inf`/`nan`, rounding to nearest
even (signed zeros kept). Reads back every format above. Tested, not proved. -/
def parseFloat? (s : String) : Option Float :=
  let cs := s.toList
  let isHex : Bool := match (splitSign cs).2 with
    | '0' :: x :: _ => x = 'x' || x = 'X'
    | _ => false
  if isHex then parseHex? s else
  match ratOfDecimalChars? cs with
  | some (neg, v) => some (Float.ofBits (signedBits neg (ratMagBits v)))
  | none => parseHex? s

end Interval64
