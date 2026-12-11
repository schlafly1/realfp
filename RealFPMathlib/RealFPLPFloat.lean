/-
Mathlib-free, precompiled part of the floating-point LP certificates (`docs/LP.md`, phase 2):
rigorous Neumaier–Shcherbina bounds from an approximate binary64 dual vector.

Data (`RatLP`): `n` variables `x₀ … x_{n-1}` in a box `lo j ≤ x j ≤ hi j`, sparse rows
`Σ a x_j ≤ b` (or `= b`), and a sparse objective `Σ c x_j`, all with rational coefficients.
Certificate: a `FloatArray` `y` (one float per row, finite, `≥ 0` unless the row is an equality)
and a rational `v`. The check computes, in outward-rounded `Interval64` arithmetic,

  `r = c - Aᵀ y`  and  `T = Σᵢ yᵢ bᵢ + Σⱼ rⱼ [lo j, hi j]`

and accepts when `T.hi ≤ v` (`< v` for `checkLt`). For every feasible `x` in the box,
`c·x = Σ yᵢ (A x)ᵢ + Σ rⱼ xⱼ ≤ Σ yᵢ bᵢ + Σ rⱼ xⱼ ∈ T`, so `c·x ≤ v`
(`RealFP.LP.F.le_of_check` in `RealFPMathlib/LP/Float.lean`). With `c = 0` and `v < 0` it
proves infeasibility (`RealFP.LP.F.infeasible_of_checkInf`).

Everything is a plain fold over arrays (`Array.modify` updates in place), linear in the number
of nonzeros; it is meant for `native_decide`.
-/
import Interval64
import RealFPLPNative

namespace RealFP.LP.F

open Interval64 (fget)

/-- A box-bounded LP with rational data. Rows are sparse lists `(j, a)`; a missing `rhs`,
    `isEq`, `lo`, `hi` entry is `0`/`false`. -/
structure RatLP where
  n : Nat
  rows : Array (List (Nat × Rat))
  rhs : Array Rat
  isEq : Array Bool
  obj : List (Nat × Rat)
  lo : Array Rat
  hi : Array Rat
  /-- `noLo[j] = true`: `x_j` has no lower bound (`lo[j]` is ignored). Missing entries are
      `false`, so data written before infinite bounds existed keeps its meaning. -/
  noLo : Array Bool := #[]
  /-- `noHi[j] = true`: `x_j` has no upper bound. -/
  noHi : Array Bool := #[]
  deriving Inhabited, Repr

namespace RatLP

/-- Number of rows. -/
def m (D : RatLP) : Nat := D.rows.size

def row (D : RatLP) (i : Nat) : List (Nat × Rat) := D.rows.getD i []
def b (D : RatLP) (i : Nat) : Rat := D.rhs.getD i 0
def eq (D : RatLP) (i : Nat) : Bool := D.isEq.getD i false
def l (D : RatLP) (j : Nat) : Rat := D.lo.getD j 0
def u (D : RatLP) (j : Nat) : Rat := D.hi.getD j 0
/-- `x_j` has a (finite) lower bound `l j`. -/
def hasLo (D : RatLP) (j : Nat) : Bool := !(D.noLo.getD j false)
/-- `x_j` has a (finite) upper bound `u j`. -/
def hasHi (D : RatLP) (j : Nat) : Bool := !(D.noHi.getD j false)

/-- The same LP with objective `0` (for infeasibility certificates). -/
def zeroObj (D : RatLP) : RatLP := { D with obj := [] }

/-- The same LP with objective `-c` (for lower bounds). -/
def negObj (D : RatLP) : RatLP := { D with obj := D.obj.map fun p => (p.1, -p.2) }

end RatLP

/-- Zero interval. -/
def zI : Interval64 := ((0 : Rat) : Interval64)

/-- The point interval of a float. -/
def pt (f : Float) : Interval64 := ⟨f, f⟩

/-! ### Fast rational → binary64 enclosure

`civ q` is the conversion done for every coefficient, right-hand side and box bound, so its cost
dominates the check (profile in `docs/LP.md`). The general `Interval64.ofRat` runs the full
rounding specification (about 9 µs). Here an *untrusted candidate* is computed with the hardware
(`intF num / natF den`, the correctly rounded quotient when `|num|, den ≤ 2⁵³`, so
exact for integers and dyadic rationals in that range, and within one ulp otherwise) and then
*verified exactly* with integer arithmetic on the decoded bits (`decBits`, `scaledCmp`): the
float is the value `q` (point interval), or it and its bit-neighbour bracket `q`. If a check
fails the result is `ofRat q`. Soundness (`mem_civ`, `RealFPMathlib/LP/Civ.lean`) needs only the
verified inequalities, never the quality of the candidate. -/

/-- Decode binary64 bits: `(negative, m, e)` with value `±m·2^e` (zero gives `m = 0`);
    `none` for infinities and NaNs. Equal to `Interval64.Spec.bitsToRat?` (`bitsToRat?_eq_decBits`). -/
def decBits (b : UInt64) : Option (Bool × Nat × Int) :=
  let ex := ((b >>> 52) &&& 0x7FF).toNat
  if ex == 0x7FF then none
  else
    let fr := (b &&& 0xFFFFFFFFFFFFF).toNat
    let neg := (b >>> 63) != 0
    if ex == 0 then some (neg, fr, -1074) else some (neg, fr + 4503599627370496, (ex : Int) - 1075)

/-- Integers `(lhs, rhs)` with `v ≤ q ↔ lhs ≤ rhs` (and likewise for `=`, `≥`, `<`, `>`) for the
    value `v = ±m·2^e` and the rational `q = num/den` (cross-multiplied, powers of two moved
    to the smaller side). -/
def scaledCmp (neg : Bool) (m : Nat) (e : Int) (q : Rat) : Int × Int :=
  let a : Int := if neg then -((m * q.den : Nat) : Int) else ((m * q.den : Nat) : Int)
  if 0 ≤ e then (a * ((2 ^ e.toNat : Nat) : Int), q.num)
  else (a, q.num * ((2 ^ e.natAbs : Nat) : Int))

/-- Approximate `Float` of a natural number (the candidate only; never trusted). `Float.ofNat` is
    slow (about 10 µs) beyond 2⁶³, this is a shift, a `UInt64` conversion and a `scaleB`. -/
def natF (n : Nat) : Float :=
  if n < 9223372036854775808 then n.toUInt64.toFloat
  else (n >>> (n.log2 - 62)).toUInt64.toFloat.scaleB ((n.log2 - 62 : Nat) : Int)

/-- Approximate `Float` of an integer (candidate only). -/
def intF (z : Int) : Float := if z < 0 then -natF z.natAbs else natF z.natAbs

/-- The neighbouring binary64 bit pattern toward `+∞` (`up`) or `-∞`: the magnitude grows
    with the bits, so this is `+1` for a positive float going up or a negative one going down,
    else `-1` (a wrap-around at zero gives a NaN/infinity pattern, rejected by `decBits`). -/
def nextBits (up : Bool) (b : UInt64) : UInt64 :=
  if up == ((b >>> 63) == 0) then b + 1 else b - 1

/-- Walk from `b` (whose value is below `q` when `up`, above otherwise) to the first float on the
    other side of `q`, at most `n` steps: `some (c, d)` with `c` the last float on the near side
    and `d` the first on the far side (adjacent bit patterns); `(d, d)` when `d` is exactly `q`. -/
def climb (q : Rat) (up : Bool) : Nat → UInt64 → Option (UInt64 × UInt64)
  | 0, _ => none
  | n + 1, b =>
    let b' := nextBits up b
    match decBits b' with
    | none => none
    | some (s, m, e) =>
      let p := scaledCmp s m e q
      if p.1 == p.2 then some (b', b')   -- `b'` is exactly `q`
      else if (if up then decide (p.2 ≤ p.1) else decide (p.1 ≤ p.2)) then some (b, b')
      else climb q up n b'

/-- Enclosure of a rational coefficient: the point interval of a float when the float is
    exactly `q` (integers and dyadic rationals up to 2⁵³ in magnitude), otherwise the two
    adjacent floats that bracket `q` (the tightest enclosure, as `ofRat q`). The hardware
    candidate is exact or within a few ulps (more when `|num|` or `den` exceed 2⁵³), and the walk
    to the bracketing pair takes up to 4 steps; `ofRat q` (directed rounding) when a check fails.
    All checks are exact integer comparisons on the decoded bits. -/
def civ (q : Rat) : Interval64 :=
  let f := intF q.num / natF q.den
  let b := f.toBits
  match decBits b with
  | none => (q : Interval64)
  | some (s, m, e) =>
    let p := scaledCmp s m e q
    if p.1 == p.2 then pt f
    else
      let below := decide (p.1 < p.2)   -- the float is below `q`: climb upward (else downward)
      match climb q below 4 b with
      | none => (q : Interval64)
      | some (c, d) => if below then ⟨Float.ofBits c, Float.ofBits d⟩ else ⟨Float.ofBits d, Float.ofBits c⟩

/-- Enclosure of the rational interval `[lo, hi]` (outer ends of `civ`). -/
def ivQ (lo hi : Rat) : Interval64 := ⟨(civ lo).lo, (civ hi).hi⟩

/-- Column indices in range. -/
def idxOk (D : RatLP) : Bool :=
  D.rows.all (fun r => r.all (fun p => decide (p.1 < D.n))) && D.obj.all (fun p => decide (p.1 < D.n))

/-- Multiplier `yᵢ` is finite, and `≥ 0` unless row `i` is an equality. -/
def yOk1 (D : RatLP) (y : FloatArray) (i : Nat) : Bool :=
  match Interval64.Spec.bitsToRat? (fget y i).toBits with
  | some q => D.eq i || decide (0 ≤ q)
  | none => false

def yOk (D : RatLP) (y : FloatArray) : Bool := (List.range D.m).all (yOk1 D y)

/-- `R[j] += c` for the objective entries. -/
def addObj (R : Array Interval64) (l : List (Nat × Rat)) : Array Interval64 :=
  l.foldl (fun R p => R.modify p.1 (· + civ p.2)) R

/-- `R[j] -= Y * a` for the entries of one row. -/
def subRow (Y : Interval64) (R : Array Interval64) (l : List (Nat × Rat)) : Array Interval64 :=
  l.foldl (fun R p => R.modify p.1 (· - Y * civ p.2)) R

/-- `R = c - Aᵀ y` over the rows in `L`. -/
def subRows (D : RatLP) (y : FloatArray) (R : Array Interval64) (L : List Nat) : Array Interval64 :=
  L.foldl (fun R i => subRow (pt (fget y i)) R (D.row i)) R

/-- Reduced costs `r = c - Aᵀ y` (intervals). -/
def resid (D : RatLP) (y : FloatArray) : Array Interval64 :=
  subRows D y (addObj (Array.replicate D.n zI) D.obj) (List.range D.m)

/-- `T₀ + Σ_{i ∈ L} yᵢ bᵢ`. -/
def sumYB (D : RatLP) (y : FloatArray) (T : Interval64) (L : List Nat) : Interval64 :=
  L.foldl (fun T i => T + pt (fget y i) * civ (D.b i)) T

/-- Box of variable `j`. -/
def boxIv (D : RatLP) (j : Nat) : Interval64 := ivQ (D.l j) (D.u j)

/-- The interval multiplying the reduced cost `Rⱼ` in the bound: the box `[lⱼ, uⱼ]`; for a
    variable with one infinite end, the finite end (the sign check `colOk` makes `Rⱼ xⱼ` largest
    there); for a free variable, `0` (`colOk` forces `Rⱼ = 0`). -/
def zIv (D : RatLP) (j : Nat) : Interval64 :=
  if D.hasLo j then (if D.hasHi j then boxIv D j else civ (D.l j))
  else (if D.hasHi j then civ (D.u j) else zI)

/-- Sign condition on the reduced cost of a variable with an infinite end (Neumaier–Shcherbina):
    no upper bound needs `Rⱼ ≤ 0`, no lower bound `Rⱼ ≥ 0`, free both (so `Rⱼ = 0`). -/
def colOk (D : RatLP) (R : Array Interval64) (j : Nat) : Bool :=
  if D.hasLo j then (if D.hasHi j then true else (R.getD j zI).hiLe 0)
  else (if D.hasHi j then (R.getD j zI).loGe 0 else (R.getD j zI).hiLe 0 && (R.getD j zI).loGe 0)

/-- Every variable has both bounds (no `noLo` / `noHi` flag set). -/
def allBounded (D : RatLP) : Bool := D.noLo.all (! ·) && D.noHi.all (! ·)

/-- The sign conditions of all variables with an infinite end (free when all are bounded). -/
def colsOk (D : RatLP) (y : FloatArray) : Bool :=
  allBounded D || (let R := resid D y; (List.range D.n).all (colOk D R))

/-- `T₀ + Σ_{j ∈ L} Rⱼ Zⱼ`. -/
def sumRX (D : RatLP) (R : Array Interval64) (T : Interval64) (L : List Nat) : Interval64 :=
  L.foldl (fun T j => T + R.getD j zI * zIv D j) T

/-- The enclosure `T` of the Neumaier–Shcherbina bound. -/
def bound (D : RatLP) (y : FloatArray) : Interval64 :=
  sumRX D (resid D y) (sumYB D y zI (List.range D.m)) (List.range D.n)

/-- Exact test `X.hi < q`. -/
def hiLt (X : Interval64) (q : Rat) : Bool :=
  match Interval64.Spec.bitsToRat? X.hi.toBits with
  | some h => decide (h < q)
  | none => false

/-- Certificate check for `∀ x ∈ box, feasible x → c·x ≤ v`. -/
def check (D : RatLP) (y : FloatArray) (v : Rat) : Bool :=
  idxOk D && yOk D y && colsOk D y && (bound D y).hiLe v

/-- Certificate check for `∀ x ∈ box, feasible x → c·x < v`. -/
def checkLt (D : RatLP) (y : FloatArray) (v : Rat) : Bool :=
  idxOk D && yOk D y && colsOk D y && hiLt (bound D y) v

/-- Certificate check for `∀ x ∈ box, feasible x → v ≤ c·x` (the bound for `-c`). -/
def checkGe (D : RatLP) (y : FloatArray) (v : Rat) : Bool :=
  check D.negObj y (-v)

/-- Infeasibility certificate: the bound for objective `0` is negative. -/
def checkInf (D : RatLP) (y : FloatArray) : Bool :=
  checkLt D.zeroObj y 0

/-! ## Text formats

LP data (`realfp-lp-data 1`):
```
realfp-lp-data 1
vars N
box j LO HI            -- one per variable (or `boxall LO HI` for all); LO may be `-inf`,
                       -- HI may be `inf` (no bound; `free j` = `box j -inf inf`)
row le|eq RHS j:a j:a ...
obj j:a j:a ...
```
Numbers are integers, `p/q`, or decimals (`-1.25`, `3e-2`). Lines starting with `#` are comments.

Float vectors: whitespace-separated IEEE-754 bit patterns as 16 hex digits (exact). -/

private def digitsNat (s : String) : Option Nat :=
  if s.isEmpty then none else s.foldl (fun acc c => acc.bind fun a =>
    if c.isDigit then some (10 * a + (c.toNat - '0'.toNat)) else none) (some 0)

/-- Parse an integer, `p/q`, or a decimal with optional exponent. -/
def parseRat? (s : String) : Option Rat :=
  let (neg, t) := if s.startsWith "-" then (true, s.drop 1) else if s.startsWith "+" then (false, s.drop 1) else (false, s)
  let t := t.toString
  let r : Option Rat :=
    match t.splitOn "/" with
    | [p, q] => do
        let p ← digitsNat p; let q ← digitsNat q
        if q = 0 then none else some ((p : Rat) / q)
    | [d] =>
        let (mant, ex) := match d.splitOn "e" with
          | [a, e] => (a, some e)
          | _ => match d.splitOn "E" with
            | [a, e] => (a, some e)
            | _ => (d, none)
        let ev : Option Int := match ex with
          | none => some 0
          | some e =>
            if e.startsWith "-" then (digitsNat (e.drop 1).toString).map (fun k => -(k : Int))
            else if e.startsWith "+" then (digitsNat (e.drop 1).toString).map (fun k => (k : Int))
            else (digitsNat e).map (fun k => (k : Int))
        match ev with
        | none => none
        | some ev =>
          match mant.splitOn "." with
          | [a] => (digitsNat a).map fun a => (a : Rat) * (10 : Rat) ^ ev
          | [a, f] => do
              let a ← if a.isEmpty then some 0 else digitsNat a
              let fv ← if f.isEmpty then some 0 else digitsNat f
              some (((a : Rat) + (fv : Rat) / (10 ^ f.length : Nat)) * (10 : Rat) ^ ev)
          | _ => none
    | _ => none
  r.map fun q => if neg then -q else q

private def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse a float from 16 hex digits of its bit pattern. -/
def parseHexFloat? (s : String) : Option Float :=
  if s.length != 16 then none else
  (s.foldl (fun acc c => acc.bind fun a => (hexVal c).map (16 * a + ·)) (some 0)).map
    fun n => Float.ofBits n.toUInt64

/-- Whitespace-separated words. -/
def words (s : String) : List String :=
  ((s.map fun c => if c == '\t' || c == '\r' || c == '\n' then ' ' else c).splitOn " ").filter (· ≠ "")

/-- Parse whitespace-separated hex floats (`[]` on error is not possible: errors give `none`). -/
def parseFloats? (s : String) : Option FloatArray :=
  (words s).foldl (fun acc w => acc.bind fun a => (parseHexFloat? w).map a.push)
    (some (FloatArray.emptyWithCapacity 0))

/-- `parseFloats?`, with the empty array on a parse error. -/
def parseFloats (s : String) : FloatArray := (parseFloats? s).getD (FloatArray.emptyWithCapacity 0)

/-- A lower bound: a number, or `-inf` (none). `some none` = no bound; `none` = parse error. -/
def parseLo? (w : String) : Option (Option Rat) :=
  if w == "-inf" || w == "-Inf" then some none else (parseRat? w).map some

/-- An upper bound: a number, or `inf` / `+inf` (none). -/
def parseHi? (w : String) : Option (Option Rat) :=
  if w == "inf" || w == "+inf" || w == "Inf" then some none else (parseRat? w).map some

private def parseEntry? (w : String) : Option (Nat × Rat) :=
  match w.splitOn ":" with
  | [j, a] => do let j ← digitsNat j; let a ← parseRat? a; some (j, a)
  | _ => none

private def parseEntries? (ws : List String) : Option (List (Nat × Rat)) :=
  ws.foldr (fun w acc => acc.bind fun l => (parseEntry? w).map (· :: l)) (some [])

/-- Parse the `realfp-lp-data 1` format. -/
def parse? (s : String) : Except String RatLP := do
  let lines := s.splitOn "\n"
  let mut D : RatLP := { n := 0, rows := #[], rhs := #[], isEq := #[], obj := [], lo := #[], hi := #[] }
  let mut seenHeader := false
  let mut ln := 0
  for line in lines do
    ln := ln + 1
    let ws := words line
    match ws with
    | [] => pure ()
    | w :: _ =>
      if w.startsWith "#" then continue
      let err : String := s!"line {ln}: cannot parse '{line}'"
      match ws with
      | ["realfp-lp-data", "1"] => seenHeader := true
      | ["vars", k] =>
        let some k := digitsNat k | throw err
        D := { D with n := k, lo := Array.replicate k 0, hi := Array.replicate k 0,
                      noLo := Array.replicate k false, noHi := Array.replicate k false }
      | ["boxall", a, c] =>
        let some a := parseLo? a | throw err
        let some c := parseHi? c | throw err
        D := { D with lo := Array.replicate D.n (a.getD 0), hi := Array.replicate D.n (c.getD 0),
                      noLo := Array.replicate D.n a.isNone, noHi := Array.replicate D.n c.isNone }
      | ["box", j, a, c] =>
        let some j := digitsNat j | throw err
        let some a := parseLo? a | throw err
        let some c := parseHi? c | throw err
        if j ≥ D.n then throw err
        D := { D with lo := D.lo.set! j (a.getD 0), hi := D.hi.set! j (c.getD 0),
                      noLo := D.noLo.set! j a.isNone, noHi := D.noHi.set! j c.isNone }
      | ["free", j] =>
        let some j := digitsNat j | throw err
        if j ≥ D.n then throw err
        D := { D with lo := D.lo.set! j 0, hi := D.hi.set! j 0,
                      noLo := D.noLo.set! j true, noHi := D.noHi.set! j true }
      | "row" :: k :: r :: es =>
        let some r := parseRat? r | throw err
        let some es := parseEntries? es | throw err
        let e ← match k with
          | "le" => pure false
          | "eq" => pure true
          | _ => throw err
        D := { D with rows := D.rows.push es, rhs := D.rhs.push r, isEq := D.isEq.push e }
      | "obj" :: es =>
        let some es := parseEntries? es | throw err
        D := { D with obj := D.obj ++ es }
      | _ => throw err
  if !seenHeader then throw "missing header 'realfp-lp-data 1'"
  return D

/-- `parse?`, with the empty LP on a parse error (the soundness theorems hold for any `RatLP`). -/
def parse (s : String) : RatLP :=
  match parse? s with
  | .ok D => D
  | .error _ => default

/-! ## Deterministic random test LPs (also generated by `lp/gen_float_bench.py`) -/

/-- 31-bit LCG step. -/
def lcg (s : Nat) : Nat := (1103515245 * s + 12345) % 2147483648

/-- Random packing LP: `m` rows over `n` variables, density `1/dens`, integer coefficients
    `1 … 9`, right-hand sides `10 … 109`, objective `1 … 9`, box `[0, 10]`. -/
def randomLP (m n dens seed : Nat) : RatLP := Id.run do
  let mut s := seed
  let mut rows : Array (List (Nat × Rat)) := Array.emptyWithCapacity m
  let mut rhs : Array Rat := Array.emptyWithCapacity m
  for _ in [0:m] do
    let mut r : List (Nat × Rat) := []
    for j in [0:n] do
      s := lcg s
      if (s / 65536) % dens == 0 then
        s := lcg s
        r := (j, ((s / 65536) % 9 + 1 : Nat)) :: r
    s := lcg s
    rows := rows.push r.reverse
    rhs := rhs.push ((s / 65536) % 100 + 10 : Nat)
  let mut obj : List (Nat × Rat) := []
  for j in [0:n] do
    s := lcg s
    obj := (j, ((s / 65536) % 9 + 1 : Nat)) :: obj
  return { n, rows, rhs, isEq := Array.replicate m false, obj := obj.reverse,
           lo := Array.replicate n 0, hi := Array.replicate n 10 }

/-- Statistics `(n, m, nnz)`. -/
def RatLP.stats (D : RatLP) : Nat × Nat × Nat :=
  (D.n, D.m, D.rows.foldl (fun k r => k + r.length) 0)

private def entriesText (l : List (Nat × Rat)) : String :=
  " ".intercalate (l.map fun p => s!"{p.1}:{p.2}")

/-- Print in the `realfp-lp-data 1` format (read back by `parse` and by `lp/realfp_lp.py`). -/
def RatLP.toText (D : RatLP) : String := Id.run do
  let mut out : Array String := #["realfp-lp-data 1", s!"vars {D.n}"]
  for j in [0:D.n] do
    out := out.push s!"box {j} {if D.hasLo j then toString (D.l j) else "-inf"} {
      if D.hasHi j then toString (D.u j) else "inf"}"
  for i in [0:D.m] do
    out := out.push s!"row {if D.eq i then "eq" else "le"} {D.b i} {entriesText (D.row i)}"
  out := out.push s!"obj {entriesText D.obj}"
  return "\n".intercalate out.toList ++ "\n"

/-- The `y` vector of a `realfp-lpf-cert 1` file (the line starting with `y`). -/
def certY? (s : String) : Option FloatArray :=
  match (s.splitOn "\n").find? (fun l => l.startsWith "y ") with
  | some l => parseFloats? (l.drop 2).toString
  | none => none

/-- `certY?`, with the empty array on a parse error. -/
def certFloats (s : String) : FloatArray := (certY? s).getD (FloatArray.emptyWithCapacity 0)

/-- Approximate (round-to-nearest) value of the bound, for display. -/
def boundHi (D : RatLP) (y : FloatArray) : Float := (bound D y).hi


/-! ## Phase-1 rows (hypothesis-style goals) as `RatLP`

`realfp_lp` reifies hypotheses into dense `RealFP.LP.Row`s. `ofRows` makes them sparse, takes
the box from the single-variable rows (`a xⱼ ≤ b`, `a xⱼ < b`, `a xⱼ = b`; the tightest
bound wins), weakens strict rows to `≤`, and uses the goal row's coefficients as the objective.
A variable with no lower (upper) bound among the rows gets `noLo` (`noHi`); the check then
needs the sign condition `colOk` on its reduced cost. -/

/-- Sparse form of a dense coefficient list (indices from `k`, zeros dropped). -/
def sparse : List Rat → Nat → List (Nat × Rat)
  | [], _ => []
  | a :: l, k => if a = 0 then sparse l (k + 1) else (k, a) :: sparse l (k + 1)

/-- Raise a lower bound to `c`. -/
def lift (c : Rat) : Option Rat → Option Rat
  | some l => some (max l c)
  | none => some c

/-- Lower an upper bound to `c`. -/
def drop (c : Rat) : Option Rat → Option Rat
  | some u => some (min u c)
  | none => some c

/-- Box bounds from one row. -/
def boxStep (p : Array (Option Rat) × Array (Option Rat)) (r : RealFP.LP.Row) :
    Array (Option Rat) × Array (Option Rat) :=
  match sparse r.coef 0 with
  | [(j, a)] =>
    match r.kind with
    | .eq => (p.1.modify j (lift (r.rhs / a)), p.2.modify j (drop (r.rhs / a)))
    | _ => if 0 < a then (p.1, p.2.modify j (drop (r.rhs / a)))
           else (p.1.modify j (lift (r.rhs / a)), p.2)
  | _ => p

/-- Lower and upper bounds of `x₀ … x_{n-1}` implied by the single-variable rows. -/
def boxOf (n : Nat) (rows : List RealFP.LP.Row) : Array (Option Rat) × Array (Option Rat) :=
  rows.foldl boxStep (Array.replicate n none, Array.replicate n none)

/-- Every variable has both bounds. -/
def boxOk (n : Nat) (rows : List RealFP.LP.Row) : Bool :=
  (boxOf n rows).1.all Option.isSome && (boxOf n rows).2.all Option.isSome

/-- The rows as a box-bounded LP with objective `g.coef`. -/
def ofRows (n : Nat) (rows : List RealFP.LP.Row) (g : RealFP.LP.Row) : RatLP where
  n := n
  rows := (rows.map fun r => sparse r.coef 0).toArray
  rhs := (rows.map (·.rhs)).toArray
  isEq := (rows.map fun r => r.kind == .eq).toArray
  obj := sparse g.coef 0
  lo := (boxOf n rows).1.map (·.getD 0)
  hi := (boxOf n rows).2.map (·.getD 0)
  noLo := (boxOf n rows).1.map Option.isNone
  noHi := (boxOf n rows).2.map Option.isNone

/-- Float check of the goal row `g` (`≤` or `<`) from `rows`. -/
def checkRowsF (n : Nat) (rows : List RealFP.LP.Row) (g : RealFP.LP.Row) (y : FloatArray) : Bool :=
  match g.kind with
    | .le => check (ofRows n rows g) y g.rhs
    | .lt => checkLt (ofRows n rows g) y g.rhs
    | .eq => false

/-- Float infeasibility check of `rows`. -/
def checkRowsInf (n : Nat) (rows : List RealFP.LP.Row) (y : FloatArray) : Bool :=
  checkInf (ofRows n rows ⟨[], 0, .le⟩) y

/-- On reified constraints (`realfp_lp`'s float mode). -/
def checkLF (n : Nat) (hs : List RealFP.LP.LCons) (g : RealFP.LP.LCons) (y : FloatArray) : Bool :=
  checkRowsF n (hs.map RealFP.LP.LCons.toRow) g.toRow y

def checkLFInf (n : Nat) (hs : List RealFP.LP.LCons) (y : FloatArray) : Bool :=
  checkRowsInf n (hs.map RealFP.LP.LCons.toRow) y

/-! ## Exact point certificates: feasibility and unboundedness (`docs/LP.md`, lp2)

A point `x` (rationals, `x.getD j 0` for `x_j`) is checked exactly against the rational data:
the box (only the finite ends) and every row. An unboundedness certificate adds a ray `d`:
`A d ≤ 0` (`= 0` on equality rows), `d` in the cone of the box (`dⱼ ≥ 0` when `x_j` has a lower
bound, `dⱼ ≤ 0` when it has an upper bound), and `c·d > 0`. Exact rational arithmetic only; small
data is checked by `decide +kernel`, large data by `native_decide`. -/

/-- `Σ a x_j` in rationals. -/
def linQ (l : List (Nat × Rat)) (x : Array Rat) : Rat := (l.map fun p => p.2 * x.getD p.1 0).sum

/-- The point satisfies the finite ends of the box. -/
def boxQ (D : RatLP) (x : Array Rat) : Bool :=
  (List.range D.n).all fun j =>
    (!D.hasLo j || decide (D.l j ≤ x.getD j 0)) && (!D.hasHi j || decide (x.getD j 0 ≤ D.u j))

/-- The point satisfies every row. -/
def feasQ (D : RatLP) (x : Array Rat) : Bool :=
  (List.range D.m).all fun i =>
    if D.eq i then decide (linQ (D.row i) x = D.b i) else decide (linQ (D.row i) x ≤ D.b i)

/-- Feasibility certificate: `x` is in the box and satisfies the rows. -/
def checkFeas (D : RatLP) (x : Array Rat) : Bool := boxQ D x && feasQ D x

/-- Feasible point with objective `≥ v`. -/
def checkFeasGe (D : RatLP) (x : Array Rat) (v : Rat) : Bool :=
  checkFeas D x && decide (v ≤ linQ D.obj x)

/-- Feasible point with objective `> v`. -/
def checkFeasGt (D : RatLP) (x : Array Rat) (v : Rat) : Bool :=
  checkFeas D x && decide (v < linQ D.obj x)

/-- `A d ≤ 0`, `= 0` on the equality rows. -/
def rayRowsQ (D : RatLP) (d : Array Rat) : Bool :=
  (List.range D.m).all fun i =>
    if D.eq i then decide (linQ (D.row i) d = 0) else decide (linQ (D.row i) d ≤ 0)

/-- `d` stays in the box from any point of it: `dⱼ ≥ 0` with a lower bound, `≤ 0` with an upper. -/
def rayConeQ (D : RatLP) (d : Array Rat) : Bool :=
  (List.range D.n).all fun j =>
    (!D.hasLo j || decide (0 ≤ d.getD j 0)) && (!D.hasHi j || decide (d.getD j 0 ≤ 0))

/-- Unboundedness certificate: feasible `x`, ray `d` with `c·d > 0`. -/
def checkUnb (D : RatLP) (x d : Array Rat) : Bool :=
  checkFeas D x && rayRowsQ D d && rayConeQ D d && decide (0 < linQ D.obj d)

/-- Unboundedness below (`c·x` takes arbitrarily small values): the ray for `-c`. -/
def checkUnbBelow (D : RatLP) (x d : Array Rat) : Bool := checkUnb D.negObj x d

/-- Parse whitespace-separated rationals (`p/q`, integers, decimals; no `inf`/`nan`). -/
def parseRats? (s : String) : Option (Array Rat) :=
  (words s).foldl (fun acc w => acc.bind fun a => (parseRat? w).map a.push) (some #[])

/-- `parseRats?`, with `#[]` on a parse error. -/
def parseRats (s : String) : Array Rat := (parseRats? s).getD #[]

/-- The vector on the line `key …` of a `realfp-lpp-cert 1` text (`x …` point, `d …` ray). -/
def certVec? (key : String) (s : String) : Option (Array Rat) :=
  match (s.splitOn "\n").find? (fun l => l.startsWith (key ++ " ")) with
  | some l => parseRats? (l.drop (key.length + 1)).toString
  | none => none

end RealFP.LP.F
