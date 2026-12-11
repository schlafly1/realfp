/-
Mathlib-free, precompiled part of the interval LP certificates (`docs/LP.md`, "Interval data").

Data (`IntLP`): `n` variables in a finite rational box `lo j ≤ x j ≤ hi j`, sparse rows whose
coefficients and right-hand sides are rational *intervals* `[lo, hi]`, each row `≤` or `=`.
A real LP with coefficients `a i k` (the `k`-th entry of row `i`) and right sides `b i` is
*enclosed* by the data when every `a i k` and `b i` lies in its interval
(`RealFP.LP.F.IntLP.Encl`, `RealFPMathlib/LP/Interval.lean`).

Certificate: a binary64 vector `y` (one entry per row, finite, `≥ 0` unless the row is an
equality), the same `realfp-lpf-cert 1` format as for `RatLP`. The check computes, in
outward-rounded `Interval64` arithmetic with interval coefficients,

  `R = - Aᵀ y`   and   `T = Σᵢ yᵢ Bᵢ + Σⱼ Rⱼ [lo j, hi j]`

and accepts when `T.hi < 0`. For every enclosed real LP and every feasible `x` in the box,
`0 = Σᵢ yᵢ (aᵢ·x) + Σⱼ rⱼ xⱼ ≤ Σᵢ yᵢ bᵢ + Σⱼ rⱼ xⱼ ∈ T` (`rⱼ = -Σᵢ yᵢ aᵢⱼ ∈ Rⱼ`), so `0 < 0`:
no enclosed LP is feasible (`RealFP.LP.F.IntLP.not_exists_of_checkInf`).

Text format: `realfp-lp-data 1` (the `RatLP` format) where any number may be an interval token
`[LO,HI]` (no spaces inside). Plain numbers are point intervals, so every finite-box
`realfp-lp-data 1` file is also valid `IntLP` data. A box bound may be an interval too; only its
outer end is used (`box j [a,b] [c,d]` means `a ≤ x_j ≤ d`). `obj` lines are ignored (the
interval check is for infeasibility only); infinite bounds and `free` are rejected.
-/
import RealFPLPFloat

namespace RealFP.LP.F

open Interval64 (fget)

/-- A box-bounded LP with rational interval data: entries `(j, aLo, aHi)`, right sides
    `(bLo, bHi)`, `≤`/`=` flags, and a finite rational box. Missing `rhs`, `isEq`, `lo`, `hi`
    entries are `(0, 0)`, `false`, `0`, `0`. -/
structure IntLP where
  n : Nat
  rows : Array (List (Nat × Rat × Rat))
  rhs : Array (Rat × Rat)
  isEq : Array Bool
  lo : Array Rat
  hi : Array Rat
  deriving Inhabited, Repr

namespace IntLP

/-- Number of rows. -/
def m (D : IntLP) : Nat := D.rows.size
def row (D : IntLP) (i : Nat) : List (Nat × Rat × Rat) := D.rows.getD i []
def bLo (D : IntLP) (i : Nat) : Rat := (D.rhs.getD i (0, 0)).1
def bHi (D : IntLP) (i : Nat) : Rat := (D.rhs.getD i (0, 0)).2
def eq (D : IntLP) (i : Nat) : Bool := D.isEq.getD i false
def l (D : IntLP) (j : Nat) : Rat := D.lo.getD j 0
def u (D : IntLP) (j : Nat) : Rat := D.hi.getD j 0

/-- The point LP `D` as interval data (needs a finite box: `noLo` / `noHi` are dropped, so use
    it only for data with every bound finite). -/
def ofRatLP (D : RatLP) : IntLP where
  n := D.n
  rows := D.rows.map fun r => r.map fun p => (p.1, p.2, p.2)
  rhs := D.rhs.map fun b => (b, b)
  isEq := D.isEq
  lo := D.lo
  hi := D.hi

/-- Statistics `(n, m, nnz)`. -/
def stats (D : IntLP) : Nat × Nat × Nat :=
  (D.n, D.m, D.rows.foldl (fun k r => k + r.length) 0)

end IntLP

/-- The interval `[lo, hi]` (outward-rounded ends). -/
def ivQ (lo hi : Rat) : Interval64 := ⟨(lo : Interval64).lo, (hi : Interval64).hi⟩

/-- Enclosure of a rational interval: `civ q` for a point interval (exact when `q` is a float),
    else `ivQ`. -/
def civ2 (lo hi : Rat) : Interval64 := if lo == hi then civ lo else ivQ lo hi

namespace IntLP

/-- Column indices in range. -/
def idxOk (D : IntLP) : Bool := D.rows.all (fun r => r.all (fun p => decide (p.1 < D.n)))

/-- Multiplier `yᵢ` is finite, and `≥ 0` unless row `i` is an equality. -/
def yOk1 (D : IntLP) (y : FloatArray) (i : Nat) : Bool :=
  match Interval64.Spec.bitsToRat? (fget y i).toBits with
  | some q => D.eq i || decide (0 ≤ q)
  | none => false

def yOk (D : IntLP) (y : FloatArray) : Bool := (List.range D.m).all (yOk1 D y)

/-- `R[j] -= Y * [aLo, aHi]` for the entries of one row. -/
def subRow (Y : Interval64) (R : Array Interval64) (l : List (Nat × Rat × Rat)) :
    Array Interval64 :=
  l.foldl (fun R p => R.modify p.1 (· - Y * civ2 p.2.1 p.2.2)) R

/-- `R = R₀ - Aᵀ y` over the rows in `L`. -/
def subRows (D : IntLP) (y : FloatArray) (R : Array Interval64) (L : List Nat) :
    Array Interval64 :=
  L.foldl (fun R i => subRow (pt (fget y i)) R (D.row i)) R

/-- Reduced costs `R = -Aᵀ y` (intervals). -/
def resid (D : IntLP) (y : FloatArray) : Array Interval64 :=
  subRows D y (Array.replicate D.n zI) (List.range D.m)

/-- `T₀ + Σ_{i ∈ L} yᵢ Bᵢ`. -/
def sumYB (D : IntLP) (y : FloatArray) (T : Interval64) (L : List Nat) : Interval64 :=
  L.foldl (fun T i => T + pt (fget y i) * civ2 (D.bLo i) (D.bHi i)) T

/-- `T₀ + Σ_{j ∈ L} Rⱼ [lⱼ, uⱼ]`. -/
def sumRX (D : IntLP) (R : Array Interval64) (T : Interval64) (L : List Nat) : Interval64 :=
  L.foldl (fun T j => T + R.getD j zI * ivQ (D.l j) (D.u j)) T

/-- The enclosure `T` of the Farkas bound `Σ yᵢ bᵢ + max_box Σ rⱼ xⱼ`. -/
def bound (D : IntLP) (y : FloatArray) : Interval64 :=
  sumRX D (resid D y) (sumYB D y zI (List.range D.m)) (List.range D.n)

/-- **Infeasibility certificate** for every real LP enclosed by `D`: the bound is negative. -/
def checkInf (D : IntLP) (y : FloatArray) : Bool :=
  idxOk D && yOk D y && hiLt (bound D y) 0

/-- Approximate (upper end of the) checked bound, for display: negative means the certificate
    proves infeasibility. -/
def boundHi (D : IntLP) (y : FloatArray) : Float := (bound D y).hi

/-! ## Text format -/

/-- A number or an interval token `[LO,HI]`. -/
def parseIv? (w : String) : Option (Rat × Rat) :=
  if w.startsWith "[" && w.endsWith "]" then
    match ((w.drop 1).dropEnd 1).toString.splitOn "," with
    | [a, b] => do let a ← parseRat? a; let b ← parseRat? b; some (a, b)
    | _ => none
  else (parseRat? w).map fun q => (q, q)

private def parseEntryI? (w : String) : Option (Nat × Rat × Rat) :=
  match w.splitOn ":" with
  | [j, a] => do
    let j ← (if j.isEmpty || !j.all Char.isDigit then none else some j.toNat!)
    let a ← parseIv? a; some (j, a.1, a.2)
  | _ => none

private def parseEntriesI? (ws : List String) : Option (List (Nat × Rat × Rat)) :=
  ws.foldr (fun w acc => acc.bind fun l => (parseEntryI? w).map (· :: l)) (some [])

private def natOf? (s : String) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit then none else some s.toNat!

/-- Parse `realfp-lp-data 1` with interval tokens. -/
def parse? (s : String) : Except String IntLP := do
  let lines := s.splitOn "\n"
  let mut D : IntLP := { n := 0, rows := #[], rhs := #[], isEq := #[], lo := #[], hi := #[] }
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
        let some k := natOf? k | throw err
        D := { D with n := k, lo := Array.replicate k 0, hi := Array.replicate k 0 }
      | ["boxall", a, c] =>
        let some a := parseIv? a | throw (err ++ " (interval data needs finite bounds)")
        let some c := parseIv? c | throw (err ++ " (interval data needs finite bounds)")
        D := { D with lo := Array.replicate D.n a.1, hi := Array.replicate D.n c.2 }
      | ["box", j, a, c] =>
        let some j := natOf? j | throw err
        let some a := parseIv? a | throw (err ++ " (interval data needs finite bounds)")
        let some c := parseIv? c | throw (err ++ " (interval data needs finite bounds)")
        if j ≥ D.n then throw err
        D := { D with lo := D.lo.set! j a.1, hi := D.hi.set! j c.2 }
      | "row" :: k :: r :: es =>
        let some r := parseIv? r | throw err
        let some es := parseEntriesI? es | throw err
        let e ← match k with
          | "le" => pure false
          | "eq" => pure true
          | _ => throw err
        D := { D with rows := D.rows.push es, rhs := D.rhs.push r, isEq := D.isEq.push e }
      | "obj" :: _ => pure ()
      | _ => throw err
  if !seenHeader then throw "missing header 'realfp-lp-data 1'"
  return D

/-- `parse?`, with the empty LP on a parse error (the soundness theorem holds for any `IntLP`). -/
def parse (s : String) : IntLP :=
  match parse? s with
  | .ok D => D
  | .error _ => default

private def ivText (a b : Rat) : String := if a == b then toString a else s!"[{a},{b}]"

/-- Print in the `realfp-lp-data 1` format with interval tokens (read back by `parse` and by
    `lp/realfp_lp.py`). -/
def toText (D : IntLP) : String := Id.run do
  let mut out : Array String := #["realfp-lp-data 1", s!"vars {D.n}"]
  for j in [0:D.n] do
    out := out.push s!"box {j} {D.l j} {D.u j}"
  for i in [0:D.m] do
    out := out.push s!"row {if D.eq i then "eq" else "le"} {ivText (D.bLo i) (D.bHi i)} {
      " ".intercalate ((D.row i).map fun p => s!"{p.1}:{ivText p.2.1 p.2.2}")}"
  return "\n".intercalate out.toList ++ "\n"

end IntLP

end RealFP.LP.F
