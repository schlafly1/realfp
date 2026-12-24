import RealFPGridNative.Disj

/-! # Split rule `sr = 2` ("weighted")

Like the widest rule (format 4c, `splitVarW`), with the binary64 width multiplied by a per-variable
weight computed from the box (docs/CertificateFormats.md §2.9.2). The certificate stores no variable, so the
rule must be reproduced bit-exactly by the producer (reference: `sphere-packing/n6/realfp/n6ref.py`, `split_var_w`)
and by the C checker (`c/grid_x.c`, `rfx_split_var_w`). Soundness never depends on it (the checker
takes the variable from the decoded tree).

All arithmetic is binary64, round to nearest. `fmin a b = if b < a then b else a` and
`fmax a b = if a < b then b else a` (Python's `min`/`max` on two floats, also with NaN). -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- A variable's weight: a constant, or `w × mSin x_g` (`mSin` = cheap upper proxy for the
maximum of `sin` on `x_g ⊂ [0, π]`). -/
inductive SrW where
  | c (w : Float)
  | sinmax (g : Nat) (w : Float)
  deriving Inhabited, Repr

/-- Python's `min(a, b)` for floats. -/
def fmin (a b : Float) : Float := if b < a then b else a
/-- Python's `max(a, b)` for floats. -/
def fmax (a b : Float) : Float := if a < b then b else a

/-- binary64 `π` rounded to nearest (`400921fb54442d18`). -/
def piRN : Float := Float.ofBits 0x400921fb54442d18

/-- `min(1, t, π − t)` maximised over `[lo, hi]`, an upper bound of `sin` there (up to rounding;
only a heuristic weight). -/
def mSin (lo hi : Float) : Float :=
  if 1 ≤ hi && lo ≤ piRN - 1 then 1
  else fmin (fmax (fmin lo (piRN - lo)) (fmin hi (piRN - hi))) 1

/-- The weight of variable `i` on the box. -/
def srWeight (ws : Array SrW) (env : Array Interval64) (i : Nat) : Float :=
  match ws.getD i (.c 1) with
  | .c w => w
  | .sinmax g w => let X := env.getD g zeroI; w * mSin X.lo X.hi

/-- **`sr = 2` split variable.** Over `i = (l mod d + t) mod d`, `t = 0 … d−1`, with `lo < hi`: the
largest score `(hi − lo) × weight`; ties and any later score that is not strictly larger (NaN) go
to the earlier candidate; `l mod d` if there is no candidate. -/
def splitVarWt (ws : Array SrW) (d l : Nat) (env : Array Interval64) : Nat :=
  let i0 := l % d
  let r := (List.range d).foldl (init := (none : Option (Nat × Float))) fun acc t =>
    let i := (i0 + t) % d
    let X := env.getD i zeroI
    if X.lo < X.hi then
      let s := (X.hi - X.lo) * srWeight ws env i
      match acc with
      | none => some (i, s)
      | some (j, bs) => if bs < s then some (i, s) else some (j, bs)
    else acc
  match r with
  | some (i, _) => i
  | none => i0

/-- The split rules of format 5: `0` cyclic (`splitVar`), `1` widest (`splitVarW`), `2` weighted. -/
def splitVarX (sr : Nat) (ws : Array SrW) (d l : Nat) (env : Array Interval64) : Nat :=
  if sr == 2 then splitVarWt ws d l env else splitVarR sr d l env

end RealFP.Grid
