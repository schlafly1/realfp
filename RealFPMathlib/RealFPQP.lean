/-
Mathlib-free, precompiled part of the convex QP / SOCP certificates (`docs/Optimization.md`).

Data (`RatQP`): an LP `RatLP` (box, rows `a·x ≤ b` / `= b`, linear objective `c`) plus
* `quad`: entries `(i, j, v)`; the objective is `c·x + Σ v x_i x_j`;
* `socs`: second-order cones `‖(A_k x + b_k)‖₂ ≤ c_k·x + d_k`.

Certificate (`QCert`, binary64): row multipliers `y` (`≥ 0` on inequality rows), a centre `z`
(`≈ -x*`), cone multipliers `(t_k, u_k)` with `‖u_k‖ ≤ t_k` checked exactly in rationals, a
float `s` with `q(w) ≥ s ‖w‖²` (the quadratic form `q(w) = Σ v w_i w_j` checked by
`Interval64.Mat.lamMinGt` on its symmetric matrix), and per variable a flag `sqv j` choosing how
the residual `r_j` of `x_j` is bounded: by the box (Neumaier–Shcherbina, as in LP) or, when
`s > 0`, by completing the square. The Lagrangian
`L(x) = f(x) + Σ y_i (a_i·x - b_i) - Σ_k (t_k ρ_k(x) + u_k·w_k(x))` is `≤ f(x)` on the feasible
set and equals `q(x+z) - q(z) - Σ r_j x_j + κ`, which the bound encloses from below in
outward-rounded `Interval64` arithmetic. See `RealFPMathlib/QP/Basic.lean` for the proofs.
-/
import Interval64
import RealFPLPFloat

namespace RealFP.QP

open Interval64 (fget IMat)
open RealFP.LP.F

/-- A second-order cone constraint `‖(rows_i·x + off_i)_i‖₂ ≤ lin·x + d`. -/
structure SOC where
  rows : Array (List (Nat × Rat)) := #[]
  off : Array Rat := #[]
  lin : List (Nat × Rat) := []
  d : Rat := 0
  deriving Inhabited, Repr

namespace SOC
def m (C : SOC) : Nat := C.rows.size
def row (C : SOC) (i : Nat) : List (Nat × Rat) := C.rows.getD i []
def b (C : SOC) (i : Nat) : Rat := C.off.getD i 0
end SOC

/-- A convex quadratic / second-order cone program. -/
structure RatQP where
  lp : RatLP
  quad : List (Nat × Nat × Rat) := []
  socs : Array SOC := #[]
  deriving Inhabited, Repr

namespace RatQP
def n (P : RatQP) : Nat := P.lp.n
def soc (P : RatQP) (k : Nat) : SOC := P.socs.getD k {}
/-- Objective `0` (infeasibility certificates). -/
def zeroObj (P : RatQP) : RatQP := { P with lp := P.lp.zeroObj, quad := [] }
end RatQP

/-- A float certificate. -/
structure QCert where
  y : FloatArray := FloatArray.emptyWithCapacity 0
  z : FloatArray := FloatArray.emptyWithCapacity 0
  t : FloatArray := FloatArray.emptyWithCapacity 0
  u : Array FloatArray := #[]
  s : Float := 0
  sqv : Array Bool := #[]
  /-- The support of the quadratic form (distinct indices containing every `quad` index);
      the curvature bound `s` only applies to these variables. -/
  sup : Array Nat := #[]
  deriving Inhabited

namespace QCert
def uk (C : QCert) (k : Nat) : FloatArray := C.u.getD k (FloatArray.emptyWithCapacity 0)
def sq (C : QCert) (j : Nat) : Bool := C.sqv.getD j false
def inS (C : QCert) (j : Nat) : Bool := C.sup.contains j
end QCert

/-- The float is finite. -/
def finF (f : Float) : Bool := (Interval64.Spec.bitsToRat? f.toBits).isSome
/-- Its exact value (`0` if not finite). -/
def ratF (f : Float) : Rat := (Interval64.Spec.bitsToRat? f.toBits).getD 0

/-! ## Checks -/

def quadIdx (P : RatQP) : Bool := P.quad.all fun e => decide (e.1 < P.n) && decide (e.2.1 < P.n)

def socIdx (P : RatQP) : Bool :=
  P.socs.all fun C => C.lin.all (fun p => decide (p.1 < P.n)) &&
    C.rows.all (fun r => r.all fun p => decide (p.1 < P.n))

/-- Cone multiplier `k`: finite, `0 ≤ t`, `Σ u_i² ≤ t²` exactly. -/
def coneOk1 (P : RatQP) (C : QCert) (k : Nat) : Bool :=
  let t := fget C.t k
  let u := C.uk k
  let S := P.soc k
  finF t && (List.range S.m).all (fun i => finF (fget u i)) && decide (0 ≤ ratF t) &&
    decide (((List.range S.m).map fun i => ratF (fget u i) * ratF (fget u i)).sum ≤ ratF t * ratF t)

def conesOk (P : RatQP) (C : QCert) : Bool := (List.range P.socs.size).all (coneOk1 P C)

/-- `R[j] += Y * a` for the entries of one row. -/
def addRow (Y : Interval64) (R : Array Interval64) (l : List (Nat × Rat)) : Array Interval64 :=
  l.foldl (fun R p => R.modify p.1 (· + Y * civ p.2)) R

/-- Add cone `k`'s multiplier terms `t_k c_k + A_kᵀ u_k`. -/
def coneRow (P : RatQP) (C : QCert) (R : Array Interval64) (k : Nat) : Array Interval64 :=
  let S := P.soc k
  let u := C.uk k
  (List.range S.m).foldl (fun R i => addRow (pt (fget u i)) R (S.row i))
    (addRow (pt (fget C.t k)) R S.lin)

/-- Add `v z_j` to `R_i` and `v z_i` to `R_j`. -/
def quadRow (z : FloatArray) (R : Array Interval64) (e : Nat × Nat × Rat) : Array Interval64 :=
  addRow (pt (fget z e.1)) (addRow (pt (fget z e.2.1)) R [(e.1, e.2.2)]) [(e.2.1, e.2.2)]

/-- The residual `r = -c - Aᵀy + Σ_k (t_k c_k + A_kᵀ u_k) + (Q + Qᵀ) z`. -/
def qresid (P : RatQP) (C : QCert) : Array Interval64 :=
  let R := resid P.lp.negObj C.y
  let R := (List.range P.socs.size).foldl (coneRow P C) R
  P.quad.foldl (quadRow C.z) R

/-- `T + t_k d_k + Σ_i u_ki b_ki`. -/
def coneK (P : RatQP) (C : QCert) (T : Interval64) (k : Nat) : Interval64 :=
  let S := P.soc k
  let u := C.uk k
  (List.range S.m).foldl (fun T i => T + pt (fget u i) * civ (S.b i))
    (T + pt (fget C.t k) * civ S.d)

/-- `T + v z_i z_j`. -/
def quadK (z : FloatArray) (T : Interval64) (e : Nat × Nat × Rat) : Interval64 :=
  T + civ e.2.2 * (pt (fget z e.1) * pt (fget z e.2.1))

/-- Enclosure of the bound on `r_j x_j - s (x_j + z_j)²`. -/
def gTerm (P : RatQP) (C : QCert) (R : Array Interval64) (j : Nat) : Interval64 :=
  let r := R.getD j zI
  let sq := ratF C.s
  if C.sq j then r * (r * civ (1 / (4 * sq)) - pt (fget C.z j))
  else
    let w := boxIv P.lp j + pt (fget C.z j)
    r * zIv P.lp j + (if C.inS j && decide (sq < 0) then civ (-sq) * (w * w) else zI)

/-- Side condition of `gTerm`. -/
def colQ (P : RatQP) (C : QCert) (R : Array Interval64) (j : Nat) : Bool :=
  let sq := ratF C.s
  if C.sq j then C.inS j && decide (0 < sq)
  else colOk P.lp R j && (!C.inS j || decide (0 ≤ sq) || (P.lp.hasLo j && P.lp.hasHi j))

/-- The support is valid: indices `< n`, distinct, containing every `quad` index. -/
def supOk (P : RatQP) (C : QCert) : Bool :=
  C.sup.all (fun j => decide (j < P.n)) && decide C.sup.toList.Nodup &&
    P.quad.all fun e => C.inS e.1 && C.inS e.2.1

/-- One `quad` entry added to the dense matrix (indices are positions in `sup`). -/
def denseStep (S : List Nat) (A : Array Rat) (e : Nat × Nat × Rat) : Array Rat :=
  let a := S.idxOf e.1
  let b := S.idxOf e.2.1
  let A := A.modify (a * S.length + b) (· + e.2.2 / 2)
  A.modify (b * S.length + a) (· + e.2.2 / 2)

/-- The dense symmetric matrix `(Q + Qᵀ)/2` on the support (row-major, rationals). -/
def qDense (P : RatQP) (S : List Nat) : Array Rat :=
  P.quad.foldl (denseStep S) (Array.replicate (S.length * S.length) 0)

def qMat (P : RatQP) (C : QCert) : IMat :=
  let S := C.sup.toList
  let A := qDense P S
  IMat.ofFn S.length fun a b => civ (A.getD (a * S.length + b) 0)

/-- `q(w) ≥ s ‖w‖²`. -/
def psdOk (P : RatQP) (C : QCert) : Bool :=
  (P.quad.isEmpty && decide (ratF C.s ≤ 0)) || Interval64.Mat.lamMinGt (qMat P C) C.s

/-- Enclosure `S` of `-κ + q(z) + Σ_j g_j`; the lower bound is `-S`. -/
def boundQP (P : RatQP) (C : QCert) : Interval64 :=
  let R := qresid P C
  let T := sumYB P.lp C.y zI (List.range P.lp.m)
  let T := (List.range P.socs.size).foldl (coneK P C) T
  let T := P.quad.foldl (quadK C.z) T
  (List.range P.n).foldl (fun T j => T + gTerm P C R j) T

/-- All checks except the bound. -/
def preOk (P : RatQP) (C : QCert) : Bool :=
  idxOk P.lp && quadIdx P && socIdx P && yOk P.lp C.y &&
    (List.range P.n).all (fun j => finF (fget C.z j)) && conesOk P C && finF C.s && supOk P C && psdOk P C &&
    (let R := qresid P C; (List.range P.n).all (colQ P C R))

/-- Certificate check for `∀ x ∈ box, feasible x → v ≤ f(x)`. -/
def checkQP (P : RatQP) (C : QCert) (v : Rat) : Bool :=
  preOk P C && (boundQP P C).hiLe (-v)

/-- Infeasibility: with objective `0`, a bound `v > 0`. -/
def checkInfQP (P : RatQP) (C : QCert) (v : Rat) : Bool :=
  decide (0 < v) && checkQP P.zeroObj C v

/-- Approximate value of the certified lower bound (for display). -/
def boundLo (P : RatQP) (C : QCert) : Float := -(boundQP P C).hi

/-! ## Exact feasible points (upper bounds) -/

def quadQ (l : List (Nat × Nat × Rat)) (x : Array Rat) : Rat :=
  (l.map fun e => e.2.2 * x.getD e.1 0 * x.getD e.2.1 0).sum

def objQ (P : RatQP) (x : Array Rat) : Rat := linQ P.lp.obj x + quadQ P.quad x

def socQ (S : SOC) (x : Array Rat) : Bool :=
  let ρ := linQ S.lin x + S.d
  decide (0 ≤ ρ) &&
    decide (((List.range S.m).map fun i =>
      (linQ (S.row i) x + S.b i) * (linQ (S.row i) x + S.b i)).sum ≤ ρ * ρ)

def feasQP (P : RatQP) (x : Array Rat) : Bool :=
  checkFeas P.lp x && (List.range P.socs.size).all fun k => socQ (P.soc k) x

/-- A feasible point with `f(x) ≤ v`. -/
def checkPointQP (P : RatQP) (x : Array Rat) (v : Rat) : Bool :=
  feasQP P x && decide (objQ P x ≤ v)

/-! ## Text formats

`realfp-qp-data 1`: the `realfp-lp-data 1` lines plus
```
quad i j v            -- adds v x_i x_j to the objective
soc d j:a ...         -- starts a cone with right side  Σ a x_j + d
socrow b j:a ...      -- a component  Σ a x_j + b  of the left side of the last cone
```
`realfp-qp-cert 1`:
```
bound V               -- the certified lower bound (rational)
s HEX                 -- q(w) ≥ s‖w‖²
y HEX ...             -- row multipliers
z HEX ...             -- centre
t HEX ...             -- cone multipliers
u K HEX ...           -- one line per cone K
sq j j ...            -- variables bounded by completing the square
sup j j ...           -- support of the quadratic form (distinct; all `quad` indices)
point r r ...         -- optional feasible point (rationals)
value V'              -- optional: f(point) ≤ V'
```
-/

private def entryQ? (w : String) : Option (Nat × Rat) :=
  match w.splitOn ":" with
  | [j, a] => do
    let j ← parseRat? j
    let a ← parseRat? a
    if j.den = 1 ∧ 0 ≤ j then some (j.num.toNat, a) else none
  | _ => none

private def entriesQ? (ws : List String) : Option (List (Nat × Rat)) :=
  ws.foldr (fun w acc => acc.bind fun l => (entryQ? w).map (· :: l)) (some [])

private def natQ? (w : String) : Option Nat := do
  let q ← parseRat? w
  if q.den = 1 ∧ 0 ≤ q then some q.num.toNat else none

def parseQP? (s : String) : Except String RatQP := do
  let mut quad : Array (Nat × Nat × Rat) := #[]
  let mut socs : Array SOC := #[]
  let mut rest : Array String := #[]
  let mut hdr := false
  for line in s.splitOn "\n" do
    let err := s!"cannot parse '{line}'"
    match words line with
    | ["realfp-qp-data", "1"] => hdr := true; rest := rest.push "realfp-lp-data 1"
    | ["quad", i, j, v] =>
      let some i := natQ? i | throw err
      let some j := natQ? j | throw err
      let some v := parseRat? v | throw err
      quad := quad.push (i, j, v)
    | "soc" :: d :: es =>
      let some d := parseRat? d | throw err
      let some es := entriesQ? es | throw err
      socs := socs.push { lin := es, d := d }
    | "socrow" :: b :: es =>
      let some b := parseRat? b | throw err
      let some es := entriesQ? es | throw err
      if socs.isEmpty then throw s!"'socrow' before 'soc': {line}"
      socs := socs.modify (socs.size - 1) fun C => { C with rows := C.rows.push es, off := C.off.push b }
    | _ => rest := rest.push line
  if !hdr then throw "missing header 'realfp-qp-data 1'"
  let D ← parse? ("\n".intercalate rest.toList)
  return { lp := D, quad := quad.toList, socs := socs }

def parseQP (s : String) : RatQP :=
  match parseQP? s with
  | .ok P => P
  | .error _ => default

private def entriesText (l : List (Nat × Rat)) : String :=
  " ".intercalate (l.map fun p => s!"{p.1}:{p.2}")

def RatQP.toText (P : RatQP) : String := Id.run do
  let t := P.lp.toText
  let body := (t.splitOn "\n").drop 1
  let mut out : Array String := #["realfp-qp-data 1"]
  for l in body do
    if l != "" then out := out.push l
  for e in P.quad do out := out.push s!"quad {e.1} {e.2.1} {e.2.2}"
  for S in P.socs do
    out := out.push s!"soc {S.d} {entriesText S.lin}"
    for i in List.range S.m do out := out.push s!"socrow {S.b i} {entriesText (S.row i)}"
  return "\n".intercalate out.toList ++ "\n"

/-- The line `key …` of a certificate (words after the key). -/
def certLine? (key : String) (s : String) : Option (List String) :=
  ((s.splitOn "\n").find? (fun l => (words l).head? == some key)).map fun l => (words l).drop 1

def floatsOf? (ws : List String) : Option FloatArray :=
  ws.foldl (fun acc w => acc.bind fun a => (parseHexFloat? w).map a.push)
    (some (FloatArray.emptyWithCapacity 0))

def parseQCert? (s : String) : Except String QCert := do
  let get (k : String) : Except String FloatArray :=
    match certLine? k s with
    | some ws => match floatsOf? ws with
      | some a => pure a
      | none => throw s!"bad hex floats on line '{k}'"
    | none => pure (FloatArray.emptyWithCapacity 0)
  let y ← get "y"
  let z ← get "z"
  let t ← get "t"
  let sv ← get "s"
  let mut u : Array FloatArray := Array.replicate t.size (FloatArray.emptyWithCapacity 0)
  for l in s.splitOn "\n" do
    match words l with
    | "u" :: k :: ws =>
      let some k := natQ? k | throw s!"bad line '{l}'"
      let some a := floatsOf? ws | throw s!"bad line '{l}'"
      if k < u.size then u := u.set! k a else throw s!"cone index {k} out of range"
    | _ => pure ()
  let sqs ← match certLine? "sq" s with
    | some ws => match ws.foldr (fun w acc => acc.bind fun l => (natQ? w).map (· :: l)) (some []) with
      | some l => pure l
      | none => throw "bad 'sq' line"
    | none => pure []
  let sup ← match certLine? "sup" s with
    | some ws => match ws.foldr (fun w acc => acc.bind fun l => (natQ? w).map (· :: l)) (some []) with
      | some l => pure l.toArray
      | none => throw "bad 'sup' line"
    | none => pure #[]
  let nz := z.size
  return { y, z, t, u, s := if sv.size > 0 then fget sv 0 else 0,
           sqv := ((List.range nz).map fun j => sqs.contains j).toArray, sup }

def parseQCert (s : String) : QCert :=
  match parseQCert? s with
  | .ok C => C
  | .error _ => default

/-- The `bound`, `value` rationals and the `point` of a certificate. -/
def certRat? (key : String) (s : String) : Option Rat :=
  match certLine? key s with
  | some [w] => parseRat? w
  | _ => none

def certPointQ? (s : String) : Option (Array Rat) :=
  (certLine? "point" s).bind fun ws => parseRats? (" ".intercalate ws)

end RealFP.QP
