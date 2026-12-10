/-
Mathlib-free, precompiled part of the SDP certificates (`docs/SDP.md`, phase 3): weak-duality
bounds for semidefinite programs with rational data.

Data (`RatSDP`): a symmetric `n × n` matrix variable `X ⪰ 0`, constraints `⟨Aᵢ, X⟩ ≤ bᵢ`
(or `= bᵢ`) and the objective `⟨C, X⟩`. Matrices are sparse lists of entries `(p, q, v)`,
meaning `M p q = M q p = v` (entries add up), so `⟨M, X⟩ = Σ v (X p q + X q p)` for `p ≠ q` and
`Σ v X p p` on the diagonal.

Certificate: multipliers `y` (`≥ 0` on `≤` rows), a lower eigenvalue bound `s` for the slack
`Z = Σ yᵢ Aᵢ − C`, and, when `s < 0`, weights `μ` with `Σ μᵢ Aᵢ = I` exactly (`μᵢ ≥ 0` on `≤`
rows), so that `tr X ≤ T = Σ μᵢ bᵢ`. Then for every feasible `X ⪰ 0`

  `⟨C, X⟩ = Σ yᵢ ⟨Aᵢ, X⟩ − ⟨Z, X⟩ ≤ Σ yᵢ bᵢ − s · tr X ≤ Σ yᵢ bᵢ + max(0, −s) · T`

(Jansson's rigorous bound; `RealFP.SDP.le_of_checkF` in `RealFPMathlib/SDP/Basic.lean`).

The float check computes `Z` as an interval matrix from the binary64 `y` by flattening the
matrices to an LP over `vec X` (index `p * n + q`) and reusing the LP residual
`RealFP.LP.F.resid`, then proves `Z − s I ≻ 0` with realfp's interval Cholesky / Gershgorin
check `Interval64.IMat.lamMinGt`. It is meant for `native_decide`.
-/
import Interval64
import RealFPLPFloat

namespace RealFP.SDP

open Interval64 (fget IMat)
open RealFP.LP.F

/-- Sparse symmetric matrix: entries `(p, q, v)`. -/
abbrev Entries := List (Nat × Nat × Rat)

/-- An SDP with rational data (matrix size `n`). Missing `rhs` / `isEq` entries are `0` / `false`. -/
structure RatSDP where
  n : Nat
  obj : Entries
  rows : Array Entries
  rhs : Array Rat
  isEq : Array Bool
  deriving Inhabited, Repr

namespace RatSDP

def m (D : RatSDP) : Nat := D.rows.size
def row (D : RatSDP) (i : Nat) : Entries := D.rows.getD i []
def b (D : RatSDP) (i : Nat) : Rat := D.rhs.getD i 0
def eq (D : RatSDP) (i : Nat) : Bool := D.isEq.getD i false
def negObj (D : RatSDP) : RatSDP := { D with obj := D.obj.map fun e => (e.1, e.2.1, -e.2.2) }
def zeroObj (D : RatSDP) : RatSDP := { D with obj := [] }

end RatSDP

/-- Flatten a symmetric matrix to `vec` coordinates `p * n + q` (both triangles). -/
def flat (n : Nat) (l : Entries) : List (Nat × Rat) :=
  l.flatMap fun e => if e.1 = e.2.1 then [(e.1 * n + e.2.1, e.2.2)]
    else [(e.1 * n + e.2.1, e.2.2), (e.2.1 * n + e.1, e.2.2)]

/-- The LP over `vec X` with the same rows (no box). -/
def RatSDP.lp (D : RatSDP) : RatLP where
  n := D.n * D.n
  rows := D.rows.map (flat D.n)
  rhs := D.rhs
  isEq := D.isEq
  obj := flat D.n D.obj
  lo := #[]
  hi := #[]

def entOk (n : Nat) (l : Entries) : Bool := l.all fun e => decide (e.1 < n) && decide (e.2.1 < n)

/-- Matrix indices in range. -/
def idxOk (D : RatSDP) : Bool := D.rows.all (entOk D.n) && entOk D.n D.obj

/-- Coefficient of `x_k` in a sparse list (duplicates add up); `RealFP.LP.F.cf`. -/
def coef : List (Nat × Rat) → Nat → Rat
  | [], _ => 0
  | p :: l, k => (if p.1 = k then p.2 else 0) + coef l k

/-- Coefficient `k` of `Σᵢ wᵢ Aᵢ` (in `vec` coordinates), exactly. -/
def wsum (D : RatSDP) (w : Nat → Rat) (k : Nat) : Rat :=
  ((List.range D.m).map fun i => if w i = 0 then 0 else w i * coef (flat D.n (D.row i)) k).sum

/-- `μᵢ ≥ 0` on `≤` rows. -/
def signOk (D : RatSDP) (w : Nat → Rat) : Bool := (List.range D.m).all fun i => D.eq i || decide (0 ≤ w i)

/-- `Σ μᵢ Aᵢ = I` exactly, `μᵢ ≥ 0` on `≤` rows: then `tr X ≤ Σ μᵢ bᵢ` on the feasible set. -/
def muOk (D : RatSDP) (mu : Array Rat) : Bool :=
  signOk D (mu.getD · 0) &&
  (List.range (D.n * D.n)).all fun k => wsum D (mu.getD · 0) k == if k / D.n = k % D.n then 1 else 0

/-- The trace bound `Σ μᵢ bᵢ`. -/
def traceB (D : RatSDP) (mu : Array Rat) : Rat := ((List.range D.m).map fun i => mu.getD i 0 * D.b i).sum

/-! ### Float path -/

/-- `Z = Σ yᵢ Aᵢ − C` as an interval matrix: minus the LP residual `c − Aᵀ y` of `vec`. -/
def zMat (D : RatSDP) (y : FloatArray) : IMat :=
  let R := resid D.lp y
  IMat.ofFn D.n fun i j => -(R.getD (i * D.n + j) zI)

/-- The rational value of a finite float (`none` for NaN / ∞). -/
def fRat? (f : Float) : Option Rat := Interval64.Spec.bitsToRat? f.toBits

/-- Enclosure of the bound `Σ yᵢ bᵢ + max(0, −s) T`. -/
def boundF (D : RatSDP) (y : FloatArray) (s : Rat) (mu : Array Rat) : Interval64 :=
  let T := sumYB D.lp y zI (List.range D.m)
  if s < 0 then T + civ (-s * traceB D mu) else T

/-- The checks shared by `checkF` / `checkFLt`: indices, signs, `Z − s I ≻ 0`, the trace bound. -/
def coreF (D : RatSDP) (y : FloatArray) (s : Float) (mu : Array Rat) : Option Rat :=
  match fRat? s with
  | none => none
  | some sq =>
    if idxOk D && yOk D.lp y && Interval64.Mat.lamMinGt (zMat D y) s && (!decide (sq < 0) || muOk D mu)
    then some sq else none

/-- Certificate check for `∀ X ⪰ 0, feasible X → ⟨C, X⟩ ≤ v`. -/
def checkF (D : RatSDP) (y : FloatArray) (s : Float) (mu : Array Rat) (v : Rat) : Bool :=
  match coreF D y s mu with
  | some sq => (boundF D y sq mu).hiLe v
  | none => false

/-- Certificate check for `⟨C, X⟩ < v`. -/
def checkFLt (D : RatSDP) (y : FloatArray) (s : Float) (mu : Array Rat) (v : Rat) : Bool :=
  match coreF D y s mu with
  | some sq => hiLt (boundF D y sq mu) v
  | none => false

/-- Lower bound `v ≤ ⟨C, X⟩`: the upper bound `−v` for `−C`. -/
def checkFGe (D : RatSDP) (y : FloatArray) (s : Float) (mu : Array Rat) (v : Rat) : Bool :=
  checkF D.negObj y s mu (-v)

/-- Infeasibility: the bound for `C = 0` is negative. -/
def checkFInf (D : RatSDP) (y : FloatArray) (s : Float) (mu : Array Rat) : Bool :=
  checkFLt D.zeroObj y s mu 0

/-! ### Text formats -/

/-- `p:q:v` -/
def parseEnt? (w : String) : Option (Nat × Nat × Rat) :=
  match w.splitOn ":" with
  | [p, q, v] => do
    let p ← p.toNat?
    let q ← q.toNat?
    let v ← parseRat? v
    pure (p, q, v)
  | _ => none

def parseEnts? (ws : List String) : Option Entries := ws.mapM parseEnt?

/-- Parse `realfp-sdp-data 1` text:

    realfp-sdp-data 1
    size 3
    obj 0:1:1 1:2:1          # entries p:q:v (M p q = M q p = v)
    row eq 1 0:0:1           # ⟨A, X⟩ = 1
    row le 2 0:1:1/2 2:2:1   # ⟨A, X⟩ ≤ 2

  `#` starts a comment. -/
def parse? (s : String) : Except String RatSDP := do
  let mut n : Option Nat := none
  let mut obj : Entries := []
  let mut rows : Array Entries := #[]
  let mut rhs : Array Rat := #[]
  let mut eqs : Array Bool := #[]
  let mut hdr := false
  for raw in s.splitOn "\n" do
    let line := ((raw.splitOn "#").headD "")
    match words line with
    | [] => pure ()
    | ["realfp-sdp-data", "1"] => hdr := true
    | ["size", k] => match k.toNat? with
      | some k => n := some k
      | none => throw s!"bad size: {k}"
    | "obj" :: es => match parseEnts? es with
      | some l => obj := obj ++ l
      | none => throw s!"bad obj line: {line}"
    | "row" :: kind :: bs :: es =>
      let some b := parseRat? bs | throw s!"bad rhs: {bs}"
      let some l := parseEnts? es | throw s!"bad row: {line}"
      let e ← match kind with
        | "eq" => pure true
        | "le" => pure false
        | "ge" => pure false
        | _ => throw s!"bad row kind: {kind}"
      if kind == "ge" then
        rows := rows.push (l.map fun e => (e.1, e.2.1, -e.2.2)); rhs := rhs.push (-b)
      else
        rows := rows.push l; rhs := rhs.push b
      eqs := eqs.push e
    | w :: _ => throw s!"unknown line: {w}"
  unless hdr do throw "missing header `realfp-sdp-data 1`"
  let some k := n | throw "missing `size`"
  return ⟨k, obj, rows, rhs, eqs⟩

def parse (s : String) : RatSDP := match parse? s with
  | .ok D => D
  | .error _ => ⟨0, [], #[], #[], #[]⟩

def ratStr (q : Rat) : String := if q.den == 1 then toString q.num else s!"{q.num}/{q.den}"

def entsText (l : Entries) : String := " ".intercalate (l.map fun e => s!"{e.1}:{e.2.1}:{ratStr e.2.2}")

def RatSDP.toText (D : RatSDP) : String := Id.run do
  let mut s := s!"realfp-sdp-data 1\nsize {D.n}\nobj {entsText D.obj}\n"
  for i in [0:D.m] do
    s := s ++ s!"row {if D.eq i then "eq" else "le"} {ratStr (D.b i)} {entsText (D.row i)}\n"
  return s

def RatSDP.stats (D : RatSDP) : Nat × Nat × Nat :=
  (D.n, D.m, D.rows.foldl (fun a r => a + r.length) D.obj.length)

/-- A line `key w₁ w₂ …` of a certificate. -/
def certLine? (s : String) (key : String) : Option (List String) :=
  (s.splitOn "\n").findSome? fun l => match words l with
    | k :: ws => if k == key then some ws else none
    | [] => none

/-- Float certificate (`realfp-sdpf-cert 1`): `lambda HEX`, `y HEX…`, optional `mu RAT…`. -/
def certF? (s : String) : Option (Float × FloatArray × Array Rat) := do
  let lam ← certLine? s "lambda"
  let lam ← match lam with | [w] => parseHexFloat? w | _ => none
  let y ← certLine? s "y"
  let y ← parseFloats? (" ".intercalate y)
  let mu ← match certLine? s "mu" with
    | some ws => (ws.mapM parseRat?).map List.toArray
    | none => some #[]
  pure (lam, y, mu)

/-- Exact certificate (`realfp-sdp-cert 1`): `lambda RAT`, `y RAT…`, optional `mu RAT…`. -/
def certQ? (s : String) : Option (Rat × Array Rat × Array Rat) := do
  let lam ← certLine? s "lambda"
  let lam ← match lam with | [w] => parseRat? w | _ => none
  let y ← certLine? s "y"
  let y ← (y.mapM parseRat?).map List.toArray
  let mu ← match certLine? s "mu" with
    | some ws => (ws.mapM parseRat?).map List.toArray
    | none => some #[]
  pure (lam, y, mu)

/-! ### Generators -/

/-- Max-cut relaxation of a graph on `n` vertices: maximise `¼ ⟨L, X⟩` (`L` the Laplacian)
    subject to `X i i = 1`. Every cut `z ∈ {±1}ⁿ` gives `X = z zᵀ` with value = cut size. -/
def maxcut (n : Nat) (edges : List (Nat × Nat)) : RatSDP := Id.run do
  let mut deg : Array Nat := Array.replicate n 0
  for (a, b) in edges do
    deg := (deg.modify a (· + 1)).modify b (· + 1)
  let diag : Entries := (List.range n).filterMap fun i =>
    if deg[i]! = 0 then none else some (i, i, (deg[i]! : Rat) / 4)
  let off : Entries := edges.map fun (a, b) => (a, b, (-1 : Rat) / 4)
  return ⟨n, diag ++ off, (List.range n).toArray.map (fun i => [(i, i, 1)]),
    Array.replicate n 1, Array.replicate n true⟩

/-- Lovász theta of a graph: maximise `⟨J, X⟩` subject to `tr X = 1`, `X a b = 0` for edges. -/
def theta (n : Nat) (edges : List (Nat × Nat)) : RatSDP :=
  let J : Entries := (List.range n).flatMap fun i => (List.range (i + 1)).map fun j => (j, i, 1)
  let tr : Entries := (List.range n).map fun i => (i, i, 1)
  ⟨n, J, (#[tr] ++ edges.toArray.map fun (a, b) => [(a, b, (1 : Rat))]),
    #[1] ++ Array.replicate edges.length 0, Array.replicate (edges.length + 1) true⟩

/-- Cycle `C_n`. -/
def cycle (n : Nat) : List (Nat × Nat) := (List.range n).map fun i => (i, (i + 1) % n)

/-- Random graph `G(n, d/100)` from the LCG of `RealFP.LP.F.randomLP`. -/
def randomGraph (n d seed : Nat) : List (Nat × Nat) := Id.run do
  let mut s := seed
  let mut es : Array (Nat × Nat) := #[]
  for i in [0:n] do
    for j in [i+1:n] do
      s := lcg s
      if (s / 65536) % 100 < d then es := es.push (i, j)
  return es.toList

end RealFP.SDP
