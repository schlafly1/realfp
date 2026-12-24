/-
Mathlib-free, precompiled part of the **Gram-matrix** SOS certificates (`docs/SOS.md`,
"Gram certificates"): instead of explicit weighted squares `Σ dᵢ lᵢ²`, a block carries a basis
`b₀, …, b_{r-1}` (polynomials, usually monomials) and a rational symmetric Gram matrix `Q`, and
stands for `σ = Σᵢⱼ Qᵢⱼ bᵢ bⱼ = bᵀ Q b`. The identity `q · p = eps + Σ g_K σ_K` is still checked
exactly over `ℚ`; `Q ⪰ 0` is checked by realfp's interval Cholesky test
(`Interval64.Mat.isPD` on the interval enclosure of `Q`), which scales to Gram matrices of size
in the hundreds where the exact `LDLᵀ` rationals of `realfp-sos-cert 1` blow up. Meant for
`native_decide`; soundness in `RealFPMathlib/SOS/Gram.lean`.

The certificate is passed to the check as **text** (`GCert.checkText`), so the term that
`native_decide` compiles stays small.
-/
import RealFPSOSNative
import RealFPLPFloat

namespace RealFP.SOS

open Interval64 (IMat)

/-- A Gram block: the product `g_K` of constraints, a basis and a rational Gram matrix (rows). -/
structure GramBlock where
  K : List Nat
  basis : List Poly
  Q : List (List Rat)
  deriving Repr, Inhabited

/-- Entry `(i, j)` of a list-of-rows matrix (`0` outside). -/
def qget (Q : List (List Rat)) (i j : Nat) : Rat := (Q.getD i []).getD j 0

namespace GramBlock

def r (b : GramBlock) : Nat := b.basis.length

/-- `bᵀ Q b = Σᵢⱼ Qᵢⱼ bᵢ bⱼ` as a sparse polynomial. -/
def poly (b : GramBlock) : Poly :=
  (List.range b.r).foldr (fun i acc =>
    (List.range b.r).foldr (fun j acc =>
      let q := qget b.Q i j
      if q = 0 then acc
      else Poly.add (Poly.scale [] q
        (Poly.mul (Poly.norm (b.basis.getD i [])) (Poly.norm (b.basis.getD j [])))) acc) acc) []

/-- `Q` is exactly symmetric. -/
def symOk (b : GramBlock) : Bool :=
  (List.range b.r).all fun i => (List.range b.r).all fun j => qget b.Q i j == qget b.Q j i

/-- The interval enclosure of `Q`. -/
def imat (b : GramBlock) : IMat := IMat.ofFn b.r fun i j => RealFP.LP.F.civ (qget b.Q i j)

/-- `Q ≻ 0`, rigorously (interval Cholesky of the enclosure). -/
def psdF (b : GramBlock) : Bool := b.symOk && Interval64.Mat.isPD b.imat

end GramBlock

/-- A Gram SOS certificate: the explicit-squares part (`qc`, `qsq`, `eps`, square blocks) and
    Gram blocks: `q · p = eps + Σ g_K σ_K + Σ g_K bᵀQb`. -/
structure GCert where
  base : Cert
  grams : List GramBlock
  deriving Repr, Inhabited

namespace GCert

def rhs (c : GCert) (gs : List Poly) : Poly :=
  c.grams.foldr (fun b acc => Poly.add (Poly.mul (gprod gs b.K) b.poly) acc) (c.base.rhs gs)

def residual (c : GCert) (p : Poly) (gs : List Poly) : Poly :=
  Poly.sub (Poly.mul (c.base.qpoly gs) p) (c.rhs gs)

/-- Signs, `Q ≻ 0` for every Gram block, and the exact identity. -/
def checkPoly (c : GCert) (p : Poly) (gs : List Poly) : Bool :=
  c.base.signsOk && c.base.zeroOk p gs && c.grams.all GramBlock.psdF && (c.residual p gs).all (fun t => t.2 == 0)

def check (c : GCert) (p : PExpr) (gs : List PExpr) : Bool :=
  c.checkPoly p.toPoly (gs.map PExpr.toPoly)

end GCert

/-! ### Text format `realfp-sos-gram 1`

    realfp-sos-gram 1
    qc 1                   # as in realfp-sos-cert 1 (qc, qsq, eps, block / sq)
    eps 0
    gram -                 # a Gram block over g_K (`-` = 1, else `0,2`)
    b 1@                   # basis element 0 (a polynomial)
    b 1@1                  # basis element 1
    q 0 0 2                # Q[0][0] = 2 (entries `i j v`; `i ≠ j` sets both Q[i][j], Q[j][i])
    q 0 1 -1/2
-/

def gParseRat? (s : String) : Option Rat := RealFP.LP.F.parseRat? s

def gParsePoly? (ts : List String) : Option Poly :=
  ts.mapM fun t => do
    match t.splitOn "@" with
    | [c, e] =>
      let q ← gParseRat? c
      let m ← if e.isEmpty then pure [] else (e.splitOn ",").mapM String.toNat?
      return (m, q)
    | _ => none

def gParseK? (k : String) : Option (List Nat) :=
  if k == "-" then some [] else (k.splitOn ",").mapM String.toNat?

/-- Gram blocks under construction: `(K, basis, entries)`. -/
abbrev GAcc := Array (List Nat × Array Poly × Array (Nat × Nat × Rat))

def setEnt (Q : Array (Array Rat)) (i j : Nat) (v : Rat) : Array (Array Rat) :=
  Q.modify i fun row => row.set! j v

def finishGram (g : List Nat × Array Poly × Array (Nat × Nat × Rat)) : GramBlock :=
  let r := g.2.1.size
  let Q0 : Array (Array Rat) := Array.replicate r (Array.replicate r 0)
  let Q := g.2.2.foldl (fun Q e => setEnt (setEnt Q e.1 e.2.1 e.2.2) e.2.1 e.1 e.2.2) Q0
  ⟨g.1, g.2.1.toList, Q.toList.map (·.toList)⟩

def parseGCert? (txt : String) : Option GCert := Id.run do
  let mut c : Cert := { blocks := [] }
  let mut blocks : Array (List Nat × Array (Rat × Poly)) := #[]
  let mut grams : GAcc := #[]
  let mut lastGram := false
  let mut hdr := false
  for raw in txt.splitOn "\n" do
    let ws := RealFP.LP.F.words ((raw.splitOn "#").headD "")
    match ws with
    | [] => pure ()
    | ["realfp-sos-gram", "1"] => hdr := true
    | ["qc", q] => match gParseRat? q with
      | some q => c := { c with qc := q }
      | none => return none
    | ["eps", q] => match gParseRat? q with
      | some q => c := { c with eps := q }
      | none => return none
    | ["qlin", d, k] => match gParseRat? d, k.toNat? with
      | some d, some k => c := { c with qlin := c.qlin ++ [(d, k)] }
      | _, _ => return none
    | "qsq" :: d :: ts => match gParseRat? d, gParsePoly? ts with
      | some d, some l => c := { c with qsq := c.qsq ++ [(d, l)] }
      | _, _ => return none
    | ["block", k] => match gParseK? k with
      | some K => blocks := blocks.push (K, #[]); lastGram := false
      | none => return none
    | "sq" :: d :: ts =>
      if blocks.isEmpty || lastGram then return none
      match gParseRat? d, gParsePoly? ts with
      | some d, some l => blocks := blocks.modify (blocks.size - 1) fun (K, L) => (K, L.push (d, l))
      | _, _ => return none
    | ["gram", k] => match gParseK? k with
      | some K => grams := grams.push (K, #[], #[]); lastGram := true
      | none => return none
    | "b" :: ts =>
      if grams.isEmpty || !lastGram then return none
      match gParsePoly? ts with
      | some l => grams := grams.modify (grams.size - 1) fun (K, B, E) => (K, B.push l, E)
      | none => return none
    | ["q", i, j, v] =>
      if grams.isEmpty || !lastGram then return none
      match i.toNat?, j.toNat?, gParseRat? v with
      | some i, some j, some v =>
        let r := (grams[grams.size - 1]!).2.1.size
        if i < r && j < r then
          grams := grams.modify (grams.size - 1) fun (K, B, E) => (K, B, E.push (i, j, v))
        else return none
      | _, _, _ => return none
    | _ => return none
  if !hdr then return none
  return some ⟨{ c with blocks := blocks.toList.map fun (K, L) => (K, L.toList) },
    grams.toList.map finishGram⟩

/-- Check a Gram certificate given as text (`false` if it does not parse). -/
def GCert.checkText (s : String) (p : PExpr) (gs : List PExpr) : Bool :=
  match parseGCert? s with
  | some c => c.check p gs
  | none => false

/-- `checkText` and `eps > 0` (for strict goals). -/
def GCert.checkPosText (s : String) (p : PExpr) (gs : List PExpr) : Bool :=
  match parseGCert? s with
  | some c => decide (0 < c.base.eps) && c.check p gs
  | none => false

end RealFP.SOS
