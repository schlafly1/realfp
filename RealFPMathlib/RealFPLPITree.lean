/-
Mathlib-free, precompiled part of the interval split trees with extra rows (`docs/LP.md`,
"Split trees with extra rows").

An `ITree` proves that a box-bounded *interval* LP `D : IntLP` has no feasible point that also
satisfies a user predicate `S` (the "model", e.g. geometry that the LP only partly encodes).
Nodes:

* `leaf y`: a binary64 Farkas vector for the interval LP at this node (the root rows, then the
  path rows from the root down), checked by `IntLP.checkInf`.
* `split a t l r`: the left subtree may assume `a·x ≤ t`, the right one `a·x ≥ t` (appended as the
  point row `-a·x ≤ -t`).
* `splitRows a t rowsL l rowsR r`: as `split`, and the left child also gets the interval rows
  `rowsL`, the right child `rowsR` (after its split row). The rows are *case facts*: valid only in
  that case. The checker does not know why they hold; the soundness theorem
  (`RealFP.LP.F.IntLP.not_exists_of_checkITree_on`, `RealFPMathlib/LP/IntTree.lean`) takes one
  hypothesis per `splitRows` side, which the user proves.

Text format (`realfp-ilpt-cert 1`), nodes in preorder:
```
realfp-ilpt-cert 1
split T j:a j:a ...            # plain split: left Σ a x_j ≤ T, right Σ a x_j ≥ T
splitrows T j:a j:a ...        # split with extra rows, followed by its row lines:
rowL le|eq RHS j:COEF ...      #   an extra row of the left child (any number, in order)
rowR le|eq RHS j:COEF ...      #   an extra row of the right child
y HEX HEX ...                  # a leaf (as in realfp-lpf-cert 1)
```
`RHS` and `COEF` are numbers or interval tokens `[LO,HI]` (as in `realfp-lp-data 1`); the split
form `a` and `T` are rationals. A leaf vector has one entry per row of its LP: the rows of `D`,
then for each node on the path from the root: its split row, then that child's extra rows.
-/
import RealFPLPTree

namespace RealFP.LP.F

/-- An interval row `Σₖ [aLoₖ, aHiₖ] x_{jₖ} ≤ [lo, hi]` (or `=` when `eq`), entries `(j, aLo, aHi)`. -/
structure IRow where
  es : List (Nat × Rat × Rat)
  lo : Rat
  hi : Rat
  eq : Bool := false
  deriving Inhabited, Repr, DecidableEq

/-- The point row `a·x ≤ t`. -/
def IRow.ofRat (a : List (Nat × Rat)) (t : Rat) : IRow :=
  { es := a.map fun p => (p.1, p.2, p.2), lo := t, hi := t, eq := false }

/-- An interval split tree whose splits may add case-specific rows (see the module doc). -/
inductive ITree where
  | leaf (y : FloatArray)
  | split (a : List (Nat × Rat)) (t : Rat) (l r : ITree)
  | splitRows (a : List (Nat × Rat)) (t : Rat) (rowsL : List IRow) (l : ITree)
      (rowsR : List IRow) (r : ITree)
  deriving Inhabited

namespace ITree

def leaves : ITree → Nat
  | .leaf _ => 1
  | .split _ _ l r => l.leaves + r.leaves
  | .splitRows _ _ _ l _ r => l.leaves + r.leaves

def depth : ITree → Nat
  | .leaf _ => 0
  | .split _ _ l r => max l.depth r.depth + 1
  | .splitRows _ _ _ l _ r => max l.depth r.depth + 1

/-- Number of extra rows in the tree. -/
def extraRows : ITree → Nat
  | .leaf _ => 0
  | .split _ _ l r => l.extraRows + r.extraRows
  | .splitRows _ _ rL l rR r => rL.length + rR.length + l.extraRows + r.extraRows

end ITree

namespace IntLP

/-- `D` with the row `r` appended (right sides and flags padded to `D.m` first). -/
def addRow (D : IntLP) (r : IRow) : IntLP :=
  { D with rows := D.rows.push r.es
           rhs := (Array.ofFn fun i : Fin D.m => (D.bLo i, D.bHi i)).push (r.lo, r.hi)
           isEq := (Array.ofFn fun i : Fin D.m => D.eq i).push r.eq }

/-- The LP with `n` variables, box `lo j ≤ x j ≤ hi j`, and exactly the rows `rs`, in order
    (linear time: one `map` per field, unlike `addRows`, which rebuilds `rhs` and `isEq` for
    every added row). Missing box entries are `0`. Soundness: `IntLP.sat_ofRows`
    (`RealFPMathlib/LP/IntTree.lean`). -/
def ofRows (n : Nat) (lo hi : Array Rat) (rs : Array IRow) : IntLP :=
  { n := n, rows := rs.map (·.es), rhs := rs.map (fun r => (r.lo, r.hi)),
    isEq := rs.map (·.eq), lo := lo, hi := hi }

/-- `D` with the rows `rs` appended in order. -/
def addRows (D : IntLP) (rs : List IRow) : IntLP := rs.foldl addRow D

/-- Row `i` as an `IRow`. -/
def irow (D : IntLP) (i : Nat) : IRow := { es := D.row i, lo := D.bLo i, hi := D.bHi i, eq := D.eq i }

/-- The left child's LP of a split on `a·x ≤ t` with extra rows `rs`. -/
def childL (D : IntLP) (a : List (Nat × Rat)) (t : Rat) (rs : List IRow) : IntLP :=
  (D.addRow (.ofRat a t)).addRows rs

/-- The right child's LP (`a·x ≥ t`, i.e. `-a·x ≤ -t`) with extra rows `rs`. -/
def childR (D : IntLP) (a : List (Nat × Rat)) (t : Rat) (rs : List IRow) : IntLP :=
  (D.addRow (.ofRat (negForm a) (-t))).addRows rs

end IntLP

/-- **Tree check**: every leaf's Farkas vector proves its interval LP (root rows, path split rows
    and path extra rows) infeasible. -/
def checkITree : IntLP → ITree → Bool
  | D, .leaf y => D.checkInf y
  | D, .split a t l r => checkITree (D.childL a t []) l && checkITree (D.childR a t []) r
  | D, .splitRows a t rL l rR r => checkITree (D.childL a t rL) l && checkITree (D.childR a t rR) r

/-- **Rule check** (optional, for the rule form of the theorem): every extra row `r` passes the
    user's Boolean test `V ctx r`, where `ctx` is the list of path rows above it (the split rows
    and the extra rows of the ancestors, then the node's own split row). -/
def rulesOk (V : List IRow → IRow → Bool) : List IRow → ITree → Bool
  | _, .leaf _ => true
  | ctx, .split a t l r =>
    rulesOk V (ctx ++ [.ofRat a t]) l && rulesOk V (ctx ++ [.ofRat (negForm a) (-t)]) r
  | ctx, .splitRows a t rL l rR r =>
    rL.all (V (ctx ++ [.ofRat a t])) && rR.all (V (ctx ++ [.ofRat (negForm a) (-t)])) &&
    rulesOk V (ctx ++ [.ofRat a t] ++ rL) l && rulesOk V (ctx ++ [.ofRat (negForm a) (-t)] ++ rR) r

/-- The first failing leaf (preorder, 0-based) and its bound, for messages. -/
def itreeFail (D : IntLP) (T : ITree) : Option (Nat × Float) :=
  (go D T 0).1
where
  go : IntLP → ITree → Nat → Option (Nat × Float) × Nat
    | D, .leaf y, k => (if D.checkInf y then none else some (k, D.boundHi y), k + 1)
    | D, .split a t l r, k =>
      match go (D.childL a t []) l k with
      | (some f, k') => (some f, k')
      | (none, k') => go (D.childR a t []) r k'
    | D, .splitRows a t rL l rR r, k =>
      match go (D.childL a t rL) l k with
      | (some f, k') => (some f, k')
      | (none, k') => go (D.childR a t rR) r k'

/-- The checked leaf bounds in preorder (negative = the leaf passes), for `(bound := true)`. -/
def itreeBounds : IntLP → ITree → Array Float
  | D, .leaf y => #[D.boundHi y]
  | D, .split a t l r => itreeBounds (D.childL a t []) l ++ itreeBounds (D.childR a t []) r
  | D, .splitRows a t rL l rR r =>
    itreeBounds (D.childL a t rL) l ++ itreeBounds (D.childR a t rR) r

/-! ## Text format -/

private def natOfI? (s : String) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit then none else some s.toNat!

private def ratEntries? (es : List String) : Option (List (Nat × Rat)) :=
  es.foldr (fun w acc => acc.bind fun l =>
    match w.splitOn ":" with
    | [j, a] => do let j ← natOfI? j; let a ← parseRat? a; some ((j, a) :: l)
    | _ => none) (some [])

private def ivEntries? (es : List String) : Option (List (Nat × Rat × Rat)) :=
  es.foldr (fun w acc => acc.bind fun l =>
    match w.splitOn ":" with
    | [j, a] => do let j ← natOfI? j; let a ← IntLP.parseIv? a; some ((j, a.1, a.2) :: l)
    | _ => none) (some [])

/-- An extra-row line `rowL|rowR le|eq RHS j:COEF ...`: `(isLeft, row)`. -/
def rowLine? (ws : List String) : Option (Bool × IRow) :=
  match ws with
  | side :: k :: rhs :: es => do
    let left ← (if side == "rowL" then some true else if side == "rowR" then some false else none)
    let e ← (if k == "le" then some false else if k == "eq" then some true else none)
    let b ← IntLP.parseIv? rhs
    let es ← ivEntries? es
    some (left, { es := es, lo := b.1, hi := b.2, eq := e })
  | _ => none

/-- Collect the `rowL` / `rowR` lines at the front. -/
def takeRows : List (List String) → List IRow × List IRow × List (List String)
  | ws :: rest =>
    match rowLine? ws with
    | some (true, r) => let (l, rr, rest') := takeRows rest; (r :: l, rr, rest')
    | some (false, r) => let (l, rr, rest') := takeRows rest; (l, r :: rr, rest')
    | none => ([], [], ws :: rest)
  | [] => ([], [], [])

/-- Parse nodes in preorder. -/
def parseINodes : Nat → List (List String) → Option (ITree × List (List String))
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, ws :: rest =>
    match ws with
    | "y" :: hs => do
      let y ← parseFloats? (" ".intercalate hs)
      some (.leaf y, rest)
    | "split" :: t :: es => do
      let t ← parseRat? t
      let a ← ratEntries? es
      let (l, rest) ← parseINodes fuel rest
      let (r, rest) ← parseINodes fuel rest
      some (.split a t l r, rest)
    | "splitrows" :: t :: es => do
      let t ← parseRat? t
      let a ← ratEntries? es
      let (rL, rR, rest) := takeRows rest
      let (l, rest) ← parseINodes fuel rest
      let (r, rest) ← parseINodes fuel rest
      some (.splitRows a t rL l rR r, rest)
    | _ => none

/-- Parse a `realfp-ilpt-cert 1` text (other lines, such as the header and comments, are
    ignored). A `rowL` / `rowR` line that does not parse is an error. -/
def parseITree? (s : String) : Option ITree :=
  let ls := ((s.splitOn "\n").map words).filter fun ws =>
    match ws with
    | "y" :: _ => true
    | "split" :: _ => true
    | "splitrows" :: _ => true
    | "rowL" :: _ => true
    | "rowR" :: _ => true
    | _ => false
  match parseINodes (ls.length + 1) ls with
  | some (T, []) => some T
  | _ => none

/-- `parseITree?`, with a failing leaf on a parse error. -/
def parseITree (s : String) : ITree := (parseITree? s).getD (.leaf emptyF)

private def ivTok (a b : Rat) : String := if a == b then toString a else s!"[{a},{b}]"

private def hexF (y : FloatArray) : String :=
  " ".intercalate ((List.range y.size).map fun i =>
    let s := String.ofList (Nat.toDigits 16 (y.get! i).toBits.toNat)
    "".pushn '0' (16 - s.length) ++ s)

/-- Print in the `realfp-ilpt-cert 1` format. -/
def ITree.toText (T : ITree) : String :=
  "realfp-ilpt-cert 1\n" ++ go T
where
  form (a : List (Nat × Rat)) : String := " ".intercalate (a.map fun p => s!"{p.1}:{p.2}")
  row (side : String) (r : IRow) : String :=
    s!"{side} {if r.eq then "eq" else "le"} {ivTok r.lo r.hi} {
      " ".intercalate (r.es.map fun p => s!"{p.1}:{ivTok p.2.1 p.2.2}")}\n"
  go : ITree → String
    | .leaf y => "y " ++ hexF y ++ "\n"
    | .split a t l r => s!"split {t} {form a}\n" ++ go l ++ go r
    | .splitRows a t rL l rR r =>
      s!"splitrows {t} {form a}\n" ++ String.join (rL.map (row "rowL")) ++
        String.join (rR.map (row "rowR")) ++ go l ++ go r

end RealFP.LP.F
