/-
Mathlib-free, precompiled part of the linear case-split trees (`docs/LP.md`, "Split trees").

A tree `LTree` proves that a box-bounded LP `D : RatLP` is infeasible. A `split a t l r` node
(a sparse linear form `a`, a rational `t`) covers every real point: the left subtree may assume
`a·x ≤ t` (the row is appended to the LP), the right subtree `a·x ≥ t` (the row `-a·x ≤ -t`).
A `leaf y` carries a binary64 Farkas vector for the LP with all the rows of its path appended
(one multiplier per row: the rows of `D` first, then the path rows from the root down), checked
by `checkInf`. Splits on a single variable (`a = e_j`) are the special case that tightens the
box.

Text format (`realfp-lpt-cert 1`), the nodes in preorder:
```
realfp-lpt-cert 1
split T j:a j:a ...      # left: Σ a x_j ≤ T, right: Σ a x_j ≥ T
y HEX HEX ...            # a leaf (as in realfp-lpf-cert 1)
y HEX ...
```
-/
import RealFPLPBatch

namespace RealFP.LP.F

/-- A linear case-split tree with binary64 Farkas leaves. -/
inductive LTree where
  | leaf (y : FloatArray)
  | split (a : List (Nat × Rat)) (t : Rat) (l r : LTree)
  deriving Inhabited

namespace LTree

def leaves : LTree → Nat
  | .leaf _ => 1
  | .split _ _ l r => l.leaves + r.leaves

def depth : LTree → Nat
  | .leaf _ => 0
  | .split _ _ l r => max l.depth r.depth + 1

end LTree

/-- `D` with the row `a·x ≤ t` appended (right sides and flags padded to `D.m` first). -/
def RatLP.addLe (D : RatLP) (a : List (Nat × Rat)) (t : Rat) : RatLP :=
  { D with rows := D.rows.push a
           rhs := (Array.ofFn fun i : Fin D.m => D.b i).push t
           isEq := (Array.ofFn fun i : Fin D.m => D.eq i).push false }

/-- `-a`. -/
def negForm (a : List (Nat × Rat)) : List (Nat × Rat) := a.map fun p => (p.1, -p.2)

/-- **Tree check**: every leaf's Farkas vector shows its LP (with the path rows) infeasible. -/
def checkTree : RatLP → LTree → Bool
  | D, .leaf y => checkInf D y
  | D, .split a t l r => checkTree (D.addLe a t) l && checkTree (D.addLe (negForm a) (-t)) r

/-- The first failing leaf (in preorder, 0-based) and its bound, for messages. -/
def treeFail (D : RatLP) (T : LTree) : Option (Nat × Float) :=
  (go D T 0).1
where
  go : RatLP → LTree → Nat → Option (Nat × Float) × Nat
    | D, .leaf y, k => (if checkInf D y then none else some (k, infBound D y), k + 1)
    | D, .split a t l r, k =>
      match go (D.addLe a t) l k with
      | (some f, k') => (some f, k')
      | (none, k') => go (D.addLe (negForm a) (-t)) r k'

/-- The checked bounds of the leaves, in preorder (for `#eval` and `(bound := true)`). -/
def treeBounds : RatLP → LTree → Array Float
  | D, .leaf y => #[infBound D y]
  | D, .split a t l r => treeBounds (D.addLe a t) l ++ treeBounds (D.addLe (negForm a) (-t)) r

/-! ## Text format -/

private def splitLine? (ws : List String) : Option (List (Nat × Rat) × Rat) :=
  match ws with
  | "split" :: t :: es => do
    let t ← parseRat? t
    let es ← es.foldr (fun w acc => acc.bind fun l =>
      match w.splitOn ":" with
      | [j, a] => do
        let j ← (if j.isEmpty || !j.all Char.isDigit then none else some j.toNat!)
        let a ← parseRat? a
        some ((j, a) :: l)
      | _ => none) (some [])
    some (es, t)
  | _ => none

/-- Parse nodes in preorder from the remaining lines (each `split …` or `y …`). -/
def parseNodes : Nat → List (List String) → Option (LTree × List (List String))
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, ws :: rest =>
    match ws with
    | "y" :: hs => do
      let y ← parseFloats? (" ".intercalate hs)
      some (.leaf y, rest)
    | _ => do
      let (a, t) ← splitLine? ws
      let (l, rest) ← parseNodes fuel rest
      let (r, rest) ← parseNodes fuel rest
      some (.split a t l r, rest)

/-- Parse a `realfp-lpt-cert 1` text (lines other than `split` / `y` are ignored). -/
def parseTree? (s : String) : Option LTree :=
  let ls := ((s.splitOn "\n").map words).filter fun ws =>
    match ws with
    | "y" :: _ => true
    | "split" :: _ => true
    | _ => false
  match parseNodes (ls.length + 1) ls with
  | some (T, []) => some T
  | _ => none

/-- `parseTree?`, with a failing leaf on a parse error. -/
def parseTree (s : String) : LTree := (parseTree? s).getD (.leaf emptyF)

/-- Print in the `realfp-lpt-cert 1` format. -/
def LTree.toText (T : LTree) : String :=
  "realfp-lpt-cert 1\n" ++ go T
where
  hex (y : FloatArray) : String :=
    " ".intercalate ((List.range y.size).map fun i =>
      let s := String.ofList (Nat.toDigits 16 (y.get! i).toBits.toNat)
      "".pushn '0' (16 - s.length) ++ s)
  go : LTree → String
    | .leaf y => "y " ++ hex y ++ "\n"
    | .split a t l r =>
      s!"split {t} {" ".intercalate (a.map fun p => s!"{p.1}:{p.2}")}\n" ++ go l ++ go r

end RealFP.LP.F
