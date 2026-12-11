/-
Mathlib-free, precompiled part of the mixed-integer LP certificates (`docs/Optimization.md`).

Data (`RatMILP`): a box-bounded LP `RatLP` (`RealFPLPFloat`) plus a flag per variable saying it
must be an integer. Certificate: a branch-and-bound tree `BB α`. An inner node
`split j k l r` (variable `j` integer) covers `x_j ≤ k` by `l` and `x_j ≥ k + 1` by `r`; the box
of the sub-problem is tightened (`setHi`, `setLo`). A leaf carries an LP dual vector `y` that
bounds the LP relaxation of its sub-box (Neumaier–Shcherbina, as `RealFP.LP.F.check`) or proves
it infeasible; an `empty` leaf has a box with `lo > hi`.

Two leaf kinds:
* float (`BB FloatArray`): binary64 duals, outward-rounded `Interval64` bound, `native_decide`;
* exact (`BB (Array Rat)`): rational duals, exact rational bound (`checkQ`), `decide +kernel`.

With an integral objective (integer coefficients on integer variables only) the leaves only need
the strict bound `c·x < v + 1` for an integer `v` (`c·x` is then an integer `≤ v`), which is how
the optimum of a pure-integer problem is certified exactly.
-/
import RealFPLPFloat

namespace RealFP.MILP

open RealFP.LP.F

/-- A mixed-integer LP: the LP data and the integer flags (missing entries: continuous). -/
structure RatMILP where
  lp : RatLP
  isInt : Array Bool := #[]
  deriving Inhabited, Repr

namespace RatMILP

/-- Variable `j` must be an integer. -/
def int (P : RatMILP) (j : Nat) : Bool := P.isInt.getD j false

/-- The objective is integer-valued on integral points: every objective entry has an integer
    coefficient and an integer variable. -/
def objIntOk (P : RatMILP) : Bool :=
  P.lp.obj.all fun p => decide (p.1 < P.lp.n) && P.int p.1 && p.2.den == 1

/-- The integer variables of a rational point are integers. -/
def intQ (P : RatMILP) (x : Array Rat) : Bool :=
  (List.range P.lp.n).all fun j => !P.int j || (x.getD j 0).den == 1

end RatMILP

/-! ## Sub-boxes -/

/-- The box with `x_j ≤ k` (an upper bound for `x_j`, replacing the old one). -/
def setHi (D : RatLP) (j : Nat) (k : Rat) : RatLP :=
  { D with
    hi := ((List.range D.n).map fun i => if i = j then k else D.u i).toArray
    noHi := ((List.range D.n).map fun i => if i = j then false else !D.hasHi i).toArray }

/-- The box with `x_j ≥ k`. -/
def setLo (D : RatLP) (j : Nat) (k : Rat) : RatLP :=
  { D with
    lo := ((List.range D.n).map fun i => if i = j then k else D.l i).toArray
    noLo := ((List.range D.n).map fun i => if i = j then false else !D.hasLo i).toArray }

/-- Some variable has `hi < lo`: the box is empty. -/
def emptyBox (D : RatLP) : Bool :=
  (List.range D.n).any fun j => D.hasLo j && D.hasHi j && decide (D.u j < D.l j)

/-! ## Branch-and-bound trees -/

/-- A branch-and-bound certificate with leaf data `α`. -/
inductive BB (α : Type) where
  | leaf (c : α)
  | empty
  | split (j : Nat) (k : Int) (l r : BB α)
  deriving Inhabited, Repr

/-- Number of leaves (`leaf` and `empty`). -/
def BB.leaves {α : Type} : BB α → Nat
  | .leaf _ => 1
  | .empty => 1
  | .split _ _ l r => l.leaves + r.leaves

/-- Number of nodes. -/
def BB.size {α : Type} : BB α → Nat
  | .leaf _ => 1
  | .empty => 1
  | .split _ _ l r => l.size + r.size + 1

/-- Depth. -/
def BB.depth {α : Type} : BB α → Nat
  | .leaf _ => 0
  | .empty => 0
  | .split _ _ l r => max l.depth r.depth + 1

/-- Check a tree: every split is on an integer variable, every leaf passes `leaf` on its
    sub-box. -/
def checkBB {α : Type} (leaf : RatLP → α → Bool) (P : RatMILP) : RatLP → BB α → Bool
  | D, .leaf c => leaf D c
  | D, .empty => emptyBox D
  | D, .split j k l r =>
    decide (j < D.n) && P.int j && checkBB leaf P (setHi D j k) l &&
      checkBB leaf P (setLo D j (k + 1)) r

/-- Root check. `ge = false`: `c·x ≤ v` (strict leaves `c·x < v + 1` when `intObj`);
    `ge = true`: `v ≤ c·x` via the objective `-c`. `leaf s w D c`: the leaf `c` shows
    `c'·x ≤ w` (`< w` when `s`) on the sub-box `D`, or that it is infeasible. -/
def checkG {α : Type} (leaf : Bool → Rat → RatLP → α → Bool) (P : RatMILP) (ge intObj : Bool)
    (v : Rat) (T : BB α) : Bool :=
  let D := if ge then P.lp.negObj else P.lp
  let w := if ge then -v else v
  if intObj then decide (v.den = 1) && P.objIntOk && checkBB (leaf true (w + 1)) P D T
  else checkBB (leaf false w) P D T

/-- Infeasibility of the mixed-integer problem: every leaf shows `0 < 0` (infeasible). -/
def checkInfG {α : Type} (leaf : Bool → Rat → RatLP → α → Bool) (P : RatMILP) (T : BB α) : Bool :=
  checkBB (leaf true 0) P P.lp.zeroObj T

/-! ## Float leaves (`native_decide`) -/

/-- Float leaf: the dual `y` bounds the LP relaxation by `w` (`< w` when `s`), or shows it
    infeasible. -/
def leafF (s : Bool) (w : Rat) (D : RatLP) (y : FloatArray) : Bool :=
  (if s then checkLt D y w else check D y w) || checkInf D y

/-- Float tree check. -/
def checkF (P : RatMILP) (ge intObj : Bool) (v : Rat) (T : BB FloatArray) : Bool :=
  checkG leafF P ge intObj v T

def checkInfF (P : RatMILP) (T : BB FloatArray) : Bool := checkInfG leafF P T

/-! ## Exact leaves (`decide +kernel`)

The exact Neumaier–Shcherbina bound with a rational dual `y`: reduced costs
`rⱼ = cⱼ - Σᵢ yᵢ aᵢⱼ` and `Σᵢ yᵢ bᵢ + Σⱼ max_{xⱼ ∈ [lⱼ, uⱼ]} rⱼ xⱼ` (with the sign conditions for
infinite ends). -/

/-- Coefficient of `x_j` in a sparse list (duplicates add up). -/
def cfQ : List (Nat × Rat) → Nat → Rat
  | [], _ => 0
  | p :: l, j => (if p.1 = j then p.2 else 0) + cfQ l j

/-- `yᵢ ≥ 0` on the inequality rows. -/
def yOkQ (D : RatLP) (y : Array Rat) : Bool :=
  (List.range D.m).all fun i => D.eq i || decide (0 ≤ y.getD i 0)

/-- Reduced cost of variable `j`. -/
def redQ (D : RatLP) (y : Array Rat) (j : Nat) : Rat :=
  cfQ D.obj j - ((List.range D.m).map fun i => y.getD i 0 * cfQ (D.row i) j).sum

/-- `max rⱼ xⱼ` over the box of `xⱼ` (`none` when unbounded: wrong sign at an infinite end). -/
def termQ (D : RatLP) (r : Rat) (j : Nat) : Option Rat :=
  if D.hasLo j then
    if D.hasHi j then some (max (r * D.l j) (r * D.u j))
    else if r ≤ 0 then some (r * D.l j) else none
  else if D.hasHi j then (if 0 ≤ r then some (r * D.u j) else none)
  else if r = 0 then some 0 else none

/-- Every reduced-cost term is bounded. -/
def termsOk (D : RatLP) (y : Array Rat) : Bool :=
  (List.range D.n).all fun j => (termQ D (redQ D y j) j).isSome

/-- The exact bound. -/
def boundQ (D : RatLP) (y : Array Rat) : Rat :=
  ((List.range D.m).map fun i => y.getD i 0 * D.b i).sum +
    ((List.range D.n).map fun j => (termQ D (redQ D y j) j).getD 0).sum

/-- Exact dual check of `c·x ≤ v` on the box. -/
def checkQ (D : RatLP) (y : Array Rat) (v : Rat) : Bool :=
  idxOk D && yOkQ D y && termsOk D y && decide (boundQ D y ≤ v)

/-- Exact dual check of `c·x < v`. -/
def checkLtQ (D : RatLP) (y : Array Rat) (v : Rat) : Bool :=
  idxOk D && yOkQ D y && termsOk D y && decide (boundQ D y < v)

/-- Exact infeasibility check. -/
def checkInfQ (D : RatLP) (y : Array Rat) : Bool := checkLtQ D.zeroObj y 0

/-- Exact leaf. -/
def leafQ (s : Bool) (w : Rat) (D : RatLP) (y : Array Rat) : Bool :=
  (if s then checkLtQ D y w else checkQ D y w) || checkInfQ D y

/-- Exact tree check. -/
def checkQT (P : RatMILP) (ge intObj : Bool) (v : Rat) (T : BB (Array Rat)) : Bool :=
  checkG leafQ P ge intObj v T

def checkInfQT (P : RatMILP) (T : BB (Array Rat)) : Bool := checkInfG leafQ P T

/-- Incumbent: an integral feasible point with `c·x ≥ a`. -/
def checkPoint (P : RatMILP) (x : Array Rat) (a : Rat) : Bool :=
  checkFeasGe P.lp x a && P.intQ x

/-- Incumbent for a minimum: an integral feasible point with `c·x ≤ a`. -/
def checkPointLe (P : RatMILP) (x : Array Rat) (a : Rat) : Bool :=
  checkFeasGe P.lp.negObj x (-a) && P.intQ x

/-! ## Text formats

MILP data (`realfp-milp-data 1`): the lines of `realfp-lp-data 1` (`vars`, `box`, `boxall`,
`free`, `row`, `obj`) plus `int j j …` (integer variables) or `intall`.

Certificate (`realfp-milp-cert 1`):
```
realfp-milp-cert 1
mode float|exact
sense le|ge|inf
intobj 0|1            -- leaves prove c·x < v + 1 (integral objective)
bound V               -- the certified bound v
point Q Q …           -- optional incumbent (exact rationals)
value A               -- its objective value
tree                  -- then the tree in preorder:
split j k
leaf W W …            -- float: 16-hex-digit bit patterns; exact: rationals
empty
```
-/

/-- Parse the `realfp-milp-data 1` format. -/
def parseMILP? (s : String) : Except String RatMILP := do
  let mut ints : List Nat := []
  let mut all := false
  let mut rest : Array String := #[]
  let mut hdr := false
  for line in s.splitOn "\n" do
    match words line with
    | ["realfp-milp-data", "1"] => hdr := true; rest := rest.push "realfp-lp-data 1"
    | ["intall"] => all := true
    | "int" :: js =>
      for w in js do
        match parseRat? w with
        | some q =>
          if q.den = 1 && 0 ≤ q then ints := q.num.toNat :: ints
          else throw s!"bad integer variable '{w}'"
        | none => throw s!"bad integer variable '{w}'"
    | _ => rest := rest.push line
  if !hdr then throw "missing header 'realfp-milp-data 1'"
  let D ← parse? ("\n".intercalate rest.toList)
  return { lp := D, isInt := ((List.range D.n).map fun j => all || ints.contains j).toArray }

/-- `parseMILP?`, with the empty problem on a parse error. -/
def parseMILP (s : String) : RatMILP :=
  match parseMILP? s with
  | .ok P => P
  | .error _ => default

/-- Print in the `realfp-milp-data 1` format. -/
def RatMILP.toText (P : RatMILP) : String :=
  let t := P.lp.toText
  let body := (t.splitOn "\n").drop 1
  let ints := (List.range P.lp.n).filter P.int
  "\n".intercalate ("realfp-milp-data 1" :: body) ++
    (if ints.isEmpty then "" else "int " ++ " ".intercalate (ints.map toString) ++ "\n")

/-- Parse a tree in preorder from word lists, with leaf parser `lp`. -/
def parseTreeAux {α : Type} (lp : List String → Option α) :
    Nat → List (List String) → Option (BB α × List (List String))
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, l :: ls =>
    match l with
    | "leaf" :: ws => (lp ws).map fun c => (.leaf c, ls)
    | ["empty"] => some (.empty, ls)
    | ["split", j, k] => do
      let j ← parseRat? j
      let k ← parseRat? k
      if j.den != 1 || j < 0 || k.den != 1 then none
      let (a, ls) ← parseTreeAux lp fuel ls
      let (b, ls) ← parseTreeAux lp fuel ls
      some (.split j.num.toNat k.num a b, ls)
    | _ => none

/-- The lines after `tree` of a certificate text, as word lists. -/
def treeLines (s : String) : List (List String) :=
  let ls := (s.splitOn "\n").map words |>.filter (fun ws => !ws.isEmpty)
  (ls.dropWhile (· != ["tree"])).drop 1

/-- Parse the tree of a certificate. -/
def parseTree? {α : Type} (lp : List String → Option α) (s : String) : Option (BB α) :=
  let ls := treeLines s
  match parseTreeAux lp (ls.length + 1) ls with
  | some (t, []) => some t
  | _ => none

/-- Float leaf words. -/
def floatLeaf? (ws : List String) : Option FloatArray :=
  ws.foldl (fun acc w => acc.bind fun a => (parseHexFloat? w).map a.push)
    (some (FloatArray.emptyWithCapacity ws.length))

/-- Exact leaf words. -/
def ratLeaf? (ws : List String) : Option (Array Rat) :=
  ws.foldl (fun acc w => acc.bind fun a => (parseRat? w).map a.push) (some #[])

/-- The float tree of a certificate text (a single `empty` leaf on a parse error: then the check
    fails unless the box really is empty). -/
def certTreeF (s : String) : BB FloatArray := (parseTree? floatLeaf? s).getD .empty

/-- The value on the line `key V` of a certificate. -/
def certVal? (key : String) (s : String) : Option Rat :=
  match (s.splitOn "\n").find? (fun l => l.startsWith (key ++ " ")) with
  | some l => parseRat? (l.drop (key.length + 1)).toString.trimAscii.toString
  | none => none

/-- The incumbent point (`point …` line). -/
def certPoint? (s : String) : Option (Array Rat) := certVec? "point" s

end RealFP.MILP
