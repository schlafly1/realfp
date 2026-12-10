/-
Mathlib-free, precompiled part of the exact linear-programming certificates (`docs/LP.md`): the
data (`Kind`, `Row`, `LExpr`) and the exact check `check` over `Rat`. Compiled to native code
(`precompileModules`) so the `realfp_lp` tactic's own pre-check runs fast; the soundness proofs
over `ℝ` are in `RealFPMathlib/LP/Basic.lean`.

A row `⟨a, b, k⟩` means `Σᵢ aᵢ xᵢ  k  b` with `k ∈ {≤, <, =}` (dense coefficients; a missing
coefficient is `0`). A certificate for the goal row `g` from rows `rᵢ` is a list of multipliers
`yᵢ` (`yᵢ ≥ 0` unless `rᵢ` is an equality) with either
* `Σ yᵢ aᵢ = g.a` and `Σ yᵢ bᵢ ≤ g.b` (`<` for a strict goal, or `≤` when some strict row has
  `yᵢ > 0`): weak duality; or
* `Σ yᵢ aᵢ = 0` and `Σ yᵢ bᵢ < 0` (or `≤ 0` when some strict row has `yᵢ > 0`): the rows are
  infeasible (Farkas), so any goal holds.

All loops are structural and linear (no `let` used twice), so `decide +kernel` evaluates each
piece once.
-/

namespace RealFP.LP

/-- Relation of a row: `≤`, `<` or `=`. -/
inductive Kind where
  | le
  | lt
  | eq
  deriving DecidableEq, Repr, Inhabited

/-- The linear constraint `Σᵢ coef[i] · xᵢ  kind  rhs`. -/
structure Row where
  coef : List Rat
  rhs : Rat
  kind : Kind := .le
  deriving Repr, Inhabited

/-- Vector sum (the shorter list is padded with zeros). -/
def vadd : List Rat → List Rat → List Rat
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: vadd a b

/-- `y · a`. -/
def vscale (y : Rat) (a : List Rat) : List Rat := a.map (y * ·)

/-- All entries are `0`. -/
def vzero : List Rat → Bool
  | [] => true
  | x :: a => decide (x = 0) && vzero a

/-- Equal as vectors (padded with zeros). -/
def veq : List Rat → List Rat → Bool
  | [], b => vzero b
  | x :: a, [] => vzero (x :: a)
  | x :: a, y :: b => decide (x = y) && veq a b

/-- Accumulator of a combination: `Σ yᵢ aᵢ`, `Σ yᵢ bᵢ`, and "a strict row has `yᵢ > 0`". -/
structure Acc where
  c : List Rat := []
  s : Rat := 0
  st : Bool := false

/-- One step of the combination. -/
def Acc.step (acc : Acc) (r : Row) (y : Rat) : Acc :=
  if y = 0 then acc else
  ⟨vadd acc.c (vscale y r.coef), acc.s + y * r.rhs, acc.st || (decide (r.kind = .lt) && decide (0 < y))⟩

/-- `Σ yᵢ rᵢ` (rows without a multiplier, or multipliers without a row, are ignored). -/
def comb : List Row → List Rat → Acc → Acc
  | r :: rs, y :: ys, acc => comb rs ys (acc.step r y)
  | _, _, acc => acc

/-- Multipliers of `≤` / `<` rows are `≥ 0`. -/
def signsOk : List Row → List Rat → Bool
  | r :: rs, y :: ys => (decide (r.kind = .eq) || decide (0 ≤ y)) && signsOk rs ys
  | _, _ => true

/-- The final test on a combination `t` for the goal `g`. -/
def accOk (g : Row) (t : Acc) : Bool :=
  (veq t.c g.coef &&
    match g.kind with
    | .le => decide (t.s ≤ g.rhs)
    | .lt => decide (t.s < g.rhs) || (t.st && decide (t.s ≤ g.rhs))
    | .eq => false) ||
  (vzero t.c && (decide (t.s < 0) || (t.st && decide (t.s ≤ 0))))

/-- The exact check: the multipliers `ys` prove the goal row `g` from `rows`. -/
def check (rows : List Row) (g : Row) (ys : List Rat) : Bool :=
  signsOk rows ys && accOk g (comb rows ys {})

/-! ### Reified linear expressions (for the `realfp_lp` tactic) -/

/-- Reified real linear expression: rational constants, variables `x_i`, `+ - ·`, and
    multiplication by a rational constant. -/
inductive LExpr where
  | const (q : Rat)
  | var (i : Nat)
  | add (a b : LExpr)
  | sub (a b : LExpr)
  | neg (a : LExpr)
  | smul (q : Rat) (a : LExpr)
  deriving Repr, Inhabited

/-- Add `s` to entry `i` (padding with zeros). -/
def addAt : Nat → Rat → List Rat → List Rat
  | 0, s, [] => [s]
  | 0, s, a :: l => (a + s) :: l
  | i + 1, s, [] => 0 :: addAt i s []
  | i + 1, s, a :: l => a :: addAt i s l

/-- `acc + s · coef(e)`: the coefficient vector, accumulated term by term (one rational
    operation per node, so a long sum costs linear time). -/
def LExpr.coefInto : LExpr → Rat → List Rat → List Rat
  | .const _, _, acc => acc
  | .var i, s, acc => addAt i s acc
  | .add a b, s, acc => b.coefInto s (a.coefInto s acc)
  | .sub a b, s, acc => b.coefInto (-s) (a.coefInto s acc)
  | .neg a, s, acc => a.coefInto (-s) acc
  | .smul q a, s, acc => a.coefInto (s * q) acc

/-- Constant term of an `LExpr`. -/
def LExpr.constOf : LExpr → Rat
  | .const q => q
  | .var _ => 0
  | .add a b => a.constOf + b.constOf
  | .sub a b => a.constOf - b.constOf
  | .neg a => - a.constOf
  | .smul q a => q * a.constOf

/-- The row `a k b`, i.e. `coef(a - b) · x  k  -const(a - b)`. -/
def LExpr.toRow (a b : LExpr) (k : Kind) : Row :=
  ⟨(LExpr.sub a b).coefInto 1 [], - (LExpr.sub a b).constOf, k⟩

/-- A reified constraint `a k b`. -/
structure LCons where
  lhs : LExpr
  rhs : LExpr
  kind : Kind
  deriving Repr, Inhabited

def LCons.toRow (c : LCons) : Row := LExpr.toRow c.lhs c.rhs c.kind

/-- The exact check on reified constraints. -/
def checkL (hs : List LCons) (g : LCons) (ys : List Rat) : Bool :=
  check (hs.map LCons.toRow) g.toRow ys

end RealFP.LP
