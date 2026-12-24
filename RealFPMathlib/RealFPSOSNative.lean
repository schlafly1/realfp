/-
Mathlib-free, precompiled part of the sum-of-squares certificates (`docs/SOS.md`): the data
(`PExpr`, sparse `Poly` over `Rat`, `Cert`) and the exact check `Cert.check`. Compiled to native
code (`precompileModules`), so `native_decide` and the `realfp_sos` tactic's own pre-check run
fast. The soundness proofs over `ℝ` are in `RealFPMathlib/SOS/Basic.lean`.
-/

namespace RealFP.SOS

/-- Reified real polynomial expression: rational constants, variables `x_i`, `+ - * ^`. -/
inductive PExpr where
  | const (q : Rat)
  | var (i : Nat)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | mul (a b : PExpr)
  | neg (a : PExpr)
  | pow (a : PExpr) (n : Nat)
  deriving Repr, Inhabited

/-! ### Monomials: exponent lists `[e₀, e₁, …]` meaning `x₀^e₀ x₁^e₁ ⋯` -/

abbrev Mon := List Nat

def Mon.mul : Mon → Mon → Mon
  | [], n => n
  | m, [] => m
  | a :: m, b :: n => (a + b) :: Mon.mul m n

/-- Lexicographic order (only used to keep polynomials sorted; soundness does not need it). -/
def Mon.cmp : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: m, b :: n => if a < b then .lt else if b < a then .gt else Mon.cmp m n

/-- The monomial `x_i`. -/
def Mon.var (i : Nat) : Mon := List.replicate i 0 ++ [1]

/-! ### Sparse polynomials: lists of `(monomial, coefficient)` -/

abbrev Poly := List (Mon × Rat)

/-- Add the term `c · m`, keeping the list sorted and merging equal monomials. -/
def Poly.ins (m : Mon) (c : Rat) : Poly → Poly
  | [] => if c = 0 then [] else [(m, c)]
  | t :: p =>
    match Mon.cmp m t.1 with
    | .lt => if c = 0 then t :: p else (m, c) :: t :: p
    | .gt => t :: Poly.ins m c p
    | .eq => if m = t.1 then (if c + t.2 = 0 then p else (t.1, c + t.2) :: p)
             else t :: Poly.ins m c p

/-- Merge two sorted polynomials (`fuel` bounds the recursion; when it runs out the rest is
appended, which keeps the value, so soundness never depends on the fuel being enough). -/
def Poly.merge : Nat → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | f + 1, a :: p, b :: q =>
    match Mon.cmp a.1 b.1 with
    | .lt => a :: Poly.merge f p (b :: q)
    | .gt => b :: Poly.merge f (a :: p) q
    | .eq => if a.1 = b.1 then (if a.2 + b.2 = 0 then Poly.merge f p q
               else (a.1, a.2 + b.2) :: Poly.merge f p q)
             else a :: b :: Poly.merge f p q

def Poly.add (p q : Poly) : Poly := Poly.merge (p.length + q.length) p q

/-- Sort and merge an arbitrary term list (insertion). -/
def Poly.norm (p : Poly) : Poly := p.foldr (fun t acc => Poly.ins t.1 t.2 acc) []

/-- `c · m · q` (multiplying by a monomial keeps the lexicographic order). -/
def Poly.scale (m : Mon) (c : Rat) (q : Poly) : Poly :=
  if c = 0 then [] else q.map fun t => (Mon.mul m t.1, c * t.2)

def Poly.mul (p q : Poly) : Poly := p.foldr (fun t acc => Poly.add (Poly.scale t.1 t.2 q) acc) []

def Poly.const (c : Rat) : Poly := Poly.ins [] c []

def Poly.neg (p : Poly) : Poly := p.map fun t => (t.1, -t.2)

def Poly.sub (p q : Poly) : Poly := Poly.add p (Poly.neg q)

def Poly.pow (p : Poly) : Nat → Poly
  | 0 => Poly.const 1
  | n + 1 => Poly.mul (Poly.pow p n) p

/-- Sparse polynomial of a `PExpr`. -/
def PExpr.toPoly : PExpr → Poly
  | .const q => Poly.const q
  | .var i => [(Mon.var i, 1)]
  | .add a b => Poly.add a.toPoly b.toPoly
  | .sub a b => Poly.sub a.toPoly b.toPoly
  | .mul a b => Poly.mul a.toPoly b.toPoly
  | .neg a => Poly.neg a.toPoly
  | .pow a n => Poly.pow a.toPoly n

/-! ### Weighted sums of squares and certificates -/

/-- `Σ dᵢ lᵢ²`. -/
def wsos (L : List (Rat × Poly)) : Poly :=
  L.foldr (fun t acc => Poly.add (Poly.scale [] t.1 (Poly.mul (Poly.norm t.2) (Poly.norm t.2))) acc) []

/-- Product of the constraints with indices in `K` (an index past the end counts as `1`). -/
def gprod (gs : List Poly) (K : List Nat) : Poly :=
  K.foldr (fun k acc => Poly.mul (gs.getD k (Poly.const 1)) acc) (Poly.const 1)

/-- An SOS / Positivstellensatz certificate (see the module docstring). -/
structure Cert where
  /-- Constant part of the multiplier `q` (must be `> 0`, unless `qlin` is used). -/
  qc : Rat := 1
  /-- Squares of the multiplier: `q = qc + Σ dᵢ lᵢ² + Σ cⱼ g_{kⱼ}`. -/
  qsq : List (Rat × Poly) := []
  /-- Constant slack: `q · p = eps + …` (`eps > 0` proves `p > 0`). -/
  eps : Rat := 0
  /-- Blocks `(K, σ_K)`: `q · p = eps + Σ g_K σ_K`. -/
  blocks : List (List Nat × List (Rat × Poly))
  /-- Constraint part of the multiplier: pairs `(cⱼ, kⱼ)` standing for `Σ cⱼ g_{kⱼ}`
      (`cⱼ > 0`, `kⱼ < gs.length`). Empty by default (backward compatible). When `qc = 0`
      and this is nonempty, `q` may vanish on the feasible set; for `eps = 0` the check then
      also requires that every listed `g_{kⱼ}` is a positive multiple of a variable and that
      `p` vanishes when those variables are `0` (`Cert.zeroOk`). -/
  qlin : List (Rat × Nat) := []
  deriving Repr, Inhabited

/-- `Σ cⱼ g_{kⱼ}` (an index past the end counts as `1`). -/
def qlinPoly (gs : List Poly) (L : List (Rat × Nat)) : Poly :=
  L.foldr (fun t acc => Poly.add (Poly.scale [] t.1 (gs.getD t.2 (Poly.const 1))) acc) []

/-- The multiplier `q = qc + Σ dᵢ lᵢ² + Σ cⱼ g_{kⱼ}`. -/
def Cert.qpoly (c : Cert) (gs : List Poly) : Poly :=
  Poly.add (Poly.add (Poly.const c.qc) (wsos c.qsq)) (qlinPoly gs c.qlin)

def Cert.rhs (c : Cert) (gs : List Poly) : Poly :=
  c.blocks.foldr (fun b acc => Poly.add (Poly.mul (gprod gs b.1) (wsos b.2)) acc)
    (Poly.const c.eps)

/-- The residual `q · p - (eps + Σ g_K σ_K)` (it must be the zero polynomial). -/
def Cert.residual (c : Cert) (p : Poly) (gs : List Poly) : Poly :=
  Poly.sub (Poly.mul (c.qpoly gs) p) (c.rhs gs)

/-- Some constraint term of the multiplier has a positive coefficient. -/
def qlinPos (L : List (Rat × Nat)) : Bool := L.any fun t => decide (0 < t.1)

/-- Signs (`qc ≥ 0`, and `qc > 0` or some `qlin` coefficient `> 0`; `eps ≥ 0`; all weights
    `≥ 0`; all `qlin` coefficients `≥ 0`). -/
def Cert.signsOk (c : Cert) : Bool :=
  decide (0 ≤ c.qc) && (decide (0 < c.qc) || qlinPos c.qlin) && decide (0 ≤ c.eps) &&
    c.qsq.all (fun t => decide (0 ≤ t.1)) &&
    c.blocks.all (fun b => b.2.all (fun t => decide (0 ≤ t.1))) &&
    c.qlin.all (fun t => decide (0 ≤ t.1))

/-- If `g` is `c · x_v` with `c > 0`: the variable `v`. -/
def Poly.posVar? (g : Poly) : Option Nat :=
  match g.filter (fun t => t.2 != 0) with
  | [(m, c)] =>
    if 0 < c then
      match (m.reverse.dropWhile (· == 0)) with
      | 1 :: rest => if rest.all (· == 0) then some rest.length else none
      | _ => none
    else none
  | _ => none

/-- The variables of the constraints listed (with positive coefficient) in `qlin`, if every
    such constraint is a positive multiple of a variable (and the index is in range). -/
def qlinVars? (gs : List Poly) : List (Rat × Nat) → Option (List Nat)
  | [] => some []
  | (c, k) :: L =>
    if c ≤ 0 then qlinVars? gs L
    else if k < gs.length then
      match Poly.posVar? (gs.getD k []) with
      | some v => (qlinVars? gs L).map (v :: ·)
      | none => none
    else none

/-- `p` is `0` whenever all variables in `vs` are `0` (every nonzero term uses one of them). -/
def Poly.vanishesOnZeroVars (p : Poly) (vs : List Nat) : Bool :=
  p.all fun t => t.2 == 0 || vs.any fun v => t.1.getD v 0 > 0

/-- The extra condition needed when the multiplier may vanish: nothing to check if `qc > 0`
    or `eps > 0`; otherwise the `qlin` constraints must be positive multiples of variables and
    `p` must vanish when those variables are `0`. -/
def Cert.zeroOk (c : Cert) (p : Poly) (gs : List Poly) : Bool :=
  if 0 < c.qc || 0 < c.eps then true
  else match qlinVars? gs c.qlin with
    | some vs => Poly.vanishesOnZeroVars p vs
    | none => false

/-- The exact check on sparse polynomials. -/
def Cert.checkPoly (c : Cert) (p : Poly) (gs : List Poly) : Bool :=
  c.signsOk && c.zeroOk p gs && (c.residual p gs).all (fun t => t.2 == 0)

/-- The exact check, for a goal `0 ≤ p` under hypotheses `0 ≤ g` for `g ∈ gs`. -/
def Cert.check (c : Cert) (p : PExpr) (gs : List PExpr) : Bool :=
  c.checkPoly p.toPoly (gs.map PExpr.toPoly)

end RealFP.SOS
