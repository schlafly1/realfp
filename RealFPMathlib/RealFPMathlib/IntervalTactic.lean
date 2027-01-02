/-
The `interval` tactic: proves real inequalities by reflection and Interval64 bisection.

```
example : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * (1 - x) ≤ 1/4 + 1/100 := by interval
example (x : ℝ) (h₀ : 1 ≤ x) (h₁ : x ≤ 2) : Real.exp x < 8 := by interval
example (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : 0 ≤ y ∧ y ≤ 1) : x * y ≤ 1 := by interval
example : … := by interval (depth := 30) (maxBoxes := 100000)
```

How it works:

1. Introduce binders; split `∧`, `Set.Icc` hypotheses; collect rational bounds `a ≤ x ≤ b`
   (`<` is weakened to `≤`) for every real variable of the goal.
2. Goals `f ≤ c`, `f < c`, `c ≤ f`, `c < f` with `c` a rational numeral are used as is; `f ≤ g`
   and `f < g` with neither side a numeral become `f - g ≤ 0` / `f - g < 0`. Conjunctions and
   `f ∈ Set.Icc a b` are split.
3. `f` is reified into `IExpr` (`+ - * / ⁻¹ √ |·| ^n exp log sin cos`, rational numerals).
4. A bisection certificate (`Cert`) is searched in compiled code by running the same Nat-level
   evaluator `evalK` the kernel uses, always splitting the widest variable at its float midpoint.
5. The proof is `prove_le e boxes c cert (by decide +kernel) xs hxs` — one kernel evaluation of
   `checkK`; soundness comes from `RealFP.checkK_sound` (no `native_decide`, standard axioms).
-/
import RealFPMathlib.IntervalSound
import RealFPMathlib.I128Sound
import RealFPMathlib.I128Roots
import RealFPMathlib.IntervalDeriv
import RealFPMathlib.Opt
import RealFPMathlib.Touch
import RealFPSOSSolve
import RealFPMathlib.Roots
import RealFPMathlib.Registry
import RealFPMathlib.Trust
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.CasesM
import Batteries.Data.BinaryHeap

open Lean Meta Elab Tactic
open Interval64.KF

namespace RealFP.IntervalTactic

initialize registerTraceClass `interval

theorem inBoxes_nil : InBoxes [] [] ↔ True := ⟨fun _ => trivial, fun _ => List.Forall₂.nil⟩

theorem inBoxes_cons {x : ℝ} {xs : List ℝ} {b : ℚ × ℚ} {bs : List (ℚ × ℚ)} :
    InBoxes (x :: xs) (b :: bs) ↔ ((b.1 : ℝ) ≤ x ∧ x ≤ (b.2 : ℝ)) ∧ InBoxes xs bs :=
  List.forall₂_cons

theorem close_le {a b A B : ℝ} (h : A ≤ B) (ha : a = A) (hb : b = B) : a ≤ b := ha ▸ hb ▸ h
theorem close_lt {a b A B : ℝ} (h : A < B) (ha : a = A) (hb : b = B) : a < b := ha ▸ hb ▸ h
theorem le_of_sub {a b : ℝ} (h : a - b ≤ 0) : a ≤ b := sub_nonpos.mp h
theorem ge_of_sub {a b : ℝ} (h : 0 ≤ b - a) : a ≤ b := sub_nonneg.mp h
theorem lt_of_sub {a b : ℝ} (h : a - b < 0) : a < b := sub_neg.mp h
theorem close_ne {a A : ℝ} (h : A ≠ 0) (ha : a = A) : a ≠ 0 := ha ▸ h
theorem ne_of_sub_ne {a b : ℝ} (h : a - b ≠ 0) : a ≠ b := fun e => h (by rw [e, sub_self])

/-! Everything below is generic in the extension table (`RealFP.Registry`): the native
searches run with the runtime table of the registered functions in the goal. -/

set_option linter.concreteInstances false
variable [ExtTbl]

theorem checkK_split_of {e : IExpr} {g : KI → Bool} {i m : Nat} {l r : Cert} {env : List KI}
    (hm : (!isNaN m && Nat.blt m (2 ^ 64)) = true)
    (hl : checkK e g l (env.set i ⟨(env.getD i zeroK).lo, m⟩) = true)
    (hr : checkK e g r (env.set i ⟨m, (env.getD i zeroK).hi⟩) = true) :
    checkK e g (.split i m l r) env = true := by
  simp only [checkK, hl, hr, Bool.and_true]; exact hm


/-! ### Certificate search (runs the kernel's own evaluator `evalK` natively) -/

def toFl (n : Nat) : Float := Float.ofBits (UInt64.ofNat n)

/-- `evalK` computed with the hardware interval evaluator `evalI` (the C runtime); equal to
`evalK` by `Interval64Proofs.evalK_toI`. Used only by the (untrusted) native searches. -/
def evalF (env : List KI) (e : IExpr) : KI :=
  let r := evalI (env.map fun X => ⟨toFl X.lo, toFl X.hi⟩) e
  ⟨r.lo.toBits.toNat, r.hi.toBits.toNat⟩

/-- Widest splittable variable and its float midpoint. -/
def pickSplit (env : List KI) : Option (Nat × Nat) := Id.run do
  let mut best : Option (Nat × Nat) := none
  let mut bestW : Float := -1
  for i in [0:env.length] do
    let X := env.getD i zeroK
    let lo := toFl X.lo
    let hi := toFl X.hi
    let mid := if (lo + hi).isInf then lo / 2 + hi / 2 else (lo + hi) / 2
    let mid := if mid == 0 then 0 else mid   -- avoid -0
    if lo < mid && mid < hi && !mid.isNaN then
      let w := hi - lo
      if w > bestW then
        bestW := w
        best := some (i, mid.toBits.toNat)
  return best

partial def search (e : IExpr) (g : KI → Bool) (maxEvals : Nat) :
    Nat → List KI → StateM Nat (Option Cert)
  | depth, env => do
    modify (· + 1)
    if g (evalF env e) then return some .leaf
    if depth == 0 || (← get) ≥ maxEvals then return none
    match pickSplit env with
    | none => return none
    | some (i, m) =>
      let X := env.getD i zeroK
      let some l ← search e g maxEvals (depth - 1) (env.set i ⟨X.lo, m⟩) | return none
      let some r ← search e g maxEvals (depth - 1) (env.set i ⟨m, X.hi⟩) | return none
      return some (.split i m l r)

def certLeaves : Cert → Nat
  | .leaf => 1
  | .split _ _ l r => certLeaves l + certLeaves r

/-! ### Certificates with derivatives (`DCert`, `checkD`) -/

def dLeaves : DCert → Nat
  | .leaf => 1
  | .split _ _ l r => dLeaves l + dLeaves r
  | .mono _ _ dc c => dLeaves dc + dLeaves c
  | .center _ _ => 1

def dStats : DCert → Nat × Nat × Nat   -- (splits, mono, center)
  | .leaf => (0, 0, 0)
  | .split _ _ l r => let a := dStats l; let b := dStats r; (a.1 + b.1 + 1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  | .mono _ _ dc c => let a := dStats dc; let b := dStats c; (a.1 + b.1, a.2.1 + b.2.1 + 1, a.2.2 + b.2.2)
  | .center _ _ => (0, 0, 1)

/-- Variables whose interval is not a point. -/
def wideVars (env : List KI) : List Nat :=
  (List.range env.length).filter fun i => (env.getD i zeroK).lo != (env.getD i zeroK).hi

/-- Search: leaf; else (if `deriv`) monotonicity with an obvious derivative sign, centred form,
monotonicity with a derivative sign proved recursively (up to `order` derivatives); else split. -/
partial def searchD (deriv : Bool) (maxEvals : Nat) (e : IExpr) (g : KI → Bool) (upper : Bool)
    (order : Nat) (allowSplit : Bool) : Nat → List KI → StateM Nat (Option DCert)
  | depth, env => do
    modify (· + 1)
    if g (evalF env e) then return some .leaf
    if (← get) ≥ maxEvals then return none
    if deriv && domOK env e then
      let tryEnd (i : Nat) (inc : Bool) (dc : DCert) : StateM Nat (Option DCert) := do
        let X := env.getD i zeroK
        let p := if inc == upper then X.hi else X.lo
        if !finK p then return none
        let some c ← searchD deriv maxEvals e g upper order allowSplit depth (env.set i ⟨p, p⟩)
          | return none
        return some (.mono i inc dc c)
      -- 1. monotone, sign visible on the box
      for i in wideVars env do
        modify (· + 1)
        let D := evalF env (e.deriv i)
        if gGe zeroHi D then
          if let some c ← tryEnd i true .leaf then return some c
        if gLe zeroLo D then
          if let some c ← tryEnd i false .leaf then return some c
      -- 2. centred form at the midpoint of the widest variable
      if let some (i, m) := pickSplit env then
        modify (· + 1)
        if checkD e g upper (.center i m) env then return some (.center i m)
      -- 3. monotone, sign proved with higher derivatives
      if order > 0 then
        for i in wideVars env do
          for inc in [true, false] do
            let gs := if inc then gGe zeroHi else gLe zeroLo
            if let some dc ← searchD deriv maxEvals (e.deriv i) gs (!inc) (order - 1) false depth env then
              if let some c ← tryEnd i inc dc then return some c
    if depth == 0 || !allowSplit || (← get) ≥ maxEvals then return none
    match pickSplit env with
    | none => return none
    | some (i, m) =>
      let X := env.getD i zeroK
      let some l ← searchD deriv maxEvals e g upper order allowSplit (depth - 1)
        (env.set i ⟨X.lo, m⟩) | return none
      let some r ← searchD deriv maxEvals e g upper order allowSplit (depth - 1)
        (env.set i ⟨m, X.hi⟩) | return none
      return some (.split i m l r)

/-! ### Multivariate centred-form certificates (`MCert`, `checkM`) -/

def mLeaves : MCert → Nat
  | .enc _ => 1
  | .d c => dLeaves c
  | .split _ _ l r => mLeaves l + mLeaves r
  | .mono _ _ dc c => dLeaves dc + mLeaves c

def mStats : MCert → Nat × Nat × Nat   -- (splits, mono, centred leaves)
  | .enc (.cen _ _ _) => (0, 0, 1)
  | .enc .nat => (0, 0, 0)
  | .d _ => (0, 0, 0)
  | .split _ _ l r => let a := mStats l; let b := mStats r; (a.1 + b.1 + 1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  | .mono _ _ _ c => let a := mStats c; (a.1, a.2.1 + 1, a.2.2)

def midBits (X : KI) : Option Nat :=
  let lo := toFl X.lo
  let hi := toFl X.hi
  let mid := if (lo + hi).isInf then lo / 2 + hi / 2 else (lo + hi) / 2
  let mid := if mid == 0 then 0 else mid
  if lo ≤ mid && mid ≤ hi && !mid.isNaN && !mid.isInf then some mid.toBits.toNat else none

/-- Nested centred form at the box midpoint (widest variables centred first). -/
def cenCert (env : List KI) : ECert := Id.run do
  let ws := (wideVars env).map fun i =>
    let X := env.getD i zeroK
    (i, toFl X.hi - toFl X.lo)
  let ws := (ws.toArray.qsort (fun a b => a.2 > b.2)).toList
  let mut k : ECert := .nat
  for (i, _) in ws.reverse do
    if let some m := midBits (env.getD i zeroK) then k := .cen i m k
  return k

/-- `encK` with precomputed derivatives `ds[i] = e.deriv i` (same value; for the native search). -/
def encKd (e : IExpr) (ds : Array IExpr) : ECert → List KI → KI
  | .nat, env => evalF env e
  | .cen i m k, env =>
    if cenOK env e i m then
      KI.add (encKd e ds k (env.set i ⟨m, m⟩))
        (KI.mul (evalF env (ds.getD i (e.deriv i))) (KI.sub (env.getD i zeroK) ⟨m, m⟩))
    else evalF env e

def partials (e : IExpr) (n : Nat) : Array IExpr := (List.range n).toArray.map e.deriv

def absMaxF (X : KI) : Float := max (toFl X.lo).abs (toFl X.hi).abs

/-- Split variable: largest `width × |∂ᵢf|` (widest if derivatives are unavailable). -/
def pickSplitM (e : IExpr) (ds : Array IExpr) (env : List KI) : Option (Nat × Nat) := Id.run do
  let dom := domOK env e
  let mut best : Option (Nat × Nat) := none
  let mut bestS : Float := -1
  for i in wideVars env do
    let X := env.getD i zeroK
    let some m := midBits X | continue
    if m == X.lo || m == X.hi then continue
    let w := toFl X.hi - toFl X.lo
    let s := if dom then
        let d := absMaxF (evalF env (ds.getD i (e.deriv i)))
        if d.isNaN || d.isInf then w * 1e300 else w * d + w * 1e-300
      else w
    if s > bestS then
      bestS := s
      best := some (i, m)
  if best.isNone then return pickSplit env
  return best

/-- Does the box pass with the natural or nested centred enclosure? -/
def passM (e : IExpr) (ds : Array IExpr) (g : KI → Bool) (env : List KI) : Bool :=
  g (evalF env e) || (domOK env e && g (encKd e ds (cenCert env) env))

/-- Split with one-step lookahead: prefer the variable whose halves pass (natural or centred
form); ties broken by `pickSplitM`'s `width × |∂ᵢf|` score. -/
def pickSplitLook (e : IExpr) (ds : Array IExpr) (g : KI → Bool) (env : List KI) :
    Option (Nat × Nat) := Id.run do
  let dflt := pickSplitM e ds env
  let ws := wideVars env
  if ws.length < 2 then return dflt
  let mut best := dflt
  let mut bestS : Nat := 0
  if let some (i, m) := dflt then
    let X := env.getD i zeroK
    bestS := (if passM e ds g (env.set i ⟨X.lo, m⟩) then 1 else 0) +
      (if passM e ds g (env.set i ⟨m, X.hi⟩) then 1 else 0)
  if bestS == 2 then return best
  for i in ws do
    let X := env.getD i zeroK
    let some m := midBits X | continue
    if m == X.lo || m == X.hi then continue
    let sc := (if passM e ds g (env.set i ⟨X.lo, m⟩) then 1 else 0) +
      (if passM e ds g (env.set i ⟨m, X.hi⟩) then 1 else 0)
    if sc > bestS then
      bestS := sc
      best := some (i, m)
  return best

/-- Depth-first search for an `MCert`: natural enclosure, nested centred form, monotonicity on
a face, else bisection (variable chosen by `pickSplitM`). -/
partial def searchM (maxEvals : Nat) (e : IExpr) (ds : Array IExpr) (g : KI → Bool) (upper : Bool) :
    Nat → List KI → StateM Nat (Option MCert)
  | depth, env => do
    modify (· + 1)
    if g (evalF env e) then return some (.enc .nat)
    if (← get) ≥ maxEvals then return none
    let dom := domOK env e
    if dom then
      let k := cenCert env
      modify (· + 1)
      if g (encKd e ds k env) then return some (.enc k)
      for i in wideVars env do
        let D := evalF env (ds.getD i (e.deriv i))
        let inc? : Option Bool :=
          if gGe zeroHi D then some true else if gLe zeroLo D then some false else none
        if let some inc := inc? then
          let X := env.getD i zeroK
          let p := if inc == upper then X.hi else X.lo
          if finK p then
            if let some c ← searchM maxEvals e ds g upper depth (env.set i ⟨p, p⟩) then
              return some (.mono i inc .leaf c)
    if depth == 0 || (← get) ≥ maxEvals then return none
    match pickSplitLook e ds g env with
    | none => return none
    | some (i, m) =>
      let X := env.getD i zeroK
      let some l ← searchM maxEvals e ds g upper (depth - 1) (env.set i ⟨X.lo, m⟩) | return none
      let some r ← searchM maxEvals e ds g upper (depth - 1) (env.set i ⟨m, X.hi⟩) | return none
      return some (.split i m l r)

/-! ### Horner form for polynomial objectives (untrusted rewriting; the equality with the
user's expression is proved by `ring_nf` when the goal is matched) -/

/-- Sparse multivariate polynomial: monomials (exponent list, coefficient). -/
abbrev Poly := List (List Nat × ℚ)

def Poly.norm (p : Poly) : Poly := Id.run do
  let mut out : Array (List Nat × ℚ) := #[]
  for (m, c) in p do
    match out.findIdx? (·.1 == m) with
    | some j => out := out.modify j fun (m', c') => (m', c' + c)
    | none => out := out.push (m, c)
  return (out.filter (·.2 != 0)).toList

def expAdd : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: expAdd as bs
  | [], bs => bs
  | as, [] => as

def Poly.mul (p q : Poly) : Poly :=
  Poly.norm (p.flatMap fun (m, c) => q.map fun (m', c') => (expAdd m m', c * c'))

def unitExp (i : Nat) : List Nat := (List.replicate i 0) ++ [1]

partial def toPoly : IExpr → Option Poly
  | .var i => some [(unitExp i, 1)]
  | .rat q => some (if q == 0 then [] else [([], q)])
  | .add a b => do return Poly.norm ((← toPoly a) ++ (← toPoly b))
  | .sub a b => do return Poly.norm ((← toPoly a) ++ (← toPoly b).map fun (m, c) => (m, -c))
  | .neg a => do return (← toPoly a).map fun (m, c) => (m, -c)
  | .mul a b => do return Poly.mul (← toPoly a) (← toPoly b)
  | .div a (.rat q) => do
    if q == 0 then none
    return (← toPoly a).map fun (m, c) => (m, c / q)
  | .pow a n => do
    let pa ← toPoly a
    let mut r : Poly := [([], 1)]
    for _ in [0:n] do r := Poly.mul r pa
    return r
  | _ => none

def expGet (m : List Nat) (i : Nat) : Nat := m.getD i 0
def expDrop (m : List Nat) (i : Nat) : List Nat := m.set i 0

def varPow (v d : Nat) : IExpr := if d == 1 then .var v else .pow (.var v) d

/-- Horner form, variables taken in the order `vs` (nested Horner for the coefficients). -/
partial def horner (vs : List Nat) (p : Poly) : IExpr :=
  match vs.find? (fun v => p.any fun (m, _) => expGet m v > 0) with
  | none => .rat (p.foldl (fun s (_, c) => s + c) 0)
  | some v =>
    let ks := ((p.map fun (m, _) => expGet m v).eraseDups.toArray.qsort (· < ·)).toList
    let coef (k : Nat) : IExpr :=
      horner vs (p.filterMap fun (m, c) => if expGet m v == k then some (expDrop m v, c) else none)
    let rec build : List Nat → IExpr
      | [] => .rat 0
      | [k] => coef k
      | k :: k' :: rest =>
        let tail := build (k' :: rest)
        let c := coef k
        let t := match tail with
          | .rat 1 => varPow v (k' - k)
          | _ => IExpr.mul (varPow v (k' - k)) tail
        match c with
        | .rat 0 => t
        | _ => .add c t
    let body := build ks
    match ks with
    | k0 :: _ => if k0 == 0 then body else match body with
      | .rat 1 => varPow v k0
      | _ => .mul (varPow v k0) body
    | [] => .rat 0

def polyDeg (p : Poly) (v : Nat) : Nat := p.foldl (fun d (m, _) => max d (expGet m v)) 0

/-- Horner form of a polynomial expression (highest-degree variables outermost), if `e` is a
polynomial and the form differs from `e`. -/
def hornerOf? (e : IExpr) (n : Nat) : Option IExpr := do
  let p ← toPoly e
  let vs := ((List.range n).toArray.qsort (fun a b => polyDeg p a > polyDeg p b)).toList
  some (horner vs p)

/-! ### Branch and bound for the global minimum (untrusted estimate, used for discovery,
witnesses and error messages; every claim is re-proved by a certificate) -/

structure BBNode where
  key : Float        -- negated lower bound (the binary heap pops the maximum)
  lb : Float
  depth : Nat
  env : List KI

instance : Ord BBNode := ⟨fun a b => if a.key < b.key then .lt else if b.key < a.key then .gt else .eq⟩

structure BBResult where
  /-- Lower bound for the minimum of `±f` from the interval enclosures (not yet certified). -/
  lower : Float
  /-- Upper bound: rigorous enclosure upper end of `±f` at `arg`. -/
  upper : Float
  /-- Approximate minimiser (float points inside the box). -/
  arg : List Float
  boxes : Nat
  deriving Inhabited

def fixNaN (x d : Float) : Float := if x.isNaN then d else x

/-- Lower bound of `s·e` on `env` (`s = -1` if `maximize`): natural and nested centred forms. -/
def bbLower (e : IExpr) (ds : Array IExpr) (maximize : Bool) (env : List KI) : Float :=
  let F := evalF env e
  let a := if maximize then -(toFl F.hi) else toFl F.lo
  let a := fixNaN a (-1.0/0.0)
  if domOK env e then
    let G := encKd e ds (cenCert env) env
    let b := fixNaN (if maximize then -(toFl G.hi) else toFl G.lo) (-1.0/0.0)
    max a b
  else a

def midEnv (env : List KI) : List KI :=
  env.map fun X => match midBits X with | some m => ⟨m, m⟩ | none => ⟨X.lo, X.lo⟩

/-- Rigorous upper bound of `s·e` at the midpoint of `env`. -/
def bbUpperAt (e : IExpr) (maximize : Bool) (env : List KI) : Float × List Float :=
  let pe := midEnv env
  let F := evalF pe e
  let u := fixNaN (if maximize then -(toFl F.lo) else toFl F.hi) (1.0/0.0)
  (u, pe.map fun X => toFl X.lo)

/-- Rigorous upper bound of `s·e` at a float point. -/
def bbUpperPt (e : IExpr) (maximize : Bool) (p : List Float) : Float :=
  let F := evalF (p.map fun x => (⟨x.toBits.toNat, x.toBits.toNat⟩ : KI)) e
  fixNaN (if maximize then -(toFl F.lo) else toFl F.hi) (1.0/0.0)

/-- Local pattern search from `p` inside `env0` (improves the reported minimiser). -/
def refineArg (e : IExpr) (maximize : Bool) (env0 : List KI) (p : List Float) (u : Float) :
    Float × List Float := Id.run do
  let n := p.length
  let los := env0.map fun X => toFl X.lo
  let his := env0.map fun X => toFl X.hi
  let mut cur := p.toArray
  let mut best := u
  let mut step : Array Float := (List.range n).toArray.map fun i =>
    (his.getD i 0 - los.getD i 0) / 64
  for _ in [0:4000] do
    let mut moved := false
    for i in [0:n] do
      for sgn in [1.0, -1.0] do
        let x := cur[i]! + sgn * step[i]!
        let x := max (los.getD i 0) (min (his.getD i 0) x)
        let cand := cur.set! i x
        let v := bbUpperPt e maximize cand.toList
        if v < best then
          best := v; cur := cand; moved := true
    if !moved then
      step := step.map (· / 2)
      if step.all fun st => st < 1e-17 then break
  return (best, cur.toList)

/-- Best-first branch and bound for `min (±e)` on `env0`; stops when the gap is below `tol`
(absolute, plus `tol·|upper|`) or after `maxBoxes` boxes. -/
partial def bnbMin (e : IExpr) (maximize : Bool) (env0 : List KI) (maxBoxes : Nat := 20000)
    (tol : Float := 1e-9) (maxDepth : Nat := 200) : BBResult := Id.run do
  let ds := partials e env0.length
  let lb0 := bbLower e ds maximize env0
  let (u0, a0) := bbUpperAt e maximize env0
  let mut heap : Batteries.BinaryHeap BBNode := Batteries.BinaryHeap.empty
  heap := heap.insert ⟨-lb0, lb0, 0, env0⟩
  let mut U := u0
  let mut arg := a0
  let mut n := 1
  let mut lower := lb0
  let mut stalled : Float := 1.0/0.0   -- min lower bound of boxes that cannot be split further
  while true do
    let (top?, h') := heap.extractMax
    heap := h'
    let some nd := top? | do lower := min stalled U; break
    lower := min nd.lb stalled
    if nd.lb ≥ U - tol * (1 + U.abs) || n ≥ maxBoxes then
      break
    if nd.depth ≥ maxDepth then
      stalled := min stalled nd.lb; continue
    match pickSplitM e ds nd.env with
    | none => stalled := min stalled nd.lb
    | some (i, m) =>
      let X := nd.env.getD i zeroK
      for ch in [nd.env.set i ⟨X.lo, m⟩, nd.env.set i ⟨m, X.hi⟩] do
        n := n + 1
        let lb := bbLower e ds maximize ch
        let (u, a) := bbUpperAt e maximize ch
        if u < U then U := u; arg := a
        if lb < U then heap := heap.insert ⟨-lb, lb, nd.depth + 1, ch⟩
  let (U', arg') := refineArg e maximize env0 arg U
  return { lower := min lower U', upper := U', arg := arg', boxes := n }

/-! ### Numbers for messages -/

def floatRat? (x : Float) : Option ℚ := Interval64.Spec.bitsToRat? x.toBits

def qToF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- `q` as a decimal if its denominator is a power of ten, else `num/den`. -/
def fmtRat (q : ℚ) : String := Id.run do
  if q.den == 1 then return s!"{q.num}"
  let some k := (List.range 40).find? (fun k => (10 ^ k) % q.den == 0) |
    return s!"{q.num}/{q.den}"
  let num : Int := q.num * ((10 ^ k / q.den : Nat) : Int)
  let a := toString num.natAbs
  let a := if a.length ≤ k then String.ofList (List.replicate (k + 1 - a.length) '0') ++ a else a
  let i := a.length - k
  let s := String.ofList (a.toList.take i) ++ "." ++ String.ofList (a.toList.drop i)
  return (if q.num < 0 then "-" else "") ++ s

/-- Decimal string of a float with `d` significant digits (for messages). -/
def fmtFloat (x : Float) : String :=
  if x.isNaN then "NaN" else if x.isInf then (if x > 0 then "∞" else "-∞") else
  match floatRat? x with
  | none => toString x
  | some q =>
    -- 12 significant digits
    let a := q.num.natAbs
    if a == 0 then "0" else
    let e := (Float.log10 x.abs).floor
    let k : Int := 11 - e.toInt64.toInt
    let scaled : ℚ := if k ≥ 0 then q * (10 ^ k.toNat : ℚ) else q / (10 ^ (-k).toNat : ℚ)
    let r : Int := (scaled + (if q ≥ 0 then 1/2 else -1/2)).floor
    let neg := r < 0
    let ds := (toString r.natAbs).toList
    let zeros (n : Nat) : List Char := List.replicate n '0'
    let cs : List Char := if k ≤ 0 then ds ++ zeros (-k).toNat
      else if ds.length > k.toNat then
        let i := ds.length - k.toNat
        ds.take i ++ ['.'] ++ ds.drop i
      else ['0', '.'] ++ zeros (k.toNat - ds.length) ++ ds
    let cs := if cs.contains '.' then
        let t := (cs.reverse.dropWhile (· == '0'))
        (if t.head? == some '.' then t.tail else t).reverse
      else cs
    let s := String.ofList cs
    (if neg then "-" else "") ++ s


/-! ### Reification -/

partial def iexprToExpr : IExpr → Expr
  | .var i => mkApp (mkConst ``IExpr.var) (toExpr i)
  | .rat q => mkApp (mkConst ``IExpr.rat) (toExpr q)
  | .add a b => mkApp2 (mkConst ``IExpr.add) (iexprToExpr a) (iexprToExpr b)
  | .sub a b => mkApp2 (mkConst ``IExpr.sub) (iexprToExpr a) (iexprToExpr b)
  | .mul a b => mkApp2 (mkConst ``IExpr.mul) (iexprToExpr a) (iexprToExpr b)
  | .div a b => mkApp2 (mkConst ``IExpr.div) (iexprToExpr a) (iexprToExpr b)
  | .neg a => mkApp (mkConst ``IExpr.neg) (iexprToExpr a)
  | .inv a => mkApp (mkConst ``IExpr.inv) (iexprToExpr a)
  | .sqrt a => mkApp (mkConst ``IExpr.sqrt) (iexprToExpr a)
  | .abs a => mkApp (mkConst ``IExpr.abs) (iexprToExpr a)
  | .pow a n => mkApp2 (mkConst ``IExpr.pow) (iexprToExpr a) (toExpr n)
  | .exp a => mkApp (mkConst ``IExpr.exp) (iexprToExpr a)
  | .log a => mkApp (mkConst ``IExpr.log) (iexprToExpr a)
  | .sin a => mkApp (mkConst ``IExpr.sin) (iexprToExpr a)
  | .cos a => mkApp (mkConst ``IExpr.cos) (iexprToExpr a)
  | .pi => mkConst ``IExpr.pi
  | .atan a => mkApp (mkConst ``IExpr.atan) (iexprToExpr a)
  | .atan2 a b => mkApp2 (mkConst ``IExpr.atan2) (iexprToExpr a) (iexprToExpr b)
  | .sinh a => mkApp (mkConst ``IExpr.sinh) (iexprToExpr a)
  | .cosh a => mkApp (mkConst ``IExpr.cosh) (iexprToExpr a)
  | .tanh a => mkApp (mkConst ``IExpr.tanh) (iexprToExpr a)
  | .log2 a => mkApp (mkConst ``IExpr.log2) (iexprToExpr a)
  | .log10 a => mkApp (mkConst ``IExpr.log10) (iexprToExpr a)
  | .tan a => mkApp (mkConst ``IExpr.tan) (iexprToExpr a)
  | .asin a => mkApp (mkConst ``IExpr.asin) (iexprToExpr a)
  | .acos a => mkApp (mkConst ``IExpr.acos) (iexprToExpr a)
  | .matan a => mkApp (mkConst ``IExpr.matan) (iexprToExpr a)
  | .ext k d a => mkApp3 (mkConst ``IExpr.ext) (toExpr k) (iexprToExpr d) (iexprToExpr a)
  | .extN k ds args =>
    let mkL (l : List IExpr) : Expr :=
      l.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``IExpr) (iexprToExpr x) acc)
        (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``IExpr))
    mkApp3 (mkConst ``IExpr.extN) (toExpr k) (mkL ds) (mkL args)

partial def dcertToExpr : DCert → Expr
  | .leaf => mkConst ``DCert.leaf
  | .split i m l r => mkApp4 (mkConst ``DCert.split) (toExpr i) (toExpr m) (dcertToExpr l) (dcertToExpr r)
  | .mono i inc dc c => mkApp4 (mkConst ``DCert.mono) (toExpr i) (toExpr inc) (dcertToExpr dc) (dcertToExpr c)
  | .center i m => mkApp2 (mkConst ``DCert.center) (toExpr i) (toExpr m)

partial def ecertToExpr : ECert → Expr
  | .nat => mkConst ``ECert.nat
  | .cen i m k => mkApp3 (mkConst ``ECert.cen) (toExpr i) (toExpr m) (ecertToExpr k)

partial def mcertToExpr : MCert → Expr
  | .enc k => mkApp (mkConst ``MCert.enc) (ecertToExpr k)
  | .d c => mkApp (mkConst ``MCert.d) (dcertToExpr c)
  | .split i m l r => mkApp4 (mkConst ``MCert.split) (toExpr i) (toExpr m) (mcertToExpr l) (mcertToExpr r)
  | .mono i inc dc c => mkApp4 (mkConst ``MCert.mono) (toExpr i) (toExpr inc) (dcertToExpr dc) (mcertToExpr c)

partial def certToExpr : Cert → Expr
  | .leaf => mkConst ``Cert.leaf
  | .split i m l r => mkApp4 (mkConst ``Cert.split) (toExpr i) (toExpr m) (certToExpr l) (certToExpr r)

/-- Rational value of a closed real numeral expression, via `norm_num`. -/
def ratOf? (e : Expr) : MetaM (Option ℚ) := do
  if e.hasFVar || e.hasMVar then return none
  try
    let r ← Mathlib.Meta.NormNum.derive (u := Level.zero) (α := mkConst ``Real) e
    return r.toRat
  catch _ => return none

def natOf? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  let e ← instantiateMVars e
  if let some n := e.rawNatLit? then return some n
  if let some n := e.nat? then return some n
  try
    let r ← Mathlib.Meta.NormNum.derive (u := Level.zero) (α := mkConst ``Nat) e
    match r.toRat with
    | some q => if q.den == 1 && 0 ≤ q.num then return some q.num.toNat else return none
    | none => return none
  catch _ => return none

partial def reify (vars : Array Expr) (e : Expr) : MetaM IExpr := do
  let e ← instantiateMVars e
  if let some i := vars.findIdx? (· == e) then return .var i
  if e.hasFVar && (e.isApp || e.isProj) then
    for i in [0:vars.size] do
      if ← withReducible (isDefEq e vars[i]!) then return .var i
  if let some q ← ratOf? e then return .rat q
  let r := reify vars
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← r a) (← r b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← r a) (← r b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← r a) (← r b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return .div (← r a) (← r b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← r a)
  | (``Inv.inv, #[_, _, a]) => return .inv (← r a)
  | (``Real.sqrt, #[a]) => return .sqrt (← r a)
  | (``abs, #[_, _, _, a]) => return .abs (← r a)
  | (``Real.exp, #[a]) => return .exp (← r a)
  | (``Real.log, #[a]) => return .log (← r a)
  | (``Real.sin, #[a]) => return .sin (← r a)
  | (``Real.cos, #[a]) => return .cos (← r a)
  | (``Real.pi, #[]) => return .pi
  | (``Real.arctan, #[a]) => return .atan (← r a)
  | (``Real.sinh, #[a]) => return .sinh (← r a)
  | (``Real.cosh, #[a]) => return .cosh (← r a)
  | (``Real.tanh, #[a]) => return .tanh (← r a)
  | (``Real.tan, #[a]) => return .tan (← r a)
  | (``Real.arcsin, #[a]) => return .asin (← r a)
  | (``Real.arccos, #[a]) => return .acos (← r a)
  | (``RealFP.matan, #[a]) => return .matan (← r a)
  | (``Real.logb, #[b, a]) =>
    let rb ← r b
    match rb with
    | .rat q =>
      if q == 2 then return .log2 (← r a)
      else if q == 10 then return .log10 (← r a)
      else if let some en ← findEntryN? ``Real.logb then
        let F ← evalExtFnN en.ext
        return .extN en.key F.derivs [rb, ← r a]
      else throwError "interval: only Real.logb 2 and Real.logb 10 are supported (import RealFPMathlib.Extensions.Logb for general bases): {e}"
    | _ =>
      if let some en ← findEntryN? ``Real.logb then
        let F ← evalExtFnN en.ext
        return .extN en.key F.derivs [rb, ← r a]
      else throwError "interval: only Real.logb 2 and Real.logb 10 are supported (import RealFPMathlib.Extensions.Logb for general bases): {e}"
  | (``Complex.arg, #[z]) =>
    -- `Complex.arg (↑x + ↑y * Complex.I)` is `atan2 y x`
    match z.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      match a.getAppFnArgs, b.getAppFnArgs with
      | (``Complex.ofReal, #[x]), (``HMul.hMul, #[_, _, _, _, c, i]) =>
        match c.getAppFnArgs with
        | (``Complex.ofReal, #[y]) =>
          unless i.isConstOf ``Complex.I do throwError "interval: expected `↑x + ↑y * Complex.I`: {z}"
          return .atan2 (← r y) (← r x)
        | _ => throwError "interval: expected `↑x + ↑y * Complex.I`: {z}"
      | _, _ => throwError "interval: expected `↑x + ↑y * Complex.I`: {z}"
    | _ => throwError "interval: expected `Complex.arg (↑x + ↑y * Complex.I)`: {z}"
  | (``HPow.hPow, #[_, nT, _, _, a, n]) =>
    unless (← isDefEq nT (mkConst ``Nat)) do
      throwError "interval: only natural-number powers are supported: {e}"
    let some k ← natOf? n | throwError "interval: exponent is not a numeral: {n}"
    return .pow (← r a) k
  | _ =>
    -- registered functions (`@[realfp_fn]`, see `RealFPMathlib.Registry`)
    if let .const c _ := e.getAppFn then
      let args := e.getAppArgs
      if args.size == 1 then
        if let some en ← findEntry? c then
          let F ← evalExtFn en.ext
          return .ext en.key F.deriv (← r args[0]!)
      if let some en ← findEntryN? c then
        if args.size == en.arity then
          let F ← evalExtFnN en.ext
          let rargs ← args.toList.mapM r
          return .extN en.key F.derivs rargs
    throwError "interval: cannot interpret {e} (variables need numeral bounds in context)"

partial def gatherFVars (e : Expr) (acc : Array FVarId) : Array FVarId :=
  match e with
  | .fvar id => if acc.contains id then acc else acc.push id
  | .app f a => gatherFVars a (gatherFVars f acc)
  | .mdata _ b => gatherFVars b acc
  | .proj _ _ b => gatherFVars b acc
  | .lam _ t b _ | .forallE _ t b _ => gatherFVars b (gatherFVars t acc)
  | .letE _ t v b _ => gatherFVars b (gatherFVars v (gatherFVars t acc))
  | _ => acc

/-- Real free variables occurring in `e`, in order of first occurrence. -/
def collectVars (e : Expr) : MetaM (Array Expr) := do
  let fvs := gatherFVars (← instantiateMVars e) #[]
  let mut out := #[]
  for fv in fvs do
    if (← isDefEq (← fv.getType) (mkConst ``Real)) then out := out.push (mkFVar fv)
  return out

/-- Rational bounds for `x` from the local context (strict bounds weakened). -/
def findBounds (x : Expr) : MetaM (ℚ × ℚ) := do
  let mut lo : Option ℚ := none
  let mut hi : Option ℚ := none
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars (← whnfR (← instantiateMVars d.type))
    let some (a, b) ← (do
        match t.getAppFnArgs with
        | (``LE.le, #[ty, _, a, b]) | (``LT.lt, #[ty, _, a, b]) =>
          if ← isDefEq ty (mkConst ``Real) then pure (some (a, b)) else pure none
        | _ => pure none) | continue
    if b == x then
      if let some q ← ratOf? a then lo := some (match lo with | some l => max l q | none => q)
    if a == x then
      if let some q ← ratOf? b then hi := some (match hi with | some h => min h q | none => q)
  match lo, hi with
  | some l, some h => return (l, h)
  | _, _ => throwError "interval: no numeral lower and upper bound for {x} in context"

/-! ### The tactic -/

structure Cfg where
  depth : Nat := 24
  maxBoxes : Nat := 50000
  /-- Boxes per `decide +kernel` call (separate kernel checks keep memory bounded). -/
  chunk : Nat := 32
  /-- Use derivatives (monotonicity, centred form). -/
  deriv : Bool := true
  /-- Highest derivative order used to prove monotonicity. -/
  order : Nat := 3
  /-- Endpoint precision: `64` (Interval64, default) or `128` (128-bit dyadic endpoints, `Interval128/Dyadic.lean`). -/
  precision : Nat := 64
  /-- Touching points `(touch := [p₁, …])` in binder order (`RealFPMathlib/Touch.lean`). -/
  touch : List (List ℚ) := []
  /-- `(touch := auto)`: locate the touching points numerically. -/
  touchAuto : Bool := false
  /-- `(touch := sos)`: hybrid interval bisection + local Putinar SOS leaves near zeros. -/
  touchSos : Bool := false

def denoteSimp : TacticM Unit := do
  let ids ← (← extSimpLemmas).mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  let ext ← if ids.isEmpty then `(tactic| skip) else `(tactic| try simp only [$ids,*])
  evalTactic (← `(tactic|
    first
    | (with_reducible rfl)
    | ((try simp only [Interval64.KF.IExpr.denote, Interval64.KF.IExpr.denoteList, List.getD_cons_zero, List.getD_cons_succ]); $ext:tactic
       all_goals first
       | (with_reducible rfl)
       | (push_cast; done)
       | (push_cast; with_reducible rfl)
       | (push_cast; ring_nf; done)
       | (norm_num; done)
       | (norm_num <;> ring_nf; done)
       | rfl)))

def inBoxesTac : TacticM Unit := do
  evalTactic (← `(tactic|
    (simp only [RealFP.IntervalTactic.inBoxes_cons, RealFP.IntervalTactic.inBoxes_nil, and_true]
     repeat' apply And.intro
     all_goals first | (push_cast; linarith) | (norm_num; linarith) | norm_num)))

/-- Proof of `checkK e g cert env = true`: subtrees with at most `chunk` boxes are one
`decide +kernel` call each, glued with `checkK_split_of`. -/
partial def proveCheck (chunk : Nat) (eE gE : Expr) (cert : Cert) (envE : Expr) : TacticM Expr := do
  match cert with
  | .split i m l r =>
    if certLeaves cert > chunk then
      let lem := mkAppN (← mkC ``checkK_split_of)
        #[eE, gE, toExpr i, toExpr m, certToExpr l, certToExpr r, envE]
      let ty ← inferType lem
      let .forallE _ _ b1 _ := ty | throwError "interval: internal (split lemma)"
      let .forallE _ hlT b2 _ := b1 | throwError "interval: internal (split lemma)"
      let .forallE _ hrT _ _ := b2 | throwError "interval: internal (split lemma)"
      let hm ← mkEqRefl (mkConst ``Bool.true)
      let getEnv (t : Expr) : MetaM Expr := do
        let some (_, lhs, _) := t.eq? | throwError "interval: internal (env)"
        return lhs.appArg!
      let hl ← proveCheck chunk eE gE l (← getEnv hlT)
      let hr ← proveCheck chunk eE gE r (← getEnv hrT)
      return mkAppN lem #[hm, hl, hr]
    else leafChunk
  | .leaf => leafChunk
where
  leafChunk : TacticM Expr := do
    let chk := mkApp4 (← mkC ``checkK) eE gE (certToExpr cert) envE
    let hM ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
    let saved ← getGoals
    setGoals [hM.mvarId!]
    RealFP.closeCheck
    setGoals saved
    instantiateMVars hM

partial def proveCheckD (chunk : Nat) (eE gE upperE : Expr) (cert : DCert) (envE : Expr) :
    TacticM Expr := do
  match cert with
  | .split i m l r =>
    if dLeaves cert > chunk then
      let lem := mkAppN (← mkC ``RealFP.checkD_split_of)
        #[eE, gE, upperE, toExpr i, toExpr m, dcertToExpr l, dcertToExpr r, envE]
      let ty ← inferType lem
      let .forallE _ _ b1 _ := ty | throwError "interval: internal (split lemma)"
      let .forallE _ hlT b2 _ := b1 | throwError "interval: internal (split lemma)"
      let .forallE _ hrT _ _ := b2 | throwError "interval: internal (split lemma)"
      let hm ← mkEqRefl (mkConst ``Bool.true)
      let getEnv (t : Expr) : MetaM Expr := do
        let some (_, lhs, _) := t.eq? | throwError "interval: internal (env)"
        return lhs.appArg!
      let hl ← proveCheckD chunk eE gE upperE l (← getEnv hlT)
      let hr ← proveCheckD chunk eE gE upperE r (← getEnv hrT)
      return mkAppN lem #[hm, hl, hr]
    else leafChunk
  | _ => leafChunk
where
  leafChunk : TacticM Expr := do
    let chk := mkApp5 (← mkC ``checkD) eE gE upperE (dcertToExpr cert) envE
    let hM ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
    let saved ← getGoals
    setGoals [hM.mvarId!]
    RealFP.closeCheck
    setGoals saved
    instantiateMVars hM

partial def proveCheckM (chunk : Nat) (eE gE upperE : Expr) (cert : MCert) (envE : Expr) :
    TacticM Expr := do
  match cert with
  | .split i m l r =>
    if mLeaves cert > chunk then
      let lem := mkAppN (← mkC ``RealFP.checkM_split_of)
        #[eE, gE, upperE, toExpr i, toExpr m, mcertToExpr l, mcertToExpr r, envE]
      let ty ← inferType lem
      let .forallE _ _ b1 _ := ty | throwError "interval: internal (split lemma)"
      let .forallE _ hlT b2 _ := b1 | throwError "interval: internal (split lemma)"
      let .forallE _ hrT _ _ := b2 | throwError "interval: internal (split lemma)"
      let hm ← mkEqRefl (mkConst ``Bool.true)
      let getEnv (t : Expr) : MetaM Expr := do
        let some (_, lhs, _) := t.eq? | throwError "interval: internal (env)"
        return lhs.appArg!
      let hl ← proveCheckM chunk eE gE upperE l (← getEnv hlT)
      let hr ← proveCheckM chunk eE gE upperE r (← getEnv hrT)
      return mkAppN lem #[hm, hl, hr]
    else leafChunk
  | _ => leafChunk
where
  leafChunk : TacticM Expr := do
    let chk := mkApp5 (← mkC ``checkM) eE gE upperE (mcertToExpr cert) envE
    let hM ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
    let saved ← getGoals
    setGoals [hM.mvarId!]
    RealFP.closeCheck
    setGoals saved
    instantiateMVars hM

/-- Certificate search for `interval` bounds: the derivative search (`searchD`) with a small
budget, then the multivariate centred-form search (`searchM`), then `searchD` with the full
budget. Returns the certificate and the number of native evaluations. -/
def findCertDM (cfg : Cfg) (e : IExpr) (g : KI → Bool) (upper : Bool) (nvars : Nat)
    (env : List KI) : Option (IExpr × (DCert ⊕ MCert)) × Nat := Id.run do
  let full := 2 * cfg.maxBoxes
  let b1 := min full 6000
  let (c1, n1) := (searchD cfg.deriv b1 e g upper cfg.order true cfg.depth env).run 0
  if let some c := c1 then return (some (e, .inl c), n1)
  let depthM := cfg.depth + 8 * nvars
  let (c2, n2) := (searchM full e (partials e nvars) g upper depthM env).run 0
  -- polynomial objectives: also try the Horner form and keep the smaller certificate
  let (c2, n2) : Option (IExpr × MCert) × Nat := match hornerOf? e nvars with
    | some h =>
      let (ch, nh) := (searchM full h (partials h nvars) g upper depthM env).run 0
      match c2, ch with
      | some a, some b => (some (if mLeaves b < mLeaves a then (h, b) else (e, a)), n2 + nh)
      | some a, none => (some (e, a), n2 + nh)
      | none, some b => (some (h, b), n2 + nh)
      | none, none => (none, n2 + nh)
    | none => (c2.map (e, ·), n2)
  if let some (e', c) := c2 then return (some (e', .inr c), n1 + n2)
  if b1 < full then
    let (c3, n3) := (searchD cfg.deriv full e g upper cfg.order true cfg.depth env).run 0
    if let some c := c3 then return (some (e, .inl c), n1 + n2 + n3)
    return (none, n1 + n2 + n3)
  return (none, n1 + n2)


/-! ### `(precision := 128)`: 128-bit dyadic interval checks -/

theorem checkD128_split_of {e : IExpr} {g : Interval128.Refl.I → Bool} {i : Nat} {q : ℚ}
    {l r : Interval128.Refl.Cert} {env : List Interval128.Refl.I}
    (hl : Interval128.Refl.checkD e g l
      (env.set i (Interval128.Refl.leftAt (env.getD i Interval128.Refl.zeroD) q)) = true)
    (hr : Interval128.Refl.checkD e g r
      (env.set i (Interval128.Refl.rightAt (env.getD i Interval128.Refl.zeroD) q)) = true) :
    Interval128.Refl.checkD e g (.split i q l r) env = true := by
  simp only [Interval128.Refl.checkD, hl, hr, Bool.and_self]

partial def cert128ToExpr : Interval128.Refl.Cert → Expr
  | .leaf => mkConst ``Interval128.Refl.Cert.leaf
  | .split i q l r => mkApp4 (mkConst ``Interval128.Refl.Cert.split) (toExpr i) (toExpr q)
      (cert128ToExpr l) (cert128ToExpr r)

/-- A dyadic split point as `Interval128.Dy.ofLimbs` (small `Nat` literals only). -/
def dyToExpr (d : Interval128.Dy.Dy) : Expr :=
  mkApp3 (mkConst ``Interval128.Dy.ofLimbs) (toExpr (decide (d.m < 0)))
    (toExpr (Interval128.Dy.limbs d.m.natAbs)) (toExpr d.e)

partial def certQToExpr : Interval128.Dy.Cert → Expr
  | .leaf => mkConst ``Interval128.Dy.Cert.leaf
  | .split i d l r => mkApp4 (mkConst ``Interval128.Dy.Cert.split) (toExpr i) (dyToExpr d)
      (certQToExpr l) (certQToExpr r)

/-- Proof of `Interval128.Dy.checkQ e g cert env = true` (dyadic endpoints), `chunk` boxes per kernel check. -/
partial def proveCheck128 (chunk : Nat) (eE gE : Expr) (cert : Interval128.Dy.Cert)
    (envE : Expr) : TacticM Expr := do
  match cert with
  | .split i q l r =>
    if cert.leaves > chunk then
      let lem := mkAppN (← mkC ``RealFP.I128Q.checkQ_split_of)
        #[eE, gE, toExpr i, dyToExpr q, certQToExpr l, certQToExpr r, envE]
      let ty ← inferType lem
      let .forallE _ hlT b1 _ := ty | throwError "interval: internal (split lemma)"
      let .forallE _ hrT _ _ := b1 | throwError "interval: internal (split lemma)"
      let getEnv (t : Expr) : MetaM Expr := do
        let some (_, lhs, _) := t.eq? | throwError "interval: internal (env)"
        return lhs.appArg!
      let hl ← proveCheck128 chunk eE gE l (← getEnv hlT)
      let hr ← proveCheck128 chunk eE gE r (← getEnv hrT)
      return mkAppN lem #[hl, hr]
    else leafChunk
  | .leaf => leafChunk
where
  leafChunk : TacticM Expr := do
    let chk := mkApp4 (← mkC ``Interval128.Dy.checkQ) eE gE (certQToExpr cert) envE
    let hM ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
    let saved ← getGoals
    setGoals [hM.mvarId!]
    RealFP.closeCheck
    setGoals saved
    instantiateMVars hM

partial def dcertQToExpr : Interval128.Dy.DCert → Expr
  | .leaf => mkConst ``Interval128.Dy.DCert.leaf
  | .split i d l r => mkApp4 (mkConst ``Interval128.Dy.DCert.split) (toExpr i) (dyToExpr d)
      (dcertQToExpr l) (dcertQToExpr r)
  | .mono i inc dc c => mkApp4 (mkConst ``Interval128.Dy.DCert.mono) (toExpr i) (toExpr inc)
      (dcertQToExpr dc) (dcertQToExpr c)
  | .center i d => mkApp2 (mkConst ``Interval128.Dy.DCert.center) (toExpr i) (dyToExpr d)

/-- (splits, monotonicity steps, centred-form leaves) of a 128-bit certificate. -/
def dqStats : Interval128.Dy.DCert → Nat × Nat × Nat
  | .leaf => (0, 0, 0)
  | .center _ _ => (0, 0, 1)
  | .split _ _ l r => let a := dqStats l; let b := dqStats r; (a.1 + b.1 + 1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  | .mono _ _ dc c => let a := dqStats dc; let b := dqStats c; (a.1 + b.1, a.2.1 + b.2.1 + 1, a.2.2 + b.2.2)

/-- Proof of `Interval128.Dy.checkDQ e g upper cert env = true`, `chunk` boxes per kernel check. -/
partial def proveCheckD128 (chunk : Nat) (eE gE upperE : Expr) (cert : Interval128.Dy.DCert)
    (envE : Expr) : TacticM Expr := do
  match cert with
  | .split i q l r =>
    if cert.leaves > chunk then
      let lem := mkAppN (← mkC ``RealFP.I128Q.checkDQ_split_of)
        #[eE, gE, upperE, toExpr i, dyToExpr q, dcertQToExpr l, dcertQToExpr r, envE]
      let ty ← inferType lem
      let .forallE _ hlT b1 _ := ty | throwError "interval: internal (split lemma)"
      let .forallE _ hrT _ _ := b1 | throwError "interval: internal (split lemma)"
      let getEnv (t : Expr) : MetaM Expr := do
        let some (_, lhs, _) := t.eq? | throwError "interval: internal (env)"
        return lhs.appArg!
      let hl ← proveCheckD128 chunk eE gE upperE l (← getEnv hlT)
      let hr ← proveCheckD128 chunk eE gE upperE r (← getEnv hrT)
      return mkAppN lem #[hl, hr]
    else leafChunk
  | _ => leafChunk
where
  leafChunk : TacticM Expr := do
    let chk := mkApp5 (← mkC ``Interval128.Dy.checkDQ) eE gE upperE (dcertQToExpr cert) envE
    let hM ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
    let saved ← getGoals
    setGoals [hM.mvarId!]
    let t0 ← IO.monoMsNow
    RealFP.closeCheck
    let t1 ← IO.monoMsNow
    trace[interval] "precision 128 check: {cert.leaves} leaves {dqStats cert}, {t1 - t0} ms"
    setGoals saved
    instantiateMVars hM

/-- Close `lhs ≤ rhs` / `lhs < rhs` (main goal) from `pf : A ≤ B` / `A < B` via two
equalities proved by `denoteSimp`. -/
def closeWith (strict : Bool) (pf : Expr) : TacticM Unit := do
  let saved ← getGoals
  let pfTy ← inferType pf
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let some (_, A, B) := (if strict then pfTy.lt? else pfTy.le?) | throwError "interval: internal"
  let (_, a, b) ← match (if strict then t.lt? else t.le?) with
    | some x => pure x | none => throwError "interval: internal (goal shape)"
  let lem := if strict then ``close_lt else ``close_le
  let ha ← mkFreshExprMVar (← mkEq a A)
  let hb ← mkFreshExprMVar (← mkEq b B)
  goal.assign (mkAppN (mkConst lem) #[a, b, A, B, pf, ha, hb])
  for m in [ha, hb] do
    setGoals [m.mvarId!]
    denoteSimp
    unless (← getGoals).isEmpty do
      throwError "interval: could not match the goal with its reified form"
  setGoals saved.tail

/-! ### Multivariate 128-bit centred-form certificates (`ECertQ`, `MCertQ`, `checkMQ`) -/

def midDyQ (X : Interval128.Dy.DI) : Option Interval128.Dy.Dy :=
  match X.lo, X.hi with
  | some a, some b =>
    let s := Interval128.Dy.addX a b
    let m := Interval128.Dy.rdn s.m (s.e - 1)
    let (qa, qb, qm) := (Interval128.Dy.toRat a, Interval128.Dy.toRat b, Interval128.Dy.toRat m)
    if qa ≤ qm && qm ≤ qb then some m else none
  | _, _ => none

/-- Nested 128-bit centred form at the box midpoint (widest variables centred first). -/
def cenCertQ (env : List Interval128.Dy.DI) : Interval128.Dy.ECertQ := Id.run do
  let ws := (Interval128.Dy.wideVarsQ env).map fun i =>
    let X := env.getD i Interval128.Dy.DI.zero
    let w : ℚ := match X.lo, X.hi with
      | some a, some b => Interval128.Dy.toRat b - Interval128.Dy.toRat a
      | _, _ => 0
    (i, w)
  let ws := (ws.toArray.qsort (fun a b => a.2 > b.2)).toList
  let mut k : Interval128.Dy.ECertQ := .nat
  for (i, _) in ws.reverse do
    if let some m := midDyQ (env.getD i Interval128.Dy.DI.zero) then
      k := .cen i m k
  return k

/-- `encQ` with precomputed derivatives `ds[i] = e.deriv i` (same value; for the search). -/
def encQd (e : IExpr) (ds : Array IExpr) :
    Interval128.Dy.ECertQ → List Interval128.Dy.DI → Interval128.Dy.DI
  | .nat, env => Interval128.Dy.evalQ env e
  | .cen i d k, env =>
    if Interval128.Dy.cenOKQ env e i d then
      Interval128.Dy.DI.add (encQd e ds k (env.set i (Interval128.Dy.DI.pt d)))
        (Interval128.Dy.DI.mul (Interval128.Dy.evalQ env (ds.getD i (e.deriv i)))
          (Interval128.Dy.DI.sub (env.getD i Interval128.Dy.DI.zero) (Interval128.Dy.DI.pt d)))
    else Interval128.Dy.evalQ env e

def absMaxQ (X : Interval128.Dy.DI) : Option ℚ :=
  match X.lo, X.hi with
  | some a, some b =>
    let qa := Interval128.Dy.toRat a
    let qb := Interval128.Dy.toRat b
    some (max (if qa < 0 then -qa else qa) (if qb < 0 then -qb else qb))
  | _, _ => none

/-- Split variable at 128 bits: largest `width × |∂ᵢf|` (widest if derivatives are unavailable). -/
def pickSplitMQ (e : IExpr) (ds : Array IExpr) (env : List Interval128.Dy.DI) :
    Option (Nat × Interval128.Dy.Dy) := Id.run do
  let dom := Interval128.Dy.domOKQ env e
  let mut best : Option (Nat × ℚ × Interval128.Dy.Dy) := none
  for i in Interval128.Dy.wideVarsQ env do
    let X := env.getD i Interval128.Dy.DI.zero
    match X.lo, X.hi with
    | some a, some b =>
      let (qa, qb) := (Interval128.Dy.toRat a, Interval128.Dy.toRat b)
      let s := Interval128.Dy.addX a b
      let m := Interval128.Dy.rdn s.m (s.e - 1)
      let qm := Interval128.Dy.toRat m
      if qa < qm && qm < qb then
        let w := qb - qa
        let score := if dom then
            match absMaxQ (Interval128.Dy.evalQ env (ds.getD i (e.deriv i))) with
            | some d => w * d + w / (10 ^ 30)
            | none => w * (10 ^ 30)
          else w
        match best with
        | some (_, s0, _) => if s0 < score then best := some (i, score, m)
        | none => best := some (i, score, m)
    | _, _ => pure ()
  if best.isNone then return Interval128.Dy.pickSplit env
  return best.map fun (i, _, m) => (i, m)

/-- Depth-first search for a 128-bit `MCertQ`: natural enclosure, nested multivariate centred
form, monotonicity on a face (up to `order`), else bisection. -/
partial def searchMQ (deriv : Bool) (maxEvals : Nat) (e : IExpr) (ds : Array IExpr)
    (g : Interval128.Dy.DI → Bool) (upper : Bool) (order : Nat) :
    Nat → List Interval128.Dy.DI → StateM Nat (Option Interval128.Dy.MCertQ)
  | depth, env => do
    modify (· + 1)
    if g (Interval128.Dy.evalQ env e) then return some (.enc .nat)
    if (← get) ≥ maxEvals then return none
    if deriv && Interval128.Dy.domOKQ env e then
      let k := cenCertQ env
      match k with
      | .nat => pure ()
      | _ =>
        modify (· + 1)
        if g (encQd e ds k env) then return some (.enc k)
      let tryEnd (i : Nat) (inc : Bool) (dc : Interval128.Dy.DCert) :
          StateM Nat (Option Interval128.Dy.MCertQ) := do
        let X := env.getD i Interval128.Dy.DI.zero
        let some p := (if inc == upper then X.hi else X.lo) | return none
        let some c ← searchMQ deriv maxEvals e ds g upper order depth
            (env.set i (Interval128.Dy.DI.pt p))
          | return none
        return some (.mono i inc dc c)
      for i in Interval128.Dy.wideVarsQ env do
        modify (· + 1)
        let D := Interval128.Dy.evalQ env (ds.getD i (e.deriv i))
        if Interval128.Dy.gGe 0 D then
          if let some c ← tryEnd i true .leaf then return some c
        if Interval128.Dy.gLe 0 D then
          if let some c ← tryEnd i false .leaf then return some c
      if order > 0 then
        for i in Interval128.Dy.wideVarsQ env do
          for inc in [true, false] do
            let gs := if inc then Interval128.Dy.gGe 0 else Interval128.Dy.gLe 0
            if let some dc ← Interval128.Dy.searchDQ deriv maxEvals (ds.getD i (e.deriv i))
                gs (!inc) (order - 1) false depth env then
              if let some c ← tryEnd i inc dc then return some c
    if depth == 0 || (← get) ≥ maxEvals then return none
    match (if deriv then pickSplitMQ e ds env else Interval128.Dy.pickSplit env) with
    | none => return none
    | some (i, m) =>
      let X := env.getD i Interval128.Dy.DI.zero
      let some l ← searchMQ deriv maxEvals e ds g upper order (depth - 1)
        (env.set i (Interval128.Dy.leftAt X m)) | return none
      let some r ← searchMQ deriv maxEvals e ds g upper order (depth - 1)
        (env.set i (Interval128.Dy.rightAt X m)) | return none
      return some (.split i m l r)

partial def ecertQToExpr : Interval128.Dy.ECertQ → Expr
  | .nat => mkConst ``Interval128.Dy.ECertQ.nat
  | .cen i d k => mkApp3 (mkConst ``Interval128.Dy.ECertQ.cen) (toExpr i) (dyToExpr d) (ecertQToExpr k)

partial def mcertQToExpr : Interval128.Dy.MCertQ → Expr
  | .enc k => mkApp (mkConst ``Interval128.Dy.MCertQ.enc) (ecertQToExpr k)
  | .d c => mkApp (mkConst ``Interval128.Dy.MCertQ.d) (dcertQToExpr c)
  | .split i d l r => mkApp4 (mkConst ``Interval128.Dy.MCertQ.split) (toExpr i) (dyToExpr d)
      (mcertQToExpr l) (mcertQToExpr r)
  | .mono i inc dc c => mkApp4 (mkConst ``Interval128.Dy.MCertQ.mono) (toExpr i) (toExpr inc)
      (dcertQToExpr dc) (mcertQToExpr c)

/-- (splits, monotonicity steps, centred-form leaves) of a 128-bit `MCertQ`. -/
def mqStats : Interval128.Dy.MCertQ → Nat × Nat × Nat
  | .enc .nat => (0, 0, 0)
  | .enc _ => (0, 0, 1)
  | .d c => dqStats c
  | .split _ _ l r => let a := mqStats l; let b := mqStats r; (a.1 + b.1 + 1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  | .mono _ _ dc c => let a := dqStats dc; let b := mqStats c; (a.1 + b.1, a.2.1 + b.2.1 + 1, a.2.2 + b.2.2)

/-- Proof of `Interval128.Dy.checkMQ e g upper cert env = true`, `chunk` boxes per kernel check. -/
partial def proveCheckM128 (chunk : Nat) (eE gE upperE : Expr) (cert : Interval128.Dy.MCertQ)
    (envE : Expr) : TacticM Expr := do
  match cert with
  | .split i q l r =>
    if cert.leaves > chunk then
      let lem := mkAppN (← mkC ``RealFP.I128Q.checkMQ_split_of)
        #[eE, gE, upperE, toExpr i, dyToExpr q, mcertQToExpr l, mcertQToExpr r, envE]
      let ty ← inferType lem
      let .forallE _ hlT b1 _ := ty | throwError "interval: internal (split lemma)"
      let .forallE _ hrT _ _ := b1 | throwError "interval: internal (split lemma)"
      let getEnv (t : Expr) : MetaM Expr := do
        let some (_, lhs, _) := t.eq? | throwError "interval: internal (env)"
        return lhs.appArg!
      let hl ← proveCheckM128 chunk eE gE upperE l (← getEnv hlT)
      let hr ← proveCheckM128 chunk eE gE upperE r (← getEnv hrT)
      return mkAppN lem #[hl, hr]
    else leafChunk
  | _ => leafChunk
where
  leafChunk : TacticM Expr := do
    let chk := mkApp5 (← mkC ``Interval128.Dy.checkMQ) eE gE upperE (mcertQToExpr cert) envE
    let hM ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
    let saved ← getGoals
    setGoals [hM.mvarId!]
    let t0 ← IO.monoMsNow
    RealFP.closeCheck
    let t1 ← IO.monoMsNow
    trace[interval] "precision 128 check: {cert.leaves} leaves {mqStats cert}, {t1 - t0} ms"
    setGoals saved
    instantiateMVars hM

/-- `f ≤ c` etc. with 128-bit dyadic endpoints (`Interval128/Dyadic.lean`): bisection at short
dyadic midpoints plus (unless `deriv := false`) monotonicity and nested multivariate centred-form
steps, checked by `RealFP.I128Q.proveM_le` / `_lt` / `_ge` / `_gt`. -/
def proveCmp128 (cfg : Cfg) (strict upper : Bool) (c : ℚ) (vars : Array Expr) (e : IExpr)
    (bs : Array (ℚ × ℚ)) : TacticM Unit := do
  let env := Interval128.Dy.boxes bs.toList
  let (g, gName, pName) :=
    match strict, upper with
    | false, true => (Interval128.Dy.gLe c, ``Interval128.Dy.gLe, ``RealFP.I128Q.proveM_le)
    | true, true => (Interval128.Dy.gLt c, ``Interval128.Dy.gLt, ``RealFP.I128Q.proveM_lt)
    | false, false => (Interval128.Dy.gGe c, ``Interval128.Dy.gGe, ``RealFP.I128Q.proveM_ge)
    | true, false => (Interval128.Dy.gGt c, ``Interval128.Dy.gGt, ``RealFP.I128Q.proveM_gt)
  let ds := if cfg.deriv then partials e vars.size else #[]
  let (cert?, evals) :=
    (searchMQ cfg.deriv cfg.maxBoxes e ds g upper cfg.order cfg.depth env).run 0
  let lifted := (Interval128.Dy.lifted e).eraseDups
  let note : MessageData := if lifted.isEmpty then m!"" else
    m!"; note: {", ".intercalate lifted} {if lifted.length == 1 then "is" else "are"} evaluated \
      with Interval64 precision (about 1e-16 relative) even at precision 128"
  let some cert := cert? | do
    let F := Interval128.Dy.evalQ env e
    throwError "interval (precision := 128): no certificate within depth {cfg.depth} / \
      {cfg.maxBoxes} boxes ({evals} evaluations); enclosure on the whole box: \
      {F.toString}, bound {fmtRat c}{note}"
  withCurrHeartbeats do
    let (ns, nm, nc) := mqStats cert
    trace[interval] "precision 128: {vars.size} variable(s), {cert.leaves} leaves ({ns} splits, \
      {nm} monotonicity steps, {nc} centred forms), {evals} native evaluations{note}"
    let eE := iexprToExpr e
    let bsE := toExpr bs.toList
    let cE := toExpr c
    let upperE := toExpr upper
    let xsE ← mkListLit (mkConst ``Real) vars.toList
    let gE := mkApp (mkConst gName) cE
    let envE := mkApp (mkConst ``Interval128.Dy.boxes) bsE
    let saved ← getGoals
    let hxsM ← mkFreshExprMVar (mkApp2 (mkConst ``InBoxes) xsE bsE)
    let hM ← proveCheckM128 cfg.chunk eE gE upperE cert envE
    setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
    let pf := mkAppN (← mkC pName) #[eE, bsE, cE, mcertQToExpr cert, hM, xsE, hxsM]
    closeWith strict pf

/-! ### Touching points: `(touch := [p₁, p₂, …])` (`RealFPMathlib/Touch.lean`) -/

def tLeaves : TCert → Nat
  | .m c => mLeaves c
  | .split _ _ l r => tLeaves l + tLeaves r
  | .touch _ => 1
  | .tan _ => 1
  | .sos _ _ => 1

/-- (ordinary leaves, touch/SOS leaves) -/
def tStats : TCert → Nat × Nat
  | .m c => (mLeaves c, 0)
  | .split _ _ l r => let a := tStats l; let b := tStats r; (a.1 + b.1, a.2 + b.2)
  | .touch _ => (0, 1)
  | .tan _ => (0, 1)
  | .sos _ _ => (0, 1)

/-- (ordinary interval leaves, touch/tan leaves, local SOS leaves) -/
def tStats3 : TCert → Nat × Nat × Nat
  | .m c => (mLeaves c, 0, 0)
  | .split _ _ l r =>
    let (a1, a2, a3) := tStats3 l
    let (b1, b2, b3) := tStats3 r
    (a1 + b1, a2 + b2, a3 + b3)
  | .touch _ => (0, 1, 0)
  | .tan _ => (0, 1, 0)
  | .sos _ _ => (0, 0, 1)

def touchToExpr (t : Touch) : Expr :=
  mkApp4 (mkConst ``Touch.mk) (toExpr t.p) (toExpr t.C) (toExpr t.rho) (toExpr t.X)

def sosCertToExpr (c : RealFP.SOS.Cert) : Expr :=
  mkApp5 (mkConst ``RealFP.SOS.Cert.mk)
    (toExpr c.qc) (toExpr c.qsq) (toExpr c.eps) (toExpr c.blocks) (toExpr c.qlin)

partial def tcertToExpr : TCert → Expr
  | .m c => mkApp (mkConst ``TCert.m) (mcertToExpr c)
  | .split i m l r =>
    mkApp4 (mkConst ``TCert.split) (toExpr i) (toExpr m) (tcertToExpr l) (tcertToExpr r)
  | .touch t => mkApp (mkConst ``TCert.touch) (touchToExpr t)
  | .tan t => mkApp (mkConst ``TCert.tan) (touchToExpr t)
  | .sos c cert => mkApp2 (mkConst ``TCert.sos) (toExpr c) (sosCertToExpr cert)

/-- `q` rounded to a multiple of `2^-k` (down, or up if `up`). -/
def roundQ (q : ℚ) (k : Nat) (up : Bool) : ℚ :=
  let s : ℚ := (2 : ℚ) ^ k
  ((if up then (q * s).ceil else (q * s).floor : ℤ) : ℚ) / s

/-- Touch-leaf data on the box `env` around `p` (untrusted; `touchOK` is re-checked). -/
def touchData (e : IExpr) (g : KI → Bool) (upper : Bool) (p : List ℚ) (env : List KI) :
    Except String Touch := do
  let n := env.length
  let H := hessK e n env
  let sgn (X : KI) : KI := if upper then KI.neg X else X
  let mut C : List (List ℚ) := []
  for k in [0:n] do
    let mut row : List ℚ := []
    for j in [0:n] do
      let X := sgn (H.getD (k * n + j) zeroK)
      let some lo := floatRat? (toFl X.lo) | throw s!"Hessian entry ({k}, {j}) is unbounded"
      let some hi := floatRat? (toFl X.hi) | throw s!"Hessian entry ({k}, {j}) is unbounded"
      row := row ++ [roundQ ((lo + hi) / 2) 24 false]
    C := C ++ [row]
  let mut rho : List ℚ := []
  for k in [0:n] do
    let F := evalK H (rowE n k upper C)
    let some r := floatRat? (toFl F.hi) | throw s!"Hessian row {k} is unbounded"
    rho := rho ++ [roundQ r 24 true + 1 / 2 ^ 24]
  let A := (List.range n).map fun i => (List.range n).map fun j =>
    RealFP.PDQ.qg C i j - if i = j then rho.getD i 0 else 0
  let X ← RealFP.PDQ.ldlInv n A
  let t : Touch := ⟨p, C, rho, X⟩
  unless tanOK e g upper t env do
    throw "the touch check failed: the tangent plane f(p) + ∇f(p)·(x − p) does not satisfy the \
      bound on the box (f(p) violates it, or the gradient at p is not small enough), or the \
      expression is not differentiable on the box"
  return t

/-- Ordinary certificate search on a box with no touching point. -/
def plainCert (cfg : Cfg) (e : IExpr) (g : KI → Bool) (upper : Bool) (n : Nat) (env : List KI) :
    Option MCert := Id.run do
  let full := 2 * cfg.maxBoxes
  let (c2, _) := (searchM full e (partials e n) g upper (cfg.depth + 8 * n) env).run 0
  if let some c := c2 then return some c
  let (c1, _) := (searchD cfg.deriv (min full 6000) e g upper cfg.order true cfg.depth env).run 0
  if let some c := c1 then return some (.d c)
  if 6000 < full then
    let (c3, _) := (searchD cfg.deriv full e g upper cfg.order true cfg.depth env).run 0
    if let some c := c3 then return some (.d c)
  return none

def boxStr (env : List KI) : String :=
  ", ".intercalate (env.map fun X => s!"[{fmtFloat (toFl X.lo)}, {fmtFloat (toFl X.hi)}]")

/-- A touching point with its float coordinates and the half-width `δ` of its touch box. -/
structure TPt where
  p : List ℚ
  pf : List Float
  δ : Float

def ptIn (env : List KI) (t : TPt) : Bool :=
  (env.zip t.pf).all fun (X, x) => toFl X.lo ≤ x && x ≤ toFl X.hi

def touchBits (x : Float) : Nat := x.toBits.toNat

/-- The touch box `[p − δ, p + δ] ∩ env`. -/
def touchBox (env : List KI) (pf : List Float) (δ : Float) : List KI :=
  (env.zip pf).map fun (X, x) =>
    ⟨if toFl X.lo < x - δ then touchBits (x - δ) else X.lo,
     if x + δ < toFl X.hi then touchBits (x + δ) else X.hi⟩

mutual
partial def buildT (cfg : Cfg) (e : IExpr) (g : KI → Bool) (upper : Bool) (n : Nat)
    (pts : List TPt) (env : List KI) : Except String TCert := do
  match pts.find? (ptIn env) with
  | none =>
    match plainCert cfg e g upper n env with
    | some c => return .m c
    | none => throw s!"no certificate on the sub-box {boxStr env} away from the touching points \
        (try a larger (depth := _) / (maxBoxes := _))"
  | some t => carveT cfg e g upper n t (pts.filter fun q => q.p != t.p) 0 env

partial def carveT (cfg : Cfg) (e : IExpr) (g : KI → Bool) (upper : Bool) (n : Nat) (t : TPt)
    (others : List TPt) (i : Nat) (env : List KI) : Except String TCert := do
  if i ≥ n then
    match touchData e g upper t.p env with
    | .ok d => return .tan d
    | .error s => throw s!"touching point {t.p.map fmtRat}: {s}"
  let X := env.getD i zeroK
  let x := t.pf.getD i 0
  if toFl X.lo < x - t.δ then
    let m := touchBits (x - t.δ)
    let l ← buildT cfg e g upper n others (env.set i ⟨X.lo, m⟩)
    let r ← carveT cfg e g upper n t others i (env.set i ⟨m, X.hi⟩)
    return .split i m l r
  if x + t.δ < toFl X.hi then
    let m := touchBits (x + t.δ)
    let l ← carveT cfg e g upper n t others (i + 1) (env.set i ⟨X.lo, m⟩)
    let r ← buildT cfg e g upper n others (env.set i ⟨m, X.hi⟩)
    return .split i m l r
  carveT cfg e g upper n t others (i + 1) env
end

/-- Largest power-of-two `δ` (at most `δ0`) for which the touch leaf passes at `p`. -/
def pickDelta (e : IExpr) (g : KI → Bool) (upper : Bool) (env : List KI) (p : List ℚ)
    (pf : List Float) (δ0 : Float) : Except String Float := do
  let mut δ := δ0
  let mut last := ""
  for _ in [0:40] do
    match touchData e g upper p (touchBox env pf δ) with
    | .ok _ => return δ
    | .error s => last := s
    δ := δ / 2
  throw last

/-- `2^⌊log₂ x⌋` for `x > 0`. -/
def pow2Below (x : Float) : Float := Id.run do
  if !(x > 0) || x.isInf then return 1
  let mut d : Float := 1
  while d > x do d := d / 2
  while 2 * d ≤ x do d := 2 * d
  return d


/-! #### `(touch := auto)`: locating touching points (untrusted, floating point) -/

/-- Value of `e` at a float point (midpoint of the point enclosure). -/
def valAt (e : IExpr) (x : Array Float) : Float :=
  let r := evalI (x.toList.map fun v => (⟨v, v⟩ : Interval64)) e
  (r.lo + r.hi) / 2

/-- Solve `A y = b` (Gaussian elimination, partial pivoting); `none` if (nearly) singular. -/
def solveLin (A : Array (Array Float)) (b : Array Float) : Option (Array Float) := Id.run do
  let n := b.size
  let mut M := (A.zip b).map fun (r, v) => r.push v
  let scale := A.foldl (fun m r => r.foldl (fun m v => max m v.abs) m) 0
  for c in [0:n] do
    let mut piv := c
    for r in [c+1:n] do
      if (M[r]!)[c]!.abs > (M[piv]!)[c]!.abs then piv := r
    if !((M[piv]!)[c]!.abs > 1e-13 * scale) then return none
    let tmp := M[c]!
    M := (M.set! c M[piv]!).set! piv tmp
    for r in [0:n] do
      if r != c then
        let f := (M[r]!)[c]! / (M[c]!)[c]!
        M := M.set! r ((M[r]!).mapIdx fun j v => v - f * (M[c]!)[j]!)
  return some ((List.range n).toArray.map fun i => (M[i]!)[n]! / (M[i]!)[i]!)

/-- Is the symmetric matrix positive definite (Cholesky, floating point)? -/
def cholPD (A : Array (Array Float)) : Bool := Id.run do
  let n := A.size
  let mut L : Array (Array Float) := Array.replicate n (Array.replicate n 0)
  for i in [0:n] do
    for j in [0:i+1] do
      let mut sum := (A[i]!)[j]!
      for k in [0:j] do sum := sum - (L[i]!)[k]! * (L[j]!)[k]!
      if i == j then
        if !(sum > 0) then return false
        L := L.set! i ((L[i]!).set! j sum.sqrt)
      else
        L := L.set! i ((L[i]!).set! j (sum / (L[j]!)[j]!))
  return true

/-- Newton's method for `∇e = 0` from `x0`, kept in the box `[lo, hi]`. -/
def newtonCrit (ds : Array IExpr) (hs : Array (Array IExpr)) (lo hi x0 : Array Float) :
    Option (Array Float) := Id.run do
  let n := x0.size
  let mut x := x0
  for _ in [0:60] do
    let gr := ds.map (valAt · x)
    let H := hs.map (·.map (valAt · x))
    let some d := solveLin H (gr.map (- ·)) | return none
    if d.any (fun v => v.isNaN || v.isInf) then return none
    let x' := (List.range n).toArray.map fun i => max lo[i]! (min hi[i]! (x[i]! + d[i]!))
    let step : Float := (List.range n).foldl (fun m i => max m (x'[i]! - x[i]!).abs) 0
    let size : Float := x'.foldl (fun m v => max m v.abs) 1
    x := x'
    if step ≤ 1e-15 * size then return some x
  return none

/-- A rational with small denominator (`≤ maxDen`) within `tol` of `x`, from the continued
fraction of `x`. -/
def snapRat (x : Float) (tol : Float) (maxDen : Nat := 1000) : Option ℚ := Id.run do
  let some r := floatRat? x | return none
  let mut y := r
  let mut h0 : ℤ := 1; let mut k0 : ℤ := 0     -- convergent h/k: previous
  let mut h1 : ℤ := 0; let mut k1 : ℤ := 1     -- and the one before
  for _ in [0:40] do
    let a := y.floor
    let h := a * h0 + h1
    let k := a * k0 + k1
    if k.natAbs > maxDen then return none
    let q : ℚ := (h : ℚ) / (k : ℚ)
    if (qToF q - x).abs ≤ tol then return some q
    h1 := h0; k1 := k0; h0 := h; k0 := k
    let fr := y - (a : ℚ)
    if fr == 0 then return none
    y := 1 / fr
  return none

/-- Candidate touching points of `e` against the bound `c` on `env` (variables in reifier
order): nondegenerate local minima (maxima for an upper bound) found by multistart Newton
whose value is within a small margin of `c`. A point is snapped to a nearby rational with
small denominator when the gradient vanishes there exactly (`evalQ`), else kept as the
float point (a dyadic rational). -/
def autoTouchPts (e : IExpr) (c : ℚ) (upper : Bool) (env : List KI) : List (List ℚ) := Id.run do
  let n := env.length
  if n == 0 || n > 6 then return []
  let lo := env.toArray.map (toFl ·.lo)
  let hi := env.toArray.map (toFl ·.hi)
  if (List.range n).any (fun i => !(lo[i]! < hi[i]!) || lo[i]!.isInf || hi[i]!.isInf) then
    return []
  let ds := (List.range n).toArray.map e.deriv
  let hs := (List.range n).toArray.map fun k => (List.range n).toArray.map fun j => hessE e k j
  let m := match n with | 1 => 9 | 2 => 6 | 3 => 4 | _ => 2
  -- grid of starting points (cell centres)
  let mut starts : Array (Array Float) := #[#[]]
  for i in [0:n] do
    let mut nxt := #[]
    for st in starts do
      for j in [0:m] do
        nxt := nxt.push (st.push (lo[i]! + (hi[i]! - lo[i]!) * (j.toFloat + 0.5) / m.toFloat))
    starts := nxt
  let cF := qToF c
  let spread : Float := starts.foldl (fun s x => max s (valAt e x - cF).abs) 0
  let tau : Float := 1e-4 * (1 + cF.abs + spread)
  let mut found : Array (Array Float) := #[]
  for x0 in starts do
    let some x := newtonCrit ds hs lo hi x0 | continue
    if (List.range n).any (fun i => x[i]! == lo[i]! || x[i]! == hi[i]!) then continue
    let H := hs.map (·.map (valAt · x))
    let H := if upper then H.map (·.map (- ·)) else H
    unless cholPD H do continue
    let v := valAt e x
    let margin := if upper then cF - v else v - cF
    unless margin ≤ tau do continue
    let close (y : Array Float) := (List.range n).all fun i =>
      (x[i]! - y[i]!).abs ≤ 1e-9 * (1 + x[i]!.abs)
    unless found.any close do found := found.push x
  let mut out : List (List ℚ) := []
  for x in found do
    let fl := x.toList.filterMap floatRat?
    unless fl.length == n do continue
    let snapped := x.toList.filterMap fun v => snapRat v (1e-9 * (1 + v.abs))
    let exact := snapped.length == n &&
      (List.range n).all fun k => evalQ snapped (e.deriv k) == some 0 ||
        zeroAt (evalK (Interval64.KF.ptK snapped) (e.deriv k))
    out := out ++ [if exact then snapped else fl]
  return out

/-- Prove the main goal (`f ≤ c`, `c ≤ f`, `<`, `>`) with touch leaves at `pts` (variables in
the order of `vars`). -/
def proveTouch (cfg : Cfg) (strict upper : Bool) (c : ℚ) (vars : Array Expr) (e : IExpr)
    (bs : Array (ℚ × ℚ)) (pts : List (List ℚ)) : TacticM Unit := do
  let n := vars.size
  for (lo, hi) in bs do
    unless lo < hi do
      throwError "interval: (touch := _) needs every variable to range over an interval of \
        positive width (got [{fmtRat lo}, {fmtRat hi}])"
  let pts := pts.eraseDups
  let env := boxes bs.toList
  let cK := KI.ofRat c
  let g := match strict, upper with
    | false, true => gLe cK.lo | true, true => gLt cK.lo
    | false, false => gGe cK.hi | true, false => gGt cK.hi
  -- float coordinates (approximate for non-dyadic points) and the separation of the points
  let mut tps : Array (List ℚ × List Float) := #[]
  for p in pts do
    unless p.length == n do
      throwError "interval: touching point {p.map fmtRat} has {p.length} coordinate(s), but the \
        goal has {n} variable(s) {vars}"
    let pf := p.map qToF
    unless (p.zip bs.toList).all (fun (q, lo, hi) => lo ≤ q && q ≤ hi) do
      throwError "interval: touching point {p.map fmtRat} is outside the box"
    tps := tps.push (p, pf)
  let widths := env.map fun X => toFl X.hi - toFl X.lo
  let mut δ0 := pow2Below ((widths.foldl min 1e300) / 4)
  for a in tps do
    for b in tps do
      if a.1 != b.1 then
        let d := (a.2.zip b.2).foldl (fun m (x, y) => max m (x - y).abs) 0
        δ0 := min δ0 (pow2Below (d / 4))
  -- polynomial objectives: also try the Horner form and keep the smaller certificate
  let cands := [e] ++ (match hornerOf? e n with | some h => [h] | none => [])
  let mut best : Option (IExpr × TCert) := none
  let mut lastErr : MessageData := m!""
  for e' in cands do
    let t0 ← IO.monoMsNow
    let r : Except MessageData (TCert × List TPt) := do
      let mut tpts : List TPt := []
      for (p, pf) in tps do
        match pickDelta e' g upper env p pf δ0 with
        | .ok δ => tpts := tpts ++ [⟨p, pf, δ⟩]
        | .error s => throw m!"touching point {p.map fmtRat}: no touch box found ({s}); the \
            Hessian must be positive definite at the point (negative definite for an upper \
            bound){if strict then m!", and a strict bound needs f(p) strictly inside it" else m!""}"
      match buildT cfg e' g upper n tpts env with
      | .ok c => pure (c, tpts)
      | .error s => throw m!"{s}"
    match r with
    | .ok (c, tpts) =>
      let (nl, nt) := tStats c
      trace[interval] "touch search ({if e' == e then "expression" else "Horner form"}): \
        {nl} ordinary boxes, {nt} touch boxes (half-widths {tpts.map (·.δ)}), \
        {(← IO.monoMsNow) - t0} ms"
      match best with
      | some (_, b) => if tLeaves c < tLeaves b then best := some (e', c)
      | none => best := some (e', c)
    | .error msg => lastErr := msg
  let some (e, cert) := best | throwError "interval: {lastErr}"
  withCurrHeartbeats do
    if tLeaves cert > cfg.maxBoxes then
      throwError "interval: certificate needs {tLeaves cert} boxes > maxBoxes {cfg.maxBoxes}"
    let (nl, nt) := tStats cert
    trace[interval] "touch: {n} variable(s), {nl} ordinary boxes, {nt} touch boxes"
    let eE := iexprToExpr e
    let bsE := toExpr bs.toList
    let cE := toExpr c
    let xsE ← mkListLit (mkConst ``Real) vars.toList
    let kc := mkApp (mkConst (if upper then ``KI.lo else ``KI.hi)) (mkApp (mkConst ``KI.ofRat) cE)
    let gE := mkApp (mkConst (match strict, upper with
      | false, true => ``gLe | true, true => ``gLt
      | false, false => ``gGe | true, false => ``gGt)) kc
    let envE := mkApp (mkConst ``boxes) bsE
    let saved ← getGoals
    let hxsM ← mkFreshExprMVar (mkApp2 (mkConst ``InBoxes) xsE bsE)
    let hM ← proveCheckT cfg.chunk eE gE (toExpr upper) cert envE
    setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
    let pf := mkAppN (← mkC (match strict, upper with
      | false, true => ``RealFP.proveT_le | true, true => ``RealFP.proveT_lt
      | false, false => ``RealFP.proveT_ge | true, false => ``RealFP.proveT_gt))
      #[eE, bsE, cE, tcertToExpr cert, hM, xsE, hxsM]
    closeWith strict pf
where
  proveCheckT (chunk : Nat) (eE gE upperE : Expr) (cert : TCert) (envE : Expr) :
      TacticM Expr := do
    match cert with
    | .split i m l r =>
      if tLeaves cert > chunk then
        let lem := mkAppN (← mkC ``RealFP.checkT_split_of)
          #[eE, gE, upperE, toExpr i, toExpr m, tcertToExpr l, tcertToExpr r, envE]
        let ty ← inferType lem
        let .forallE _ _ b1 _ := ty | throwError "interval: internal (split lemma)"
        let .forallE _ hlT b2 _ := b1 | throwError "interval: internal (split lemma)"
        let .forallE _ hrT _ _ := b2 | throwError "interval: internal (split lemma)"
        let hm ← mkEqRefl (mkConst ``Bool.true)
        let getEnv (t : Expr) : MetaM Expr := do
          let some (_, lhs, _) := t.eq? | throwError "interval: internal (env)"
          return lhs.appArg!
        let hl ← proveCheckT chunk eE gE upperE l (← getEnv hlT)
        let hr ← proveCheckT chunk eE gE upperE r (← getEnv hrT)
        return mkAppN lem #[hm, hl, hr]
      else leafChunk eE gE upperE cert envE
    | .m mc =>
      let t0 ← IO.monoMsNow
      let h ← proveCheckM chunk eE gE upperE mc envE
      trace[interval] "touch check (ordinary part, {mLeaves mc} leaves): {(← IO.monoMsNow) - t0} ms"
      return mkAppN (← mkC ``RealFP.checkT_m_of) #[eE, gE, upperE, mcertToExpr mc, envE, h]
    | .touch _ | .tan _ | .sos _ _ => leafChunk eE gE upperE cert envE
  leafChunk (eE gE upperE : Expr) (cert : TCert) (envE : Expr) : TacticM Expr := do
    let chk := mkApp5 (← mkC ``checkT) eE gE upperE (tcertToExpr cert) envE
    let hM ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
    let saved ← getGoals
    setGoals [hM.mvarId!]
    let t0 ← IO.monoMsNow
    RealFP.closeCheck
    trace[interval] "touch check ({tLeaves cert} leaves): {(← IO.monoMsNow) - t0} ms"
    setGoals saved
    instantiateMVars hM

/-! ### Hybrid interval grid + local Putinar SOS leaves (`touch := sos` / `realfp_hybrid`) -/

/-- Try to discharge a subbox `env` with a local Putinar SOS certificate via `RealFPSOSSolve`.
If `globalCert?` is present (pure unconstrained SOS already found at the root), reuses it
immediately in O(1). Otherwise tries compact linear Putinar (`maxProd := 1`) first; when
`escalate` is true, also tries `maxProd := 2` and full solver escalation. Pre-checks `sosOK`
natively so only valid certificates are emitted. -/
def tryLocalSOS (e : IExpr) (pTarget : RealFP.SOS.Poly) (g : KI → Bool) (upper : Bool)
    (c : ℚ) (n : Nat) (env : List KI) (globalCert? : Option RealFP.SOS.Cert)
    (escalate : Bool) : Option TCert := do
  let checkCert := fun (cert : RealFP.SOS.Cert) =>
    if sosOK e g upper c cert env then some (.sos c cert) else none
  if let some gc := globalCert? then
    if let some r := checkCert gc then return r
  let gs ← boxPolys? env
  -- Linear Putinar on the subbox bounds (compact, well-conditioned, small denominators)
  match RealFP.SOS.Solve.solveSOS pTarget gs n false
      { maxProd := 1, escalate := false, maxIter := 80 } with
  | .exact cert _ _ =>
    if let some r := checkCert cert then return r
  | _ => pure ()
  if escalate then
    match RealFP.SOS.Solve.solveSOS pTarget gs n false
        { maxProd := 2, escalate := false, maxIter := 100 } with
    | .exact cert _ _ =>
      if let some r := checkCert cert then return r
    | _ => pure ()
  none

/-- Hybrid bisection search: clears subboxes away from zeros with fast interval leaves (`MCert`)
and closes remaining near-zero subboxes with local Putinar SOS leaves (`TCert.sos`). -/
partial def buildHybridSOS (cfg : Cfg) (e : IExpr) (pTarget : RealFP.SOS.Poly)
    (ds : Array IExpr) (g : KI → Bool) (upper : Bool) (c : ℚ) (n : Nat)
    (globalCert? : Option RealFP.SOS.Cert)
    (minSosDepth maxDepth maxSosCalls : Nat) :
    Nat → List KI → StateM (Nat × Nat) (Except String TCert)
  | depth, env => do
    let (leaves, sosCalls) ← get
    if leaves ≥ cfg.maxBoxes then
      return .error s!"exceeded maxBoxes ({cfg.maxBoxes})"
    -- Fast interval check: natural enclosure or centered form
    if g (evalF env e) then
      modify fun (l, sc) => (l + 1, sc)
      return .ok (.m (.enc .nat))
    if domOK env e then
      let k := cenCert env
      if g (encKd e ds k env) then
        modify fun (l, sc) => (l + 1, sc)
        return .ok (.m (.enc k))
    -- Clear strictly positive/negative subboxes (with dependency cancellation) using interval
    -- bisection BEFORE invoking SOS, so SOS only runs on subboxes actually near a zero.
    let (mcFast?, _) := (searchM 64 e ds g upper 6 env).run 0
    if let some mc := mcFast? then
      modify fun (l, sc) => (l + mLeaves mc, sc)
      return .ok (.m mc)
    -- At or past minSosDepth, try fast local Putinar SOS on this subbox
    if depth ≥ minSosDepth then
      if globalCert?.isNone && sosCalls ≥ maxSosCalls then
        return .error s!"exceeded local SOS failure budget ({maxSosCalls})"
      if let some sc := tryLocalSOS e pTarget g upper c n env globalCert? false then
        modify fun (l, s) => (l + 1, s)
        return .ok sc
      if globalCert?.isNone then modify fun (l, sc) => (l, sc + 1)
    -- Otherwise bisect if depth allows
    if depth < maxDepth then
      if let some (i, m) := pickSplitLook e ds g env then
        let X := env.getD i zeroK
        match ← buildHybridSOS cfg e pTarget ds g upper c n globalCert? minSosDepth maxDepth
            maxSosCalls (depth + 1) (env.set i ⟨X.lo, m⟩) with
        | .error err => return .error err
        | .ok l =>
          match ← buildHybridSOS cfg e pTarget ds g upper c n globalCert? minSosDepth maxDepth
              maxSosCalls (depth + 1) (env.set i ⟨m, X.hi⟩) with
          | .error err => return .error err
          | .ok r => return .ok (.split i m l r)
    -- At maxDepth (or unsplittable box): try escalated local SOS, then full interval search
    let (_, sosCalls2) ← get
    if globalCert?.isNone && sosCalls2 ≥ maxSosCalls then
      return .error s!"exceeded local SOS failure budget ({maxSosCalls})"
    if let some sc := tryLocalSOS e pTarget g upper c n env globalCert? true then
      modify fun (l, s) => (l + 1, s)
      return .ok sc
    if globalCert?.isNone then modify fun (l, sc) => (l, sc + 1)
    if let some mc := plainCert cfg e g upper n env then
      modify fun (l, s) => (l + mLeaves mc, s)
      return .ok (.m mc)
    return .error s!"local SOS and interval search failed on subbox {boxStr env}"

/-- Prove a polynomial bound on `bs` using the hybrid interval-grid + local-SOS certificate
(`TCert` with `.m` and `.sos` leaves), checked in the kernel via `checkT`. -/
def proveHybridSOS (cfg : Cfg) (strict upper : Bool) (c : ℚ) (vars : Array Expr)
    (e : IExpr) (bs : Array (ℚ × ℚ)) : TacticM Unit := do
  -- If c is non-dyadic (so g (KI.ofRat c) = false) on a non-strict bound, shift to bound 0
  let g0 : KI → Bool := match strict, upper with
    | false, true => gLe (KI.ofRat c).lo | true, true => gLt (KI.ofRat c).lo
    | false, false => gGe (KI.ofRat c).hi | true, false => gGt (KI.ofRat c).hi
  let (e, c, g) ← do
    if g0 (KI.ofRat c) then
      pure (e, c, g0)
    else if !strict then
      let goal ← getMainGoal
      if upper then
        let gs ← goal.apply (mkConst ``le_of_sub)
        replaceMainGoal gs
        pure (.sub e (.rat c), (0 : ℚ), gLe (KI.ofRat 0).lo)
      else
        let gs ← goal.apply (mkConst ``ge_of_sub)
        replaceMainGoal gs
        pure (.sub e (.rat c), (0 : ℚ), gGe (KI.ofRat 0).hi)
    else
      throwError "interval (touch := sos): strict bound with non-dyadic constant {fmtRat c} \
        is not supported by SOS leaves"
  let some p := e.toPoly?
    | throwError "interval (touch := sos): expression is not a polynomial"
  let pTarget := if upper then RealFP.SOS.Poly.sub (RealFP.SOS.Poly.const c) p
                 else RealFP.SOS.Poly.sub p (RealFP.SOS.Poly.const c)
  let n := vars.size
  let env := boxes bs.toList
  let ds := partials e n
  let maxDepth := min cfg.depth (2 * n + 4)
  let minSosDepth := min (if n ≤ 1 then 2 else if n == 2 then 3 else 2) maxDepth
  let t0 ← IO.monoMsNow
  -- Check once at the root whether pTarget is already globally SOS (reused on near-zero leaves)
  let globalCert? : Option RealFP.SOS.Cert :=
    match RealFP.SOS.Solve.solveSOS pTarget [] n false
        { maxProd := 1, escalate := false, maxIter := 50 } with
    | .exact cert _ _ => if sosOK e g upper c cert env then some cert else none
    | _ => none
  let (res, _) :=
    (buildHybridSOS cfg e pTarget ds g upper c n globalCert? minSosDepth maxDepth 16 0 env).run (0, 0)
  let cert ← match res with
    | .ok cert => pure cert
    | .error err =>
      -- Fallback: try Putinar SOS on the root box (e.g. when the polynomial uses the outer box
      -- constraints directly)
      match tryLocalSOS e pTarget g upper c n env globalCert? true with
      | some sc => pure sc
      | none =>
        match boxPolys? env with
        | some gs =>
          match RealFP.SOS.Solve.solveSOS pTarget gs n false
              { maxProd := 2, escalate := true, maxIter := 120 } with
          | .exact cert _ _ =>
            if sosOK e g upper c cert env then pure (.sos c cert)
            else throwError "interval (touch := sos): {err}"
          | _ => throwError "interval (touch := sos): {err}"
        | none => throwError "interval (touch := sos): {err}"
  let (nInt, _, nSos) := tStats3 cert
  trace[interval] "hybrid SOS search: {n} variable(s), {nInt} interval leaf/leaves, \
    {nSos} local SOS leaf/leaves ({(← IO.monoMsNow) - t0} ms)"
  withCurrHeartbeats do
    if tLeaves cert > cfg.maxBoxes then
      throwError "interval (touch := sos): certificate needs {tLeaves cert} boxes > maxBoxes \
        {cfg.maxBoxes}"
    let eE := iexprToExpr e
    let bsE := toExpr bs.toList
    let cE := toExpr c
    let xsE ← mkListLit (mkConst ``Real) vars.toList
    let kc := mkApp (mkConst (if upper then ``KI.lo else ``KI.hi))
      (mkApp (mkConst ``KI.ofRat) cE)
    let gE := mkApp (mkConst (match strict, upper with
      | false, true => ``gLe | true, true => ``gLt
      | false, false => ``gGe | true, false => ``gGt)) kc
    let envE := mkApp (mkConst ``boxes) bsE
    let saved ← getGoals
    let hxsM ← mkFreshExprMVar (mkApp2 (mkConst ``InBoxes) xsE bsE)
    let hM ← proveCheckTHybrid cfg.chunk eE gE (toExpr upper) cert envE
    setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
    let pf := mkAppN (← mkC (match strict, upper with
      | false, true => ``RealFP.proveT_le | true, true => ``RealFP.proveT_lt
      | false, false => ``RealFP.proveT_ge | true, false => ``RealFP.proveT_gt))
      #[eE, bsE, cE, tcertToExpr cert, hM, xsE, hxsM]
    closeWith strict pf
where
  proveCheckTHybrid (chunk : Nat) (eE gE upperE : Expr) (cert : TCert) (envE : Expr) :
      TacticM Expr := do
    match cert with
    | .split i m l r =>
      let (_, _, nSos) := tStats3 cert
      if tLeaves cert > chunk || nSos > 1 then
        let lem := mkAppN (← mkC ``RealFP.checkT_split_of)
          #[eE, gE, upperE, toExpr i, toExpr m, tcertToExpr l, tcertToExpr r, envE]
        let ty ← inferType lem
        let .forallE _ _ b1 _ := ty | throwError "interval: internal (split lemma)"
        let .forallE _ hlT b2 _ := b1 | throwError "interval: internal (split lemma)"
        let .forallE _ hrT _ _ := b2 | throwError "interval: internal (split lemma)"
        let hm ← mkEqRefl (mkConst ``Bool.true)
        let getEnv (t : Expr) : MetaM Expr := do
          let some (_, lhs, _) := t.eq? | throwError "interval: internal (env)"
          return lhs.appArg!
        let hl ← proveCheckTHybrid chunk eE gE upperE l (← getEnv hlT)
        let hr ← proveCheckTHybrid chunk eE gE upperE r (← getEnv hrT)
        return mkAppN lem #[hm, hl, hr]
      else leafChunkH eE gE upperE cert envE
    | .m mc =>
      let h ← proveCheckM chunk eE gE upperE mc envE
      return mkAppN (← mkC ``RealFP.checkT_m_of) #[eE, gE, upperE, mcertToExpr mc, envE, h]
    | .touch _ | .tan _ | .sos _ _ => leafChunkH eE gE upperE cert envE
  leafChunkH (eE gE upperE : Expr) (cert : TCert) (envE : Expr) : TacticM Expr := do
    let chk := mkApp5 (← mkC ``checkT) eE gE upperE (tcertToExpr cert) envE
    let hM ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
    let saved ← getGoals
    setGoals [hM.mvarId!]
    let t0 ← IO.monoMsNow
    RealFP.closeCheck
    trace[interval] "hybrid SOS check ({tLeaves cert} leaves): {(← IO.monoMsNow) - t0} ms"
    setGoals saved
    instantiateMVars hM

/-- Prove `lhs ≤ rhs` (`strict = false`) or `lhs < rhs` on the main goal. -/
def proveCmp (cfg : Cfg) (strict : Bool) (lhs rhs : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  -- orient: f ≤ c (upper) or c ≤ f (lower), else move everything left
  let (f, c, upper) ← do
    if let some c ← ratOf? rhs then pure (lhs, c, true)
    else if let some c ← ratOf? lhs then pure (rhs, c, false)
    else
      let lem := if strict then ``lt_of_sub else ``le_of_sub
      let gs ← goal.apply (mkConst lem)
      replaceMainGoal gs
      pure (← mkAppM ``HSub.hSub #[lhs, rhs], (0 : ℚ), true)
  let goal ← getMainGoal
  goal.withContext do
  let vars ← collectVars f
  let e ← reify vars f
  let bs ← vars.mapM (fun v => (findBounds v : MetaM (ℚ × ℚ)))
  if !cfg.touch.isEmpty then
    if cfg.precision == 128 then
      throwError "interval: (touch := _) is implemented at precision 64 only"
    -- coordinates are given in binder (local context) order
    let lctx ← getLCtx
    let idx (v : Expr) : Nat := match v with
      | .fvar id => ((lctx.find? id).map (·.index)).getD 0
      | _ => 0
    let sorted := vars.qsort (fun a b => idx a < idx b)
    for p in cfg.touch do
      unless p.length == vars.size do
        throwError "interval: touching point {p.map fmtRat} has {p.length} coordinate(s); the goal \
          has {vars.size} variable(s), in order {sorted}"
    let pts := cfg.touch.map fun p => vars.toList.map fun v =>
      p.getD ((sorted.findIdx? (· == v)).getD 0) 0
    return ← proveTouch cfg strict upper c vars e bs pts
  if cfg.touchSos then
    if cfg.precision == 128 then
      throwError "interval: (touch := sos) is implemented at precision 64 only"
    return ← proveHybridSOS cfg strict upper c vars e bs
  let mut autoNote : MessageData := m!""
  if cfg.touchAuto then
    if cfg.precision == 128 then
      throwError "interval: (touch := auto) is implemented at precision 64 only"
    let t0 ← IO.monoMsNow
    let pts := autoTouchPts e c upper (boxes bs.toList)
    trace[interval] "touch := auto: {pts.length} candidate point(s) {pts.map (·.map fmtRat)} \
      ({(← IO.monoMsNow) - t0} ms)"
    if pts.isEmpty then
      autoNote := m!"\n(touch := auto) found no nondegenerate local extremum within a small \
        margin of the bound"
    else
      let s ← saveState
      try
        return ← proveTouch cfg strict upper c vars e bs pts
      catch ex =>
        trace[interval] "touch := auto: {ex.toMessageData}; trying fallback"
        s.restore
        autoNote := m!"\n(touch := auto) at {pts.map (·.map fmtRat)}: {ex.toMessageData}\n\
          (if the bound is attained exactly at an irrational point, interval arithmetic cannot \
          prove it: rewrite the goal so the touching point is rational, or give it symbolically)"
    -- Automatic fallback to hybrid interval + local Putinar SOS for polynomial goals
    if e.toPoly?.isSome then
      let s ← saveState
      try
        return ← proveHybridSOS cfg strict upper c vars e bs
      catch ex =>
        trace[interval] "touch := auto (hybrid SOS fallback): {ex.toMessageData}; trying ordinary search"
        s.restore
  if cfg.precision == 128 then return ← proveCmp128 cfg strict upper c vars e bs
  let env := boxes bs.toList
  let cK := KI.ofRat c
  let (g, gName, pName) :=
    match strict, upper with
    | false, true => (gLe cK.lo, ``gLe, ``proveD_le)
    | true, true => (gLt cK.lo, ``gLt, ``proveD_lt)
    | false, false => (gGe cK.hi, ``gGe, ``proveD_ge)
    | true, false => (gGt cK.hi, ``gGt, ``proveD_gt)
  let (cert?, evals) := findCertDM cfg e g upper vars.size env
  let some (e, cert) := cert? | do
    -- explain with a branch-and-bound estimate of the extremum
    let r := bnbMin e upper env 20000 1e-9
    let (lo, hi, word) := if upper then (-r.upper, -r.lower, "maximum") else (r.lower, r.upper, "minimum")
    let pt := MessageData.joinSep ((vars.toList.zip r.arg).map fun (v, x) =>
      m!"{v} ≈ {fmtFloat x}") ", "
    let cF := qToF c
    let false? := if upper then (if strict then lo ≥ cF else lo > cF)
      else (if strict then hi ≤ cF else hi < cF)
    let expl := if false? then
        m!"the bound is false: the {word} is ≈ {fmtFloat (if upper then lo else hi)} at {pt} \
          (rigorous value at that point), beyond {fmtFloat cF}"
      else
        m!"the {word} on the box is in [{fmtFloat lo}, {fmtFloat hi}] (branch and bound, \
          attained near {pt}), so the bound {fmtFloat cF} has a margin of only \
          {fmtFloat (if upper then cF - hi else lo - cF)}; loosen it or raise (depth := _) / \
          (maxBoxes := _)"
    let margin := if upper then cF - hi else lo - cF
    let hint : MessageData :=
      if !false? && margin.abs ≤ 1e-12 * max 1 cF.abs then
        m!"; the margin is at the resolution of binary64, so `(precision := 128)` \
          (128-bit endpoints) may prove it"
      else m!""
    throwError "interval: no certificate within depth {cfg.depth} / {cfg.maxBoxes} boxes \
      ({evals} evaluations): {expl}{hint}{autoNote}"
  -- the (untrusted, native) search above does not count against `maxHeartbeats`
  withCurrHeartbeats do
    let leaves := match cert with | .inl c => dLeaves c | .inr c => mLeaves c
    if leaves > cfg.maxBoxes then
      throwError "interval: certificate needs {leaves} boxes > maxBoxes {cfg.maxBoxes}"
    let stMsg : MessageData := match cert with
      | .inl c =>
        let st := dStats c
        m!"{st.1} splits, {st.2.1} mono, {st.2.2} centred"
      | .inr c =>
        let st := mStats c
        m!"{st.1} splits, {st.2.1} mono, {st.2.2} multivariate centred"
    trace[interval] "{vars.size} variable(s), {leaves} boxes ({stMsg}), {evals} native evaluations"
    let eE := iexprToExpr e
    let bsE := toExpr bs.toList
    let cE := toExpr c
    let xsE ← mkListLit (mkConst ``Real) vars.toList
    let kc := mkApp (mkConst (if upper then ``KI.lo else ``KI.hi)) (mkApp (mkConst ``KI.ofRat) cE)
    let gE := mkApp (mkConst gName) kc
    let envE := mkApp (mkConst ``boxes) bsE
    let saved ← getGoals
    let hxsTy := mkApp2 (mkConst ``InBoxes) xsE bsE
    let hxsM ← mkFreshExprMVar hxsTy
    let pf ← match cert with
      | .inl dc => do
        let hM ← proveCheckD cfg.chunk eE gE (toExpr upper) dc envE
        setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
        pure (mkAppN (← mkC pName) #[eE, bsE, cE, dcertToExpr dc, hM, xsE, hxsM])
      | .inr mc => do
        let hM ← proveCheckM cfg.chunk eE gE (toExpr upper) mc envE
        setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
        let pM := match strict, upper with
          | false, true => ``proveM_le | true, true => ``proveM_lt
          | false, false => ``proveM_ge | true, false => ``proveM_gt
        pure (mkAppN (← mkC pM) #[eE, bsE, cE, mcertToExpr mc, hM, xsE, hxsM])
    let pfTy ← inferType pf
    -- close `lhs ≤ rhs` from `A ≤ B` via two equalities
    let goal ← getMainGoal
    let t ← whnfR (← instantiateMVars (← goal.getType))
    let some (_, A, B) := (if strict then pfTy.lt? else pfTy.le?) | throwError "interval: internal"
    let (_, a, b) ← match (if strict then t.lt? else t.le?) with
      | some x => pure x | none => throwError "interval: internal (goal shape)"
    let lem := if strict then ``close_lt else ``close_le
    let ha ← mkFreshExprMVar (← mkEq a A)
    let hb ← mkFreshExprMVar (← mkEq b B)
    goal.assign (mkAppN (mkConst lem) #[a, b, A, B, pf, ha, hb])
    for m in [ha, hb] do
      setGoals [m.mvarId!]
      denoteSimp
      unless (← getGoals).isEmpty do
        throwError "interval: could not match the goal with its reified form"
    setGoals saved.tail


/-- Prove `lhs ≠ rhs` (exclusion of zeros of `lhs - rhs` on the box) by bisection until every
box excludes `0`. -/
def proveNe (cfg : Cfg) (lhs rhs : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  let f ← goal.withContext do
    if let some q ← ratOf? rhs then
      if q == 0 then return lhs
    let gs ← goal.apply (mkConst ``ne_of_sub_ne)
    replaceMainGoal gs
    mkAppM ``HSub.hSub #[lhs, rhs]
  let goal ← getMainGoal
  goal.withContext do
  let vars ← collectVars f
  let e ← reify vars f
  let bs ← vars.mapM (fun v => (findBounds v : MetaM (ℚ × ℚ)))
  if cfg.precision == 128 then
    let env := Interval128.Dy.boxes bs.toList
    let (cert?, evals) := (Interval128.Dy.search e Interval128.Dy.nzQ cfg.depth
      (2 * cfg.maxBoxes) env).run 0
    let some cert := cert? |
      throwError "interval (precision := 128): could not show {f} ≠ 0: no bisection certificate \
        within depth {cfg.depth} / {cfg.maxBoxes} boxes ({evals} evaluations); enclosure on the \
        whole box: {(Interval128.Dy.evalQ env e).toString}"
    trace[interval] "≠ 0 at precision 128: {cert.leaves} boxes, {evals} native evaluations"
    let eE := iexprToExpr e
    let bsE := toExpr bs.toList
    let xsE ← mkListLit (mkConst ``Real) vars.toList
    let hM ← proveCheck128 cfg.chunk eE (mkConst ``Interval128.Dy.nzQ) cert
      (mkApp (mkConst ``Interval128.Dy.boxes) bsE)
    let saved ← getGoals
    let hxsM ← mkFreshExprMVar (mkApp2 (mkConst ``InBoxes) xsE bsE)
    setGoals [hxsM.mvarId!]
    inBoxesTac
    setGoals saved
    let pf := mkAppN (← mkC ``RealFP.I128Q.prove_neQ) #[eE, bsE, certQToExpr cert, hM, xsE, hxsM]
    let goal ← getMainGoal
    let ha ← mkFreshExprMVar (← mkEq f (mkApp2 (← mkC ``IExpr.denote) xsE eE))
    goal.assign (mkAppN (mkConst ``close_ne) #[f, mkApp2 (← mkC ``IExpr.denote) xsE eE, pf, ha])
    setGoals [ha.mvarId!]
    denoteSimp
    unless (← getGoals).isEmpty do
      throwError "interval: could not match the goal with its reified form"
    setGoals saved.tail
    return
  let env := boxes bs.toList
  let (cert?, evals) := (search e RealFP.Roots.gNe (2 * cfg.maxBoxes) cfg.depth env).run 0
  let some cert := cert? |
    throwError "interval: could not show {f} ≠ 0: no bisection certificate within depth \
      {cfg.depth} / {cfg.maxBoxes} boxes ({evals} evaluations). The expression may vanish on \
      the box (if it does, `root_exists` proves that); otherwise try larger (depth := _)"
  trace[interval] "≠ 0: {certLeaves cert} boxes, {evals} native evaluations"
  let eE := iexprToExpr e
  let bsE := toExpr bs.toList
  let certE := certToExpr cert
  let xsE ← mkListLit (mkConst ``Real) vars.toList
  let hM ← proveCheck cfg.chunk eE (mkConst ``RealFP.Roots.gNe) cert
    (mkApp (mkConst ``boxes) bsE)
  let saved ← getGoals
  let hxsM ← mkFreshExprMVar (mkApp2 (mkConst ``InBoxes) xsE bsE)
  setGoals [hxsM.mvarId!]
  inBoxesTac
  setGoals saved
  let pf := mkAppN (← mkC ``RealFP.Roots.prove_ne) #[eE, bsE, certE, hM, xsE, hxsM]
  let goal ← getMainGoal
  let ha ← mkFreshExprMVar (← mkEq f (mkApp2 (← mkC ``IExpr.denote) xsE eE))
  goal.assign (mkAppN (mkConst ``close_ne) #[f, mkApp2 (← mkC ``IExpr.denote) xsE eE, pf, ha])
  setGoals [ha.mvarId!]
  denoteSimp
  unless (← getGoals).isEmpty do
    throwError "interval: could not match the goal with its reified form"
  setGoals saved.tail

partial def intervalCore (cfg : Cfg) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let t ← instantiateMVars (← goal.getType)
  let t ← whnfR t
  match t.getAppFnArgs with
  | (``And, #[_, _]) =>
    let gs ← goal.apply (mkConst ``And.intro [])
    for g in gs do
      setGoals [g]; intervalCore cfg
    setGoals []
  | (``Membership.mem, #[_, _, _, s, x]) =>
    let s ← whnfR s
    match s.getAppFnArgs with
    | (``Set.Icc, #[_, _, a, b]) =>
      let _ := (a, b, x)
      evalTactic (← `(tactic| rw [Set.mem_Icc]))
      intervalCore cfg
    | _ => throwError "interval: unsupported set membership {t}"
  | (``Not, #[p]) =>
    let p ← whnfR (← instantiateMVars p)
    match p.getAppFnArgs with
    | (``Eq, #[ty, a, b]) =>
      unless ← isDefEq ty (mkConst ``Real) do throwError "interval: goal is not over ℝ"
      unless cfg.touch.isEmpty && !cfg.touchAuto && !cfg.touchSos do
        throwError "interval: (touch := _) applies to `≤` / `≥` goals, not `≠`"
      proveNe cfg a b
    | _ => throwError "interval: unsupported goal {t}"
  | (``LE.le, #[ty, _, a, b]) =>
    unless ← isDefEq ty (mkConst ``Real) do throwError "interval: goal is not over ℝ"
    proveCmp cfg false a b
  | (``LT.lt, #[ty, _, a, b]) =>
    unless ← isDefEq ty (mkConst ``Real) do throwError "interval: goal is not over ℝ"
    proveCmp cfg true a b
  | _ => throwError "interval: unsupported goal {t}; expected `f ≤ g`, `f < g`, `f ≠ g`, \
      `f ∈ Set.Icc a b` or a conjunction of these (over ℝ, variables bounded in context)"

/-- Option for `interval`, `realfp` and the related tactics, e.g. `(depth := 8)` or `(trust := native)`. -/
declare_syntax_cat intervalOpt
/-- Numeric tactic option: `(depth := n)`, `(maxBoxes := n)`, `(chunk := n)`, `(order := n)`, `(precision := 64|128)`. -/
syntax "(" ident " := " num ")" : intervalOpt
/-- Identifier tactic option: `(trust := kernel|native)`, `(deriv := false)`. -/
syntax "(" ident " := " ident ")" : intervalOpt
/-- Touching points `(touch := [p₁, p₂, …])`: points where the bound is attained (`f(p) = c`,
`∇f(p) = 0`, Hessian definite), one coordinate per variable in binder order, e.g.
`(touch := [1])` or `(touch := [(1, 1), (-1, 1)])`. Each point gets a small box proved by
second-order Taylor expansion (`RealFPMathlib/Touch.lean`); the rest is searched as usual.
Coordinates may be any rationals. `(touch := auto)` (parsed as an identifier option) locates
the points numerically. -/
syntax (name := touchOpt) "(" &"touch" " := " "[" term,* "]" ")" : intervalOpt

/-- Coordinates of a touching point `(a, b, …)`, `(a)` or `a`. -/
def touchCoords (t : Syntax) : Array Syntax :=
  if t.getKind == ``Lean.Parser.Term.tuple then #[t[1][0]] ++ t[1][2].getSepArgs
  else if t.getKind == ``Lean.Parser.Term.paren then #[t[1]]
  else #[t]

/-- Rational coordinates of the points in a `(touch := [...])` option. -/
def parseTouch (o : Syntax) : TacticM (List (List ℚ)) := withMainContext do
  let mut out : List (List ℚ) := []
  for t in o[4].getSepArgs do
    let mut pt : List ℚ := []
    for c in touchCoords t do
      let x ← elabTerm c (some (mkConst ``Real))
      let some q ← ratOf? (← instantiateMVars x) |
        throwErrorAt c "interval: touching point coordinate {c} is not a rational numeral"
      pt := pt ++ [q]
    out := out ++ [pt]
  if out.isEmpty then
    throwErrorAt o "interval: (touch := []) lists no points; omit the option instead"
  return out
/-- `interval` with options in any order: `(depth := n)`, `(maxBoxes := n)`, `(chunk := n)`,
    `(deriv := false)`, `(order := n)`, `(trust := kernel|native)`, `(precision := 64|128)`,
    `(touch := [p₁, …])`, `(touch := auto)`. -/
syntax (name := intervalTac) "interval" (ppSpace intervalOpt)* : tactic

def evalIntervalWith (initCfg : Cfg) (opts : Array Syntax) : TacticM Unit := do
  let mut cfg : Cfg := initCfg
  let mut trust : Name := `inherit
  for o in opts do
    if o.getKind == ``touchOpt then
      cfg := { cfg with touch := ← parseTouch o }
      continue
    let k := o[1].getId
    let v := o[3]
    let n := v.isNatLit?
    if k == `depth then cfg := { cfg with depth := n.getD cfg.depth }
    else if k == `maxBoxes then cfg := { cfg with maxBoxes := n.getD cfg.maxBoxes }
    else if k == `chunk then cfg := { cfg with chunk := n.getD cfg.chunk }
    else if k == `order then cfg := { cfg with order := n.getD cfg.order }
    else if k == `deriv then cfg := { cfg with deriv := v.getId != `false }
    else if k == `trust then trust := v.getId
    else if k == `touch then
      if v.getId == `auto then
        cfg := { cfg with touchAuto := true }
      else if v.getId == `sos then
        cfg := { cfg with touchSos := true }
      else
        throwErrorAt o "interval: (touch := _) takes `auto`, `sos`, or a list of points `[p₁, …]`"
    else if k == `precision then
      match n with
      | some 64 => cfg := { cfg with precision := 64 }
      | some 128 => cfg := { cfg with precision := 128 }
      | _ => throwErrorAt o "interval: (precision := _) must be 64 (default, Interval64) or 128 \
          (128-bit dyadic endpoints)"
    else throwErrorAt o "interval: unknown option {k} (expected depth, maxBoxes, chunk, deriv, \
      order, trust, precision)"
  RealFP.requireNative
  RealFP.withTrust trust do
  -- keep the user's binder names (`x`, not `x✝`) so messages can refer to them
  liftMetaTactic fun g => do
    let (_, g) ← g.introNP (getIntrosSize (← instantiateMVars (← g.getType)))
    return [g]
  evalTactic (← `(tactic| try simp only [Set.mem_Icc, Set.mem_Ioo, Set.mem_Ico, Set.mem_Ioc,
    ge_iff_le, gt_iff_lt] at *))
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  withRegistered (intervalCore cfg)

@[tactic intervalTac] def evalInterval : Tactic := fun stx =>
  evalIntervalWith {} stx[1].getArgs

/-- `realfp_hybrid`: hybrid interval-grid + local Putinar SOS tactic (alias for
`interval (touch := sos)`). Accepts the same options as `interval`. -/
syntax (name := realfpHybridTac) "realfp_hybrid" (ppSpace intervalOpt)* : tactic

@[tactic realfpHybridTac] def evalRealfpHybrid : Tactic := fun stx =>
  evalIntervalWith { touchSos := true } stx[1].getArgs

end RealFP.IntervalTactic
