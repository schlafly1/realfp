/-
The `sum_bound` tactic and the `#realfp_sum` command: rigorous bounds on finite sums of reals.

```
example : (∑ i ∈ Finset.range 1000, 1 / ((i : ℝ) + 1)) ∈ Set.Icc (7.485 : ℝ) 7.486 := by sum_bound
example : ∑ i ∈ Finset.Icc 1 100, Real.exp (-(i : ℝ) / 10) ≤ 9.5 := by sum_bound
#realfp_sum ∑ i ∈ Finset.range 100000, 1 / ((i : ℝ) + 1)
```

* Goals `A ≤ B`, `A < B`, `A ≥ B`, `A > B`, `x ∈ Set.Icc a b`, conjunctions; `A`, `B` are
  arithmetic (`interval`'s operations) on closed constants and sums `∑ i ∈ S, f i`, with `S` one
  of `Finset.range N`, `Finset.Ico a b`, `Finset.Icc a b`, `Finset.Ioc a b`, `Finset.Ioo a b`
  (numeral bounds) and `f` built from `interval`'s operations (rational numerals, `+ - * / ⁻¹ ^n √
  |·| exp log sin cos atan sinh cosh tanh tan arcsin arccos π`, registered functions) applied to
  the index `(i : ℝ)`, `q ^ i` (`q` a rational numeral), `(i ! : ℝ)`. Casts of `ℕ`-expressions
  are pushed in first (`push_cast`).
* Each term is enclosed by the `interval` evaluator at the point `i`; the enclosures are added in a
  pairwise tree (`Interval64/Kernel/Sum.lean`). There is no certificate: the proof is one
  `decide +kernel` of the Boolean check, soundness `RealFP.FiniteSum.sum_le_K` etc.
  (standard axioms only). `(trust := native)` closes it with `native_decide` instead (the check
  runs in compiled code; for large `N`).
* Options: `(trust := kernel|native)`, `(block := b)` (leaf size of the tree, default 4).
-/
import RealFPMathlib.FiniteSum
import RealFPMathlib.IntervalTactic
import RealFPMathlib.Registry
import RealFPMathlib.Trust
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open Lean Meta Elab Tactic Elab.Command
open Interval64 Interval64.KF RealFP.IntervalTactic RealFP.FiniteSum

namespace RealFP.FiniteSumTactic

set_option linter.concreteInstances false

/-- Option block size: leaves of the pairwise tree. -/
structure SCfg where
  blk : Nat := 4

def satomToExpr : SAtom → Expr
  | .idx => mkConst ``SAtom.idx
  | .qpow j => mkApp (mkConst ``SAtom.qpow) (toExpr j)
  | .fact => mkConst ``SAtom.fact

def specToExpr (s : SumSpec) : MetaM Expr := do
  return mkAppN (mkConst ``SumSpec.mk)
    #[iexprToExpr s.e, ← mkListLit (mkConst ``Rat) (s.consts.map toExpr),
      ← mkListLit (mkConst ``SAtom) (s.atoms.map satomToExpr), toExpr s.lo, toExpr s.n, toExpr s.blk]

/-! ### Finding and reifying sums -/

/-- Does `e` contain a `Finset.sum`? -/
def hasSum (e : Expr) : Bool := (e.find? fun s => s.isAppOf ``Finset.sum).isSome

/-- The maximal `Finset.sum` subterms of `e` (over `ℕ`, valued in `ℝ`), in order of occurrence. -/
partial def findSums (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``Finset.sum, #[α, β, _, _, _]) =>
    unless (← isDefEq β (mkConst ``Real)) && (← isDefEq α (mkConst ``Nat)) do
      throwError "sum_bound: only sums of real numbers over a finite set of natural numbers are \
        supported: {e}"
    return if acc.contains e then acc else acc.push e
  | _ =>
    match e with
    | .app f a => findSums a (← findSums f acc)
    | .mdata _ b => findSums b acc
    | _ => return acc

/-- `(lo, n)`: the finite set of naturals is `Finset.Ico lo (lo + n)`. -/
def parseRange (S : Expr) : MetaM (Nat × Nat) := do
  let nat (e : Expr) : MetaM Nat := do
    let some k ← natOf? e | throwError "sum_bound: the bound {e} of the index range is not a numeral"
    return k
  match S.getAppFnArgs with
  | (``Finset.range, #[n]) => return (0, ← nat n)
  | (``Finset.Ico, #[_, _, _, a, b]) => let a ← nat a; let b ← nat b; return (a, b - a)
  | (``Finset.Icc, #[_, _, _, a, b]) => let a ← nat a; let b ← nat b; return (a, b + 1 - a)
  | (``Finset.Ioc, #[_, _, _, a, b]) => let a ← nat a; let b ← nat b; return (a + 1, b - a)
  | (``Finset.Ioo, #[_, _, _, a, b]) => let a ← nat a; let b ← nat b; return (a + 1, b - a - 1)
  | _ => throwError "sum_bound: unsupported index set {S}; expected `Finset.range N`, \
      `Finset.Ico a b`, `Finset.Icc a b`, `Finset.Ioc a b` or `Finset.Ioo a b` with numeral bounds"

/-- Is `e` an atom of the summand in the index `i`: `↑i`, `↑(i !)`, `q ^ i`? `qpow` carries the base here; `reifySum` replaces it by the index of the constant. -/
def atomOf? (i e : Expr) : MetaM (Option (SAtom × Option Rat)) := do
  match e.getAppFnArgs with
  | (``Nat.cast, #[ty, _, j]) =>
    unless ← isDefEq ty (mkConst ``Real) do return none
    if j == i then return some (.idx, none)
    match j.getAppFnArgs with
    | (``Nat.factorial, #[k]) => return if k == i then some (.fact, none) else none
    | _ => return none
  | (``HPow.hPow, #[_, nT, _, _, a, n]) =>
    if n == i && (← isDefEq nT (mkConst ``Nat)) then
      if let some q ← ratOf? a then return some (.qpow 0, some q)
    return none
  | _ => return none

partial def collectAtoms (i e : Expr) (acc : Array (Expr × SAtom × Option Rat)) :
    MetaM (Array (Expr × SAtom × Option Rat)) := do
  if let some a ← atomOf? i e then
    return if acc.any (·.1 == e) then acc else acc.push (e, a)
  match e with
  | .app f a => collectAtoms i a (← collectAtoms i f acc)
  | .mdata _ b => collectAtoms i b acc
  | _ => return acc

/-- Rebuild an expression, replacing variables by `fv` and rational constants by `fr`. -/
partial def mapLeaves (fv : Nat → IExpr) (fr : Rat → IExpr) : IExpr → IExpr
  | .var i => fv i
  | .rat q => fr q
  | .add a b => .add (mapLeaves fv fr a) (mapLeaves fv fr b)
  | .sub a b => .sub (mapLeaves fv fr a) (mapLeaves fv fr b)
  | .mul a b => .mul (mapLeaves fv fr a) (mapLeaves fv fr b)
  | .div a b => .div (mapLeaves fv fr a) (mapLeaves fv fr b)
  | .neg a => .neg (mapLeaves fv fr a)
  | .inv a => .inv (mapLeaves fv fr a)
  | .sqrt a => .sqrt (mapLeaves fv fr a)
  | .abs a => .abs (mapLeaves fv fr a)
  | .pow a n => .pow (mapLeaves fv fr a) n
  | .exp a => .exp (mapLeaves fv fr a)
  | .log a => .log (mapLeaves fv fr a)
  | .sin a => .sin (mapLeaves fv fr a)
  | .cos a => .cos (mapLeaves fv fr a)
  | .pi => .pi
  | .atan a => .atan (mapLeaves fv fr a)
  | .atan2 a b => .atan2 (mapLeaves fv fr a) (mapLeaves fv fr b)
  | .sinh a => .sinh (mapLeaves fv fr a)
  | .cosh a => .cosh (mapLeaves fv fr a)
  | .tanh a => .tanh (mapLeaves fv fr a)
  | .log2 a => .log2 (mapLeaves fv fr a)
  | .log10 a => .log10 (mapLeaves fv fr a)
  | .tan a => .tan (mapLeaves fv fr a)
  | .asin a => .asin (mapLeaves fv fr a)
  | .acos a => .acos (mapLeaves fv fr a)
  | .matan a => .matan (mapLeaves fv fr a)
  | .ext k d a => .ext k d (mapLeaves fv fr a)
  | .extN k ds args => .extN k ds (args.map (mapLeaves fv fr))

/-- The rational constants of `e`, in order of occurrence. -/
partial def ratsOf : IExpr → Array Rat → Array Rat
  | .rat q, acc => if acc.contains q then acc else acc.push q
  | .add a b, acc | .sub a b, acc | .mul a b, acc | .div a b, acc | .atan2 a b, acc =>
    ratsOf b (ratsOf a acc)
  | .neg a, acc | .inv a, acc | .sqrt a, acc | .abs a, acc | .pow a _, acc | .exp a, acc
  | .log a, acc | .sin a, acc | .cos a, acc | .atan a, acc | .sinh a, acc | .cosh a, acc
  | .tanh a, acc | .log2 a, acc | .log10 a, acc | .tan a, acc | .asin a, acc | .acos a, acc
  | .matan a, acc | .ext _ _ a, acc => ratsOf a acc
  | .extN _ _ args, acc => args.foldl (fun s a => ratsOf a s) acc
  | _, acc => acc

/-- The summand as an `IExpr` in its constants and atoms; `↑i` is always the first atom, and the
rational constants (also the bases of `q ^ i`) are hoisted into `SumSpec.consts` (enclosed once). -/
def reifySum (cfg : SCfg) (term : Expr) : MetaM SumSpec := do
  let (``Finset.sum, #[_, _, _, S, f]) := term.getAppFnArgs | throwError "sum_bound: not a sum {term}"
  let (lo, n) ← parseRange S
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    let body := (f.beta #[i]).headBeta
    let found ← collectAtoms i body #[]
    let idxE ← match found.find? (·.2.1 == .idx) with
      | some (e, _) => pure e
      | none => mkAppOptM ``Nat.cast #[mkConst ``Real, none, i]
    let others := found.filter (·.2.1 != .idx)
    let vars := #[idxE] ++ others.map (·.1)
    let e0 ← reify vars body
    let consts := others.foldl (fun acc (_, _, q) => match q with
      | some q => if acc.contains q then acc else acc.push q
      | none => acc) (ratsOf e0 #[])
    let m := consts.size
    let ix (q : Rat) : Nat := (consts.findIdx? (· == q)).getD 0
    let e := mapLeaves (fun j => .var (j + m)) (fun q => .var (ix q)) e0
    let atoms := SAtom.idx :: others.toList.map fun (_, a, q) =>
      match a, q with
      | .qpow _, some q => .qpow (ix q)
      | a, _ => a
    return { e, consts := consts.toList, atoms, lo, n, blk := cfg.blk }

/-- Reify expressions built from the sums `terms` (variable `j` = sum `j`): the sums are replaced by
fresh local variables first, so that `norm_num` (inside `reify`) cannot evaluate them. -/
def reifyOuter (terms : Array Expr) (es : Array Expr) : MetaM (Array IExpr) :=
  withLocalDeclsD (terms.map fun _ => (`s, fun _ => pure (mkConst ``Real))) fun fvs => do
    let es' := es.map fun e => e.replace fun x =>
      match terms.findIdx? (· == x) with
      | some j => some fvs[j]!
      | none => none
    let mut out := #[]
    for e in es' do out := out.push (← reify fvs e)
    return out

/-! ### Proofs -/

def runTac (ty : Expr) (tac : TacticM Unit) : TacticM Expr := do
  let m ← mkFreshExprMVar ty
  let saved ← getGoals
  setGoals [m.mvarId!]
  tac
  let rest ← getGoals
  setGoals saved
  unless rest.isEmpty do throwError "sum_bound: internal error, unsolved goals {rest}"
  instantiateMVars m

/-- `term = spec.val` (the goal's sum is the specification's real value). -/
def proveVal (term : Expr) (spec : SumSpec) : TacticM Expr := do
  let valC ← mkC ``SumSpec.val
  let ty ← mkEq term (mkApp valC (← specToExpr spec))
  let ids ← (← extSimpLemmas).mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  let base : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ← #[``IExpr.denote, ``IExpr.denoteList, ``List.map, ``SAtom.real,
    ``SumSpec.rs, ``List.cons_append, ``List.nil_append, ``List.getD_cons_zero, ``List.getD_cons_succ].mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  let args := base ++ ids
  runTac ty do
    evalTactic (← `(tactic| refine Finset.sum_congr ?_ ?_))
    let gs ← getGoals
    match gs with
    | [g1, g2] =>
      setGoals [g1]
      evalTactic (← `(tactic| (ext x
                               simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_Icc,
                                 Finset.mem_Ioc, Finset.mem_Ioo]
                               all_goals omega)))
      setGoals [g2]
      evalTactic (← `(tactic| (intro i _
                               simp only [$args,*]
                               first
                               | rfl
                               | (push_cast; first | rfl | (ring_nf; done))
                               | norm_num
                               | (push_cast; ring_nf))))
      setGoals []
    | _ => throwError "sum_bound: internal error (sum_congr goals)"

/-- Native evaluation of `outer(sums)` as an interval (compiled code; untrusted, for diagnostics
and the preliminary check). -/
def enclosure [ExtTbl] (outer : IExpr) (ss : List SumSpec) : Interval64 :=
  toIv (sumEvalI outer ss)

def showIv (X : Interval64) : String := X.toString

inductive Rel | le | lt | ge | gt
  deriving BEq

/-- Close `outer(sums) rel c` (`c` rational): check natively first, then build the proof. -/
def prove [ExtTbl] (outer : IExpr) (terms : Array Expr) (ss : List SumSpec) (rel : Rel) (c : ℚ) :
    TacticM Unit := do
  let kc := KI.ofRat c
  let ok := match rel with
    | .le => sumLeI outer ss kc.lo | .lt => sumLtI outer ss kc.lo
    | .ge => sumGeI outer ss kc.hi | .gt => sumGtI outer ss kc.hi
  unless ok do
    let sym := match rel with | .le => "≤" | .lt => "<" | .ge => "≥" | .gt => ">"
    throwError "sum_bound: cannot prove `… {sym} {c}`: the enclosure of the expression is {
      showIv (enclosure outer ss)}"
  let native := realfp.native.get (← getOptions)
  let thm := match rel, native with
    | .le, false => ``sum_le_K | .lt, false => ``sum_lt_K | .ge, false => ``sum_ge_K
    | .gt, false => ``sum_gt_K | .le, true => ``sum_le_I | .lt, true => ``sum_lt_I
    | .ge, true => ``sum_ge_I | .gt, true => ``sum_gt_I
  let ssE ← mkListLit (mkConst ``SumSpec) (← ss.mapM fun s => specToExpr s)
  let app0 := mkAppN (← mkC thm) #[iexprToExpr outer, ssE, toExpr c]
  let .forallE _ hTy _ _ ← whnf (← inferType app0) | throwError "sum_bound: internal error"
  let pm ← mkFreshExprMVar hTy
  let saved ← getGoals
  setGoals [pm.mvarId!]
  RealFP.closeCheck
  setGoals saved
  -- values
  let mut vals : Expr := mkConst ``True.intro
  let mut hs : Array Expr := #[]
  for t in terms, s in ss do hs := hs.push (← proveVal t s)
  for h in hs.reverse do vals ← mkAppM ``And.intro #[h, vals]
  let xs ← mkListLit (mkConst ``Real) terms.toList
  let pf := mkAppN app0 #[pm, xs, vals]
  let goal ← getMainGoal
  let g ← goal.assert `hS (← inferType pf) pf
  let (hf, g) ← g.intro1P
  -- the sums become opaque variables: `norm_num` / `linarith` must never see (and expand) them
  let (_, g) ← g.revert #[hf]
  let (_, g) ← g.generalize (terms.map fun t => { expr := t })
  let (_, g) ← g.intro `hS
  replaceMainGoal [g]
  let h := mkIdent `hS
  let ids ← (← extSimpLemmas).mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  evalTactic (← `(tactic|
    (simp only [IExpr.denote, IExpr.denoteList, List.getD_cons_zero, List.getD_cons_succ, $ids,*] at $h:ident
     try push_cast at $h:ident
     first
     | linarith
     | (norm_num at $h:ident ⊢; linarith))))

/-- Prove `l rel r` for sums. -/
def proveCmp [ExtTbl] (cfg : SCfg) (strict : Bool) (l r : Expr) : TacticM Unit := do
  let terms ← findSums r (← findSums l #[])
  if terms.isEmpty then throwError "sum_bound: the goal contains no `Finset.sum`"
  let ss ← terms.toList.mapM fun t => reifySum cfg t
  let rNum ← if hasSum r then pure none else ratOf? r
  let lNum ← if hasSum l then pure none else ratOf? l
  let os ← reifyOuter terms #[l, r]
  let (ol, or) := (os[0]!, os[1]!)
  if let some c := rNum then
    prove ol terms ss (if strict then .lt else .le) c
  else if let some c := lNum then
    prove or terms ss (if strict then .gt else .ge) c
  else
    prove (.sub ol or) terms ss (if strict then .lt else .le) 0

partial def core [ExtTbl] (cfg : SCfg) : TacticM Unit := do
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  match t.getAppFnArgs with
  | (``And, #[_, _]) =>
    evalTactic (← `(tactic| constructor))
    for g in ← getGoals do
      setGoals [g]; core cfg
  | (``LE.le, #[ty, _, l, r]) | (``LT.lt, #[ty, _, l, r]) =>
    unless ← isDefEq ty (mkConst ``Real) do throwError "sum_bound: goal is not over ℝ"
    proveCmp cfg (t.isAppOf ``LT.lt) l r
  | _ => throwError "sum_bound: unsupported goal {t}; expected `f ≤ g`, `f < g`, `f ≥ g`, `f > g`, \
      `f ∈ Set.Icc a b` or a conjunction of these, with `Finset.sum` terms"

/-- `sum_bound` : rigorous bounds on finite sums of reals by interval evaluation of each term.
Options `(trust := kernel|native)`, `(block := b)`. -/
syntax (name := sumBoundTac) "sum_bound" (ppSpace intervalOpt)* : tactic

def parseCfg (opts : Array Syntax) : TacticM (SCfg × Name) := do
  let mut cfg : SCfg := {}
  let mut trust : Name := `inherit
  for o in opts do
    let k := o[1].getId
    let n := o[3].isNatLit?
    if k == `trust then trust := o[3].getId
    else if k == `block then
      let some b := n | throwErrorAt o "sum_bound: (block := b) needs a numeral"
      cfg := { cfg with blk := b }
    else throwErrorAt o "sum_bound: option `{k}` does not apply (sum_bound takes `trust`, `block`)"
  return (cfg, trust)

@[tactic sumBoundTac] def evalSumBound : Tactic := fun stx => do
  let (cfg, trust) ← parseCfg stx[1].getArgs
  RealFP.requireNative
  RealFP.withTrust trust do
  evalTactic (← `(tactic| try simp only [Set.mem_Icc, ge_iff_le, gt_iff_lt]))
  evalTactic (← `(tactic| try push_cast))
  -- uses the surrounding declaration's `maxHeartbeats` (raise it for large `N` or kernel checks)
  withRegistered (core cfg)

/-! ### `#realfp_sum` -/

/-- `#realfp_sum e` prints a rigorous enclosure of the real expression `e` built from finite sums
(`∑ i ∈ Finset.range N, f i`, …) and constants. Options `(block := b)`. -/
elab "#realfp_sum " e:term : command => do
  runTermElabM fun _ => do
    let e ← Term.elabTerm e (some (mkConst ``Real))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let terms ← findSums e #[]
    let cfg : SCfg := {}
    let ss ← terms.toList.mapM fun t => reifySum cfg t
    RealFP.requireNative
    let os ← reifyOuter terms #[e]
    let X : Interval64 := @enclosure ExtTbl.empty os[0]! ss
    logInfo m!"{showIv X}"

end RealFP.FiniteSumTactic
