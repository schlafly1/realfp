/-
The `eventually_bound` tactic and the `#realfp_eventually` command (`docs/EVENTUAL_BOUNDS.md`).
-/
import RealFPMathlib.Eventual
import RealFPMathlib.IntervalTactic
import RealFPMathlib.FiniteSumTactic

open Lean Meta Elab Tactic Elab.Command
open Interval64 Interval64.KF RealFP.IntervalTactic RealFP.Eventual

namespace RealFP.EventualTactic
set_option linter.concreteInstances false  -- the `[ExtTbl]` binders are deliberate (statements stay general)

set_option linter.concreteInstances false

/-! ### Certificate search on a half-line (untrusted, native) -/

/-- Is the upper end of the box `+∞`? -/
def hiInf (X : KI) : Bool := X.hi == infBits

/-- Split point for the half-line `[lo, +∞]`: `max (2 lo) (lo + 1)` (a float, exact). -/
def tailSplit (X : KI) : Option Nat :=
  let lo := toFl X.lo
  let m := if lo < 1 then lo + 1 else 2 * lo
  if m.isInf || m.isNaN || !(lo < m) then none else some m.toBits.toNat

variable [ExtTbl]

/-- Search a `DCert` for `g (e x)` on a one-variable box whose upper end may be `+∞`: on a
half-line, try the tail directly (leaf, monotonicity towards the finite end, derivative signs),
else split off the bounded piece `[lo, m]` (ordinary `searchD`) and continue on `[m, +∞]`. -/
partial def searchTail (cfg : Cfg) (budget : Nat) (e : IExpr) (g : KI → Bool) (upper : Bool)
    (tailDepth : Nat) (env : List KI) : StateM Nat (Option DCert) := do
  let X := env.getD 0 zeroK
  if !hiInf X then
    return ← searchD cfg.deriv budget e g upper cfg.order true cfg.depth env
  if let some c ← searchD cfg.deriv budget e g upper cfg.order false 0 env then return some c
  if tailDepth == 0 || (← get) ≥ budget then return none
  let some m := tailSplit X | return none
  let some l ← searchD cfg.deriv budget e g upper cfg.order true cfg.depth [⟨X.lo, m⟩] | return none
  let some r ← searchTail cfg budget e g upper (tailDepth - 1) [⟨m, X.hi⟩] | return none
  return some (.split 0 m l r)

end RealFP.EventualTactic

namespace RealFP.EventualTactic
set_option linter.concreteInstances false  -- the `[ExtTbl]` binders are deliberate (statements stay general)

/-! ### Options -/

structure ECfg where
  icfg : Cfg := {}
  /-- Native evaluations per certificate search. -/
  budget : Nat := 4000
  /-- Half-line splits `[a, 2a]` before the remaining tail must be handled in one piece. -/
  tailDepth : Nat := 64
  /-- Cut-off for `∃ N, …` / `∀ᶠ` goals (default: searched). -/
  cutoff : Option Nat := none
  /-- Finitely many natural numbers checked one by one before the tail certificate. -/
  maxPoints : Nat := 64
  /-- Allowed strategies (`(strategy := plain|log|exp|inv|all)`). -/
  strategy : Name := `all
  /-- Discrete-step method for sums / factorials. -/
  steps : Bool := true
  /-- Heartbeat budget per strategy (thousands, as `maxHeartbeats`). -/
  heartbeats : Nat := 2000000
  /-- Wall-clock budget for the whole tactic, in seconds (`(timeout := 0)`: none). -/
  timeout : Nat := 120
  /-- Internal: the deadline (`IO.monoMsNow`), set by the tactic from `timeout`. -/
  deadline : Nat := 0

initialize registerTraceClass `eventually

/-! ### Small helpers -/

def ratE (q : ℚ) : Expr := toExpr q

/-- `((q : ℚ) : ℝ)` as an expression. -/
def ratRealE (q : ℚ) : MetaM Expr := mkAppOptM ``Rat.cast #[mkConst ``Real, none, ratE q]

def runTacOn (ty : Expr) (tac : TacticM Unit) : TacticM Expr := do
  let m ← mkFreshExprMVar ty
  let saved ← getGoals
  setGoals [m.mvarId!]
  try tac finally pure ()
  let rest ← getGoals
  setGoals saved
  unless rest.isEmpty do throwError "eventually_bound: internal error, unsolved goals {rest}"
  instantiateMVars m

/-- Try `k`; on failure restore the state and return the error message. -/
def attempt (k : TacticM Unit) : TacticM (Option MessageData) := do
  let s ← saveState
  tryCatchRuntimeEx (do k; return none)
    (fun ex => do s.restore; return some ex.toMessageData)

/-- `attempt` with a heartbeat budget (in thousands, as `maxHeartbeats`). -/
def attemptHB (hb : Nat) (k : TacticM Unit) : TacticM (Option MessageData) :=
  attempt (withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 })
    (withCurrHeartbeats k))

/-- Fail once the wall-clock budget is spent. -/
def checkTime (cfg : ECfg) : TacticM Unit := do
  if cfg.deadline > 0 && (← IO.monoMsNow) > cfg.deadline then
    throwError "eventually_bound: time budget exhausted (timeout := {cfg.timeout} s); raise it \
      with `(timeout := …)`, or pick a strategy / cut-off by hand"

def fmtQ (q : ℚ) : String := fmtRat q

/-! ### The one-variable tail prover (`∀ x, X ≤ x → A ⋈ B`) -/

/-- Kind of comparison of an oriented goal `f ⋈ c`. -/
structure Orient where
  f : Expr
  c : ℚ
  upper : Bool
  strict : Bool

/-- Orient `l ⋈ r` (`⋈` is `≤` or `<`): numeral on one side, else move everything left. -/
def orient (strict : Bool) (l r : Expr) : TacticM Orient := do
  if let some c ← ratOf? r then return ⟨l, c, true, strict⟩
  if let some c ← ratOf? l then return ⟨r, c, false, strict⟩
  let lem := if strict then ``lt_of_sub else ``le_of_sub
  let gs ← (← getMainGoal).apply (mkConst lem)
  replaceMainGoal gs
  return ⟨← mkAppM ``HSub.hSub #[l, r], 0, true, strict⟩

def goalPred (o : Orient) : (KI → Bool) × Name :=
  let cK := KI.ofRat o.c
  match o.strict, o.upper with
  | false, true => (gLe cK.lo, ``gLe)
  | true, true => (gLt cK.lo, ``gLt)
  | false, false => (gGe cK.hi, ``gGe)
  | true, false => (gGt cK.hi, ``gGt)

def gArg (o : Orient) : Expr :=
  mkApp (mkConst (if o.upper then ``KI.lo else ``KI.hi)) (mkApp (mkConst ``KI.ofRat) (ratE o.c))

/-- Native point check `e(p) ⋈ c` (the same Boolean the kernel checks). -/
def ptCheck [ExtTbl] (o : Orient) (e : IExpr) (p : ℚ) : Bool :=
  match o.strict, o.upper with
  | false, true => ptLe e p o.c | true, true => ptLt e p o.c
  | false, false => ptGe e p o.c | true, false => ptGt e p o.c

/-- Rigorously false at `p` (the enclosure lies entirely on the wrong side). -/
def ptFalse [ExtTbl] (o : Orient) (e : IExpr) (p : ℚ) : Bool :=
  let F := evalF [KI.ofRat p] e
  let c := KI.ofRat o.c
  match o.strict, o.upper with
  | false, true => gGt c.hi F | true, true => gGe c.hi F
  | false, false => gLt c.lo F | true, false => gLe c.lo F

def ptStr [ExtTbl] (e : IExpr) (p : ℚ) : String :=
  let F := evalF [KI.ofRat p] e
  s!"[{fmtFloat (toFl F.lo)}, {fmtFloat (toFl F.hi)}]"

/-- A certificate for the tail: direct (`inl`) or monotone with the end point (`inr`). -/
inductive TailCert where
  | direct (c : DCert)
  | mono (inc : Bool) (dc : DCert)

/-- Native search for a tail certificate of `e ⋈ c` on `[X, ∞)`. -/
def findTail [ExtTbl] (cfg : ECfg) (o : Orient) (e : IExpr) (X : ℚ) : Option TailCert × Nat :=
  Id.run do
  let env := [halfK X]
  let (g, _) := goalPred o
  let (c1, n1) := (searchTail cfg.icfg cfg.budget e g o.upper cfg.tailDepth env).run 0
  if let some c := c1 then return (some (.direct c), n1)
  -- monotone towards the finite end `X`, the bound checked at `X`
  let inc := !o.upper
  if domOK env e && ptCheck o e X then
    let gs := if inc then gGe zeroHi else gLe zeroLo
    let (c2, n2) := (searchTail cfg.icfg cfg.budget (e.deriv 0) gs (!inc) cfg.tailDepth env).run 0
    if let some dc := c2 then return (some (.mono inc dc), n1 + n2)
    return (none, n1 + n2)
  return (none, n1)

/-- `((X : ℚ) : ℝ) ≤ x` from the hypothesis `hx : X' ≤ x`. -/
def castHyp (X : ℚ) (x hx : Expr) : TacticM Expr := do
  let ty ← mkAppM ``LE.le #[← ratRealE X, x]
  runTacOn ty do
    let h := mkIdent `hx_
    let g ← getMainGoal
    let g ← g.assert `hx_ (← inferType hx) hx
    let (_, g) ← g.intro1P
    setGoals [g]
    evalTactic (← `(tactic| first | (push_cast; linarith [$h:ident]) | (norm_num at *; linarith)))

/-- Prove the current goal `∀ x, X ≤ x → l ⋈ r` (`⋈` ∈ `≤ <`, one comparison) directly with a
half-line certificate. -/
def coreDirect [ExtTbl] (cfg : ECfg) (refute : Bool := false) : TacticM Unit := do
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let .forallE nm _ _ _ := t | throwError "eventually_bound: expected `∀ x, X ≤ x → …`, got {t}"
  let (fvs, g) ← goal.introN 2 [nm, `hx]
  replaceMainGoal [g]
  g.withContext do
  let x := mkFVar fvs[0]!
  let hx := mkFVar fvs[1]!
  let hxTy ← whnfR (← instantiateMVars (← inferType hx))
  let some (_, Xe, _) := hxTy.le? | throwError "eventually_bound: expected a hypothesis `X ≤ x`, got {hxTy}"
  let some X ← ratOf? Xe | throwError "eventually_bound: the lower end {Xe} is not a rational numeral"
  let body ← whnfR (← instantiateMVars (← g.getType))
  let (strict, l, r) ← match body.le?, body.lt? with
    | some (_, l, r), _ => pure (false, l, r)
    | _, some (_, l, r) => pure (true, l, r)
    | _, _ => throwError "eventually_bound: unsupported comparison {body}"
  let o ← orient strict l r
  let goal ← getMainGoal
  goal.withContext do
  let e ← reify #[x] o.f
  -- refuse rigorously false claims
  for p in [X, X + 1, 2 * X + 1, 10 * X + 10, 1000 * X + 1000] do
    if refute && ptFalse o e p then
      throwError "eventually_bound: the claim is false at {nm} = {fmtQ p}: the expression is in \
        {ptStr e p}, {if o.upper then "above" else "below"} {fmtQ o.c}"
  let (tc?, evals) := findTail cfg o e X
  let some tc := tc? | throwError "eventually_bound: no half-line certificate on [{fmtQ X}, ∞) \
    ({evals} evaluations); at {nm} = {fmtQ X} the expression is in {ptStr e X}"
  withCurrHeartbeats do
  let eE := iexprToExpr e
  let XE := ratE X
  let cE := ratE o.c
  let (_, gName) := goalPred o
  let gE := mkApp (mkConst gName) (gArg o)
  let envE ← mkListLit (mkConst ``KI) [mkApp (mkConst ``halfK) XE]
  let hx' ← castHyp X x hx
  let pf ← match tc with
    | .direct cert =>
      trace[eventually] "direct certificate: {dLeaves cert} boxes {dStats cert}, {evals} evaluations"
      let hM ← proveCheckD cfg.icfg.chunk eE gE (toExpr o.upper) cert envE
      let thm := match o.strict, o.upper with
        | false, true => ``tail_le | true, true => ``tail_lt
        | false, false => ``tail_ge | true, false => ``tail_gt
      pure (mkAppN (← mkC thm) #[eE, XE, cE, dcertToExpr cert, hM, x, hx'])
    | .mono inc dc =>
      trace[eventually] "monotone tail ({if inc then "increasing" else "decreasing"}): derivative \
        certificate {dLeaves dc} boxes, {evals} evaluations"
      let dE := mkAppN (mkConst ``IExpr.deriv) #[toExpr (0 : Nat), eE]
      let (gs, gsN) := if inc then (mkApp (mkConst ``gGe) (mkConst ``zeroHi), ``gGe)
        else (mkApp (mkConst ``gLe) (mkConst ``zeroLo), ``gLe)
      let _ := gs; let _ := gsN
      let hD ← proveCheckD cfg.icfg.chunk dE gs (toExpr (!inc)) dc envE
      let domE := mkApp2 (← mkC ``domOK) envE eE
      let hDom ← runTacOn (← mkEq domE (mkConst ``Bool.true)) RealFP.closeCheck
      let ptN := match o.strict, o.upper with
        | false, true => ``pt_le | true, true => ``pt_lt
        | false, false => ``pt_ge | true, false => ``pt_gt
      let ptApp := mkAppN (← mkC ptN) #[eE, XE, cE]
      let .forallE _ hPtTy _ _ ← whnf (← inferType ptApp) | throwError "eventually_bound: internal"
      let hPt ← runTacOn hPtTy RealFP.closeCheck
      let hm := mkAppN (← mkC (if inc then ``tail_monotone else ``tail_antitone))
        #[eE, XE, dcertToExpr dc, hDom, hD]
      let close := match o.strict, o.upper with
        | false, true => ``le_of_mono | true, true => ``lt_of_mono
        | false, false => ``ge_of_mono | true, false => ``gt_of_mono
      let fn ← withLocalDeclD `y (mkConst ``Real) fun y => do
        mkLambdaFVars #[y] (mkApp2 (← mkC ``IExpr.denote) (← mkListLit (mkConst ``Real) [y]) eE)
      let lem ← mkAppOptM close #[fn, none, none, hm, mkApp ptApp hPt]
      pure (mkApp2 lem x hx')
  let pf ← instantiateMVars pf
  closeWith o.strict (← betaPf pf)
where
  betaPf (pf : Expr) : MetaM Expr := do
    let ty ← inferType pf
    let ty' ← Meta.transform ty (post := fun e => return .done e.headBeta)
    mkExpectedTypeHint pf ty'

end RealFP.EventualTactic

namespace RealFP.EventualTactic
set_option linter.concreteInstances false  -- the `[ExtTbl]` binders are deliberate (statements stay general)

/-! ### Closed goals (single points) -/

/-- Prove a closed comparison `l ⋈ r` (no variables): `norm_num` (exact), else interval
evaluation (`pt_le` … with no variable). -/
def proveClosed [ExtTbl] : TacticM Unit := do
  if (← attempt (evalTactic (← `(tactic| (norm_num [Finset.sum_range_succ, Nat.factorial]; done))))).isNone then
    return
  evalTactic (← `(tactic| try simp only [ge_iff_le, gt_iff_lt]))
  let goal ← getMainGoal
  goal.withContext do
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let (strict, l, r) ← match t.le?, t.lt? with
    | some (_, l, r), _ => pure (false, l, r)
    | _, some (_, l, r) => pure (true, l, r)
    | _, _ => throwError "eventually_bound: cannot prove the closed goal {t}"
  let o ← orient strict l r
  let goal ← getMainGoal
  goal.withContext do
  let e ← reify #[] o.f
  unless ptCheck o e 0 do
    if ptFalse o e 0 then
      throwError "eventually_bound: false: {o.f} is in {ptStr e 0}, {if o.upper then "above" else "below"} {fmtQ o.c}"
    throwError "eventually_bound: cannot decide {o.f} vs {fmtQ o.c}: enclosure {ptStr e 0}"
  let eE := iexprToExpr e
  let ptN := match o.strict, o.upper with
    | false, true => ``pt_le | true, true => ``pt_lt
    | false, false => ``pt_ge | true, false => ``pt_gt
  let ptApp := mkAppN (← mkC ptN) #[eE, ratE 0, ratE o.c]
  let .forallE _ hPtTy _ _ ← whnf (← inferType ptApp) | throwError "eventually_bound: internal"
  let hPt ← runTacOn hPtTy RealFP.closeCheck
  closeWith o.strict (mkApp ptApp hPt)

/-! ### Strategies for `∀ x : ℝ, X ≤ x → P x` -/

def logLemmas : TacticM Unit := do
  evalTactic (← `(tactic| try simp (disch := first | positivity | assumption) only [Real.log_mul,
    Real.log_div, Real.log_pow, Real.log_exp, Real.log_inv, Real.log_sqrt, Real.log_rpow,
    Real.log_one, one_div]))

def expLemmas : TacticM Unit := do
  evalTactic (← `(tactic| try simp only [Real.log_exp, RealFP.Eventual.sqrt_exp',
    RealFP.Eventual.exp_pow', RealFP.Eventual.inv_exp', RealFP.Eventual.one_div_exp']))

/-- The lower end `X` of the goal `∀ x, X ≤ x → …`. -/
def tailLower : TacticM ℚ := do
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let .forallE _ _ b _ := t | throwError "eventually_bound: expected `∀ x, X ≤ x → …`"
  let .forallE _ hTy _ _ := b | throwError "eventually_bound: expected `∀ x, X ≤ x → …`"
  let some (_, Xe, _) := hTy.le? | throwError "eventually_bound: expected `X ≤ x`, got {hTy}"
  let some X ← ratOf? Xe | throwError "eventually_bound: the lower end {Xe} is not a rational numeral"
  return X

/-- Under `∀ x, X ≤ x → …`: introduce, run `k` (which rewrites the body), revert. -/
def underTail (k : TacticM Unit) (pos : Bool := true) : TacticM Unit := do
  let X ← tailLower
  evalTactic (← `(tactic| intro $(mkIdent `x):ident $(mkIdent `hx):ident))
  if pos && X > 0 then
    evalTactic (← `(tactic| have hx0 : (0 : ℝ) < $(mkIdent `x) := by
      first | (norm_num at $(mkIdent `hx):ident ⊢; linarith) | (push_cast at $(mkIdent `hx):ident ⊢; linarith)))
  k
  if pos && X > 0 then evalTactic (← `(tactic| clear hx0))
  evalTactic (← `(tactic| revert $(mkIdent `x):ident))

/-- The log strategy: `f ≤ g` with `f, g > 0` on the tail becomes `log f ≤ log g`. -/
def stratLog [ExtTbl] (cfg : ECfg) (inner : TacticM Unit) : TacticM Unit := do
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let .forallE nm xTy b _ := t | throwError "log: shape"
  let .forallE _ hTy body _ := b | throwError "log: shape"
  let some (_, Xe, _) := hTy.le? | throwError "log: shape"
  let body := body.lowerLooseBVars 1 1
  let strict := body.isAppOf ``LT.lt
  let (l, r) ← match body.le?, body.lt? with
    | some (_, l, r), _ => pure (l, r)
    | _, some (_, l, r) => pure (l, r)
    | _, _ => throwError "log: not a comparison"
  let f := Expr.lam nm xTy l .default
  let g := Expr.lam nm xTy r .default
  let lem := if strict then ``tail_log_lt else ``tail_log_le
  let m1 ← mkFreshExprSyntheticOpaqueMVar (← positivityTy f Xe)
  let m2 ← mkFreshExprSyntheticOpaqueMVar (← positivityTy g Xe)
  let m3 ← mkFreshExprSyntheticOpaqueMVar (← logTy strict f g Xe)
  let pf ← mkAppOptM lem #[f, g, Xe, m1, m2, m3]
  unless ← isDefEq (← inferType pf) t do throwError "log: internal (type)"
  goal.assign pf
  for gp in [m1.mvarId!, m2.mvarId!] do
    setGoals [gp]
    if (← attempt (evalTactic (← `(tactic| (intro x hx; positivity))))).isSome then
      coreDirect cfg
  setGoals [m3.mvarId!]
  underTail logLemmas
  inner
where
  positivityTy (f Xe : Expr) : MetaM Expr :=
    withLocalDeclD `x (mkConst ``Real) fun x => do
      let h ← mkAppM ``LE.le #[Xe, x]
      mkForallFVars #[x] (← mkArrow h (← mkAppM ``LT.lt #[← mkNumeral (mkConst ``Real) 0, f.beta #[x]]))
  logTy (strict : Bool) (f g Xe : Expr) : MetaM Expr :=
    withLocalDeclD `x (mkConst ``Real) fun x => do
      let h ← mkAppM ``LE.le #[Xe, x]
      let a ← mkAppM ``Real.log #[f.beta #[x]]
      let b ← mkAppM ``Real.log #[g.beta #[x]]
      mkForallFVars #[x] (← mkArrow h (← mkAppM (if strict then ``LT.lt else ``LE.le) #[a, b]))

/-- The `x = exp u` strategy. -/
def stratExp [ExtTbl] (_cfg : ECfg) (inner : TacticM Unit) : TacticM Unit := do
  let X ← tailLower
  unless X > 0 do throwError "exp: needs a positive lower end"
  let lx := Float.log (qToF X)
  let U : ℚ := (((lx - 1e-6) * 1000000).floor.toInt64.toInt : ℚ) / 1000000
  let Ue ← ratRealE U
  let Uq := toExpr U
  let _ := Uq
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let .forallE nm xTy b _ := t | throwError "exp: shape"
  let .forallE _ hTy body _ := b | throwError "exp: shape"
  let some (_, Xe, _) := hTy.le? | throwError "exp: shape"
  let body := body.lowerLooseBVars 1 1
  let P := Expr.lam nm xTy body .default
  let m1 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[← mkAppM ``Real.exp #[Ue], Xe])
  let m2ty ← withLocalDeclD `u (mkConst ``Real) fun u => do
    let h ← mkAppM ``LE.le #[Ue, u]
    mkForallFVars #[u] (← mkArrow h (P.beta #[← mkAppM ``Real.exp #[u]]))
  let m2 ← mkFreshExprSyntheticOpaqueMVar m2ty
  let pf ← mkAppOptM ``of_exp_subst #[P, Xe, Ue, m1, m2]
  unless ← isDefEq (← inferType pf) t do throwError "exp: internal (type)"
  goal.assign pf
  let g1 := m1.mvarId!
  let g2 := m2.mvarId!
  setGoals [g1]
  proveClosed
  setGoals [g2]
  underTail expLemmas (pos := false)
  inner

/-- The `x = 1 / t` strategy: the tail becomes `t ∈ (0, 1/X]`, cleared of fractions by
`field_simp` and proved by `interval`. -/
def stratInv (trust : Name) : TacticM Unit := do
  let X ← tailLower
  unless X > 0 do throwError "inv: needs a positive lower end"
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let .forallE nm xTy b _ := t | throwError "inv: shape"
  let .forallE _ hTy body _ := b | throwError "inv: shape"
  let some (_, Xe, _) := hTy.le? | throwError "inv: shape"
  let body := body.lowerLooseBVars 1 1
  let P := Expr.lam nm xTy body .default
  let m1 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LT.lt #[← mkNumeral (mkConst ``Real) 0, Xe])
  let m2ty ← withLocalDeclD `t (mkConst ``Real) fun tv => do
    let z ← mkNumeral (mkConst ``Real) 0
    let h0 ← mkAppM ``LE.le #[z, tv]
    let h1 ← mkAppM ``LE.le #[tv, ← mkAppM ``Inv.inv #[Xe]]
    let h2 ← mkAppM ``LT.lt #[z, tv]
    let one ← mkNumeral (mkConst ``Real) 1
    mkForallFVars #[tv] (← mkArrow h0 (← mkArrow h1 (← mkArrow h2
      (P.beta #[← mkAppM ``HDiv.hDiv #[one, tv]]))))
  let m2 ← mkFreshExprSyntheticOpaqueMVar m2ty
  let pf ← mkAppOptM ``of_inv_subst #[P, Xe, m1, m2]
  unless ← isDefEq (← inferType pf) t do throwError "inv: internal (type)"
  goal.assign pf
  setGoals [m1.mvarId!]
  evalTactic (← `(tactic| norm_num))
  setGoals [m2.mvarId!]
  evalTactic (← `(tactic| intro t ht0 ht1 htp))
  evalTactic (← `(tactic| try simp only [one_div, inv_inv] at *))
  evalTactic (← `(tactic| try field_simp))
  let tr := mkIdent trust
  let mb := mkIdent `maxBoxes
  let tk := mkIdent `trust
  if trust == `inherit then evalTactic (← `(tactic| interval ($mb:ident := 5000)))
  else evalTactic (← `(tactic| interval ($mb:ident := 5000) ($tk:ident := $tr:ident)))

def containsRpow : TacticM Bool := do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  return (t.find? fun s => match s.getAppFnArgs with
    | (``HPow.hPow, #[_, ty, _, _, _, _]) => ty.isConstOf ``Real
    | _ => false).isSome

/-- Split `∀ x, X ≤ x → P ∧ Q` (and `Set.Icc`). -/
partial def splitTail (k : TacticM Unit) (nat : Bool) : TacticM Unit := do
  evalTactic (← `(tactic| try simp only [Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc, Set.mem_Ioo,
    ge_iff_le, gt_iff_lt]))
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let .forallE _ _ b _ := t | throwError "eventually_bound: expected `∀ x, X ≤ x → …`, got {t}"
  let .forallE _ _ body _ := b | throwError "eventually_bound: expected `∀ x, X ≤ x → …`, got {t}"
  if body.isAppOf ``And then
    let lem := mkIdent (if nat then ``nat_and else ``tail_and)
    evalTactic (← `(tactic| refine $lem ?_ ?_))
    let gs ← getGoals
    for g in gs do
      setGoals [g]
      evalTactic (← `(tactic| beta_reduce))
      splitTail k nat
  else k

/-- The polynomial strategy (rational functions, tight at infinity): `x = X + z²`, clear the
denominators, expand; every coefficient of the difference nonnegative closes it by `positivity`. -/
def stratPoly : TacticM Unit := do
  let X ← tailLower
  let Xs : Term ← if X.den == 1 then
      (if X.num ≥ 0 then `(($(Syntax.mkNumLit (toString X.num)) : ℝ))
       else `((-$(Syntax.mkNumLit (toString (-X.num))) : ℝ)))
    else if X.num ≥ 0 then
      `(($(Syntax.mkNumLit (toString X.num)) / $(Syntax.mkNumLit (toString X.den)) : ℝ))
    else `((-$(Syntax.mkNumLit (toString (-X.num))) / $(Syntax.mkNumLit (toString X.den)) : ℝ))
  let x := mkIdent `x
  let hx := mkIdent `hx
  let z := mkIdent `z
  evalTactic (← `(tactic| intro $x:ident $hx:ident))
  evalTactic (← `(tactic| try norm_num at $hx:ident))
  evalTactic (← `(tactic| obtain ⟨$z:ident, rfl⟩ : ∃ $z:ident : ℝ, $x:ident = $Xs + $z:ident ^ 2 :=
    ⟨Real.sqrt ($x:ident - $Xs), by rw [Real.sq_sqrt (by linarith)]; ring⟩))
  evalTactic (← `(tactic| first | rw [← sub_nonneg] | rw [← sub_pos]))
  evalTactic (← `(tactic| try field_simp))
  evalTactic (← `(tactic| try ring_nf))
  evalTactic (← `(tactic| positivity))

/-- Prove `∀ x : ℝ, X ≤ x → l ⋈ r` by the strategies in turn. -/
def proveRealAtom [ExtTbl] (cfg : ECfg) (trust : Name) : TacticM Unit := do
  -- `a ^ (y : ℝ)` with `a > 0` becomes `exp (log a * y)`
  if ← containsRpow then
    underTail (evalTactic (← `(tactic| simp (disch := first | positivity | assumption) only
      [Real.rpow_def_of_pos])))
  let mut errs : Array MessageData := #[]
  let all := cfg.strategy == `all
  let plain : TacticM Unit := coreDirect cfg
  let strats : List (Name × TacticM Unit) :=
    [(`poly, stratPoly),
     (`plain, coreDirect cfg (refute := true)),
     (`log, stratLog cfg plain),
     (`exp, stratExp cfg (do
        if let some _ ← attempt plain then stratLog cfg plain)),
     (`log, stratLog cfg (stratExp cfg plain)),
     (`inv, stratInv trust),
     (`log, stratLog cfg (stratInv trust))]
  for (nm, s) in strats do
    unless all || cfg.strategy == nm do continue
    checkTime cfg
    let t0 ← IO.monoMsNow
    let r ← attemptHB cfg.heartbeats s
    trace[eventually] "strategy {nm}: {(← IO.monoMsNow) - t0} ms"
    match r with
    | none =>
      trace[eventually] "strategy {nm}: proved"
      return
    | some m =>
      trace[eventually] "strategy {nm}: {m}"
      -- a rigorous counterexample ends the search
      if (toString (← m.toString)).startsWith "eventually_bound: the claim is false" then throw (.error .missing m)
      errs := errs.push m!"• {nm}: {m}"
  throwError "eventually_bound: could not prove the tail bound.\n{MessageData.joinSep errs.toList "\n"}"

def proveRealTail [ExtTbl] (cfg : ECfg) (trust : Name) : TacticM Unit :=
  splitTail (proveRealAtom cfg trust) false

end RealFP.EventualTactic

namespace RealFP.EventualTactic
set_option linter.concreteInstances false  -- the `[ExtTbl]` binders are deliberate (statements stay general)

/-! ### Natural-number tails `∀ n : ℕ, N ≤ n → P n` -/

/-- Subterms `a ^ n` (`a : ℝ`) whose exponent is the variable `n`. -/
partial def varPows (n : Expr) (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := match e.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, a, k]) => if k == n && !acc.contains a then acc.push a else acc
    | _ => acc
  match e with
  | .app f a => varPows n a (varPows n f acc)
  | .lam _ t b _ | .forallE _ t b _ => varPows n b (varPows n t acc)
  | .mdata _ b => varPows n b acc
  | _ => acc

/-- Does `n` occur in `e` other than as the real cast `(n : ℝ)`? -/
def occursRaw (n : Expr) (e : Expr) : MetaM Bool := do
  let e' := e.replace fun s =>
    match s.getAppFnArgs with
    | (``Nat.cast, #[R, _, a]) => if a == n && R.isConstOf ``Real then some (mkConst ``Real.pi) else none
    | _ => none
  return e'.containsFVar n.fvarId!

/-- `∀ n : ℕ, N ≤ n → B n` with `n` only under `(n : ℝ)`: the real-variable statement. -/
def toReal : TacticM Unit := do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let .forallE nm nTy b bi := t | throwError "eventually_bound: expected `∀ n, N ≤ n → …`"
  let .forallE _ hTy _ _ := b | throwError "eventually_bound: expected `∀ n, N ≤ n → …`"
  let N ← withLocalDecl nm bi nTy fun n => do
    let some (_, Ne, _) := (hTy.instantiate1 n).le? | throwError "eventually_bound: expected `N ≤ n`"
    let some N ← natOf? Ne | throwError "eventually_bound: the cut-off {Ne} is not a numeral"
    return N
  let P ← withLocalDecl nm bi nTy fun n => do
    let body := (b.instantiate1 n).bindingBody!.instantiate1 (mkConst ``True.intro)
    let cast ← mkAppOptM ``Nat.cast #[mkConst ``Real, none, n]
    let abst ← kabstract body cast
    if abst.containsFVar n.fvarId! then
      throwError "eventually_bound: `{n}` occurs other than as `({n} : ℝ)` in {body}"
    return Expr.lam `x (mkConst ``Real) abst .default
  let mv ← mkFreshExprMVar (← mkForallFVars #[] (← withLocalDeclD `x (mkConst ``Real) fun x => do
    let lo ← ratRealE (N : ℚ)
    let hx ← mkAppM ``LE.le #[lo, x]
    mkForallFVars #[x] (← mkArrow hx (P.beta #[x]))))
  let pf ← mkAppOptM ``nat_of_real #[P, toExpr N, mv]
  unless ← isDefEq (← inferType pf) t do
    throwError "eventually_bound: internal error (nat → real)"
  goal.assign pf
  replaceMainGoal [mv.mvarId!]
  evalTactic (← `(tactic| try norm_num only [Rat.cast_natCast, Nat.cast_ofNat]))

/-- Tail from `N` with no single points: rewrite `a ^ n`, then the real statement. -/
def natFrom [ExtTbl] (cfg : ECfg) (trust : Name) : TacticM Unit := do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let .forallE nm _ _ _ := t | throwError "eventually_bound: expected `∀ n, N ≤ n → …`"
  let (fvs, g) ← goal.introN 2 [nm, `hn]
  replaceMainGoal [g]
  evalTactic (← `(tactic| try push_cast))
  let g ← getMainGoal
  let n := mkFVar fvs[0]!
  let pows := varPows n (← instantiateMVars (← g.getType)) #[]
  for a in pows do
    let aS ← g.withContext (Term.exprToSyntax a)
    let nS ← g.withContext (Term.exprToSyntax n)
    let ok ← attempt (evalTactic (← `(tactic|
      rw [RealFP.Eventual.pow_eq_exp_log (a := $aS) (by positivity) $nS])))
    if let some m := ok then
      throwError "eventually_bound: cannot rewrite `{a} ^ {n}` as `exp ({n} * log {a})`: positivity \
        of the base failed ({m})"
  let g ← getMainGoal
  if ← g.withContext (occursRaw n (← instantiateMVars (← g.getType))) then
    throwError "eventually_bound: `{n}` occurs other than as `({n} : ℝ)` (a sum or factorial): \
      the step method is needed"
  evalTactic (← `(tactic| revert $(mkIdent nm):ident))
  toReal
  proveRealTail cfg trust

/-- `∀ n, N ≤ n → n < M → P n` by `interval_cases` and closed checks. -/
def provePoints [ExtTbl] : TacticM Unit := do
  evalTactic (← `(tactic| intro n hn1 hn2))
  evalTactic (← `(tactic| interval_cases n))
  let gs ← getGoals
  for g in gs do
    setGoals [g]
    proveClosed
  setGoals []

/-- `∀ n, N ≤ n → P n` (one comparison): the tail from `N`, else from `M = N + 1, N + 2, N + 4, …`
with the points `N ≤ n < M` checked one by one. -/
def proveNatAtom [ExtTbl] (cfg : ECfg) (trust : Name) (natStep : TacticM Unit) : TacticM Unit := do
  let N ← do
    let t ← instantiateMVars (← (← getMainGoal).getType)
    let .forallE nm nTy b bi := t | throwError "eventually_bound: expected `∀ n, N ≤ n → …`"
    withLocalDecl nm bi nTy fun n => do
      let some (_, Ne, _) := (b.bindingDomain!.instantiate1 n).le? | throwError "expected `N ≤ n`"
      let some N ← natOf? Ne | throwError "eventually_bound: the cut-off {Ne} is not a numeral"
      pure N
  let first ← attempt (do
    if let some m ← attempt (natFrom cfg trust) then
      if cfg.steps then
        if let some m2 ← attempt natStep then
          throwError "{m}\n• steps: {m2}"
      else throw (.error .missing m))
  let some m0 := first | return
  if (toString (← m0.toString)).contains "the claim is false" then throw (.error .missing m0)
  let mut k := 1
  let mut errs := #[m0]
  while k ≤ cfg.maxPoints && k > 0 do
    checkTime cfg
    let M := N + k
    let r ← attempt (do
      evalTactic (← `(tactic| refine RealFP.Eventual.nat_split $(Syntax.mkNumLit (toString M)) ?_ ?_))
      let gs ← getGoals
      let [g1, g2] := gs | throwError "internal: nat_split"
      setGoals [g2]
      provePoints
      setGoals [g1]
      if let some m ← attempt (natFrom cfg trust) then
        if cfg.steps then natStep else throw (.error .missing m))
    match r with
    | none => return
    | some m =>
      let s := toString (← m.toString)
      if s.contains "false:" || s.contains "the claim is false" then
        throwError "eventually_bound: refused, the claim fails at a point: {m}"
      errs := errs.push m
    k := 4 * k
  throwError "eventually_bound: no proof from n ≥ {N} (also tried cut-offs up to {N + cfg.maxPoints} \
    with the points in between checked one by one).\nFrom {N}: {m0}"

end RealFP.EventualTactic

namespace RealFP.EventualTactic
set_option linter.concreteInstances false  -- the `[ExtTbl]` binders are deliberate (statements stay general)

/-! ### Entry point -/

/-! ### Step method: induction from `N` (sums, products, factorials) -/

/-- Apply a step lemma `{f g : ℕ → ℝ} {N : ℕ} (hyps…) : ∀ n, N ≤ n → f n ⋈ g n` to the goal with
`f`, `g` built explicitly; returns the hypothesis goals (beta-reduced). -/
def applyStep (lem : Name) : TacticM (List MVarId) := do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let .forallE nm nTy b _ := t | throwError "step: shape"
  let .forallE _ hTy body _ := b | throwError "step: shape"
  let some (_, Ne, _) := hTy.le? | throwError "step: shape"
  if Ne.hasLooseBVars then throwError "step: shape"
  let body := body.lowerLooseBVars 1 1
  let (l, r) ← match body.le?, body.lt? with
    | some (_, l, r), _ => pure (l, r)
    | _, some (_, l, r) => pure (l, r)
    | _, _ => throwError "step: not a comparison"
  let f := Expr.lam nm nTy l .default
  let g := Expr.lam nm nTy r .default
  let app := mkAppN (← mkConstWithFreshMVarLevels lem) #[f, g, Ne]
  let appTy ← inferType app
  let (mvs, _, concl) ← forallMetaTelescopeReducing appTy (some (appTy.getForallArity - 2))
  unless ← isDefEq concl t do throwError "step: internal (type) {concl} =?= {t}"
  goal.assign (mkAppN app mvs)
  mvs.toList.mapM fun mv => do
    let g := mv.mvarId!
    g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))

/-- Base case: a closed comparison at `n = N` (sums and factorials unfolded). -/
def proveBase [ExtTbl] : TacticM Unit := do
  evalTactic (← `(tactic| try simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial, Finset.sum_Icc_succ_top,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Finset.Icc_self, Finset.sum_singleton]))
  evalTactic (← `(tactic| try push_cast))
  proveClosed

/-- The step goal `∀ n, N ≤ n → Q n`: unfold one step, simplify, then the real-variable layer. -/
def proveStepGoal [ExtTbl] (cfg : ECfg) (trust : Name) (simpK : TacticM Unit) : TacticM Unit := do
  let n := mkIdent `n
  let hn := mkIdent `hn
  evalTactic (← `(tactic| intro $n:ident $hn:ident))
  simpK
  evalTactic (← `(tactic| revert $n:ident $hn:ident))
  natFrom cfg trust

/-- Increments: `f (n+1) - f n ≤ g (n+1) - g n` after one step of every sum. -/
def stepIncr [ExtTbl] (cfg : ECfg) (trust : Name) (strict : Bool) : TacticM Unit := do
  let gs ← applyStep (if strict then ``lt_of_step_incr else ``le_of_step_incr)
  let [g0, gs'] := gs | throwError "step: internal"
  setGoals [g0]; proveBase
  setGoals [gs']
  proveStepGoal cfg trust do
    evalTactic (← `(tactic| simp (disch := omega) only [Finset.sum_range_succ,
      Finset.sum_Icc_succ_top, Finset.prod_range_succ, add_sub_cancel_left, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]))
    evalTactic (← `(tactic| try push_cast))
    evalTactic (← `(tactic| try ring_nf))

/-- Ratios: `f (n+1) / f n ≤ g (n+1) / g n` for positive products, powers and factorials. -/
def stepRatio [ExtTbl] (cfg : ECfg) (trust : Name) (strict : Bool) : TacticM Unit := do
  let gs ← applyStep (if strict then ``lt_of_step_ratio else ``le_of_step_ratio)
  let [g0, gf, gg, gs'] := gs | throwError "step: internal"
  setGoals [g0]; proveBase
  for gp in [gf, gg] do
    setGoals [gp]
    evalTactic (← `(tactic| (intro n hn; positivity)))
  setGoals [gs']
  proveStepGoal cfg trust do
    evalTactic (← `(tactic| simp only [Nat.factorial_succ, pow_succ, Finset.prod_range_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]))
    evalTactic (← `(tactic| try simp (disch := positivity) only [mul_div_cancel_left₀,
      mul_div_cancel_right₀, div_self, mul_div_assoc]))
    evalTactic (← `(tactic| try push_cast))

/-- The step method: increments (sums), then ratios (products, powers, factorials). -/
def natStep [ExtTbl] (cfg : ECfg) (trust : Name) : TacticM Unit := do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let strict := match t with
    | .forallE _ _ (.forallE _ _ body _) _ => body.isAppOf ``LT.lt
    | _ => false
  let mut errs : Array MessageData := #[]
  for (nm, k) in [("increments", stepIncr cfg trust strict), ("ratios", stepRatio cfg trust strict)] do
    checkTime cfg
    match ← attempt k with
    | none => trace[eventually] "step method ({nm}): proved"; return
    | some m => errs := errs.push m!"{nm}: {m}"
  throwError "step method failed: {MessageData.joinSep errs.toList "; "}"

def proveNatTail [ExtTbl] (cfg : ECfg) (trust : Name) : TacticM Unit :=
  splitTail (proveNatAtom cfg trust (natStep cfg trust)) true

/-- Is the goal `∀ v : T, …` with `T` = `ℕ` (`some true`), `ℝ` (`some false`)? -/
def forallKind : TacticM (Option Bool) := do
  let t ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  match t with
  | .forallE _ ty _ _ =>
    if ty.isConstOf ``Nat then return some true
    if ty.isConstOf ``Real then return some false
    return none
  | _ => return none

/-- Cut-offs tried for `∃ N, …` / `∀ᶠ` goals. -/
def cutoffs (cfg : ECfg) : List Nat :=
  match cfg.cutoff with
  | some N => [N]
  | none => [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 4096, 16384, 65536, 2 ^ 20, 2 ^ 24, 2 ^ 30]

partial def coreGoal [ExtTbl] (cfg : ECfg) (trust : Name) : TacticM Unit := do
  evalTactic (← `(tactic| try simp only [ge_iff_le, gt_iff_lt, Set.mem_Ici]))
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  if t.isAppOf ``Filter.Eventually then
    evalTactic (← `(tactic| rw [Filter.eventually_atTop]))
    return ← coreGoal cfg trust
  if t.isAppOf ``Exists then
    let mut errs : Array MessageData := #[]
    for N in cutoffs cfg do
      checkTime cfg
      let r ← attempt (do
        evalTactic (← `(tactic| refine ⟨$(Syntax.mkNumLit (toString N)), ?_⟩))
        evalTactic (← `(tactic| try simp only [ge_iff_le, gt_iff_lt]))
        match ← forallKind with
        | some true => proveNatTail { cfg with maxPoints := 0 } trust
        | some false => proveRealTail cfg trust
        | none => throwError "eventually_bound: expected `∃ N, ∀ n ≥ N, …`")
      match r with
      | none =>
        trace[eventually] "cut-off {N}"
        return
      | some m =>
        errs := errs.push m
    throwError "eventually_bound: no cut-off found (tried {cutoffs cfg}); last error: {errs.back?.getD m!""}"
  match ← forallKind with
  | some true => proveNatTail cfg trust
  | some false => proveRealTail cfg trust
  | none =>
    throwError "eventually_bound: unsupported goal {t}; expected `∀ n : ℕ, N ≤ n → P n`, \
      `∀ x : ℝ, X ≤ x → P x`, `∃ N, ∀ n ≥ N, P n` or `∀ᶠ n in Filter.atTop, P n`, with `P` a \
      comparison `≤ < ≥ >`, `∈ Set.Icc a b` or a conjunction"

/-- `eventually_bound`: bounds for all sufficiently large `n : ℕ` or `x : ℝ`. -/
syntax (name := eventuallyBoundTac) "eventually_bound" (ppSpace intervalOpt)* : tactic

def parseECfg (opts : Array Syntax) : TacticM (ECfg × Name) := do
  let mut cfg : ECfg := {}
  let mut trust : Name := `inherit
  for o in opts do
    let k := o[1].getId
    let v := o[3]
    let n := v.isNatLit?
    if k == `trust then trust := v.getId
    else if k == `cutoff then cfg := { cfg with cutoff := n }
    else if k == `points then cfg := { cfg with maxPoints := n.getD cfg.maxPoints }
    else if k == `budget then cfg := { cfg with budget := n.getD cfg.budget }
    else if k == `depth then cfg := { cfg with icfg := { cfg.icfg with depth := n.getD cfg.icfg.depth } }
    else if k == `order then cfg := { cfg with icfg := { cfg.icfg with order := n.getD cfg.icfg.order } }
    else if k == `strategy then cfg := { cfg with strategy := v.getId }
    else if k == `timeout then cfg := { cfg with timeout := n.getD cfg.timeout }
    else if k == `steps then cfg := { cfg with steps := v.getId != `false }
    else throwErrorAt o "eventually_bound: unknown option {k} (expected trust, cutoff, points, \
      budget, depth, order, strategy, steps, timeout)"
  return (cfg, trust)

@[tactic eventuallyBoundTac] def evalEventuallyBound : Tactic := fun stx => do
  let (cfg, trust) ← parseECfg stx[1].getArgs
  let now ← IO.monoMsNow
  let cfg := if cfg.timeout == 0 then cfg else { cfg with deadline := now + 1000 * cfg.timeout }
  RealFP.requireNative
  RealFP.withTrust trust do
  -- each strategy has its own heartbeat budget (`attemptHB`); the whole tactic still counts
  -- against the surrounding declaration's `maxHeartbeats`, and is also bounded by `cfg.timeout`
  withRegistered (coreGoal cfg trust)

/-! ### `#realfp_eventually` -/

/-- `#realfp_eventually (opts)* fun n : ℕ => P n` reports the least `N` for which
`∀ n ≥ N, P n` is certified: a cut-off `N₀` is found by doubling (`eventually_bound` from
`N₀`), then the points below `N₀` are decided one by one downwards (`norm_num`, else an interval
point check) until one fails; that point is the evidence for `N - 1`. The statement at the
reported `N` is then proved again by `eventually_bound` (with the points in between). Options as
for `eventually_bound`, plus `(max := m)` for the largest doubling cut-off (default `2 ^ 20`). -/
syntax (name := realfpEventuallyCmd) "#realfp_eventually " (intervalOpt)* term : command

/-- `∀ n : ℕ, N ≤ n → P n`. -/
def tailGoal (P : Expr) (N : Nat) : MetaM Expr :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let h ← mkAppM ``LE.le #[toExpr N, n]
    mkForallFVars #[n] (← mkArrow h (← Core.betaReduce (mkApp P n)))

/-- Run a tactic on a fresh goal; `none` on success, else the error. -/
def tryProve (ty : Expr) (tac : TacticM Unit) : TermElabM (Option MessageData) := do
  let mv ← mkFreshExprMVar ty
  let s ← saveState
  try
    let gs ← Tactic.run mv.mvarId! tac
    s.restore
    if gs.isEmpty then return none else return some m!"unsolved goals"
  catch ex =>
    s.restore
    return some ex.toMessageData

@[command_elab realfpEventuallyCmd] def elabRealfpEventually : CommandElab := fun stx => do
  let opts := stx[1].getArgs
  let mut maxN : Nat := 2 ^ 20
  let mut rest : Array Syntax := #[]
  for o in opts do
    if o[1].getId == `max then maxN := o[3].isNatLit?.getD maxN else rest := rest.push o
  let tacOpts : Array (TSyntax `intervalOpt) := rest.map (⟨·⟩)
  runTermElabM fun _ => do
    let P ← Term.elabTerm stx[2] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let P ← instantiateMVars P
    let ty ← whnf (← inferType P)
    unless ty.isForall && ty.bindingDomain!.isConstOf ``Nat do
      throwError "#realfp_eventually: expected a predicate `fun n : ℕ => P n`, got {P} : {ty}"
    let t0 ← IO.monoMsNow
    let tac ← `(tactic| eventually_bound $tacOpts*)
    let run (N : Nat) : TermElabM (Option MessageData) := do
      tryProve (← tailGoal P N) (evalTactic tac)
    -- 1. a cut-off by doubling
    let mut N0? : Option Nat := none
    let mut N := 0
    let mut lastErr : MessageData := m!""
    while N ≤ maxN do
      match ← run N with
      | none => N0? := some N; break
      | some m => lastErr := m
      N := if N == 0 then 1 else 2 * N
    let some N0 := N0? | throwError "#realfp_eventually: no cut-off up to {maxN} could be \
      certified (the claim may be false, or beyond the strategies).\nLast attempt: {lastErr}"
    -- 2. points below `N0`, downwards
    let mut least := N0
    let mut evidence : MessageData := m!"n = 0 is the smallest natural number"
    while least > 0 do
      let k := least - 1
      let goalK ← Core.betaReduce (mkApp P (toExpr k))
      match ← tryProve goalK (withRegistered proveClosed) with
      | none => least := k
      | some m =>
        let refuted := (← tryProve (mkNot goalK) (evalTactic (← `(tactic| norm_num)))).isNone
        evidence := if refuted then m!"at n = {k} the claim is false (refuted by norm_num)"
          else m!"at n = {k} it is not certified: {m}"
        break
    -- 3. the reported statement, proved again
    let final ← run least
    let ms := (← IO.monoMsNow) - t0
    match final with
    | none =>
      logInfo m!"least certified N = {least} for {P}: `∀ n ≥ {least}, P n` \
        is proved by `eventually_bound` (doubling found N₀ = {N0}); {evidence}. ({ms} ms)"
    | some m =>
      logInfo m!"certified N = {N0} (the points down to {least} hold, but `eventually_bound` from \
        {least} failed: {m}); {evidence}. ({ms} ms)"

end RealFP.EventualTactic
