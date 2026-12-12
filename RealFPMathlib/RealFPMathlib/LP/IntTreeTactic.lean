/-
`realfp_lp` for interval split trees with extra rows (`docs/LP.md`, "Split trees with extra
rows"; `RealFPMathlib/LP/IntTree.lean`).

Two goal shapes, for a closed `D : IntLP`:

1. The tree in the goal (any closed `T : ITree`; no certificate option needed):

   * `∀ a b, D.Encl a b → T.Oblig (fun x => S x ∧ D.inBox x ∧ D.feasibleWith a b x) → ¬ ∃ x, S x ∧ D.inBox x ∧ D.feasibleWith a b x`
   * the same without `S`, or with `T.ObligRoot`

   The tactic checks `checkITree D T` by `native_decide` and applies the matching theorem.

2. The plain interval goal, with a `realfp-ilpt-cert 1` certificate (`(cert := "file")` or inline):

   * `∀ a b, D.Encl a b → ¬ ∃ x, S x ∧ D.inBox x ∧ D.feasibleWith a b x` (or without `S`)

   The tactic turns the certificate into an explicit `ITree` term (rows as rational literals;
   point rows as `IRow.ofRat a t`), checks it, introduces `a b` and the enclosure hypothesis, and
   leaves the obligations of the `splitRows` nodes as goals, in preorder (left side, then right
   side, at each node), each of the form
   `∀ x, (case) → lin a x ≤ t → RowsHold rows x` (resp. `t ≤ lin a x`).
-/
import RealFPMathlib.LP.IntTree
import RealFPMathlib.LP.BatchTactic

open Lean Meta Elab Tactic

namespace RealFP.LP.F

namespace Tac

open RealFP.SOS.Tac (relPath)

/-! ### Explicit tree terms -/

/-- A rational literal (Lean source). -/
def ratSrc (q : Rat) : String :=
  if q.den == 1 then s!"({q.num} : Rat)" else s!"({q.num}/{q.den} : Rat)"

def formSrc (a : List (Nat × Rat)) : String :=
  "[" ++ ", ".intercalate (a.map fun p => s!"({p.1}, {ratSrc p.2})") ++ "]"

/-- An extra row (Lean source): `IRow.ofRat a t` for a point `≤` row, else `IRow.mk`. -/
def irowSrc (r : IRow) : String :=
  if !r.eq && r.lo == r.hi && r.es.all (fun p => p.2.1 == p.2.2) then
    s!"(RealFP.LP.F.IRow.ofRat {formSrc (r.es.map fun p => (p.1, p.2.1))} {ratSrc r.lo})"
  else
    s!"(RealFP.LP.F.IRow.mk [{", ".intercalate (r.es.map fun p =>
      s!"({p.1}, {ratSrc p.2.1}, {ratSrc p.2.2})")}] {ratSrc r.lo} {ratSrc r.hi} {r.eq})"

def rowsSrc (rs : List IRow) : String := "[" ++ ", ".intercalate (rs.map irowSrc) ++ "]"

/-- The tree as Lean source (leaves as `parseFloats "HEX …"`). -/
def itreeSrc : ITree → String
  | .leaf y => s!"(RealFP.LP.F.ITree.leaf (RealFP.LP.F.parseFloats \"{hexOf y}\"))"
  | .split a t l r => s!"(RealFP.LP.F.ITree.split {formSrc a} {ratSrc t} {itreeSrc l} {itreeSrc r})"
  | .splitRows a t rL l rR r =>
    s!"(RealFP.LP.F.ITree.splitRows {formSrc a} {ratSrc t} {rowsSrc rL} {itreeSrc l} {rowsSrc rR} {itreeSrc r})"

/-- Elaborate the explicit tree term. -/
def elabITree (T : ITree) : TacticM Expr := do
  let src := itreeSrc T
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "realfp_lp: internal error (tree term does not parse: {e})"
  let e ← Tactic.elabTermEnsuringType stx (mkConst ``ITree)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

unsafe def evalITreeUnsafe (T : Expr) : MetaM ITree := evalExpr ITree (mkConst ``ITree) T
@[implemented_by evalITreeUnsafe] opaque evalITree (T : Expr) : MetaM ITree

def ilptText? (cfg : RealFP.LP.Tac.LCfg) : MetaM (Option String) := do
  let some s := cfg.cert | return none
  if (s.splitOn "realfp-ilpt-cert").length > 1 then return some s
  if lpfInline s || s.trimAscii.toString.startsWith "split" then return none
  let f ← relPath s
  unless ← f.pathExists do return none
  let t ← IO.FS.readFile f
  if (t.splitOn "realfp-ilpt-cert").length > 1 then return some t else return none

/-- `checkITree D T = true` by `native_decide`, with the first failing leaf on failure. -/
def checkITreeProof (D TE : Expr) (Dv : Unit → MetaM IntLP) (Tv : ITree) : TacticM Expr := do
  try nativeTrue (mkApp2 (mkConst ``checkITree) D TE) catch _ => do
    match itreeFail (← Dv ()) Tv with
    | some (k, b) => throwError "realfp_lp: leaf {k} (0-based, preorder) of the split tree does not \
        check (index, sign or bound: its bound is about {b}; infeasibility needs a negative bound)"
    | none => throwError "realfp_lp: the split tree does not check"

/-- The interval data `D` of a goal `∀ a b, IntLP.Encl D a b → …`. -/
def encl? (tgt : Expr) : MetaM (Option Expr) := do
  let tgt ← instantiateMVars tgt
  unless tgt.isForall do return none
  forallBoundedTelescope tgt (some 3) fun xs _ => do
    unless xs.size == 3 do return none
    let h ← inferType xs[2]!
    unless h.isAppOfArity ``IntLP.Encl 3 do return none
    return some (h.getArg! 0)

/-- The tree `T` of a goal `∀ a b, D.Encl a b → T.Oblig P → …` (or `ObligRoot`). -/
def obligTree? (tgt : Expr) : MetaM (Option Expr) := do
  let tgt ← instantiateMVars tgt
  forallBoundedTelescope tgt (some 4) fun xs _ => do
    unless xs.size == 4 do return none
    let h ← inferType xs[3]!
    if h.isAppOfArity ``ITree.Oblig 2 then return some (h.getArg! 1)
    if h.isAppOfArity ``ITree.ObligRoot 2 then return some (h.getArg! 1)
    return none

/-- The type `(ℕ → ℝ) → Prop` of a model predicate. -/
def predTy : Expr :=
  mkForall `x .default (mkForall `i .default (mkConst ``Nat) (mkConst ``Real)) (mkSort Level.zero)

/-- Try the candidate proofs in order; the first whose type matches the goal. -/
def closeWith (goal : MVarId) (tgt : Expr) (cands : List (MetaM Expr)) : MetaM Bool := do
  for c in cands do
    let s ← saveState
    let pf ← c
    if ← isDefEq (← inferType pf) tgt then
      goal.assign (← instantiateMVars pf)
      return true
    s.restore
  return false

def logTree (cfg : RealFP.LP.Tac.LCfg) (Dv : Unit → MetaM IntLP) (Tv : ITree) (ms : Nat) :
    MetaM Unit := do
  if cfg.showBound then
    logInfo m!"realfp_lp: split tree with {Tv.leaves} leaves (depth {Tv.depth}, {Tv.extraRows} extra \
      rows); checked leaf bounds: {itreeBounds (← Dv ()) Tv}"
  if cfg.timing then
    logInfo m!"realfp_lp (split tree with extra rows): {Tv.leaves} leaves, depth {Tv.depth}: \
      native_decide check {ms} ms"

/-- Shape 1: the tree is in the goal. -/
def itreeGoalCore (cfg : RealFP.LP.Tac.LCfg) (D TE : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  if D.hasFVar || D.hasMVar || TE.hasFVar || TE.hasMVar then
    throwError "realfp_lp: the LP data and the tree must be closed terms"
  let Dv : Unit → MetaM IntLP := fun _ => Tac.evalIntLP D
  let Tv ← evalITree TE
  let t0 ← IO.monoMsNow
  let hc ← checkITreeProof D TE Dv Tv
  let t1 ← IO.monoMsNow
  let S ← mkFreshExprMVar predTy
  let ok ← closeWith goal tgt [
    pure (mkApp3 (mkConst ``IntLP.not_exists_of_checkITree) D TE hc),
    pure (mkApp4 (mkConst ``IntLP.not_exists_of_checkITree_on) D TE hc S),
    pure (mkApp4 (mkConst ``IntLP.not_exists_of_checkITree_root) D TE hc S)]
  unless ok do throwError "realfp_lp: the goal does not match not_exists_of_checkITree(_on/_root)"
  logTree cfg Dv Tv (t1 - t0)
  replaceMainGoal []

/-- Shape 2: a plain interval goal and a `realfp-ilpt-cert 1` certificate; the obligations are
    left as goals. -/
def itreeCertCore (cfg : RealFP.LP.Tac.LCfg) (D : Expr) (txt : String) : TacticM Unit := do
  let goal ← getMainGoal
  if D.hasFVar || D.hasMVar then throwError "realfp_lp: the LP data must be a closed term"
  let some Tv := parseITree? txt
    | throwError "realfp_lp: bad split-tree certificate (realfp-ilpt-cert 1)"
  let TE ← goal.withContext (elabITree Tv)
  let Dv : Unit → MetaM IntLP := fun _ => Tac.evalIntLP D
  let t0 ← IO.monoMsNow
  let hc ← goal.withContext (checkITreeProof D TE Dv Tv)
  let t1 ← IO.monoMsNow
  let (fvs, g) ← goal.introN 3 [`a, `b, `henc]
  let gs ← g.withContext do
    let a := mkFVar fvs[0]!
    let b := mkFVar fvs[1]!
    let he := mkFVar fvs[2]!
    let S ← mkFreshExprMVar predTy
    let cands : List (MetaM Expr) := [
      pure (mkApp6 (mkConst ``IntLP.not_exists_of_checkITree) D TE hc a b he),
      pure (mkApp7 (mkConst ``IntLP.not_exists_of_checkITree_on) D TE hc S a b he)]
    let mut res : Option (List MVarId) := none
    for c in cands do
      if res.isSome then continue
      let s ← saveState
      try
        let pf ← c
        res := some (← g.apply pf)
      catch _ => s.restore
    match res with
    | some gs => pure gs
    | none => throwError "realfp_lp: the goal is not ∀ a b, D.Encl a b → ¬ ∃ x, [S x ∧] D.inBox x ∧ \
        D.feasibleWith a b x"
  -- unfold the obligations and split them
  let mut out : List MVarId := []
  for og in gs do
    let r ← Tactic.run og (evalTactic (← `(tactic|
      (dsimp only [RealFP.LP.F.ITree.Oblig]
       repeat' (first | exact True.intro | apply And.intro)))))
    out := out ++ r
  logTree cfg Dv Tv (t1 - t0)
  replaceMainGoal out

@[tactic RealFP.LP.Tac.realfpLp] def evalRealfpLpITree : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_lp $opts:lpOpt*) =>
    let tgt ← getMainTarget
    let some D ← encl? tgt | throwUnsupportedSyntax
    if let some TE ← obligTree? tgt then
      itreeGoalCore (← RealFP.LP.Tac.parseOpts opts) D TE
    else
      let cfg ← RealFP.LP.Tac.parseOpts opts
      match ← ilptText? cfg with
      | some txt => itreeCertCore cfg D txt
      | none => throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

end Tac

end RealFP.LP.F
