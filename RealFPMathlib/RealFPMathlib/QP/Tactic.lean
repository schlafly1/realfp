/-
`realfp_qp`: certified bounds for convex QPs and SOCPs (`docs/Optimization.md`). For a closed
`P : RatQP` it proves

* `∀ x, P.lp.inBox x → P.feasible x → B ≤ P.objVal x`
* `¬ ∃ x, P.lp.inBox x ∧ P.feasible x`
* `P.minVal ∈ Set.Icc A B`

with `A`, `B` rational numerals. The certificate (`realfp-qp-cert 1`) comes from
`(cert := "file")` (relative to the current file; written by the tool when missing), an inline
text or `String` constant, or the `realfp-qp` tool (`qp/realfp_qp.py`, Clarabel via cvxpy;
`$REALFP_QP`, `$REALFP_QP_PYTHON`). The check runs by `native_decide`.
-/
import RealFPMathlib.QP.Basic
import RealFPMathlib.MILP.Tactic

open Lean Meta Elab Tactic

namespace RealFP.QP

open RealFP.LP.F

theorem ge_of_checkQP_w {P : RatQP} {C : QCert} {v : ℚ} {B : ℝ} (h : checkQP P C v = true)
    (hB : B ≤ (v : ℝ)) : ∀ x, P.lp.inBox x → P.feasible x → B ≤ P.objVal x :=
  fun _ hb hf => hB.trans (ge_of_checkQP h hb hf)

theorem minVal_mem_w {P : RatQP} {C : QCert} {x : Array ℚ} {a b : ℚ} {A B : ℝ}
    (h1 : checkQP P C a = true) (h2 : checkPointQP P x b = true) (hA : A ≤ (a : ℝ))
    (hB : (b : ℝ) ≤ B) : P.minVal ∈ Set.Icc A B :=
  Set.Icc_subset_Icc hA hB (minVal_mem_of_check h1 h2)

namespace Tac

open RealFP.SOS.Tac (relPath)
open RealFP.MILP.Tac (findOptTool proveNum ratR)

def runTool (data : String) (args : Array String) : MetaM String := do
  let some (cmd, pre) ← findOptTool "REALFP_QP" "REALFP_QP_PYTHON" "realfp-qp"
      ["qp", "realfp_qp.py"] | throwError
    "realfp_qp: no certificate given and the realfp-qp tool was not found. Set REALFP_QP to \
     qp/realfp_qp.py (and REALFP_QP_PYTHON to a Python 3 with cvxpy and clarabel), or give \
     (cert := …); see docs/Optimization.md"
  let (h, path) ← IO.FS.createTempFile
  h.putStr data; h.flush
  try RealFP.LP.Tac.runProc "realfp_qp" "REALFP_QP" "REALFP_QP_PYTHON" cmd
        (pre ++ #[path.toString] ++ args)
  finally IO.FS.removeFile path

inductive Goal
  | ge (P B : Expr) | inf (P : Expr) | minMem (P A B : Expr)

def Goal.P : Goal → Expr
  | .ge P _ | .inf P | .minMem P _ _ => P

/-- `P` from `RatLP.inBox (RatQP.lp P) x`. -/
def qpOfInBox? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``RatLP.inBox 2 && (e.getArg! 0).isAppOfArity ``RatQP.lp 1 then
    some ((e.getArg! 0).appArg!)
  else none

def goalShape? (tgt : Expr) : MetaM (Option Goal) := do
  let tgt ← instantiateMVars tgt
  if tgt.isAppOfArity ``Not 1 then
    let e := tgt.appArg!
    if e.isAppOfArity ``Exists 2 then
      if let .lam _ _ body _ := e.appArg! then
        if body.isAppOfArity ``And 2 then
          if let some P := qpOfInBox? (body.getArg! 0) then return some (.inf P)
    return none
  match tgt.getAppFnArgs with
  | (``Membership.mem, #[_, _, _, s, a]) =>
    let (s, a) := if s.isAppOfArity ``Set.Icc 4 then (s, a) else (a, s)
    unless s.isAppOfArity ``Set.Icc 4 do return none
    if a.isAppOfArity ``RatQP.minVal 1 then return some (.minMem a.appArg! (s.getArg! 2) (s.getArg! 3))
    return none
  | _ =>
  unless tgt.isForall do return none
  forallTelescopeReducing tgt fun xs concl => do
    unless xs.size == 3 do return none
    let some P := qpOfInBox? (← inferType xs[1]!) | return none
    let isObj (e : Expr) := e.isAppOfArity ``RatQP.objVal 2
    match (← instantiateMVars concl).getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) => return if isObj b then some (.ge P a) else none
    | (``GE.ge, #[_, _, a, b]) => return if isObj a then some (.ge P b) else none
    | _ => return none

unsafe def evalQPUnsafe (P : Expr) : MetaM RatQP := evalExpr RatQP (mkConst ``RatQP) P
@[implemented_by evalQPUnsafe] opaque evalQP (P : Expr) : MetaM RatQP

def proveTrue (e : Expr) : TacticM Expr := do
  let hc ← mkFreshExprMVar (← mkEq e (mkConst ``Bool.true))
  let gs ← Tactic.run hc.mvarId! (evalTactic (← `(tactic| native_decide)))
  unless gs.isEmpty do throwError "realfp_qp: the certificate check did not close"
  return hc

structure Cfg where
  cert : Option String := none
  timing : Bool := false

def core (cfg : Cfg) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  let some g ← goalShape? tgt | throwError "realfp_qp: unsupported goal (see docs/Optimization.md)"
  let P := g.P
  if P.hasFVar || P.hasMVar then throwError "realfp_qp: the problem must be a closed term"
  let t0 ← IO.monoMsNow
  let Pv ← evalQP P
  let args := match g with
    | .inf _ => #["--sense", "inf"]
    | .ge .. => #["--no-point"]
    | _ => #[]
  let certTxt ← match cfg.cert with
    | some s =>
      if (s.splitOn "realfp-qp-cert").length > 1 then pure s else do
        let f ← relPath s
        if ← f.pathExists then IO.FS.readFile f
        else
          let t ← runTool Pv.toText args
          IO.FS.writeFile f t
          logInfo m!"realfp_qp: certificate written to {s}"
          pure t
    | none => runTool Pv.toText args
  let t1 ← IO.monoMsNow
  let C := parseQCert certTxt
  let CE := mkApp (mkConst ``parseQCert) (mkStrLit certTxt)
  let v := (certRat? "bound" certTxt).getD 0
  let vE := toExpr v
  let pf ← match g with
    | .inf _ => do
      unless checkInfQP Pv C v do throwError "realfp_qp: the infeasibility certificate does not check"
      let h ← proveTrue (mkApp3 (mkConst ``checkInfQP) P CE vE)
      mkAppOptM ``not_exists_of_checkInfQP #[P, CE, vE, h]
    | .ge _ B => do
      unless checkQP Pv C v do
        throwError "realfp_qp: the certificate does not check (bound {v})"
      let h ← proveTrue (mkApp3 (mkConst ``checkQP) P CE vE)
      let hB ← proveNum (← mkAppM ``LE.le #[B, ← ratR v])
      mkAppOptM ``ge_of_checkQP_w #[P, CE, vE, B, h, hB]
    | .minMem _ A B => do
      unless checkQP Pv C v do
        throwError "realfp_qp: the certificate does not check (bound {v})"
      let some x := certPointQ? certTxt | throwError "realfp_qp: the certificate has no point"
      let b := (certRat? "value" certTxt).getD 0
      unless checkPointQP Pv x b do throwError "realfp_qp: the feasible point does not check"
      let h1 ← proveTrue (mkApp3 (mkConst ``checkQP) P CE vE)
      let h2 ← proveTrue (mkApp3 (mkConst ``checkPointQP) P (toExpr x) (toExpr b))
      let hA ← proveNum (← mkAppM ``LE.le #[A, ← ratR v])
      let hB ← proveNum (← mkAppM ``LE.le #[← ratR b, B])
      mkAppOptM ``minVal_mem_w #[P, CE, toExpr x, vE, toExpr b, A, B, h1, h2, hA, hB]
  let t2 ← IO.monoMsNow
  unless ← isDefEq (← inferType pf) tgt do
    throwError "realfp_qp: internal error (proof type mismatch)"
  if cfg.timing then
    logInfo m!"realfp_qp: certificate {t1 - t0} ms, check {t2 - t1} ms"
  goal.assign pf
  replaceMainGoal []

declare_syntax_cat qpOpt
syntax "(" ident " := " str ")" : qpOpt
syntax "(" ident " := " ident ")" : qpOpt

/-- `realfp_qp`, `realfp_qp (cert := "file.cert")` (or inline text, or a `String` constant),
    `realfp_qp (timing := true)`. -/
syntax (name := realfpQp) "realfp_qp" (ppSpace qpOpt)* : tactic

def parseOpts (opts : Array (TSyntax `qpOpt)) : TacticM Cfg := do
  let mut c : Cfg := {}
  for o in opts do
    match o with
    | `(qpOpt| (cert := $s:str)) => c := { c with cert := some s.getString }
    | `(qpOpt| ($k:ident := $v:ident)) =>
      if k.getId == `cert then
        let e ← Term.elabTerm v (some (mkConst ``String))
        let s ← unsafe evalExpr String (mkConst ``String) (← instantiateMVars e)
        c := { c with cert := some s }
        continue
      let b ← match v.getId with
        | `true => pure true
        | `false => pure false
        | _ => throwError "realfp_qp: expected true or false"
      match k.getId with
      | `timing => c := { c with timing := b }
      | _ => throwError "realfp_qp: unknown option {k.getId}"
    | _ => throwError "realfp_qp: bad option"
  return c

elab_rules : tactic
  | `(tactic| realfp_qp $opts:qpOpt*) => do core (← parseOpts opts)

end Tac

end RealFP.QP
