/-
`realfp_milp`: mixed-integer LP bounds from branch-and-bound certificates
(`docs/Optimization.md`). For a closed `P : RatMILP` it proves

* `∀ x, P.inBox x → P.feasible x → P.integral x → P.objVal x ≤ b`   (and `b ≤ P.objVal x`)
* `¬ ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x`
* `P.optVal ∈ Set.Icc a b`, `P.optVal = b`, `P.minVal ∈ Set.Icc a b`, `P.minVal = b`

with `a`, `b` rational numerals. The certificate (`realfp-milp-cert 1`) comes from
`(cert := "file")` (relative to the current file; written by the tool when missing) or from the
`realfp-milp` tool (`milp/realfp_milp.py`; `$REALFP_MILP`, `$REALFP_MILP_PYTHON`). Float mode
(default) checks the tree by `native_decide`; `(exact := true)` uses rational duals and
`decide +kernel` (standard axioms only; `P` must then be a term the kernel can evaluate, such as
a structure literal, not `parseMILP (include_str …)`).
-/
import RealFPMathlib.MILP.Basic
import RealFPMathlib.LP.FloatTactic

open Lean Meta Elab Tactic

namespace RealFP.MILP

open RealFP.LP.F

/-! ### Forms with real bounds (used by the tactic) -/

theorem le_of_checkF_w {P : RatMILP} {io : Bool} {v : ℚ} {T : BB FloatArray} {B : ℝ}
    (h : checkF P false io v T = true) (hB : (v : ℝ) ≤ B) :
    ∀ x, P.inBox x → P.feasible x → P.integral x → P.objVal x ≤ B :=
  fun x hb hf hi => (le_of_checkF h x hb hf hi).trans hB

theorem ge_of_checkF_w {P : RatMILP} {io : Bool} {v : ℚ} {T : BB FloatArray} {B : ℝ}
    (h : checkF P true io v T = true) (hB : B ≤ (v : ℝ)) :
    ∀ x, P.inBox x → P.feasible x → P.integral x → B ≤ P.objVal x :=
  fun x hb hf hi => hB.trans (ge_of_checkF h x hb hf hi)

theorem le_of_checkQT_w {P : RatMILP} {io : Bool} {v : ℚ} {T : BB (Array ℚ)} {B : ℝ}
    (h : checkQT P false io v T = true) (hB : (v : ℝ) ≤ B) :
    ∀ x, P.inBox x → P.feasible x → P.integral x → P.objVal x ≤ B :=
  fun x hb hf hi => (le_of_checkQT h x hb hf hi).trans hB

theorem ge_of_checkQT_w {P : RatMILP} {io : Bool} {v : ℚ} {T : BB (Array ℚ)} {B : ℝ}
    (h : checkQT P true io v T = true) (hB : B ≤ (v : ℝ)) :
    ∀ x, P.inBox x → P.feasible x → P.integral x → B ≤ P.objVal x :=
  fun x hb hf hi => hB.trans (ge_of_checkQT h x hb hf hi)

theorem optVal_mem_w {P : RatMILP} {a v : ℚ} {A B : ℝ}
    (h1 : ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x ∧ (a : ℝ) ≤ P.objVal x)
    (h2 : ∀ x, P.inBox x → P.feasible x → P.integral x → P.objVal x ≤ v)
    (hA : A ≤ (a : ℝ)) (hB : (v : ℝ) ≤ B) : P.optVal ∈ Set.Icc A B :=
  Set.Icc_subset_Icc hA hB (optVal_mem h1 h2)

theorem minVal_mem_w {P : RatMILP} {a v : ℚ} {A B : ℝ}
    (h1 : ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x ∧ P.objVal x ≤ (a : ℝ))
    (h2 : ∀ x, P.inBox x → P.feasible x → P.integral x → (v : ℝ) ≤ P.objVal x)
    (hA : A ≤ (v : ℝ)) (hB : (a : ℝ) ≤ B) : P.minVal ∈ Set.Icc A B :=
  Set.Icc_subset_Icc hA hB (minVal_mem h1 h2)

theorem optVal_eq_w {P : RatMILP} {a v : ℚ} {B : ℝ}
    (h1 : ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x ∧ (a : ℝ) ≤ P.objVal x)
    (h2 : ∀ x, P.inBox x → P.feasible x → P.integral x → P.objVal x ≤ v)
    (hA : (a : ℝ) = B) (hB : (v : ℝ) = B) : P.optVal = B := by
  have := optVal_mem h1 h2
  exact le_antisymm (hB ▸ this.2) (hA ▸ this.1)

theorem minVal_eq_w {P : RatMILP} {a v : ℚ} {B : ℝ}
    (h1 : ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x ∧ P.objVal x ≤ (a : ℝ))
    (h2 : ∀ x, P.inBox x → P.feasible x → P.integral x → (v : ℝ) ≤ P.objVal x)
    (hA : (a : ℝ) = B) (hB : (v : ℝ) = B) : P.minVal = B := by
  have := minVal_mem h1 h2
  exact le_antisymm (hA ▸ this.2) (hB ▸ this.1)

namespace Tac

open RealFP.SOS.Tac (ratOf? relPath)

/-- Command (and leading arguments) of an optimization tool: `$env` (a program or `.py` script
    run with `$pyEnv`, default `python3`), `exe` on `PATH`, or the script in the source tree. -/
def findOptTool (env pyEnv exe : String) (script : List String) :
    IO (Option (String × Array String)) := do
  let py := (← IO.getEnv pyEnv).getD "python3"
  if let some p ← IO.getEnv env then
    if ← System.FilePath.pathExists p then
      return some (if p.endsWith ".py" then (py, #[p]) else (p, #[]))
  if let some path ← IO.getEnv "PATH" then
    for d in path.splitOn ":" do
      let p := System.FilePath.mk d / exe
      if ← p.pathExists then return some (p.toString, #[])
  let sp ← Lean.searchPathRef.get
  for d in sp do
    for up in [["..", "..", "..", "..", ".."], ["..", "..", "..", "..", "..", "..", "..", ".."]] do
      let p := script.foldl (· / ·) (up.foldl (· / ·) d)
      if ← p.pathExists then return some (py, #[p.toString])
  return none

/-- Run the `realfp-milp` tool on data text. -/
def runTool (data : String) (args : Array String) : MetaM String := do
  let some (cmd, pre) ← findOptTool "REALFP_MILP" "REALFP_MILP_PYTHON" "realfp-milp"
      ["milp", "realfp_milp.py"] | throwError
    "realfp_milp: no certificate given and the realfp-milp tool was not found. Set REALFP_MILP to \
     milp/realfp_milp.py (and REALFP_MILP_PYTHON to a Python 3 with scipy), or give (cert := …); \
     see docs/Optimization.md"
  let (h, path) ← IO.FS.createTempFile
  h.putStr data; h.flush
  try RealFP.LP.Tac.runProc "realfp_milp" "REALFP_MILP" "REALFP_MILP_PYTHON" cmd
        (pre ++ #[path.toString] ++ args)
  finally IO.FS.removeFile path

inductive Goal
  | le (P B : Expr) | ge (P B : Expr) | inf (P : Expr)
  | optMem (P A B : Expr) | optEq (P B : Expr) | minMem (P A B : Expr) | minEq (P B : Expr)

def Goal.P : Goal → Expr
  | .le P _ | .ge P _ | .inf P | .optMem P _ _ | .optEq P _ | .minMem P _ _ | .minEq P _ => P

/-- `true` for goals proved by a tree for `-c` (lower bounds / minima). -/
def Goal.isGe : Goal → Bool
  | .ge .. | .minMem .. | .minEq .. => true
  | _ => false

def goalShape? (tgt : Expr) : MetaM (Option Goal) := do
  let tgt ← instantiateMVars tgt
  if tgt.isAppOfArity ``Not 1 then
    let e := tgt.appArg!
    if e.isAppOfArity ``Exists 2 then
      if let .lam _ _ body _ := e.appArg! then
        if body.isAppOfArity ``And 2 && (body.getArg! 0).isAppOfArity ``RatMILP.inBox 2 then
          return some (.inf ((body.getArg! 0).getArg! 0))
    return none
  match tgt.getAppFnArgs with
  | (``Eq, #[_, a, b]) =>
    if a.isAppOfArity ``RatMILP.optVal 1 then return some (.optEq a.appArg! b)
    if a.isAppOfArity ``RatMILP.minVal 1 then return some (.minEq a.appArg! b)
    return none
  | (``Membership.mem, #[_, _, _, s, a]) =>
    let (s, a) := if s.isAppOfArity ``Set.Icc 4 then (s, a) else (a, s)
    unless s.isAppOfArity ``Set.Icc 4 do return none
    if a.isAppOfArity ``RatMILP.optVal 1 then return some (.optMem a.appArg! (s.getArg! 2) (s.getArg! 3))
    if a.isAppOfArity ``RatMILP.minVal 1 then return some (.minMem a.appArg! (s.getArg! 2) (s.getArg! 3))
    return none
  | _ =>
  unless tgt.isForall do return none
  forallTelescopeReducing tgt fun xs concl => do
    unless xs.size == 4 do return none
    let hb ← inferType xs[1]!
    unless hb.isAppOfArity ``RatMILP.inBox 2 do return none
    let P := hb.getArg! 0
    let isObj (e : Expr) := e.isAppOfArity ``RatMILP.objVal 2
    match (← instantiateMVars concl).getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) =>
      if isObj a then return some (.le P b)
      if isObj b then return some (.ge P a)
      return none
    | (``GE.ge, #[_, _, a, b]) =>
      if isObj b then return some (.le P a)
      if isObj a then return some (.ge P b)
      return none
    | _ => return none

unsafe def evalMILPUnsafe (P : Expr) : MetaM RatMILP := evalExpr RatMILP (mkConst ``RatMILP) P
@[implemented_by evalMILPUnsafe] opaque evalMILP (P : Expr) : MetaM RatMILP

/-- The exact tree as a term. -/
def bbExprQ : BB (Array ℚ) → Expr
  | .leaf c => mkApp2 (mkConst ``BB.leaf) (mkApp (mkConst ``Array [Level.zero]) (mkConst ``Rat)) (toExpr c)
  | .empty => mkApp (mkConst ``BB.empty) (mkApp (mkConst ``Array [Level.zero]) (mkConst ``Rat))
  | .split j k l r => mkApp5 (mkConst ``BB.split) (mkApp (mkConst ``Array [Level.zero]) (mkConst ``Rat))
      (mkNatLit j) (toExpr k) (bbExprQ l) (bbExprQ r)

/-- Prove `e = true` by `native_decide` or `decide +kernel`. -/
def proveTrue (e : Expr) (exact : Bool) : TacticM Expr := do
  let hc ← mkFreshExprMVar (← mkEq e (mkConst ``Bool.true))
  let gs ← if exact then Tactic.run hc.mvarId! (evalTactic (← `(tactic| decide +kernel)))
    else Tactic.run hc.mvarId! (evalTactic (← `(tactic| native_decide)))
  unless gs.isEmpty do throwError "realfp_milp: the certificate check did not close"
  return hc

/-- Prove a real (in)equality between numerals by `norm_num`. -/
def proveNum (ty : Expr) : TacticM Expr := do
  let h ← mkFreshExprMVar ty
  let gs ← Tactic.run h.mvarId! (evalTactic (← `(tactic| norm_num)))
  unless gs.isEmpty do throwError "realfp_milp: could not prove {ty}"
  return h

def ratR (q : ℚ) : MetaM Expr := mkAppOptM ``Rat.cast #[mkConst ``Real, none, toExpr q]

structure Cfg where
  cert : Option String := none
  exact : Bool := false
  timing : Bool := false

def core (cfg : Cfg) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  let some g ← goalShape? tgt | throwError "realfp_milp: unsupported goal (see docs/Optimization.md)"
  let P := g.P
  if P.hasFVar || P.hasMVar then throwError "realfp_milp: the problem must be a closed term"
  let t0 ← IO.monoMsNow
  let Pv ← evalMILP P
  let sense := match g with | .inf _ => "inf" | g => if g.isGe then "ge" else "le"
  let mode := if cfg.exact then "exact" else "float"
  let certTxt ← match cfg.cert with
    | some s =>
      if (s.splitOn "realfp-milp-cert").length > 1 then pure s else do
        let f ← relPath s
        if ← f.pathExists then IO.FS.readFile f
        else
          let t ← runTool Pv.toText #["--sense", sense, "--mode", mode]
          IO.FS.writeFile f t
          logInfo m!"realfp_milp: certificate written to {s}"
          pure t
    | none => runTool Pv.toText #["--sense", sense, "--mode", mode]
  let t1 ← IO.monoMsNow
  let io := (certVal? "intobj" certTxt) == some 1
  let ioE := toExpr io
  let geE := toExpr g.isGe
  -- the tree check `chk : Bool` and its soundness theorem names
  let (chkE, okTree) : (Expr → Expr) × (ℚ → Bool) ← if cfg.exact then do
      let some T := parseTree? ratLeaf? certTxt | throwError "realfp_milp: cannot parse the exact tree"
      pure (fun (vE : Expr) => match g with
        | .inf _ => mkApp2 (mkConst ``checkInfQT) P (bbExprQ T)
        | _ => mkApp5 (mkConst ``checkQT) P geE ioE vE (bbExprQ T),
        fun (v : ℚ) => match g with
        | .inf _ => checkInfQT Pv T
        | _ => checkQT Pv g.isGe io v T)
    else do
      let some T := parseTree? floatLeaf? certTxt | throwError "realfp_milp: cannot parse the float tree"
      let TE := mkApp (mkConst ``certTreeF) (mkStrLit certTxt)
      pure (fun (vE : Expr) => match g with
        | .inf _ => mkApp2 (mkConst ``checkInfF) P TE
        | _ => mkApp5 (mkConst ``checkF) P geE ioE vE TE,
        fun (v : ℚ) => match g with
        | .inf _ => checkInfF Pv T
        | _ => checkF Pv g.isGe io v T)
  let v := (certVal? "bound" certTxt).getD 0
  unless okTree v do
    throwError "realfp_milp: the certificate does not check (sense {sense}, bound {v})"
  let vE := toExpr v
  let hT ← proveTrue (chkE vE) cfg.exact
  let t2 ← IO.monoMsNow
  let sfx := if cfg.exact then "QT" else "F"
  let treeThm (ge : Bool) := (if ge then `RealFP.MILP.ge_of_check else `RealFP.MILP.le_of_check).appendAfter sfx
  -- the universal statement for the tree's own bound
  let treePf : MetaM Expr := mkAppOptM (treeThm g.isGe) #[P, ioE, vE, none, hT]
  let pointPf (geq : Bool) : TacticM (Expr × ℚ) := do
    let some x := certPoint? certTxt | throwError "realfp_milp: the certificate has no point"
    let a := (certVal? "value" certTxt).getD 0
    let ck := if geq then mkApp3 (mkConst ``checkPointLe) P (toExpr x) (toExpr a)
      else mkApp3 (mkConst ``checkPoint) P (toExpr x) (toExpr a)
    unless (if geq then checkPointLe Pv x a else checkPoint Pv x a) do
      throwError "realfp_milp: the incumbent point does not check"
    let h ← proveTrue ck cfg.exact
    let thm := if geq then ``exists_of_checkPointLe else ``exists_of_checkPoint
    return (← mkAppOptM thm #[P, toExpr x, toExpr a, h], a)
  let pf ← match g with
    | .inf _ => do
      let thm := if cfg.exact then ``infeasible_of_checkInfQT else ``infeasible_of_checkInfF
      mkAppOptM thm #[P, none, hT]
    | .le _ B => do
      let hB ← proveNum (← mkAppM ``LE.le #[← ratR v, B])
      mkAppOptM ((`RealFP.MILP.le_of_check).appendAfter (sfx ++ "_w")) #[P, ioE, vE, none, B, hT, hB]
    | .ge _ B => do
      let hB ← proveNum (← mkAppM ``LE.le #[B, ← ratR v])
      mkAppOptM ((`RealFP.MILP.ge_of_check).appendAfter (sfx ++ "_w")) #[P, ioE, vE, none, B, hT, hB]
    | .optMem _ A B => do
      let (h1, a) ← pointPf false
      let hA ← proveNum (← mkAppM ``LE.le #[A, ← ratR a])
      let hB ← proveNum (← mkAppM ``LE.le #[← ratR v, B])
      mkAppOptM ``optVal_mem_w #[P, toExpr a, vE, A, B, h1, ← treePf, hA, hB]
    | .minMem _ A B => do
      let (h1, a) ← pointPf true
      let hA ← proveNum (← mkAppM ``LE.le #[A, ← ratR v])
      let hB ← proveNum (← mkAppM ``LE.le #[← ratR a, B])
      mkAppOptM ``minVal_mem_w #[P, toExpr a, vE, A, B, h1, ← treePf, hA, hB]
    | .optEq _ B => do
      let (h1, a) ← pointPf false
      let hA ← proveNum (← mkEq (← ratR a) B)
      let hB ← proveNum (← mkEq (← ratR v) B)
      mkAppOptM ``optVal_eq_w #[P, toExpr a, vE, B, h1, ← treePf, hA, hB]
    | .minEq _ B => do
      let (h1, a) ← pointPf true
      let hA ← proveNum (← mkEq (← ratR a) B)
      let hB ← proveNum (← mkEq (← ratR v) B)
      mkAppOptM ``minVal_eq_w #[P, toExpr a, vE, B, h1, ← treePf, hA, hB]
  unless ← isDefEq (← inferType pf) tgt do
    throwError "realfp_milp: internal error (proof type mismatch)"
  if cfg.timing then
    logInfo m!"realfp_milp ({mode}): certificate {t1 - t0} ms, tree check {t2 - t1} ms"
  goal.assign pf
  replaceMainGoal []

declare_syntax_cat milpOpt
syntax "(" ident " := " str ")" : milpOpt
syntax "(" ident " := " ident ")" : milpOpt

/-- `realfp_milp`, `realfp_milp (cert := "file.cert")` (or a `String` constant holding the text), `realfp_milp (exact := true)`,
    `realfp_milp (timing := true)`. -/
syntax (name := realfpMilp) "realfp_milp" (ppSpace milpOpt)* : tactic

def parseOpts (opts : Array (TSyntax `milpOpt)) : TacticM Cfg := do
  let mut c : Cfg := {}
  for o in opts do
    match o with
    | `(milpOpt| (cert := $s:str)) => c := { c with cert := some s.getString }
    | `(milpOpt| ($k:ident := $v:ident)) =>
      if k.getId == `cert then
        -- a `String` constant holding the certificate text
        let e ← Term.elabTerm v (some (mkConst ``String))
        let s ← unsafe evalExpr String (mkConst ``String) (← instantiateMVars e)
        c := { c with cert := some s }
        continue
      let b ← match v.getId with
        | `true => pure true
        | `false => pure false
        | _ => throwError "realfp_milp: expected true or false"
      match k.getId with
      | `exact => c := { c with exact := b }
      | `timing => c := { c with timing := b }
      | _ => throwError "realfp_milp: unknown option {k.getId}"
    | _ => throwError "realfp_milp: bad option"
  return c

elab_rules : tactic
  | `(tactic| realfp_milp $opts:milpOpt*) => do core (← parseOpts opts)

end Tac

end RealFP.MILP
