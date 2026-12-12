/-
Tactic support for the floating-point LP certificates (`docs/LP.md`, phase 2).

For a closed `D : RatLP` (for example `RatLP.parse (include_str "big.lp")` or
`randomLP 500 500 10 5`), `realfp_lp` (or `realfp_lpf`) proves

* `∀ x, D.inBox x → D.feasible x → D.objVal x ≤ v`   (`le_of_check`)
* `∀ x, D.inBox x → D.feasible x → D.objVal x < v`   (`lt_of_checkLt`)
* `∀ x, D.inBox x → D.feasible x → v ≤ D.objVal x`   (`ge_of_checkGe`)
* `¬ ∃ x, D.inBox x ∧ D.feasible x`                  (`not_exists_of_checkInf`)

with `v` a rational numeral (`(v : ℝ)` of `v : ℚ`, or any real numeral `norm_num` evaluates).
The binary64 dual vector comes from `(cert := "file")` (a `realfp-lpf-cert 1` file, path
relative to the current file; written by the tool when missing), inline `(cert := "y HEX …")`,
or the `realfp-lp` tool (`lp/realfp_lp.py`: HiGHS via scipy when installed, else a built-in
float simplex; `$REALFP_LP_PYTHON` picks the Python). The check runs by `native_decide`.
-/
import RealFPMathlib.LP.Float
import RealFPMathlib.LP.Point
import RealFPMathlib.LP.Tactic
import RealFPMathlib.Trust

open Lean Meta Elab Tactic

namespace RealFP.LP.F

namespace Tac

open RealFP.SOS.Tac (ratOf? relPath)

inductive Sense | le | lt | ge | inf
  deriving BEq, Inhabited

def Sense.toolArg : Sense → String
  | .le | .lt => "le"
  | .ge => "ge"
  | .inf => "inf"

/-- The shape of a float-LP goal: `(D, sense, bound expression b : ℝ)`. -/
def goalShape? (tgt : Expr) : MetaM (Option (Expr × Sense × Option Expr)) := do
  let tgt ← instantiateMVars tgt
  if tgt.isAppOfArity ``Not 1 then
    let e := tgt.appArg!
    if e.isAppOfArity ``Exists 2 then
      match e.appArg! with
      | .lam _ _ body _ =>
        if body.isAppOfArity ``And 2 && (body.getArg! 0).isAppOfArity ``RatLP.inBox 2 then
          return some ((body.getArg! 0).getArg! 0, .inf, none)
        return none
      | _ => return none
    return none
  unless tgt.isForall do return none
  forallTelescopeReducing tgt fun xs concl => do
    unless xs.size == 3 do return none
    let hb ← inferType xs[1]!
    unless hb.isAppOfArity ``RatLP.inBox 2 do return none
    let D := hb.getArg! 0
    let concl ← instantiateMVars concl
    let isObj (e : Expr) := e.isAppOfArity ``RatLP.objVal 2
    match concl.getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) =>
      if isObj a then return some (D, .le, some b)
      if isObj b then return some (D, .ge, some a)
      return none
    | (``GE.ge, #[_, _, a, b]) =>
      if isObj b then return some (D, .le, some a)
      if isObj a then return some (D, .ge, some b)
      return none
    | (``LT.lt, #[_, _, a, b]) => if isObj a then return some (D, .lt, some b) else return none
    | (``GT.gt, #[_, _, a, b]) => if isObj b then return some (D, .lt, some a) else return none
    | _ => return none

/-- Run the tool on LP data with `--sense`; returns the certificate text. -/
def runToolF (data : String) (sense : Sense) : MetaM String := do
  let some (cmd, pre) ← RealFP.LP.Tac.findTool | do
    RealFP.LP.Tac.toolMissing "realfp_lp" "REALFP_LP" "REALFP_LP_PYTHON" "realfp-lp" "lp/realfp_lp.py"
    return ""
  let (h, path) ← IO.FS.createTempFile
  h.putStr data; h.flush
  try RealFP.LP.Tac.runProc "realfp_lp" "REALFP_LP" "REALFP_LP_PYTHON" cmd
        (pre ++ #[path.toString, "--sense", sense.toolArg])
  finally IO.FS.removeFile path

/-- Run the tool on LP data with `--sense S`. -/
def runToolS (data : String) (sense : String) : MetaM String := do
  let some (cmd, pre) ← RealFP.LP.Tac.findTool | do
    RealFP.LP.Tac.toolMissing "realfp_lp" "REALFP_LP" "REALFP_LP_PYTHON" "realfp-lp" "lp/realfp_lp.py"
    return ""
  let (h, path) ← IO.FS.createTempFile
  h.putStr data; h.flush
  try RealFP.LP.Tac.runProc "realfp_lp" "REALFP_LP" "REALFP_LP_PYTHON" cmd
        (pre ++ #[path.toString, "--sense", sense])
  finally IO.FS.removeFile path

unsafe def evalRatLPUnsafe (D : Expr) : MetaM RatLP := evalExpr RatLP (mkConst ``RatLP) D
@[implemented_by evalRatLPUnsafe] opaque evalRatLP (D : Expr) : MetaM RatLP

/-- The float-certificate core of `realfp_lp`. -/
def floatCore (cfg : RealFP.LP.Tac.LCfg) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  let some (D, sense, b?) ← goalShape? tgt | throwError "realfp_lp: not a float-LP goal"
  if D.hasFVar || D.hasMVar then throwError "realfp_lp: the LP data must be a closed term"
  let t0 ← IO.monoMsNow
  -- the bound
  let (v, vE, hvE?) ← match b? with
    | none => pure ((0 : ℚ), toExpr (0 : ℚ), none)
    | some b =>
      if b.isAppOfArity ``Rat.cast 3 && !(b.getArg! 2).hasFVar then
        let vE := b.getArg! 2
        let v ← unsafe evalExpr ℚ (mkConst ``Rat) vE
        pure (v, vE, none)
      else
        let some v ← ratOf? b | throwError "realfp_lp: the bound {b} is not a rational numeral"
        -- `((v : ℚ) : ℝ) = b`
        let vE := toExpr v
        let eqTy ← mkEq (← mkAppOptM ``Rat.cast #[mkConst ``Real, none, vE]) b
        let hv ← mkFreshExprMVar eqTy
        let gs ← Tactic.run hv.mvarId! (evalTactic (← `(tactic| norm_num)))
        unless gs.isEmpty do throwError "realfp_lp: could not normalize the bound {b}"
        pure (v, vE, some hv)
  let Dv ← evalRatLP D
  let t1 ← IO.monoMsNow
  -- certificate
  let (certTxt, fromTool) ← match cfg.cert with
    | some s =>
      if (s.splitOn "realfp-lpf-cert").length > 1 || s.trimAscii.toString.startsWith "y " then
        pure (s, false)
      else do
        let f ← relPath s
        if ← f.pathExists then pure (← IO.FS.readFile f, false)
        else
          let t ← runToolF Dv.toText sense
          IO.FS.writeFile f t
          logInfo m!"realfp_lp: certificate written to {s}"
          pure (t, false)
    | none => pure (← runToolF Dv.toText sense, true)
  let some Y := certY? certTxt | throwError "realfp_lp: bad certificate (no `y` line of hex floats)"
  let t2 ← IO.monoMsNow
  let ok := match sense with
    | .le => check Dv Y v
    | .lt => checkLt Dv Y v
    | .ge => checkGe Dv Y v
    | .inf => checkInf Dv Y
  unless ok do
    let hi := match sense with
      | .ge => -(boundHi Dv.negObj Y)
      | .inf => boundHi Dv.zeroObj Y
      | _ => boundHi Dv Y
    throwError "realfp_lp: the float certificate does not check (index, sign or bound: \
      the certified bound is about {hi}; the goal asks {v})"
  if cfg.showBound then
    let hi : Float := match sense with
      | .ge => -(boundHi Dv.negObj Y)
      | .inf => boundHi Dv.zeroObj Y
      | _ => boundHi Dv Y
    let what : String := match sense with
      | .ge => "lower bound of the objective"
      | .inf => "infeasibility bound (negative)"
      | _ => "upper bound of the objective"
    logInfo m!"realfp_lp: checked {what} {hi} ({Dv.m} rows, {Dv.n} variables)"
  -- the `native_decide` check
  let hexs := " ".intercalate ((List.range Y.size).map fun i =>
    let b := (Y.get! i).toBits.toNat
    let s := String.ofList (Nat.toDigits 16 b)
    "".pushn '0' (16 - s.length) ++ s)
  let YE := mkApp (mkConst ``parseFloats) (mkStrLit hexs)
  let (chk, thm) := match sense with
    | .le => (``check, ``le_of_check)
    | .lt => (``checkLt, ``lt_of_checkLt)
    | .ge => (``checkGe, ``ge_of_checkGe)
    | .inf => (``checkInf, ``not_exists_of_checkInf)
  let chkE := if sense == .inf then mkApp2 (mkConst chk) D YE else mkApp3 (mkConst chk) D YE vE
  RealFP.requireNative
  RealFP.warnIfInterpreted "realfp__mathlib_RealFPLPNative" "the LP certificate checker (RealFPLPNative)"
  let hc ← mkFreshExprMVar (← mkEq chkE (mkConst ``Bool.true))
  let gs ← Tactic.run hc.mvarId! (evalTactic (← `(tactic| native_decide)))
  unless gs.isEmpty do throwError "realfp_lp: native_decide check failed"
  let t3 ← IO.monoMsNow
  let pf ← if sense == .inf then pure (mkApp3 (mkConst thm) D YE hc) else
    forallTelescopeReducing tgt fun xs _ => do
      let p := mkAppN (mkConst thm) #[D, YE, vE, hc, xs[0]!, xs[1]!, xs[2]!]
      let p ← match hvE? with
        | none => pure p
        | some hv =>
          if sense == .ge then mkAppM ``le_of_eq_of_le #[← mkEqSymm hv, p]
          else if sense == .lt then mkAppM ``lt_of_lt_of_eq #[p, hv]
          else mkAppM ``le_of_le_of_eq #[p, hv]
      mkLambdaFVars xs p
  unless ← isDefEq (← inferType pf) tgt do
    throwError "realfp_lp: internal error (proof type mismatch)"
  if fromTool && !cfg.quiet then
    logInfo m!"realfp_lp: float certificate from realfp-lp ({Dv.m} rows, {Dv.n} variables); \
      use (cert := \"name.cert\") to store it"
  if cfg.timing then
    logInfo m!"realfp_lp (float): {Dv.m} rows, {Dv.n} variables: evaluate data {t1 - t0} ms, \
      certificate {t2 - t1} ms, native_decide check {t3 - t2} ms"
  goal.assign pf
  replaceMainGoal []


/-! ### Point certificates: feasibility, unboundedness, enclosure of the optimum (lp2) -/

inductive PSense | feas | feasGe | feasGt | unb | unbBelow | notBdd | encl
  deriving BEq, Inhabited

/-- The tool's `--sense` for a point goal. -/
def PSense.toolArg : PSense → String
  | .feas => "feas"
  | .feasGe | .feasGt => "opt"
  | .encl => "encl"
  | .unb | .notBdd => "unb"
  | .unbBelow => "unb-min"

/-- `inBox D x ∧ feasible D x ∧ rest` with `x` the loose bound variable `#0`: `(D, rest?)`. -/
def boxFeas? (body : Expr) : Option (Expr × Option Expr) :=
  if body.isAppOfArity ``And 2 && (body.getArg! 0).isAppOfArity ``RatLP.inBox 2 then
    let D := (body.getArg! 0).getArg! 0
    let r := body.getArg! 1
    if r.isAppOfArity ``RatLP.feasible 2 then some (D, none)
    else if r.isAppOfArity ``And 2 && (r.getArg! 0).isAppOfArity ``RatLP.feasible 2 then
      some (D, some (r.getArg! 1))
    else none
  else none

/-- Shapes: `(D, sense, bounds)`. -/
def pointShape? (tgt : Expr) : MetaM (Option (Expr × PSense × Array Expr)) := do
  let tgt ← instantiateMVars tgt
  let isObj (e : Expr) := e.isAppOfArity ``RatLP.objVal 2
  -- `∃ x, inBox ∧ feasible (∧ v ≤ objVal x)`
  if tgt.isAppOfArity ``Exists 2 then
    let .lam _ _ body _ := tgt.appArg! | return none
    let some (D, rest) := boxFeas? body | return none
    if D.hasLooseBVars then return none
    match rest with
    | none => return some (D, .feas, #[])
    | some c =>
      match c.getAppFnArgs with
      | (``LE.le, #[_, _, a, b]) =>
        if isObj b && !a.hasLooseBVars then return some (D, .feasGe, #[a]) else return none
      | (``GE.ge, #[_, _, a, b]) =>
        if isObj a && !b.hasLooseBVars then return some (D, .feasGe, #[b]) else return none
      | (``LT.lt, #[_, _, a, b]) =>
        if isObj b && !a.hasLooseBVars then return some (D, .feasGt, #[a]) else return none
      | (``GT.gt, #[_, _, a, b]) =>
        if isObj a && !b.hasLooseBVars then return some (D, .feasGt, #[b]) else return none
      | _ => return none
  -- `∀ M : ℝ, ∃ x, inBox ∧ feasible ∧ M < objVal x` (or `objVal x < M`)
  if let .forallE _ ty (body : Expr) _ := tgt then
    unless ty.isConstOf ``Real do return none
    unless body.isAppOfArity ``Exists 2 do return none
    let .lam _ _ b2 _ := body.appArg! | return none
    let some (D, some c) := boxFeas? b2 | return none
    if D.hasLooseBVars then return none
    -- inside: `#1` is `M`, `#0` is `x`
    let isM (e : Expr) := e == .bvar 1
    match c.getAppFnArgs with
    | (``LT.lt, #[_, _, a, b]) =>
      if isM a && isObj b then return some (D, .unb, #[])
      if isObj a && isM b then return some (D, .unbBelow, #[])
      return none
    | (``GT.gt, #[_, _, a, b]) =>
      if isObj a && isM b then return some (D, .unb, #[])
      if isM a && isObj b then return some (D, .unbBelow, #[])
      return none
    | _ => return none
  -- `¬ ∃ B, ∀ x, inBox → feasible → objVal x ≤ B`
  if tgt.isAppOfArity ``Not 1 then
    let e := tgt.appArg!
    unless e.isAppOfArity ``Exists 2 do return none
    let .lam _ ty body _ := e.appArg! | return none
    unless ty.isConstOf ``Real do return none
    let .forallE _ _ (.forallE _ hb (.forallE _ hf c _) _) _ := body | return none
    unless hb.isAppOfArity ``RatLP.inBox 2 && hf.isAppOfArity ``RatLP.feasible 2 do return none
    let D := hb.getArg! 0
    if D.hasLooseBVars then return none
    match c.getAppFnArgs with
    | (``LE.le, #[_, _, a, _]) => if isObj a then return some (D, .notBdd, #[]) else return none
    | _ => return none
  -- `D.optVal ∈ Set.Icc a b`
  if tgt.isAppOfArity ``Membership.mem 5 then
    let args := tgt.getAppArgs
    let (S, v) := (args[3]!, args[4]!)
    if v.isAppOfArity ``RatLP.optVal 1 && S.isAppOfArity ``Set.Icc 4 then
      return some (v.getArg! 0, .encl, #[S.getArg! 2, S.getArg! 3])
  return none

/-- A rational `v` and a proof of `((v : ℚ) : ℝ) = b`. -/
def ratBound (b : Expr) : TacticM (ℚ × Expr × Expr) := do
  if b.isAppOfArity ``Rat.cast 3 && !(b.getArg! 2).hasFVar then
    let vE := b.getArg! 2
    let v ← unsafe evalExpr ℚ (mkConst ``Rat) vE
    return (v, vE, ← mkEqRefl b)
  let some v ← ratOf? b | throwError "realfp_lp: the bound {b} is not a rational numeral"
  let vE := toExpr v
  let eqTy ← mkEq (← mkAppOptM ``Rat.cast #[mkConst ``Real, none, vE]) b
  let hv ← mkFreshExprMVar eqTy
  let gs ← Tactic.run hv.mvarId! (evalTactic (← `(tactic| norm_num)))
  unless gs.isEmpty do throwError "realfp_lp: could not normalize the bound {b}"
  return (v, vE, hv)

/-- The kernel can evaluate `D` when it unfolds (through definitions) to a `RatLP.mk` literal. -/
partial def isLiteralData (D : Expr) : MetaM Bool := do
  let D ← instantiateMVars D
  if D.isAppOf ``RatLP.mk then return true
  if let .const c _ := D.getAppFn then
    if let some (.defnInfo d) := (← getEnv).find? c then
      if D.getAppNumArgs == 0 then return ← isLiteralData d.value
  return false

/-- Prove `chk = true`: `decide +kernel` when `kernel`, else (or when the kernel gives up)
    `native_decide`. Returns the proof and whether `native_decide` was used. -/
def decideTrue (chk : Expr) (kernel : Bool) : TacticM (Expr × Bool) := do
  let h ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
  if kernel then
    let st ← saveState
    let ok ← try
        let gs ← Tactic.run h.mvarId! (evalTactic (← `(tactic| decide +kernel)))
        pure gs.isEmpty
      catch _ => pure false
    if ok then return (h, false)
    st.restore
  RealFP.requireNative
  RealFP.warnIfInterpreted "realfp__mathlib_RealFPLPNative" "the LP certificate checker (RealFPLPNative)"
  let gs ← Tactic.run h.mvarId! (evalTactic (← `(tactic| native_decide)))
  unless gs.isEmpty do throwError "realfp_lp: native_decide check failed"
  return (h, true)

def ratsText (a : Array ℚ) : String := " ".intercalate (a.toList.map toString)

/-- Kernel-size limit for point certificates (nonzeros of the data plus the vector lengths). -/
def kernelLimit : ℕ := 4000

/-- The point-certificate core of `realfp_lp`. -/
def pointCore (cfg : RealFP.LP.Tac.LCfg) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  let some (D, sense, bs) ← pointShape? tgt | throwError "realfp_lp: not a point-certificate goal"
  if D.hasFVar || D.hasMVar then throwError "realfp_lp: the LP data must be a closed term"
  let t0 ← IO.monoMsNow
  let bnds : Array (ℚ × Expr × Expr) ← bs.mapM ratBound
  let Dv ← evalRatLP D
  -- certificate text
  let isText (s : String) := (s.splitOn "realfp-lpp-cert").length > 1 ||
    s.trimAscii.toString.startsWith "x "
  let (certTxt, fromTool) ← match cfg.cert with
    | some s =>
      if isText s then pure (s, false)
      else do
        let f ← relPath s
        if ← f.pathExists then pure (← IO.FS.readFile f, false)
        else
          let t ← runToolS Dv.toText sense.toolArg
          IO.FS.writeFile f t
          logInfo m!"realfp_lp: certificate written to {s}"
          pure (t, false)
    | none => pure (← runToolS Dv.toText sense.toolArg, true)
  let some X := certVec? "x" certTxt | throwError "realfp_lp: bad point certificate (no `x` line \
    of rationals; `inf`/`nan` are not allowed)"
  let needRay := sense == PSense.unb || sense == PSense.unbBelow || sense == PSense.notBdd
  let Dr ← if needRay then
      match certVec? "d" certTxt with
      | some d => pure d
      | none => throwError "realfp_lp: the unboundedness certificate needs a ray line `d …`"
    else pure #[]
  let Y? := if sense == PSense.encl then certY? certTxt else none
  if sense == PSense.encl && Y?.isNone then
    throwError "realfp_lp: the enclosure needs a dual line `y HEX…` (from `--sense opt`) besides `x …`"
  let t1 ← IO.monoMsNow
  -- check in the elaborator first, for a readable error
  let v0 := (bnds[0]?.map (·.1)).getD 0
  let ok := match sense with
    | .feas => checkFeas Dv X
    | .feasGe => checkFeasGe Dv X v0
    | .feasGt => checkFeasGt Dv X v0
    | .unb | .notBdd => checkUnb Dv X Dr
    | .unbBelow => checkUnbBelow Dv X Dr
    | .encl => checkFeasGe Dv X v0 && check Dv Y?.get! bnds[1]!.1
  unless ok do
    let why :=
      if !boxQ Dv X then "the point is outside the box"
      else if !feasQ Dv X then "the point violates a row"
      else if needRay then
        let Dd := if sense == PSense.unbBelow then Dv.negObj else Dv
        if !rayRowsQ Dd Dr then "the ray violates a row (needs A d ≤ 0, = 0 on equality rows)"
        else if !rayConeQ Dd Dr then "the ray leaves the box (sign of d on a bounded variable)"
        else "the ray does not increase the objective (needs c·d > 0)"
      else if sense == PSense.encl && !checkFeasGe Dv X v0 then
        s!"the point's objective {linQ Dv.obj X} is below {v0}"
      else if sense == PSense.encl then
        s!"the dual bound (about {boundHi Dv Y?.get!}) is above {bnds[1]!.1}"
      else s!"the point's objective {linQ Dv.obj X} misses the bound {v0}"
    throwError "realfp_lp: the point certificate does not check: {why}"
  let size := Dv.rows.foldl (fun k r => k + r.length) 0 + X.size + Dr.size
  let kernel := sense != PSense.encl && size ≤ kernelLimit && (← isLiteralData D)
  let XE := if kernel then toExpr X else mkApp (mkConst ``parseRats) (mkStrLit (ratsText X))
  let dE := if kernel then toExpr Dr else mkApp (mkConst ``parseRats) (mkStrLit (ratsText Dr))
  let (pf, native) ← match sense with
    | .feas =>
      let (h, nat) ← decideTrue (mkApp2 (mkConst ``checkFeas) D XE) kernel
      pure (mkApp3 (mkConst ``exists_of_checkFeas) D XE h, nat)
    | .feasGe | .feasGt =>
      let (v, vE, hv) := bnds[0]!
      let _ := v
      let (c, th) := if sense == PSense.feasGe then (``checkFeasGe, ``exists_ge_of_checkFeasGe')
        else (``checkFeasGt, ``exists_gt_of_checkFeasGt')
      let (h, nat) ← decideTrue (mkApp3 (mkConst c) D XE vE) kernel
      pure (← mkAppM th #[h, hv], nat)
    | .unb | .notBdd =>
      let (h, nat) ← decideTrue (mkApp3 (mkConst ``checkUnb) D XE dE) kernel
      let th := if sense == PSense.unb then ``unbounded_of_checkUnb else ``not_bdd_of_checkUnb
      pure (mkApp4 (mkConst th) D XE dE h, nat)
    | .unbBelow =>
      let (h, nat) ← decideTrue (mkApp3 (mkConst ``checkUnbBelow) D XE dE) kernel
      pure (mkApp4 (mkConst ``unbounded_below_of_checkUnbBelow) D XE dE h, nat)
    | .encl =>
      let (_, aE, ha) := bnds[0]!
      let (_, bE, hb) := bnds[1]!
      let Y := Y?.get!
      let hexs := " ".intercalate ((List.range Y.size).map fun i => RealFP.LP.Tac.hex16 (Y.get! i))
      let YE := mkApp (mkConst ``parseFloats) (mkStrLit hexs)
      let (h1, _) ← decideTrue (mkApp3 (mkConst ``checkFeasGe) D XE aE) false
      let (h2, _) ← decideTrue (mkApp3 (mkConst ``check) D YE bE) false
      pure (← mkAppM ``optVal_mem_of_checks' #[h1, h2, ha, hb], true)
  let t2 ← IO.monoMsNow
  unless ← isDefEq (← inferType pf) tgt do
    throwError "realfp_lp: internal error (proof type mismatch)"
  if fromTool && !cfg.quiet then
    let inline := if X.size + Dr.size ≤ 12 && sense != PSense.encl then
        m!"\n  realfp_lp (cert := \"x {ratsText X}{if needRay then "\\nd " ++ ratsText Dr else ""}\")"
      else m!"; use (cert := \"name.cert\") to store it"
    logInfo m!"realfp_lp: point certificate from realfp-lp ({Dv.m} rows, {Dv.n} variables; \
      {if native then "native_decide" else "decide +kernel"}){inline}"
  if cfg.timing then
    logInfo m!"realfp_lp (point): {Dv.m} rows, {Dv.n} variables: certificate {t1 - t0} ms, \
      check {t2 - t1} ms ({if native then "native_decide" else "decide +kernel"})"
  goal.assign pf
  replaceMainGoal []

/-- `realfp_lpf`: the float-certificate entry (see the module docstring). -/
syntax (name := realfpLpf) "realfp_lpf" (ppSpace lpOpt)* : tactic

@[tactic realfpLpf] def evalRealfpLpf : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_lpf $opts:lpOpt*) =>
    if (← pointShape? (← getMainTarget)).isSome then pointCore (← RealFP.LP.Tac.parseOpts opts)
    else floatCore (← RealFP.LP.Tac.parseOpts opts)
  | _ => throwUnsupportedSyntax

/-- `realfp_lp` on a float-LP goal (`RatLP.inBox` / `RatLP.feasible`) uses the float path. -/
@[tactic RealFP.LP.Tac.realfpLp] def evalRealfpLpFloat : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_lp $opts:lpOpt*) =>
    if (← pointShape? (← getMainTarget)).isSome then
      pointCore (← RealFP.LP.Tac.parseOpts opts)
      return
    if (← goalShape? (← getMainTarget)).isNone then throwUnsupportedSyntax
    floatCore (← RealFP.LP.Tac.parseOpts opts)
  | _ => throwUnsupportedSyntax

end Tac

end RealFP.LP.F
