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
import RealFPMathlib.LP.Tactic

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
  let some (cmd, pre) ← RealFP.LP.Tac.findTool | throwError
    "realfp_lp: no certificate given and the realfp-lp tool was not found (set REALFP_LP, \
     or give (cert := …)); see docs/LP.md"
  let (h, path) ← IO.FS.createTempFile
  h.putStr data; h.flush
  let out ← IO.Process.output
    { cmd := cmd, args := pre ++ #[path.toString, "--sense", sense.toolArg] }
  IO.FS.removeFile path
  if out.exitCode != 0 then
    let msg := out.stderr.trimAscii.toString
    throwError "realfp_lp: {if msg.startsWith "realfp-lp: " then msg.drop 11 else msg}"
  return out.stdout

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

/-- `realfp_lpf`: the float-certificate entry (see the module docstring). -/
syntax (name := realfpLpf) "realfp_lpf" (ppSpace lpOpt)* : tactic

@[tactic realfpLpf] def evalRealfpLpf : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_lpf $opts:lpOpt*) => floatCore (← RealFP.LP.Tac.parseOpts opts)
  | _ => throwUnsupportedSyntax

/-- `realfp_lp` on a float-LP goal (`RatLP.inBox` / `RatLP.feasible`) uses the float path. -/
@[tactic RealFP.LP.Tac.realfpLp] def evalRealfpLpFloat : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_lp $opts:lpOpt*) =>
    if (← goalShape? (← getMainTarget)).isNone then throwUnsupportedSyntax
    floatCore (← RealFP.LP.Tac.parseOpts opts)
  | _ => throwUnsupportedSyntax

end Tac

end RealFP.LP.F
