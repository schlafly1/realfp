/-
Tactic support for the interval LP data (`IntLP`), batches of LPs and linear case-split trees
(`docs/LP.md`, "Interval data, batches and split trees").

`realfp_lp` proves, for a closed `D : IntLP`,

* `∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x`
  (`IntLP.not_exists_of_checkInf`)

from a `realfp-lpf-cert 1` certificate (`(cert := "file")`, inline `(cert := "y HEX …")`, or the
`realfp-lp` tool, which solves the midpoint LP). The check runs by `native_decide`.
-/
import RealFPMathlib.LP.Interval
import RealFPMathlib.LP.FloatTactic

open Lean Meta Elab Tactic

namespace RealFP.LP.F

namespace Tac

open RealFP.SOS.Tac (relPath)

/-- The 16-hex-digit bit patterns of a float vector, separated by spaces. -/
def hexOf (Y : FloatArray) : String :=
  " ".intercalate ((List.range Y.size).map fun i =>
    let b := (Y.get! i).toBits.toNat
    let s := String.ofList (Nat.toDigits 16 b)
    "".pushn '0' (16 - s.length) ++ s)

/-- Close `chk = true` by `native_decide`; returns the proof. -/
def nativeTrue (chk : Expr) : TacticM Expr := do
  let hc ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
  let gs ← Tactic.run hc.mvarId! (evalTactic (← `(tactic| native_decide)))
  unless gs.isEmpty do throwError "realfp_lp: native_decide check failed"
  instantiateMVars hc

/-- The certificate text: inline, from a file (written by the tool when missing), or from the
    tool. Returns `(text, fromTool)`. -/
def certText (cfg : RealFP.LP.Tac.LCfg) (data : Unit → String) (sense : String)
    (isInline : String → Bool) : MetaM (String × Bool) := do
  match cfg.cert with
  | some s =>
    if isInline s then pure (s, false)
    else do
      let f ← relPath s
      if ← f.pathExists then pure (← IO.FS.readFile f, false)
      else
        let t ← runToolS (data ()) sense
        IO.FS.writeFile f t
        logInfo m!"realfp_lp: certificate written to {s}"
        pure (t, false)
  | none => pure (← runToolS (data ()) sense, true)

def lpfInline (s : String) : Bool :=
  (s.splitOn "realfp-lpf-cert").length > 1 || s.trimAscii.toString.startsWith "y "

/-! ### Interval data -/

/-- `∀ a b, IntLP.Encl D a b → ¬ ∃ x, …`: the data `D`. -/
def intShape? (tgt : Expr) : MetaM (Option Expr) := do
  let tgt ← instantiateMVars tgt
  unless tgt.isForall do return none
  forallBoundedTelescope tgt (some 3) fun xs concl => do
    unless xs.size == 3 do return none
    let h ← inferType xs[2]!
    unless h.isAppOfArity ``IntLP.Encl 3 do return none
    unless concl.isAppOfArity ``Not 1 do return none
    return some (h.getArg! 0)

unsafe def evalIntLPUnsafe (D : Expr) : MetaM IntLP := evalExpr IntLP (mkConst ``IntLP) D
@[implemented_by evalIntLPUnsafe] opaque evalIntLP (D : Expr) : MetaM IntLP

def intCore (cfg : RealFP.LP.Tac.LCfg) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  let some D ← intShape? tgt | throwError "realfp_lp: not an interval-LP goal"
  if D.hasFVar || D.hasMVar then throwError "realfp_lp: the LP data must be a closed term"
  let t0 ← IO.monoMsNow
  let Dv ← evalIntLP D
  let t1 ← IO.monoMsNow
  let (txt, fromTool) ← certText cfg (fun _ => Dv.toText) "inf" lpfInline
  let some Y := certY? txt | throwError "realfp_lp: bad certificate (no `y` line of hex floats)"
  let t2 ← IO.monoMsNow
  unless Dv.checkInf Y do
    throwError "realfp_lp: the interval certificate does not check (index, sign or bound: the \
      certified bound is about {Dv.boundHi Y}; infeasibility needs a negative bound)"
  if cfg.showBound then
    logInfo m!"realfp_lp: checked bound {Dv.boundHi Y} ({Dv.m} rows, {Dv.n} variables)"
  let YE := mkApp (mkConst ``parseFloats) (mkStrLit (hexOf Y))
  let hc ← nativeTrue (mkApp2 (mkConst ``IntLP.checkInf) D YE)
  let t3 ← IO.monoMsNow
  let pf := mkApp3 (mkConst ``IntLP.not_exists_of_checkInf) D YE hc
  unless ← isDefEq (← inferType pf) tgt do
    throwError "realfp_lp: internal error (proof type mismatch)"
  if fromTool && !cfg.quiet then
    logInfo m!"realfp_lp: interval certificate from realfp-lp ({Dv.m} rows, {Dv.n} variables); \
      use (cert := \"name.cert\") to store it"
  if cfg.timing then
    logInfo m!"realfp_lp (interval): {Dv.m} rows, {Dv.n} variables: evaluate data {t1 - t0} ms, \
      certificate {t2 - t1} ms, native_decide check {t3 - t2} ms"
  goal.assign pf
  replaceMainGoal []

/-- `realfp_lp` on interval-LP goals. -/
@[tactic RealFP.LP.Tac.realfpLp] def evalRealfpLpBatch : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_lp $opts:lpOpt*) =>
    let tgt ← getMainTarget
    if (← intShape? tgt).isSome then
      intCore (← RealFP.LP.Tac.parseOpts opts)
    else throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

end Tac

end RealFP.LP.F
