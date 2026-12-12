/-
Tactic support for the interval LP data (`IntLP`), batches of LPs and linear case-split trees
(`docs/LP.md`, "Interval data, batches and split trees").

`realfp_lp` proves, for a closed `D : IntLP`,

* `∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x`
  (`IntLP.not_exists_of_checkInf`)

and, for a closed `Ds : Array RatLP` (for example `parseMany (include_str "ID.lps")`) or
`Ds : Array IntLP`, with one `native_decide`,

* `∀ D ∈ Ds, ¬ ∃ x, D.inBox x ∧ D.feasible x`                            (`not_exists_of_checkInfAll`)
* `∀ D ∈ Ds, ∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x` (`IntLP.not_exists_of_checkInfAll`)

from the concatenated certificates (`(cert := "ID.certs")`: the `y` lines in order; the tool
writes the file when it is missing). A failing batch names the first failing index.

and, for a closed `D : RatLP` and a linear split tree (`realfp-lpt-cert 1`, made by
`lp/realfp_lptree.py`; `(cert := "file")` or inline),

* `¬ ∃ x, D.inBox x ∧ D.feasible x`                                     (`not_exists_of_checkTree`)

Single LPs: from a `realfp-lpf-cert 1` certificate (`(cert := "file")`, inline `(cert := "y HEX …")`, or the
`realfp-lp` tool, which solves the midpoint LP). The check runs by `native_decide`.
-/
import RealFPMathlib.LP.Interval
import RealFPMathlib.LP.Batch
import RealFPMathlib.LP.Tree
import RealFPMathlib.LP.FloatTactic
import RealFPMathlib.Trust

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
  RealFP.warnIfInterpreted "realfp__mathlib_RealFPLPNative" "the LP certificate checker (RealFPLPNative)"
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
  RealFP.requireNative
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

/-! ### Batches -/

/-- `∀ D ∈ Ds, …`: `(Ds, isInterval)`. -/
def batchShape? (tgt : Expr) : MetaM (Option (Expr × Bool)) := do
  let tgt ← instantiateMVars tgt
  unless tgt.isForall do return none
  forallBoundedTelescope tgt (some 2) fun xs concl => do
    unless xs.size == 2 do return none
    let ty ← inferType xs[0]!
    let isInt ← if ty.isConstOf ``RatLP then pure false
      else if ty.isConstOf ``IntLP then pure true else return none
    let hm ← inferType xs[1]!
    unless hm.isAppOfArity ``Membership.mem 5 do return none
    let args := hm.getAppArgs
    let Ds := if args[3]! == xs[0]! then args[4]! else args[3]!
    if Ds.hasFVar then return none
    if isInt then
      if (← intShape? (concl.replaceFVar xs[0]! (mkConst ``Unit.unit))).isNone && !concl.isForall then
        return none
    else
      unless concl.isAppOfArity ``Not 1 do return none
    return some (Ds, isInt)

unsafe def evalRatLPsUnsafe (D : Expr) : MetaM (Array RatLP) :=
  evalExpr (Array RatLP) (mkApp (mkConst ``Array [Level.zero]) (mkConst ``RatLP)) D
@[implemented_by evalRatLPsUnsafe] opaque evalRatLPs (D : Expr) : MetaM (Array RatLP)

unsafe def evalIntLPsUnsafe (D : Expr) : MetaM (Array IntLP) :=
  evalExpr (Array IntLP) (mkApp (mkConst ``Array [Level.zero]) (mkConst ``IntLP)) D
@[implemented_by evalIntLPsUnsafe] opaque evalIntLPs (D : Expr) : MetaM (Array IntLP)

/-- A string literal, possibly behind definitions (`def txt : String := include_str …`). -/
partial def strLit? (e : Expr) (fuel : Nat := 8) : MetaM (Option String) := do
  let e ← instantiateMVars e
  if let .lit (.strVal t) := e then return some t
  if fuel = 0 then return none
  match ← unfoldDefinition? e with
  | some e' => strLit? e' (fuel - 1)
  | none => return none

/-- If `Ds` is (after unfolding definitions such as `def leaves := parseMany (include_str …)`)
    `parseMany s` / `IntLP.parseMany s` for a string literal `s`, the literal. The streaming
    check (`checkInfAllText`) then parses one LP at a time instead of building the array. -/
partial def parseManyLit? (isInt : Bool) (Ds : Expr) (fuel : Nat := 8) : MetaM (Option String) := do
  let Ds ← instantiateMVars Ds
  if Ds.isAppOfArity (if isInt then ``IntLP.parseMany else ``parseMany) 1 then
    return ← strLit? Ds.appArg!
  if fuel = 0 then return none
  match ← unfoldDefinition? Ds with
  | some Ds' => parseManyLit? isInt Ds' (fuel - 1)
  | none => return none

def batchCore (cfg : RealFP.LP.Tac.LCfg) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  let some (Ds, isInt) ← batchShape? tgt | throwError "realfp_lp: not a batch goal"
  let t0 ← IO.monoMsNow
  -- the data is evaluated in the tactic only to run the tool or to explain a failure
  -- (`native_decide` evaluates it again)
  let info : Unit → MetaM (Array (Unit → String) × Array Nat) := fun _ => do
    if isInt then
      let v ← evalIntLPs Ds
      return ((v.map fun D => fun (_ : Unit) => D.toText), v.map (·.m))
    else
      let v ← evalRatLPs Ds
      return ((v.map fun D => fun (_ : Unit) => D.toText), v.map (·.m))
  let t1 ← IO.monoMsNow
  -- certificates: a file (written by the tool, one LP at a time, when missing) or inline
  let txt ← match cfg.cert with
    | some s =>
      if lpfInline s then pure s
      else do
        let f ← relPath s
        if ← f.pathExists then IO.FS.readFile f
        else
          let (texts, _) ← info ()
          let nLP := texts.size
          let mut out := ""
          for i in [0:nLP] do
            let t ← try runToolS (texts[i]! ()) "inf"
              catch e => throwError "realfp_lp: no certificate for LP {i} of the batch: {e.toMessageData}"
            out := out ++ t
          IO.FS.writeFile f out
          logInfo m!"realfp_lp: {nLP} certificates written to {s}"
          pure out
    | none => throwError "realfp_lp: a batch needs (cert := \"file\") (concatenated certificates)"
  let ys := certsOf txt
  let t2 ← IO.monoMsNow
  -- no separate pre-check: `native_decide` runs the check once; only when it fails is the
  -- first failing index computed (for the message)
  let lit? ← parseManyLit? isInt Ds
  let boundsF : Unit → MetaM (Array Float) := fun _ => do
    match lit? with
    | some t => return if isInt then IntLP.boundsAllText t ys else infBoundsText t ys
    | none =>
      if isInt then return IntLP.boundsAll (← evalIntLPs Ds) ys
      else return infBounds (← evalRatLPs Ds) ys
  let YsE := mkApp (mkConst ``certsOf) (mkStrLit
    (String.join (ys.toList.map fun y => "y " ++ hexOf y ++ "\n")))
  -- streaming check when the data is a literal text: one LP is parsed at a time
  let (chk, thm, arg) := match lit? with
    | some t =>
      if isInt then (``IntLP.checkInfAllText, ``IntLP.not_exists_of_checkInfAllText, mkStrLit t)
      else (``checkInfAllText, ``not_exists_of_checkInfAllText, mkStrLit t)
    | none =>
      if isInt then (``IntLP.checkInfAll, ``IntLP.not_exists_of_checkInfAll, Ds)
      else (``checkInfAll, ``not_exists_of_checkInfAll, Ds)
  RealFP.requireNative
  let hc ← try nativeTrue (mkApp2 (mkConst chk) arg YsE) catch _ => do
    let (_, sizes) ← info ()
    let nLP := sizes.size
    unless ys.size == nLP do
      throwError "realfp_lp: {ys.size} certificates (`y` lines) for {nLP} LPs"
    let fail ← if isInt then pure (IntLP.firstFail (← evalIntLPs Ds) ys)
      else pure (firstFail (← evalRatLPs Ds) ys)
    let i := fail.getD 0
    throwError "realfp_lp: the certificate of LP {i} (0-based) of the batch does not check \
      (index, sign or bound: its bound is about {(← boundsF ())[i]!}, {sizes[i]!} rows)\
      {if i = 0 then "" else s!"; LPs 0 … {i - 1} pass"}"
  let t3 ← IO.monoMsNow
  if cfg.showBound then
    let bounds ← boundsF ()
    let worst := bounds.foldl max (-1.0e308)
    logInfo m!"realfp_lp: {bounds.size} LPs, checked bounds (largest = smallest margin {worst}): {bounds}"
  let pf := mkApp3 (mkConst thm) arg YsE hc
  unless ← isDefEq (← inferType pf) tgt do
    throwError "realfp_lp: internal error (proof type mismatch)"
  if cfg.timing then
    logInfo m!"realfp_lp (batch): {ys.size} LPs: setup {t1 - t0} ms, certificates {t2 - t1} ms, \
      native_decide check {t3 - t2} ms"
  goal.assign pf
  replaceMainGoal []

/-! ### Linear split trees -/

/-- The tree certificate text, if `cfg.cert` is one (inline, or an existing file). -/
def treeCertText? (cfg : RealFP.LP.Tac.LCfg) : MetaM (Option String) := do
  let some s := cfg.cert | return none
  if (s.splitOn "realfp-lpt-cert").length > 1 || s.trimAscii.toString.startsWith "split " then
    return some s
  if lpfInline s then return none
  let f ← relPath s
  unless ← f.pathExists do return none
  let t ← IO.FS.readFile f
  if (t.splitOn "realfp-lpt-cert").length > 1 then return some t else return none

def treeCore (cfg : RealFP.LP.Tac.LCfg) (txt : String) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  let some (D, .inf, _) ← goalShape? tgt | throwError "realfp_lp: a split tree proves `¬ ∃ x, D.inBox x ∧ D.feasible x`"
  if D.hasFVar || D.hasMVar then throwError "realfp_lp: the LP data must be a closed term"
  let t0 ← IO.monoMsNow
  let some T := parseTree? txt | throwError "realfp_lp: bad split-tree certificate (realfp-lpt-cert 1)"
  let TE := mkApp (mkConst ``parseTree) (mkStrLit T.toText)
  RealFP.requireNative
  let hc ← try nativeTrue (mkApp2 (mkConst ``checkTree) D TE) catch _ => do
    let Dv ← evalRatLP D
    match treeFail Dv T with
    | some (k, b) => throwError "realfp_lp: leaf {k} (0-based, preorder) of the split tree does not \
        check (index, sign or bound: its bound is about {b})"
    | none => throwError "realfp_lp: the split tree does not check"
  let t1 ← IO.monoMsNow
  if cfg.showBound then
    let Dv ← evalRatLP D
    logInfo m!"realfp_lp: split tree with {T.leaves} leaves (depth {T.depth}); checked leaf bounds: \
      {treeBounds Dv T}"
  let pf := mkApp3 (mkConst ``not_exists_of_checkTree) D TE hc
  unless ← isDefEq (← inferType pf) tgt do
    throwError "realfp_lp: internal error (proof type mismatch)"
  if cfg.timing then
    logInfo m!"realfp_lp (split tree): {T.leaves} leaves, depth {T.depth}: native_decide check {t1 - t0} ms"
  goal.assign pf
  replaceMainGoal []

/-- `realfp_lp` on interval-LP goals, batches and split trees. -/
@[tactic RealFP.LP.Tac.realfpLp] def evalRealfpLpBatch : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_lp $opts:lpOpt*) =>
    let tgt ← getMainTarget
    if (← intShape? tgt).isSome then
      intCore (← RealFP.LP.Tac.parseOpts opts)
    else if (← batchShape? tgt).isSome then
      batchCore (← RealFP.LP.Tac.parseOpts opts)
    else if let some (_, .inf, _) ← goalShape? tgt then
      let cfg ← RealFP.LP.Tac.parseOpts opts
      match ← treeCertText? cfg with
      | some txt => treeCore cfg txt
      | none => throwUnsupportedSyntax
    else throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

end Tac

end RealFP.LP.F
