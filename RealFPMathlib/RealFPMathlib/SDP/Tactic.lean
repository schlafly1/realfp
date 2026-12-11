/-
Tactic `realfp_sdp` for SDP weak-duality bounds (`docs/SDP.md`, phase 3).

For a closed `D : RatSDP` (`RatSDP.parse (include_str "f.sdp")`, `maxcut n edges`,
`theta n edges`, …) it proves

* `∀ X : D.Mat, X.PosSemidef → D.feasible X → D.objVal X ≤ v`   (also `<`, `≥`)
* `¬ ∃ X : D.Mat, X.PosSemidef ∧ D.feasible X`

and, for a block-diagonal `D : RatBSDP` (`RatBSDP.parseB …`, several matrix variables),

* `∀ X : D.Mat, (∀ k, (X k).PosSemidef) → D.feasible X → D.objVal X ≤ v`   (also `<`, `≥`)
* `¬ ∃ X : D.Mat, (∀ k, (X k).PosSemidef) ∧ D.feasible X`

(the same certificates, checked block by block: `checkBF` / `checkBQ`, `SDP/Block.lean`)
with `v` a rational numeral. The dual certificate comes from `(cert := "file")` (path relative
to the current file; written by the tool when missing), inline certificate text, or the
`realfp-sdp` tool (`sdp/realfp_sdp.py`, cvxpy + Clarabel; `$REALFP_SDP_PYTHON`, else
`$REALFP_SOS_PYTHON`, else `python3`). Two checkers:

* float (`realfp-sdpf-cert 1`; default for `n > 6`, or `(float := true)`): `native_decide` on
  `checkF` (interval `Z`, interval Cholesky `lamMinGt`).
* exact (`realfp-sdp-cert 1`; default for `n ≤ 6`, or `(float := false)`): the tactic computes
  `Z` and an exact `LDLᵀ` congruence for `Z − s I`; `decide +kernel` on `checkQ`.
-/
import RealFPMathlib.SDP.Basic
import RealFPMathlib.SDP.Block
import RealFPMathlib.LP.FloatTactic

open Lean Meta Elab Tactic

namespace RealFP.SDP

namespace Tac

open RealFP.SOS.Tac (ratOf? relPath)
open RealFP.LP.F.Tac (Sense)

/-- The shape of an SDP goal: `(D, sense, bound expression b : ℝ)`. -/
def goalShape? (tgt : Expr) : MetaM (Option (Expr × Sense × Option Expr)) := do
  let tgt ← instantiateMVars tgt
  if tgt.isAppOfArity ``Not 1 then
    let e := tgt.appArg!
    if e.isAppOfArity ``Exists 2 then
      match e.appArg! with
      | .lam _ _ body _ =>
        if body.isAppOfArity ``And 2 && (body.getArg! 1).isAppOfArity ``RatSDP.feasible 2 then
          return some ((body.getArg! 1).getArg! 0, .inf, none)
        return none
      | _ => return none
    return none
  unless tgt.isForall do return none
  forallTelescopeReducing tgt fun xs concl => do
    unless xs.size == 3 do return none
    let hf ← inferType xs[2]!
    unless hf.isAppOfArity ``RatSDP.feasible 2 do return none
    let D := hf.getArg! 0
    let concl ← instantiateMVars concl
    let isObj (e : Expr) := e.isAppOfArity ``RatSDP.objVal 2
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

/-- The `realfp-sdp` tool: `(cmd, leading args)`. -/
def findTool : IO (Option (String × Array String)) := do
  let py := (← IO.getEnv "REALFP_SDP_PYTHON").getD ((← IO.getEnv "REALFP_SOS_PYTHON").getD "python3")
  if let some p ← IO.getEnv "REALFP_SDP" then
    if ← System.FilePath.pathExists p then
      return some (if p.endsWith ".py" then (py, #[p]) else (p, #[]))
  if let some path ← IO.getEnv "PATH" then
    for d in path.splitOn ":" do
      let p := System.FilePath.mk d / "realfp-sdp"
      if ← p.pathExists then return some (p.toString, #[])
  let sp ← Lean.searchPathRef.get
  for d in sp do
    for up in [["..", "..", "..", "..", ".."], ["..", "..", "..", "..", "..", "..", "..", ".."]] do
      let p := up.foldl (· / ·) d / "sdp" / "realfp_sdp.py"
      if ← p.pathExists then return some (py, #[p.toString])
  return none

def runTool (data : String) (sense : Sense) (exact : Bool) : MetaM String := do
  let some (cmd, pre) ← findTool | do
    RealFP.LP.Tac.toolMissing "realfp_sdp" "REALFP_SDP" "REALFP_SDP_PYTHON" "realfp-sdp"
      "sdp/realfp_sdp.py"
    return ""
  let (h, path) ← IO.FS.createTempFile
  h.putStr data; h.flush
  try RealFP.LP.Tac.runProc "realfp_sdp" "REALFP_SDP" "REALFP_SDP_PYTHON" cmd
        (pre ++ #[path.toString, "--sense", sense.toolArg] ++ (if exact then #["--exact"] else #[]))
  finally IO.FS.removeFile path

unsafe def evalRatSDPUnsafe (D : Expr) : MetaM RatSDP := evalExpr RatSDP (mkConst ``RatSDP) D
@[implemented_by evalRatSDPUnsafe] opaque evalRatSDP (D : Expr) : MetaM RatSDP

def hex16 (f : Float) : String :=
  let s := String.ofList (Nat.toDigits 16 f.toBits.toNat)
  "".pushn '0' (16 - s.length) ++ s

/-- The `L` (exact `Z`) of an exact certificate. -/
def zList (D : RatSDP) (y : Array ℚ) : List (List ℚ) :=
  (List.range D.n).map fun i => (List.range D.n).map fun j =>
    wsum D (fun t => y.getD t 0) (i * D.n + j) - coef (flat D.n D.obj) (i * D.n + j)

def ratsE (a : Array ℚ) : Expr := toExpr a

def core (cfg : RealFP.LP.Tac.LCfg) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  let some (D, sense, b?) ← goalShape? tgt | throwError "realfp_sdp: not an SDP goal (see docs/SDP.md)"
  if D.hasFVar || D.hasMVar then throwError "realfp_sdp: the SDP data must be a closed term"
  let t0 ← IO.monoMsNow
  let (v, vE, hvE?) ← match b? with
    | none => pure ((0 : ℚ), toExpr (0 : ℚ), none)
    | some b =>
      if b.isAppOfArity ``Rat.cast 3 && !(b.getArg! 2).hasFVar then
        let vE := b.getArg! 2
        let v ← unsafe evalExpr ℚ (mkConst ``Rat) vE
        pure (v, vE, none)
      else
        let some v ← ratOf? b | throwError "realfp_sdp: the bound {b} is not a rational numeral"
        let vE := toExpr v
        let eqTy ← mkEq (← mkAppOptM ``Rat.cast #[mkConst ``Real, none, vE]) b
        let hv ← mkFreshExprMVar eqTy
        let gs ← Tactic.run hv.mvarId! (evalTactic (← `(tactic| norm_num)))
        unless gs.isEmpty do throwError "realfp_sdp: could not normalize the bound {b}"
        pure (v, vE, some hv)
  let Dv ← evalRatSDP D
  let t1 ← IO.monoMsNow
  let wantExact := match cfg.float with | some f => !f | none => Dv.n ≤ 6
  let (certTxt, fromTool) ← match cfg.cert with
    | some s =>
      if (s.splitOn "realfp-sdp").length > 1 || (s.splitOn "lambda ").length > 1 then
        pure (s, false)
      else do
        let f ← relPath s
        if ← f.pathExists then pure (← IO.FS.readFile f, false)
        else
          let t ← runTool Dv.toText sense wantExact
          IO.FS.writeFile f t
          logInfo m!"realfp_sdp: certificate written to {s}"
          pure (t, false)
    | none => pure (← runTool Dv.toText sense wantExact, true)
  let isFloat := (certTxt.splitOn "realfp-sdpf-cert").length > 1 ||
    (!((certTxt.splitOn "realfp-sdp-cert").length > 1) && !wantExact)
  let Dc := match sense with | .ge => Dv.negObj | .inf => Dv.zeroObj | _ => Dv
  let t2 ← IO.monoMsNow
  let mut hc : Expr := default
  let mut args : Array Expr := #[]
  let mut thm : Name := .anonymous
  let mut viaNative := false
  if isFloat then
    let some (s, Y, mu) := certF? certTxt | throwError
      "realfp_sdp: bad float certificate (need `lambda HEX` and `y HEX…` lines)"
    let ok := match sense with
      | .le => checkF Dv Y s mu v
      | .lt => checkFLt Dv Y s mu v
      | .ge => checkFGe Dv Y s mu v
      | .inf => checkFInf Dv Y s mu
    unless ok do
      let why := if !idxOk Dv then "an index is out of range"
        else if !RealFP.LP.F.yOk Dc.lp Y then "a multiplier of a ≤ row is negative or not finite"
        else if !Interval64.Mat.lamMinGt (zMat Dc Y) s then
          s!"the slack Z - ({s}) I is not certified positive definite"
        else if (coreF Dc Y s mu).isNone then "λ < 0 needs `mu` with Σ μᵢ Aᵢ = I (μ ≥ 0 on ≤ rows)"
        else
          let sq := (fRat? s).getD 0
          s!"the certified bound is about {(boundF Dc Y sq mu).hi}; the goal asks {v}"
      throwError "realfp_sdp: the float certificate does not check: {why}"
    let YE := mkApp (mkConst ``RealFP.LP.F.parseFloats) (mkStrLit (" ".intercalate ((List.range Y.size).map
      fun i => hex16 (Y.get! i))))
    let sE := mkApp (mkConst ``Float.ofBits) (toExpr s.toBits)
    let muE := ratsE mu
    let (chk, th) := match sense with
      | .le => (``checkF, ``le_of_checkF)
      | .lt => (``checkFLt, ``lt_of_checkFLt)
      | .ge => (``checkFGe, ``ge_of_checkFGe)
      | .inf => (``checkFInf, ``not_exists_of_checkFInf)
    let chkE := if sense == .inf then mkApp4 (mkConst chk) D YE sE muE
      else mkApp5 (mkConst chk) D YE sE muE vE
    let h ← mkFreshExprMVar (← mkEq chkE (mkConst ``Bool.true))
    let gs ← Tactic.run h.mvarId! (evalTactic (← `(tactic| native_decide)))
    unless gs.isEmpty do throwError "realfp_sdp: native_decide check failed"
    hc := h; thm := th
    args := if sense == .inf then #[D, YE, sE, muE] else #[D, YE, sE, muE, vE]
  else
    let some (s, y, mu) := certQ? certTxt | throwError
      "realfp_sdp: bad exact certificate (need `lambda RAT` and `y RAT…` lines)"
    let L := zList Dc y
    let A := (List.range Dv.n).map fun i => (List.range Dv.n).map fun j =>
      RealFP.PDQ.qg L i j - if i = j then s else 0
    let XC ← match RealFP.PDQ.ldlInv Dv.n A with
      | .ok X => pure X
      | .error e => throwError "realfp_sdp: the exact certificate does not check: {e} (Z - λ I)"
    let ok := match sense with
      | .le => checkQ Dv y s mu L XC v
      | .lt => checkQLt Dv y s mu L XC v
      | .ge => checkQGe Dv y s mu L XC v
      | .inf => checkQInf Dv y s mu L XC
    unless ok do
      let why := if !idxOk Dv then "an index is out of range"
        else if !signOk Dc (fun t => y.getD t 0) then "a multiplier of a ≤ row is negative"
        else if !(coreQ Dc y s mu L XC) then
          "λ < 0 needs `mu` with Σ μᵢ Aᵢ = I (μ ≥ 0 on ≤ rows)"
        else s!"the certified bound is {boundQ Dc y s mu}; the goal asks {v}"
      throwError "realfp_sdp: the exact certificate does not check: {why}"
    let (chk, th) := match sense with
      | .le => (``checkQ, ``le_of_checkQ)
      | .lt => (``checkQLt, ``lt_of_checkQLt)
      | .ge => (``checkQGe, ``ge_of_checkQGe)
      | .inf => (``checkQInf, ``not_exists_of_checkQInf)
    let base := #[D, ratsE y, toExpr s, ratsE mu, toExpr L, toExpr XC]
    let as := if sense == .inf then base else base.push vE
    let h ← mkFreshExprMVar (← mkEq (mkAppN (mkConst chk) as) (mkConst ``Bool.true))
    -- `decide +kernel` (no compiler trust); data the kernel cannot unfold (e.g. `parse` of a
    -- string) falls back to `native_decide` on the same exact check
    let st ← saveState
    let ok ← try
        let gs ← Tactic.run h.mvarId! (evalTactic (← `(tactic| decide +kernel)))
        pure gs.isEmpty
      catch _ => pure false
    unless ok do
      st.restore
      viaNative := true
      let gs ← Tactic.run h.mvarId! (evalTactic (← `(tactic| native_decide)))
      unless gs.isEmpty do throwError "realfp_sdp: exact check failed"
      unless cfg.quiet do
        logInfo m!"realfp_sdp: the kernel could not evaluate the data; checked the exact \
          certificate by native_decide"
    hc := h; thm := th; args := as
  let t3 ← IO.monoMsNow
  let pf ← if sense == .inf then pure (mkAppN (mkConst thm) (args.push hc)) else
    forallTelescopeReducing tgt fun xs _ => do
      let p := mkAppN (mkConst thm) (args ++ #[hc, xs[0]!, xs[1]!, xs[2]!])
      let p ← match hvE? with
        | none => pure p
        | some hv =>
          if sense == .ge then mkAppM ``le_of_eq_of_le #[← mkEqSymm hv, p]
          else if sense == .lt then mkAppM ``lt_of_lt_of_eq #[p, hv]
          else mkAppM ``le_of_le_of_eq #[p, hv]
      mkLambdaFVars xs p
  unless ← isDefEq (← inferType pf) tgt do
    throwError "realfp_sdp: internal error (proof type mismatch)"
  let mode := if isFloat then "float, native_decide"
    else if viaNative then "exact, native_decide" else "exact, decide +kernel"
  if fromTool && !cfg.quiet then
    logInfo m!"realfp_sdp: {mode} certificate from realfp-sdp (n = {Dv.n}, {Dv.m} rows); \
      use (cert := \"name.cert\") to store it"
  if cfg.timing then
    logInfo m!"realfp_sdp ({mode}): n = {Dv.n}, {Dv.m} rows: evaluate data {t1 - t0} ms, \
      certificate {t2 - t1} ms, check {t3 - t2} ms"
  goal.assign pf
  replaceMainGoal []


/-! ### Block-diagonal SDPs (`RatBSDP`) -/

/-- The shape of a block SDP goal: `(D, sense, bound expression b : ℝ)`. -/
def goalShapeB? (tgt : Expr) : MetaM (Option (Expr × Sense × Option Expr)) := do
  let tgt ← instantiateMVars tgt
  if tgt.isAppOfArity ``Not 1 then
    let e := tgt.appArg!
    if e.isAppOfArity ``Exists 2 then
      match e.appArg! with
      | .lam _ _ body _ =>
        if body.isAppOfArity ``And 2 && (body.getArg! 1).isAppOfArity ``RatBSDP.feasible 2 then
          return some ((body.getArg! 1).getArg! 0, .inf, none)
        return none
      | _ => return none
    return none
  unless tgt.isForall do return none
  forallTelescopeReducing tgt fun xs concl => do
    unless xs.size == 3 do return none
    let hf ← inferType xs[2]!
    unless hf.isAppOfArity ``RatBSDP.feasible 2 do return none
    let D := hf.getArg! 0
    let concl ← instantiateMVars concl
    let isObj (e : Expr) := e.isAppOfArity ``RatBSDP.objVal 2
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

unsafe def evalRatBSDPUnsafe (D : Expr) : MetaM RatBSDP := evalExpr RatBSDP (mkConst ``RatBSDP) D
@[implemented_by evalRatBSDPUnsafe] opaque evalRatBSDP (D : Expr) : MetaM RatBSDP

/-- `realfp_sdp` on a block SDP goal (`RatBSDP`): the same certificates, checked block by block. -/
def coreB (cfg : RealFP.LP.Tac.LCfg) (D : Expr) (sense : Sense) (b? : Option Expr) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  if D.hasFVar || D.hasMVar then throwError "realfp_sdp: the SDP data must be a closed term"
  let t0 ← IO.monoMsNow
  let (v, vE, hvE?) ← match b? with
    | none => pure ((0 : ℚ), toExpr (0 : ℚ), none)
    | some b =>
      if b.isAppOfArity ``Rat.cast 3 && !(b.getArg! 2).hasFVar then
        let vE := b.getArg! 2
        let v ← unsafe evalExpr ℚ (mkConst ``Rat) vE
        pure (v, vE, none)
      else
        let some v ← ratOf? b | throwError "realfp_sdp: the bound {b} is not a rational numeral"
        let vE := toExpr v
        let eqTy ← mkEq (← mkAppOptM ``Rat.cast #[mkConst ``Real, none, vE]) b
        let hv ← mkFreshExprMVar eqTy
        let gs ← Tactic.run hv.mvarId! (evalTactic (← `(tactic| norm_num)))
        unless gs.isEmpty do throwError "realfp_sdp: could not normalize the bound {b}"
        pure (v, vE, some hv)
  let Dv ← evalRatBSDP D
  let t1 ← IO.monoMsNow
  let nmax := Dv.sizes.foldl max 0
  let wantExact := match cfg.float with | some f => !f | none => nmax ≤ 6
  let (certTxt, fromTool) ← match cfg.cert with
    | some s =>
      if (s.splitOn "realfp-sdp").length > 1 || (s.splitOn "lambda ").length > 1 then
        pure (s, false)
      else do
        let f ← relPath s
        if ← f.pathExists then pure (← IO.FS.readFile f, false)
        else
          let t ← runTool Dv.toText sense wantExact
          IO.FS.writeFile f t
          logInfo m!"realfp_sdp: certificate written to {s}"
          pure (t, false)
    | none => pure (← runTool Dv.toText sense wantExact, true)
  let isFloat := (certTxt.splitOn "realfp-sdpf-cert").length > 1 ||
    (!((certTxt.splitOn "realfp-sdp-cert").length > 1) && !wantExact)
  let Dc := match sense with | .ge => Dv.negObj | .inf => Dv.zeroObj | _ => Dv
  let t2 ← IO.monoMsNow
  let mut hc : Expr := default
  let mut args : Array Expr := #[]
  let mut thm : Name := .anonymous
  let mut viaNative := false
  if isFloat then
    let some (s, Y, mu) := certF? certTxt | throwError
      "realfp_sdp: bad float certificate (need `lambda HEX` and `y HEX…` lines)"
    let ok := match sense with
      | .le => checkBF Dv Y s mu v
      | .lt => checkBFLt Dv Y s mu v
      | .ge => checkBFGe Dv Y s mu v
      | .inf => checkBFInf Dv Y s mu
    unless ok do
      let bad := (List.range Dv.nb).find? fun k => (coreF (Dc.blk k) Y s mu).isNone
      let why := if Dv.nb == 0 then "the SDP has no blocks"
        else if !Dv.blkOk then "a block index is out of range"
        else if !RealFP.LP.F.yOk (Dc.blk 0).lp Y then "a multiplier of a ≤ row is negative or not finite"
        else match bad with
        | some k =>
          if !idxOk (Dc.blk k) then s!"an index of block {k} is out of range"
          else if !Interval64.Mat.lamMinGt (zMat (Dc.blk k) Y) s then
            s!"block {k}: the slack Z - ({s}) I is not certified positive definite"
          else s!"block {k}: λ < 0 needs `mu` with Σ μᵢ Aᵢ = I (μ ≥ 0 on ≤ rows)"
        | none =>
          let sq := (fRat? s).getD 0
          s!"the certified bound is about {(boundBF Dc Y sq mu).hi}; the goal asks {v}"
      throwError "realfp_sdp: the float certificate does not check: {why}"
    let YE := mkApp (mkConst ``RealFP.LP.F.parseFloats) (mkStrLit (" ".intercalate ((List.range Y.size).map
      fun i => hex16 (Y.get! i))))
    let sE := mkApp (mkConst ``Float.ofBits) (toExpr s.toBits)
    let muE := ratsE mu
    let (chk, th) := match sense with
      | .le => (``checkBF, ``le_of_checkBF)
      | .lt => (``checkBFLt, ``lt_of_checkBFLt)
      | .ge => (``checkBFGe, ``ge_of_checkBFGe)
      | .inf => (``checkBFInf, ``not_exists_of_checkBFInf)
    let chkE := if sense == .inf then mkApp4 (mkConst chk) D YE sE muE
      else mkApp5 (mkConst chk) D YE sE muE vE
    let h ← mkFreshExprMVar (← mkEq chkE (mkConst ``Bool.true))
    let gs ← Tactic.run h.mvarId! (evalTactic (← `(tactic| native_decide)))
    unless gs.isEmpty do throwError "realfp_sdp: native_decide check failed"
    hc := h; thm := th
    args := if sense == .inf then #[D, YE, sE, muE] else #[D, YE, sE, muE, vE]
  else
    let some (s, y, mu) := certQ? certTxt | throwError
      "realfp_sdp: bad exact certificate (need `lambda RAT` and `y RAT…` lines)"
    let mut Ls : List (List (List ℚ)) := []
    let mut XCs : List (List (List ℚ)) := []
    for k in [0:Dv.nb] do
      let Bk := Dc.blk k
      let L := zList Bk y
      let A := (List.range Bk.n).map fun i => (List.range Bk.n).map fun j =>
        RealFP.PDQ.qg L i j - if i = j then s else 0
      let XC ← match RealFP.PDQ.ldlInv Bk.n A with
        | .ok X => pure X
        | .error e => throwError
            "realfp_sdp: the exact certificate does not check: block {k}: {e} (Z - λ I)"
      Ls := Ls ++ [L]; XCs := XCs ++ [XC]
    let ok := match sense with
      | .le => checkBQ Dv y s mu Ls XCs v
      | .lt => checkBQLt Dv y s mu Ls XCs v
      | .ge => checkBQGe Dv y s mu Ls XCs v
      | .inf => checkBQInf Dv y s mu Ls XCs
    unless ok do
      let why := if Dv.nb == 0 then "the SDP has no blocks"
        else if !Dv.blkOk then "a block index is out of range"
        else if !signOk (Dc.blk 0) (fun t => y.getD t 0) then "a multiplier of a ≤ row is negative"
        else if !(coreBQ Dc y s mu Ls XCs) then
          "an index is out of range, or λ < 0 needs `mu` with Σ μᵢ Aᵢ = I (μ ≥ 0 on ≤ rows)"
        else s!"the certified bound is {boundBQ Dc y s mu}; the goal asks {v}"
      throwError "realfp_sdp: the exact certificate does not check: {why}"
    let (chk, th) := match sense with
      | .le => (``checkBQ, ``le_of_checkBQ)
      | .lt => (``checkBQLt, ``lt_of_checkBQLt)
      | .ge => (``checkBQGe, ``ge_of_checkBQGe)
      | .inf => (``checkBQInf, ``not_exists_of_checkBQInf)
    let base := #[D, ratsE y, toExpr s, ratsE mu, toExpr Ls, toExpr XCs]
    let as := if sense == .inf then base else base.push vE
    let h ← mkFreshExprMVar (← mkEq (mkAppN (mkConst chk) as) (mkConst ``Bool.true))
    let st ← saveState
    let ok ← try
        let gs ← Tactic.run h.mvarId! (evalTactic (← `(tactic| decide +kernel)))
        pure gs.isEmpty
      catch _ => pure false
    unless ok do
      st.restore
      viaNative := true
      let gs ← Tactic.run h.mvarId! (evalTactic (← `(tactic| native_decide)))
      unless gs.isEmpty do throwError "realfp_sdp: exact check failed"
      unless cfg.quiet do
        logInfo m!"realfp_sdp: the kernel could not evaluate the data; checked the exact \
          certificate by native_decide"
    hc := h; thm := th; args := as
  let t3 ← IO.monoMsNow
  let pf ← if sense == .inf then pure (mkAppN (mkConst thm) (args.push hc)) else
    forallTelescopeReducing tgt fun xs _ => do
      let p := mkAppN (mkConst thm) (args ++ #[hc, xs[0]!, xs[1]!, xs[2]!])
      let p ← match hvE? with
        | none => pure p
        | some hv =>
          if sense == .ge then mkAppM ``le_of_eq_of_le #[← mkEqSymm hv, p]
          else if sense == .lt then mkAppM ``lt_of_lt_of_eq #[p, hv]
          else mkAppM ``le_of_le_of_eq #[p, hv]
      mkLambdaFVars xs p
  unless ← isDefEq (← inferType pf) tgt do
    throwError "realfp_sdp: internal error (proof type mismatch)"
  let mode := if isFloat then "float, native_decide"
    else if viaNative then "exact, native_decide" else "exact, decide +kernel"
  if fromTool && !cfg.quiet then
    logInfo m!"realfp_sdp: {mode} certificate from realfp-sdp ({Dv.nb} blocks {toString Dv.sizes.toList}, \
      {Dv.m} rows); use (cert := \"name.cert\") to store it"
  if cfg.timing then
    logInfo m!"realfp_sdp ({mode}): {Dv.nb} blocks {toString Dv.sizes.toList}, {Dv.m} rows: evaluate data \
      {t1 - t0} ms, certificate {t2 - t1} ms, check {t3 - t2} ms"
  goal.assign pf
  replaceMainGoal []

/-- `realfp_sdp`: SDP weak-duality bounds (see the module docstring). Options as `realfp_lp`:
`(cert := "file" | "inline text")`, `(float := true|false)`, `(timing := true)`, `(quiet := true)`. -/
syntax (name := realfpSdp) "realfp_sdp" (ppSpace lpOpt)* : tactic

@[tactic realfpSdp] def evalRealfpSdp : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_sdp $opts:lpOpt*) => do
    let cfg ← RealFP.LP.Tac.parseOpts opts
    let tgt ← instantiateMVars (← getMainTarget)
    match ← goalShapeB? tgt with
    | some (D, sense, b?) => coreB cfg D sense b?
    | none => core cfg
  | _ => throwUnsupportedSyntax

end Tac

end RealFP.SDP
