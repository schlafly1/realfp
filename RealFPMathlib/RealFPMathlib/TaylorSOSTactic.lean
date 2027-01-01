/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The `realfp_taylor_sos` tactic: hybrid multivariate Taylor-model + exact Putinar SOS prover
for non-polynomial inequalities on boxes (`docs/TAYLOR_SOS.md`).

Usage:
```lean
example : ∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
    ∀ y ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
      (2 - 1 / 100000 : ℝ) ≤ Real.exp (x - y) + Real.exp (y - x) := by
  realfp_taylor_sos (order := 6)
```

Options: `(order := N)` (Taylor degree, default 4), `(prec := P)` (dyadic coefficient bits,
default 24), `(depth := D)` (max split depth, default 10), `(maxBoxes := M)` (default 2000),
`(chunk := C)` (default 64), `(trust := kernel | native)` (default inherits `realfp.trust`,
which is `kernel`).
-/
import RealFPMathlib.TaylorSOS
import RealFPMathlib.IntervalTactic

open Lean Meta Elab Tactic
open Interval64.KF
open RealFP.IntervalTactic
open RealFP.TaylorSOS

namespace RealFP.TaylorSOSTactic

/-- Configuration for `realfp_taylor_sos`. -/
structure TSOSCfg where
  order : Nat := 4
  prec : Nat := 24
  depth : Nat := 10
  maxBoxes : Nat := 2000
  chunk : Nat := 64
  maxSosCalls : Nat := 32
  deriving Repr, Inhabited

/-! ### Split / leaf helper lemmas for chunked kernel checking -/

section Helpers
set_option linter.concreteInstances false
variable [ExtTbl]

theorem checkTSOS_split_of (e : IExpr) (g : KI → Bool) (upper : Bool)
    (i m : Nat) (l r : TSOSCert) (env : List KI)
    (hm : (!isNaN m && Nat.blt m (2 ^ 64)) = true)
    (hl : checkTSOS e g upper l (env.set i ⟨(env.getD i zeroK).lo, m⟩) = true)
    (hr : checkTSOS e g upper r (env.set i ⟨m, (env.getD i zeroK).hi⟩) = true) :
    checkTSOS e g upper (.split i m l r) env = true := by
  simp only [checkTSOS, Bool.and_eq_true] at hm ⊢
  exact ⟨⟨hm, hl⟩, hr⟩

theorem checkTSOS_m_of (e : IExpr) (g : KI → Bool) (upper : Bool) (c : MCert) (env : List KI)
    (h : checkM e g upper c env = true) :
    checkTSOS e g upper (.m c) env = true := h

end Helpers

/-! ### Certificate reflection to `Expr` -/

def tsosCertToExpr : TSOSCert → Expr
  | .m c => mkApp (mkConst ``TSOSCert.m) (mcertToExpr c)
  | .split i m l r =>
    mkApp4 (mkConst ``TSOSCert.split) (toExpr i) (toExpr m) (tsosCertToExpr l) (tsosCertToExpr r)
  | .tsos ord prec c cert =>
    mkApp4 (mkConst ``TSOSCert.tsos) (toExpr ord) (toExpr prec) (toExpr c) (sosCertToExpr cert)

def tsosLeaves : TSOSCert → Nat
  | .m c => mLeaves c
  | .split _ _ l r => tsosLeaves l + tsosLeaves r
  | .tsos _ _ _ _ => 1

def tsosStats : TSOSCert → Nat × Nat
  | .m c => (mLeaves c, 0)
  | .split _ _ l r =>
    let (i1, s1) := tsosStats l
    let (i2, s2) := tsosStats r
    (i1 + i2, s1 + s2)
  | .tsos _ _ _ _ => (0, 1)

/-! ### Untrusted search: interval clearing + multivariate Taylor-model + Putinar SOS -/

/-- Result of attempting a Taylor-model + Putinar SOS leaf on a subbox.
- `skipped`: Taylor remainder was non-finite or too large at the box midpoint (`pTarget(0) < 0`),
  so the SDP solver was not called.
- `failed`: SDP solver was called but did not produce a verified certificate.
- `proved cert`: verified `TSOSCert.tsos` leaf. -/
inductive TryTSOSResult
  | skipped
  | failed
  | proved (cert : TSOSCert)

/-- Try to close a subbox `env` with a single Taylor-model + Putinar SOS leaf. -/
def tryTaylorSOS (e : IExpr) (g : KI → Bool) (upper : Bool) (ord prec : Nat) (c : ℚ) (n : Nat)
    (env : List KI) (escalate : Bool) : TryTSOSResult :=
  if !g (KI.ofRat c) then .skipped
  else match boxMidHalf? env with
  | none => .skipped
  | some (ms, hs) =>
    let A := mtmEval ord prec ms hs e
    if isNaN A.R.lo || isNaN A.R.hi then .skipped
    else match Interval64.Spec.bitsToRat? (UInt64.ofNat A.R.lo),
               Interval64.Spec.bitsToRat? (UInt64.ofNat A.R.hi) with
    | some rLo, some rHi =>
      let pTarget :=
        if upper then RealFP.SOS.Poly.sub (RealFP.SOS.Poly.const (c - rHi)) A.P
        else RealFP.SOS.Poly.add A.P (RealFP.SOS.Poly.const (rLo - c))
      -- Fast midpoint feasibility check: if pTarget(0) < 0, no SOS certificate exists on [-h, h]
      if (polySplitConst pTarget).1 < 0 then .skipped
      else
        let gs := shiftedBoxPolys hs
        let checkCert (cert : RealFP.SOS.Cert) : Option TSOSCert :=
          if tsosOK e g upper ord prec c cert env then some (.tsos ord prec c cert) else none
        -- First try linear Putinar (maxProd := 1) with solver escalation
        let r1 : Option TSOSCert :=
          match RealFP.SOS.Solve.solveSOS pTarget gs n false
              { maxProd := 1, escalate := true, maxIter := 200 } with
          | .exact cert _ _ => checkCert cert
          | _ => none
        match r1 with
        | some cert => .proved cert
        | none =>
          if escalate then
            match RealFP.SOS.Solve.solveSOS pTarget gs n false
                { maxProd := 2, escalate := true, maxIter := 250 } with
            | .exact cert _ _ =>
              match checkCert cert with
              | some cert' => .proved cert'
              | none => .failed
            | _ => .failed
          else .failed
    | _, _ => .skipped

/-- Pick the widest non-point coordinate to split at its binary64 midpoint. -/
def pickWidestSplit (env : List KI) : Option (Nat × Nat) :=
  let rec go (i : Nat) (best : Option (Nat × Nat × Float)) : List KI → Option (Nat × Nat)
    | [] => best.map fun (idx, mid, _) => (idx, mid)
    | X :: rest =>
      let lo := Float.ofBits (UInt64.ofNat X.lo)
      let hi := Float.ofBits (UInt64.ofNat X.hi)
      let w := hi - lo
      let m := (lo + hi) * 0.5
      let mBits := m.toBits.toNat
      let best' :=
        if !m.isNaN && lo < m && m < hi then
          match best with
          | none => some (i, mBits, w)
          | some (_, _, bw) => if w > bw then some (i, mBits, w) else best
        else best
      go (i + 1) best' rest
  go 0 none env

set_option linter.concreteInstances false in
/-- Recursive hybrid search:
1. Fast interval leaves (natural / centered form) clear subboxes away from tight regions.
2. Taylor-model + Putinar SOS leaf (`TSOSCert.tsos`) closes tight subboxes once the Taylor
   remainder shrinks below the margin.
3. Otherwise bisect the widest coordinate at its binary64 midpoint. -/
partial def buildTaylorSOS [ExtTbl] (cfg : TSOSCfg) (e : IExpr) (ds : Array IExpr)
    (g : KI → Bool) (upper : Bool) (c : ℚ) (n : Nat) :
    Nat → List KI → StateM (Nat × Nat) (Except String TSOSCert)
  | depth, env => do
    let (leaves, sosCalls) ← get
    if leaves ≥ cfg.maxBoxes then
      return .error s!"exceeded maxBoxes ({cfg.maxBoxes})"
    -- 1. Fast interval enclosure (natural)
    if g (evalF env e) then
      modify fun (l, sc) => (l + 1, sc)
      return .ok (.m (.enc .nat))
    -- 2. Fast centered-form enclosure
    if domOK env e then
      let k := cenCert env
      if g (encKd e ds k env) then
        modify fun (l, sc) => (l + 1, sc)
        return .ok (.m (.enc k))
    -- 3. Try Taylor-model + Putinar SOS on this subbox
    if sosCalls < cfg.maxSosCalls then
      let escalate := depth ≥ cfg.depth || depth ≥ 3
      match tryTaylorSOS e g upper cfg.order cfg.prec c n env escalate with
      | .proved cert =>
        modify fun (l, sc) => (l + 1, sc + 1)
        return .ok cert
      | .failed =>
        modify fun (l, sc) => (l, sc + 1)
      | .skipped => pure ()
    -- 4. Bisect if depth allows
    if depth ≥ cfg.depth then
      return .error s!"reached max depth ({cfg.depth}) without closing subbox"
    let some (idx, mid) := pickWidestSplit env
      | return .error "cannot split box further"
    let X := env.getD idx zeroK
    let lEnv := env.set idx ⟨X.lo, mid⟩
    let rEnv := env.set idx ⟨mid, X.hi⟩
    match ← buildTaylorSOS cfg e ds g upper c n (depth + 1) lEnv with
    | .error err => return .error err
    | .ok lCert =>
      match ← buildTaylorSOS cfg e ds g upper c n (depth + 1) rEnv with
      | .error err => return .error err
      | .ok rCert => return .ok (.split idx mid lCert rCert)

/-! ### Proof builder and tactic front end -/

partial def proveCheckTSOS (chunk : Nat) (eE gE upperE : Expr) (cert : TSOSCert) (envE : Expr) :
    TacticM Expr := do
  match cert with
  | .split i m l r =>
    let (_, nSos) := tsosStats cert
    if tsosLeaves cert > chunk || nSos > 1 then
      let lem := mkAppN (← mkC ``checkTSOS_split_of)
        #[eE, gE, upperE, toExpr i, toExpr m, tsosCertToExpr l, tsosCertToExpr r, envE]
      let ty ← inferType lem
      let .forallE _ _ b1 _ := ty | throwError "realfp_taylor_sos: internal (split lemma)"
      let .forallE _ hlT b2 _ := b1 | throwError "realfp_taylor_sos: internal (split lemma)"
      let .forallE _ hrT _ _ := b2 | throwError "realfp_taylor_sos: internal (split lemma)"
      let hm ← mkEqRefl (mkConst ``Bool.true)
      let getEnv (t : Expr) : MetaM Expr := do
        let some (_, lhs, _) := t.eq? | throwError "realfp_taylor_sos: internal (env)"
        return lhs.appArg!
      let hl ← proveCheckTSOS chunk eE gE upperE l (← getEnv hlT)
      let hr ← proveCheckTSOS chunk eE gE upperE r (← getEnv hrT)
      return mkAppN lem #[hm, hl, hr]
    else leafChunk eE gE upperE cert envE
  | .m mc =>
    let h ← proveCheckM chunk eE gE upperE mc envE
    return mkAppN (← mkC ``checkTSOS_m_of) #[eE, gE, upperE, mcertToExpr mc, envE, h]
  | .tsos _ _ _ _ => leafChunk eE gE upperE cert envE
where
  leafChunk (eE gE upperE : Expr) (cert : TSOSCert) (envE : Expr) : TacticM Expr := do
    let chk := mkApp5 (← mkC ``checkTSOS) eE gE upperE (tsosCertToExpr cert) envE
    let hM ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
    let saved ← getGoals
    setGoals [hM.mvarId!]
    let t0 ← IO.monoMsNow
    RealFP.closeCheck
    trace[interval] "taylor_sos check ({tsosLeaves cert} leaves): {(← IO.monoMsNow) - t0} ms"
    setGoals saved
    instantiateMVars hM

def proveTaylorSOSCmp (cfg : TSOSCfg) (strict : Bool) (lhs rhs : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let (f, c, upper) ← do
    if let some c ← ratOf? rhs then pure (lhs, c, true)
    else if let some c ← ratOf? lhs then pure (rhs, c, false)
    else
      let lem := if strict then ``lt_of_sub else ``le_of_sub
      let gs ← goal.apply (mkConst lem)
      replaceMainGoal gs
      pure (← mkAppM ``HSub.hSub #[lhs, rhs], (0 : ℚ), true)
  let goal ← getMainGoal
  goal.withContext do
  let vars ← collectVars f
  let e ← reify vars f
  let bs ← vars.mapM (fun v => (findBounds v : MetaM (ℚ × ℚ)))
  let cK := KI.ofRat c
  let (g, gName, pName) :=
    match strict, upper with
    | false, true => (gLe cK.lo, ``gLe, ``proveTSOS_le)
    | true, true => (gLt cK.lo, ``gLt, ``proveTSOS_lt)
    | false, false => (gGe cK.hi, ``gGe, ``proveTSOS_ge)
    | true, false => (gGt cK.hi, ``gGt, ``proveTSOS_gt)
  -- For non-dyadic rational constants c, g (KI.ofRat c) can be false for non-strict bounds;
  -- shift by c so the bound is 0 (exact dyadic).
  let (e, c, g) ← do
    if g (KI.ofRat c) then pure (e, c, g)
    else if !strict then
      let goal ← getMainGoal
      if upper then
        let gs ← goal.apply (mkConst ``le_of_sub)
        replaceMainGoal gs
        pure (.sub e (.rat c), (0 : ℚ), gLe (KI.ofRat 0).lo)
      else
        let gs ← goal.apply (mkConst ``ge_of_sub)
        replaceMainGoal gs
        pure (.sub e (.rat c), (0 : ℚ), gGe (KI.ofRat 0).hi)
    else
      throwError "realfp_taylor_sos: strict bound with non-dyadic constant {fmtRat c} is not supported"
  let n := vars.size
  let env := boxes bs.toList
  let ds := partials e n
  let t0 ← IO.monoMsNow
  let (res, _) := (buildTaylorSOS cfg e ds g upper c n 0 env).run (0, 0)
  let cert ← match res with
    | .ok cert => pure cert
    | .error err =>
      -- Final fallback: escalate SOS directly on root box
      match tryTaylorSOS e g upper cfg.order cfg.prec c n env true with
      | .proved sc => pure sc
      | _ => throwError "realfp_taylor_sos: {err}"
  let (nInt, nSos) := tsosStats cert
  trace[interval] "taylor_sos search: {n} variable(s), order {cfg.order}, prec {cfg.prec}, \
    {nInt} interval leaf/leaves, {nSos} Taylor-SOS leaf/leaves ({(← IO.monoMsNow) - t0} ms)"
  withCurrHeartbeats do
    let eE := iexprToExpr e
    let bsE := toExpr bs.toList
    let cE := toExpr c
    let xsE ← mkListLit (mkConst ``Real) vars.toList
    let kc := mkApp (mkConst (if upper then ``KI.lo else ``KI.hi))
      (mkApp (mkConst ``KI.ofRat) cE)
    let gE := mkApp (mkConst gName) kc
    let envE := mkApp (mkConst ``boxes) bsE
    let saved ← getGoals
    let hxsM ← mkFreshExprMVar (mkApp2 (mkConst ``InBoxes) xsE bsE)
    let hM ← proveCheckTSOS cfg.chunk eE gE (toExpr upper) cert envE
    setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
    let pf := mkAppN (← mkC pName)
      #[eE, bsE, cE, tsosCertToExpr cert, hM, xsE, hxsM]
    closeWith strict pf

def taylorSosCore (cfg : TSOSCfg) : TacticM Unit := do
  let ty ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  if ty.isAppOfArity ``LE.le 4 then
    proveTaylorSOSCmp cfg false ty.appFn!.appArg! ty.appArg!
  else if ty.isAppOfArity ``LT.lt 4 then
    proveTaylorSOSCmp cfg true ty.appFn!.appArg! ty.appArg!
  else
    throwError "realfp_taylor_sos: expected an inequality (`≤`, `<`, `≥`, `>`), got {ty}"

/-- `realfp_taylor_sos`: prove non-polynomial real inequalities on boxes by combining
multivariate Taylor models with exact Putinar SOS certificates (`docs/TAYLOR_SOS.md`). -/
syntax (name := realfpTaylorSosTac) "realfp_taylor_sos" (ppSpace intervalOpt)* : tactic

@[tactic realfpTaylorSosTac] def evalRealfpTaylorSos : Tactic := fun stx => do
  let mut cfg : TSOSCfg := {}
  let mut trust : Name := `inherit
  for o in stx[1].getArgs do
    let k := o[1].getId
    let v := o[3]
    let n := v.isNatLit?
    if k == `order then cfg := { cfg with order := n.getD cfg.order }
    else if k == `prec then cfg := { cfg with prec := n.getD cfg.prec }
    else if k == `depth then cfg := { cfg with depth := n.getD cfg.depth }
    else if k == `maxBoxes then cfg := { cfg with maxBoxes := n.getD cfg.maxBoxes }
    else if k == `chunk then cfg := { cfg with chunk := n.getD cfg.chunk }
    else if k == `trust then trust := v.getId
    else throwErrorAt o "realfp_taylor_sos: unknown option {k} (expected order, prec, depth, maxBoxes, chunk, trust)"
  RealFP.requireNative
  RealFP.withTrust trust do
  liftMetaTactic fun g => do
    let (_, g) ← g.introNP (getIntrosSize (← instantiateMVars (← g.getType)))
    return [g]
  evalTactic (← `(tactic| try simp only [Set.mem_Icc, Set.mem_Ioo, Set.mem_Ico, Set.mem_Ioc,
    ge_iff_le, gt_iff_lt] at *))
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  withRegistered (taylorSosCore cfg)

end RealFP.TaylorSOSTactic
