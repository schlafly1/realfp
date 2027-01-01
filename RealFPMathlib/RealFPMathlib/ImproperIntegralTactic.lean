/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The `improper_integral_bound` tactic: kernel-checked bounds on improper integrals:
* Infinite domains `∫ x in Set.Ioi a, f x` / `Set.Ici a` with `(cutoff := T)` and `(tail := htail)`.
* Left-endpoint singularities `∫ x in a..b, f x` with `(cut := δ)` and `(head := hhead)`.

Splits the integral at `T` (or `δ`), encloses the smooth finite subinterval with `integral_bound`,
and closes the combined bound (including non-rational targets like `√π / 2 + ε`) with `interval`.
-/
import RealFPMathlib.ImproperIntegral
import RealFPMathlib.IntegralTactic

open Lean Meta Elab Tactic
open Interval64 Interval64.KF RealFP.IntervalTactic RealFP.IntegralTactic
open RealFP.ImproperIntegral

namespace RealFP.ImproperIntegralTactic

set_option linter.concreteInstances false

/-- Evaluate a closed real expression numerically to a float enclosure using `reify` + `evalI`. -/
def evalClosed [ExtTbl] (e : Expr) : TacticM (Option (ℚ × ℚ)) := do
  if let some q ← ratOf? e then return some (q, q)
  try
    let ie ← reify #[] e
    let iv := evalI [] ie
    match KQ.ratOf (KQ.bitsOf iv.lo), KQ.ratOf (KQ.bitsOf iv.hi) with
    | some l, some h => return some (l, h)
    | _, _ => return none
  catch _ => return none

/-- Numerically approximate `∫ x in a..b, f x` by midpoint Riemann sum (untrusted, only for
choosing a rational split bound between the finite integral and the target). -/
def approxIntegral [ExtTbl] (f : Expr) (qa qb : ℚ) : TacticM (Option (ℚ × ℚ)) := do
  try
    let ie ← lambdaTelescope f fun xs body => do
      unless xs.size == 1 do throwError "expected unary integrand"
      reify xs body
    let n : Nat := 128
    let step := (qb - qa) / (n : ℚ)
    let mut lo : ℚ := 0
    let mut hi : ℚ := 0
    for i in List.range n do
      let mid := qa + ((i : ℚ) + (1 / 2 : ℚ)) * step
      let iv := evalI [ofRatInterval mid mid] ie
      match KQ.ratOf (KQ.bitsOf iv.lo), KQ.ratOf (KQ.bitsOf iv.hi) with
      | some a, some b =>
        lo := lo + a * step
        hi := hi + b * step
      | _, _ => return none
    return some (lo, hi)
  catch _ => return none

/-- Pick a short decimal rational strictly between `a < b`. -/
def midDecimal (a b : ℚ) : ℚ := Id.run do
  let m := (a + b) / 2
  for k in List.range 16 do
    let d : ℚ := 10 ^ k
    let x : ℚ := ((m * d).floor : ℤ) / d
    if a < x && x < b then return x
    let x2 : ℚ := ((m * d).floor + 1 : ℤ) / d
    if a < x2 && x2 < b then return x2
  return m

/-- Close a numerical real inequality `a ≤ b` or `a < b` (possibly with `exp`, `log`, `sqrt`, `π`). -/
def closeNumIneq : TacticM Unit := do
  evalTactic (← `(tactic|
    first
    | linarith
    | norm_num
    | (push_cast; linarith)
    | interval))

/-- Prove `IntegrableOn f (Set.Ioc a T)` for a continuous integrand on `[a, T]`. -/
def proveIntegrableOnIoc : TacticM Unit := do
  evalTactic (← `(tactic|
    first
    | (apply Continuous.integrableOn_Ioc; fun_prop)
    | (apply ContinuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self;
       apply ContinuousOn.mono _ (Set.Subset.refl _); fun_prop)
    | (apply (intervalIntegral.intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1;
       apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num); fun_prop)))

/-- Prove `IntervalIntegrable f volume δ b` for a continuous integrand on `[δ, b]`. -/
def proveIntervalIntegrable : TacticM Unit := do
  evalTactic (← `(tactic|
    first
    | (apply Continuous.intervalIntegrable; fun_prop)
    | (apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num); fun_prop)))

syntax improperOpt :=
  "(" ident ":=" term ")"

/-- `improper_integral_bound`: kernel-checked bounds on improper integrals.
* Infinite domain (`Set.Ioi` / `Set.Ici`): `improper_integral_bound (cutoff := T) (tail := htail)`
* Endpoint singularity (`∫ x in a..b, f x`): `improper_integral_bound (cut := δ) (head := hhead)`
Also accepts `(precision := 64|128)`, `(order := K)`, `(maxBoxes := n)`, `(trust := kernel|native)`. -/
syntax (name := improperIntegralBoundTac) "improper_integral_bound" (ppSpace improperOpt)* : tactic

/-- Parse `∫ x in Set.Ioi a, f x` or `∫ x in Set.Ici a, f x`. Returns `(isIci, aE, fE)`. -/
def parseIoi? (I : Expr) : TacticM (Option (Bool × Expr × Expr)) := do
  let I ← instantiateMVars I
  let (fn, as) := I.getAppFnArgs
  if fn == ``MeasureTheory.integral && as.size ≥ 5 then
    let meas := ← instantiateMVars as[as.size - 2]!
    let fE := as[as.size - 1]!
    let (mfn, mas) := meas.getAppFnArgs
    if mfn == ``MeasureTheory.Measure.restrict && mas.size ≥ 3 then
      let s ← instantiateMVars mas[mas.size - 1]!
      let (sfn, sas) := s.getAppFnArgs
      if sfn == ``Set.Ioi && sas.size ≥ 3 then
        return some (false, sas[sas.size - 1]!, fE)
      if sfn == ``Set.Ici && sas.size ≥ 3 then
        return some (true, sas[sas.size - 1]!, fE)
  return none

/-- Parse `∫ x in a..b, f x`. Returns `(aE, bE, fE)`. -/
def parseIntervalInt? (I : Expr) : TacticM (Option (Expr × Expr × Expr)) := do
  let I ← instantiateMVars I
  let (fn, as) := I.getAppFnArgs
  if fn == ``intervalIntegral && as.size ≥ 4 then
    return some (as[as.size - 3]!, as[as.size - 2]!, as[as.size - 4]!)
  return none

/-- Extract `(tLo, tHi)` from a tail/head hypothesis of type `... ∧ (tLo ≤ I ∧ I ≤ tHi)`. -/
def parseBoundsHyp (ty : Expr) : TacticM (Option (Expr × Expr)) := do
  let ty ← whnfR (← instantiateMVars ty)
  match ty.getAppFnArgs with
  | (``And, #[_, rest]) =>
    let rest ← whnfR (← instantiateMVars rest)
    match rest.getAppFnArgs with
    | (``And, #[hlo, hhi]) =>
      let hlo ← whnfR (← instantiateMVars hlo)
      let hhi ← whnfR (← instantiateMVars hhi)
      match hlo.getAppFnArgs, hhi.getAppFnArgs with
      | (``LE.le, #[_, _, lo, _]), (``LE.le, #[_, _, _, hi]) => return some (lo, hi)
      | _, _ => return none
    | _ => return none
  | _ => return none

/-- Solve one improper-integral inequality or Icc conjunction for `Set.Ioi`/`Set.Ici`. -/
def solveIoi [ExtTbl] (cutoffStx tailStx : Term) (cfg : ICfg) (prec128 : Bool) : TacticM Unit := withMainContext do
  evalTactic (← `(tactic| try simp only [Set.mem_Icc]))
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  -- Extract (I, loTarget?, hiTarget?) where targets are arbitrary real Exprs
  let (I, loTarget?, hiTarget?, isConj) ← do
    match t.getAppFnArgs with
    | (``And, #[p, q]) =>
      let p ← whnfR (← instantiateMVars p)
      let q ← whnfR (← instantiateMVars q)
      match p.getAppFnArgs, q.getAppFnArgs with
      | (``LE.le, #[_, _, l1, r1]), (``LE.le, #[_, _, l2, r2]) =>
        if (← parseIoi? r1).isSome && (← isDefEq r1 l2) then
          pure (r1, some (l1, false), some (r2, false), true)
        else throwError "improper_integral_bound: expected `lo ≤ I ∧ I ≤ hi`"
      | _, _ => throwError "improper_integral_bound: unsupported conjunction {t}"
    | (``LE.le, #[_, _, l, r]) | (``LT.lt, #[_, _, l, r]) =>
      let strict := t.isAppOf ``LT.lt
      if (← parseIoi? r).isSome then pure (r, some (l, strict), none, false)
      else if (← parseIoi? l).isSome then pure (l, none, some (r, strict), false)
      else throwError "improper_integral_bound: no `∫ x in Set.Ioi/Ici a, f x` in {t}"
    | _ => throwError "improper_integral_bound: unsupported goal {t}"
  let some (isIci, aE, fE) ← parseIoi? I | throwError "improper_integral_bound: cannot parse Ioi"
  let tailE ← elabTerm tailStx none
  let tailTy ← inferType tailE
  let some (tLoE, tHiE) ← parseBoundsHyp tailTy |
    throwError "improper_integral_bound: `tail` must have type `IntegrableOn f (Ioi T) ∧ tLo ≤ ∫ ... ∧ ∫ ... ≤ tHi`, got {tailTy}"
  let cutoffE ← elabTerm cutoffStx (some (mkConst ``Real))
  let some qa ← ratOf? aE | throwError "improper_integral_bound: lower limit must be a rational numeral"
  let some qT ← ratOf? cutoffE | throwError "improper_integral_bound: cutoff must be a rational numeral"
  let some (finApproxLo, finApproxHi) ← approxIntegral fE qa qT |
    throwError "improper_integral_bound: could not approximate finite integral on [{qa}, {qT}]"
  let some (tLoL, _) ← evalClosed tLoE |
    throwError "improper_integral_bound: could not numerically enclose tail lower bound {tLoE}"
  let some (_, tHiH) ← evalClosed tHiE |
    throwError "improper_integral_bound: could not numerically enclose tail upper bound {tHiE}"
  -- Compute rational bounds (qFinLo?, qFinHi?) for the finite integral ∫ x in a..T, f x
  let qFinLo? : Option (ℚ × Bool) ← match loTarget? with
    | none => pure none
    | some (loE, strict) =>
      let some (_, loH) ← evalClosed loE |
        throwError "improper_integral_bound: could not enclose lower target {loE}"
      let need := loH - tLoL
      if need < finApproxLo then pure (some (midDecimal need ((need + finApproxLo) / 2), false))
      else pure (some (need, strict))
  let qFinHi? : Option (ℚ × Bool) ← match hiTarget? with
    | none => pure none
    | some (hiE, strict) =>
      let some (hiL, _) ← evalClosed hiE |
        throwError "improper_integral_bound: could not enclose upper target {hiE}"
      let need := hiL - tHiH
      if finApproxHi < need then pure (some (midDecimal ((finApproxHi + need) / 2) need, false))
      else pure (some (need, strict))
  -- Rewrite I = (∫ x in a..T, f x) + ∫ x in Ioi T, f x
  let splitThm := if isIci then mkIdent ``integral_Ici_eq_add else mkIdent ``integral_Ioi_eq_add
  let hTail := mkIdent `hImpTail
  let hSplit := mkIdent `hImpSplit
  let aStx ← PrettyPrinter.delab aE
  evalTactic (← `(tactic|
    (have $hTail:ident := $tailStx
     have $hSplit:ident := $splitThm (a := ($aStx : ℝ)) (T := ($cutoffStx : ℝ)) (by norm_num) (by
       first
       | (apply Continuous.integrableOn_Ioc; fun_prop)
       | (apply Continuous.integrableOn_Ioc; exact continuous_const.div (by fun_prop) (fun _ => by positivity))
       | (apply (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self)) $hTail:ident.1
     rw [$hSplit:ident])))
  -- Now call integral_bound to add hypothesis hFin on ∫ x in a..T, f x
  let vol ← mkAppOptM ``MeasureTheory.volume #[some (mkConst ``Real), none]
  let finI ← mkAppM ``intervalIntegral #[fE, aE, cutoffE, vol]
  if prec128 then
    addBound128 finI qFinLo? qFinHi? cfg
  else
    addBoundAuto finI qFinLo? qFinHi? cfg
  -- Simplify hI and close with tail bounds + interval/linarith
  let hI := mkIdent `hI
  let hI1 := mkIdent `hI1
  let hI2 := mkIdent `hI2
  evalTactic (← `(tactic|
    (simp only [Interval64.KF.IExpr.denote, Interval64.KF.IExpr.denoteList,
      List.getD_cons_zero, List.getD_cons_succ] at $hI:ident
     push_cast at $hI:ident
     obtain ⟨$hI1:ident, $hI2:ident⟩ := $hI:ident)))
  let closeSide : TacticM Unit := do
    evalTactic (← `(tactic|
      first
      | linarith [$hTail:ident.2.1, $hTail:ident.2.2]
      | (refine le_trans (add_le_add $hI2:ident $hTail:ident.2.2) ?_; first | linarith | (norm_num; done) | interval)
      | (refine le_trans ?_ (add_le_add $hI1:ident $hTail:ident.2.1); first | linarith | (norm_num; done) | interval)
      | (refine lt_of_le_of_lt (add_le_add $hI2:ident $hTail:ident.2.2) ?_; first | linarith | (norm_num; done) | interval)
      | (refine lt_of_lt_of_le ?_ (add_le_add $hI1:ident $hTail:ident.2.1); first | linarith | (norm_num; done) | interval)))
  if isConj then
    evalTactic (← `(tactic| constructor))
    let gs ← getGoals
    for g in gs do
      setGoals [g]; closeSide
  else
    closeSide

/-- Solve one endpoint-singularity inequality or Icc conjunction for `∫ x in a..b, f x`. -/
def solveCut [ExtTbl] (cutStx headStx : Term) (cfg : ICfg) (prec128 : Bool) : TacticM Unit := withMainContext do
  evalTactic (← `(tactic| try simp only [Set.mem_Icc]))
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let (I, loTarget?, hiTarget?, isConj) ← do
    match t.getAppFnArgs with
    | (``And, #[p, q]) =>
      let p ← whnfR (← instantiateMVars p)
      let q ← whnfR (← instantiateMVars q)
      match p.getAppFnArgs, q.getAppFnArgs with
      | (``LE.le, #[_, _, l1, r1]), (``LE.le, #[_, _, l2, r2]) =>
        if (← parseIntervalInt? r1).isSome && (← isDefEq r1 l2) then
          pure (r1, some (l1, false), some (r2, false), true)
        else throwError "improper_integral_bound: expected `lo ≤ I ∧ I ≤ hi`"
      | _, _ => throwError "improper_integral_bound: unsupported conjunction {t}"
    | (``LE.le, #[_, _, l, r]) | (``LT.lt, #[_, _, l, r]) =>
      let strict := t.isAppOf ``LT.lt
      if (← parseIntervalInt? r).isSome then pure (r, some (l, strict), none, false)
      else if (← parseIntervalInt? l).isSome then pure (l, none, some (r, strict), false)
      else throwError "improper_integral_bound: no `∫ x in a..b, f x` in {t}"
    | _ => throwError "improper_integral_bound: unsupported goal {t}"
  let some (_, bE, fE) ← parseIntervalInt? I | throwError "improper_integral_bound: cannot parse intervalIntegral"
  let headE ← elabTerm headStx none
  let headTy ← inferType headE
  let some (hLoE, hHiE) ← parseBoundsHyp headTy |
    throwError "improper_integral_bound: `head` must have type `IntervalIntegrable f volume a δ ∧ hLo ≤ ∫ ... ∧ ∫ ... ≤ hHi`, got {headTy}"
  let cutE ← elabTerm cutStx (some (mkConst ``Real))
  let some qδ ← ratOf? cutE | throwError "improper_integral_bound: cut must be a rational numeral"
  let some qb ← ratOf? bE | throwError "improper_integral_bound: upper limit must be a rational numeral"
  let some (bodyApproxLo, bodyApproxHi) ← approxIntegral fE qδ qb |
    throwError "improper_integral_bound: could not approximate smooth integral on [{qδ}, {qb}]"
  let some (hLoL, _) ← evalClosed hLoE |
    throwError "improper_integral_bound: could not enclose head lower bound {hLoE}"
  let some (_, hHiH) ← evalClosed hHiE |
    throwError "improper_integral_bound: could not enclose head upper bound {hHiE}"
  let qBodyLo? : Option (ℚ × Bool) ← match loTarget? with
    | none => pure none
    | some (loE, strict) =>
      let some (_, loH) ← evalClosed loE |
        throwError "improper_integral_bound: could not enclose lower target {loE}"
      let need := loH - hLoL
      if need < bodyApproxLo then pure (some (midDecimal need ((need + bodyApproxLo) / 2), false))
      else pure (some (need, strict))
  let qBodyHi? : Option (ℚ × Bool) ← match hiTarget? with
    | none => pure none
    | some (hiE, strict) =>
      let some (hiL, _) ← evalClosed hiE |
        throwError "improper_integral_bound: could not enclose upper target {hiE}"
      let need := hiL - hHiH
      if bodyApproxHi < need then pure (some (midDecimal ((bodyApproxHi + need) / 2) need, false))
      else pure (some (need, strict))
  let hHead := mkIdent `hImpHead
  let hSplit := mkIdent `hImpSplit
  let bStx ← PrettyPrinter.delab bE
  evalTactic (← `(tactic|
    (have $hHead:ident := $headStx
     have $hSplit:ident := (intervalIntegral.integral_add_adjacent_intervals (c := ($bStx : ℝ)) $hHead:ident.1 (by
       first
       | (apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num);
          have _hCutPos : (0 : ℝ) < ($cutStx : ℝ) := by norm_num
          first
          | (apply ContinuousOn.mul; exact Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le _hCutPos hx.1); fun_prop)
          | (apply ContinuousOn.div continuousOn_const Real.continuous_sqrt.continuousOn; intro x hx; exact (Real.sqrt_pos.2 (lt_of_lt_of_le _hCutPos hx.1)).ne')
          | (exact Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le _hCutPos hx.1))
          | fun_prop)
       | (apply Continuous.intervalIntegrable; fun_prop))).symm
     rw [$hSplit:ident])))
  let vol ← mkAppOptM ``MeasureTheory.volume #[some (mkConst ``Real), none]
  let bodyI ← mkAppM ``intervalIntegral #[fE, cutE, bE, vol]
  if prec128 then
    addBound128 bodyI qBodyLo? qBodyHi? cfg
  else
    addBoundAuto bodyI qBodyLo? qBodyHi? cfg
  let hI := mkIdent `hI
  let hI1 := mkIdent `hI1
  let hI2 := mkIdent `hI2
  evalTactic (← `(tactic|
    (simp only [Interval64.KF.IExpr.denote, Interval64.KF.IExpr.denoteList,
      List.getD_cons_zero, List.getD_cons_succ] at $hI:ident
     push_cast at $hI:ident
     obtain ⟨$hI1:ident, $hI2:ident⟩ := $hI:ident)))
  let closeSide : TacticM Unit := do
    evalTactic (← `(tactic|
      first
      | linarith [$hHead:ident.2.1, $hHead:ident.2.2]
      | (refine le_trans (add_le_add $hHead:ident.2.2 $hI2:ident) ?_; first | linarith | (norm_num; done) | interval)
      | (refine le_trans ?_ (add_le_add $hHead:ident.2.1 $hI1:ident); first | linarith | (norm_num; done) | interval)
      | (refine lt_of_le_of_lt (add_le_add $hHead:ident.2.2 $hI2:ident) ?_; first | linarith | (norm_num; done) | interval)
      | (refine lt_of_lt_of_le ?_ (add_le_add $hHead:ident.2.1 $hI1:ident); first | linarith | (norm_num; done) | interval)))
  if isConj then
    evalTactic (← `(tactic| constructor))
    let gs ← getGoals
    for g in gs do
      setGoals [g]; closeSide
  else
    closeSide

@[tactic improperIntegralBoundTac] def evalImproperIntegralBound : Tactic := fun stx => do
  let mut cfg : ICfg := {}
  let mut trust : Name := `inherit
  let mut prec128 := false
  let mut cutoff? : Option Term := none
  let mut tail? : Option Term := none
  let mut cut? : Option Term := none
  let mut head? : Option Term := none
  for o in stx[1].getArgs do
    let k := o[1].getId
    let val : Term := ⟨o[3]⟩
    if k == `cutoff then cutoff? := some val
    else if k == `tail then tail? := some val
    else if k == `cut then cut? := some val
    else if k == `head then head? := some val
    else if k == `trust then trust := o[3].getId
    else if k == `order then
      let some K := o[3].isNatLit? | throwErrorAt o "improper_integral_bound: (order := K) needs a numeral"
      cfg := { cfg with orders := [K] }
    else if k == `maxBoxes then
      let some m := o[3].isNatLit? | throwErrorAt o "improper_integral_bound: (maxBoxes := n) needs a numeral"
      cfg := { cfg with maxCells := m }
    else if k == `precision then
      match o[3].isNatLit? with
      | some 64 => prec128 := false
      | some 128 => prec128 := true
      | _ => throwErrorAt o "improper_integral_bound: precision must be 64 or 128"
    else throwErrorAt o "improper_integral_bound: unknown option `{k}`"
  RealFP.requireNative
  RealFP.withTrust trust do
  withRegistered do
    match cutoff?, tail?, cut?, head? with
    | some c, some t, none, none => solveIoi c t cfg prec128
    | none, none, some c, some h => solveCut c h cfg prec128
    | _, _, _, _ =>
      throwError "improper_integral_bound: pass either (cutoff := T) (tail := htail) for infinite domains or (cut := δ) (head := hhead) for endpoint singularities"

end RealFP.ImproperIntegralTactic
