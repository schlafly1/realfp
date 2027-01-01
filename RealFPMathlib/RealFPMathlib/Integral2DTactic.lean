/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The `integral2_bound` tactic: kernel-checked bounds on 2D integrals over rectangles,
both iterated (`∫ x in a..b, ∫ y in c..d, f x y`) and product-measure
(`∫ p in Set.Icc a b ×ˢ Set.Icc c d, f p`), via multivariate Taylor models (`Integral2D`).
-/
import RealFPMathlib.Integral2D

open Lean Meta Elab Tactic
open Interval64 Interval64.KF RealFP.IntervalTactic RealFP.Integral2D

namespace RealFP.Integral2DTactic

set_option linter.concreteInstances false

/-- A rational strictly between `a < b` with a short decimal expansion. -/
def between (a b : ℚ) : ℚ := Id.run do
  for k in List.range 40 do
    let d : ℚ := 10 ^ k
    let x : ℚ := ((a * d).floor + 1 : ℤ) / d
    if a < x && x < b then return x
  return (a + b) / 2

def meetsRat (lo hi : ℚ) (lower upper : Option (ℚ × Bool)) : Bool :=
  let okL := match lower with
    | some (c, true) => decide (c < lo)
    | some (c, false) => decide (c ≤ lo)
    | none => true
  let okU := match upper with
    | some (c, true) => decide (hi < c)
    | some (c, false) => decide (hi ≤ c)
    | none => true
  okL && okU

private inductive STree where
  | leaf (xl xh yl yh : ℚ) (ord prec : Nat) (bnd : Option (ℚ × ℚ))
  | splitX (mid : ℚ) (l r : STree)
  | splitY (mid : ℚ) (l r : STree)

private def STree.toCert : STree → RectCert
  | .leaf _ _ _ _ ord prec _ => .leaf ord prec
  | .splitX mid l r => .splitX mid l.toCert r.toCert
  | .splitY mid l r => .splitY mid l.toCert r.toCert

private def STree.leaves : STree → Nat
  | .leaf .. => 1
  | .splitX _ l r | .splitY _ l r => l.leaves + r.leaves

private def STree.total : STree → Option (ℚ × ℚ)
  | .leaf _ _ _ _ _ _ b => b
  | .splitX _ l r | .splitY _ l r =>
    match l.total, r.total with
    | some (l1, u1), some (l2, u2) => some (l1 + l2, u1 + u2)
    | _, _ => none

private def STree.maxErr : STree → ℚ
  | .leaf _ _ _ _ _ _ none => (1000000 : ℚ)
  | .leaf _ _ _ _ _ _ (some (lo, hi)) => hi - lo
  | .splitX _ l r | .splitY _ l r => max l.maxErr r.maxErr

private def STree.splitWorst [ExtTbl] (e : IExpr) (thresh : ℚ) (budget : Nat) : STree → STree × Nat
  | t@(.leaf xl xh yl yh ord prec bnd) =>
    if budget == 0 then (t, 0)
    else
      let err := match bnd with | none => (1000000 : ℚ) | some (lo, hi) => hi - lo
      if err ≥ thresh then
        if xh - xl ≥ yh - yl then
          let mid := (xl + xh) / 2
          let l := STree.leaf xl mid yl yh ord prec (cell2D ord prec e xl mid yl yh)
          let r := STree.leaf mid xh yl yh ord prec (cell2D ord prec e mid xh yl yh)
          (.splitX mid l r, budget - 1)
        else
          let mid := (yl + yh) / 2
          let l := STree.leaf xl xh yl mid ord prec (cell2D ord prec e xl xh yl mid)
          let r := STree.leaf xl xh mid yh ord prec (cell2D ord prec e xl xh mid yh)
          (.splitY mid l r, budget - 1)
      else (t, budget)
  | .splitX mid l r =>
    let (l', b1) := l.splitWorst e thresh budget
    let (r', b2) := r.splitWorst e thresh b1
    (.splitX mid l' r', b2)
  | .splitY mid l r =>
    let (l', b1) := l.splitWorst e thresh budget
    let (r', b2) := r.splitWorst e thresh b1
    (.splitY mid l' r', b2)

/-- Adaptive search for a `RectCert` at a fixed Taylor order and dyadic rounding precision. -/
def searchOrder [ExtTbl] (e : IExpr) (ord prec : Nat) (qa qb qc qd : ℚ)
    (lower upper : Option (ℚ × Bool)) (maxLeaves : Nat) : Option (RectCert × ℚ × ℚ × Nat) := Id.run do
  let mut t := STree.leaf qa qb qc qd ord prec (cell2D ord prec e qa qb qc qd)
  for _ in List.range 32 do
    if let some (lo, hi) := t.total then
      if meetsRat lo hi lower upper then
        return some (t.toCert, lo, hi, t.leaves)
    let cur := t.leaves
    if cur ≥ maxLeaves then return none
    let thresh := t.maxErr / 4
    let (t', _) := t.splitWorst e thresh (maxLeaves - cur)
    if t'.leaves == cur then return none
    t := t'
  return none

/-- Convert a `RectCert` to a Lean `Expr`. -/
def rectCertToExpr : RectCert → Expr
  | .leaf ord prec =>
    mkApp2 (mkConst ``RectCert.leaf) (toExpr ord) (toExpr prec)
  | .splitX mid l r =>
    mkApp3 (mkConst ``RectCert.splitX) (toExpr mid) (rectCertToExpr l) (rectCertToExpr r)
  | .splitY mid l r =>
    mkApp3 (mkConst ``RectCert.splitY) (toExpr mid) (rectCertToExpr l) (rectCertToExpr r)

/-- Parse a 2D integral expression: either
    `∫ x in a..b, ∫ y in c..d, f x y` (returns `isProd = false`) or
    `∫ p in Set.Icc a b ×ˢ Set.Icc c d, f p` (returns `isProd = true`). -/
def parseIntegral2? (I : Expr) : TacticM (Option (Bool × Expr × Expr × Expr × Expr × IExpr)) := do
  let I ← instantiateMVars I
  let (fn, as) := I.getAppFnArgs
  if fn == ``intervalIntegral && as.size ≥ 4 then
    let fOuter := as[as.size - 4]!
    let aE := as[as.size - 3]!
    let bE := as[as.size - 2]!
    let res ← lambdaTelescope fOuter fun xs outerBody => do
      if xs.size != 1 then return none
      let outerBody ← instantiateMVars outerBody
      let (fn2, as2) := outerBody.getAppFnArgs
      if fn2 == ``intervalIntegral && as2.size ≥ 4 then
        let fInner := as2[as2.size - 4]!
        let cE := as2[as2.size - 3]!
        let dE := as2[as2.size - 2]!
        lambdaTelescope fInner fun ys innerBody => do
          if ys.size != 1 then return none
          let e ← reify #[xs[0]!, ys[0]!] innerBody
          return some (false, aE, bE, cE, dE, e)
      else return none
    return res
  else if fn == ``MeasureTheory.integral && as.size ≥ 5 then
    let meas := as[as.size - 2]!
    let fProd := as[as.size - 1]!
    let (mfn, mas) := (← instantiateMVars meas).getAppFnArgs
    if mfn == ``MeasureTheory.Measure.restrict && mas.size ≥ 3 then
      let s ← whnfR (← instantiateMVars mas[mas.size - 1]!)
      let (sfn, sas) := s.getAppFnArgs
      if (sfn == ``Set.prod && sas.size ≥ 4) || (sfn == ``SProd.sprod && sas.size ≥ 6) then
        let sx ← instantiateMVars sas[sas.size - 2]!
        let sy ← instantiateMVars sas[sas.size - 1]!
        let (xfn, xas) := sx.getAppFnArgs
        let (yfn, yas) := sy.getAppFnArgs
        if xfn == ``Set.Icc && xas.size ≥ 4 && yfn == ``Set.Icc && yas.size ≥ 4 then
          let aE := xas[xas.size - 2]!
          let bE := xas[xas.size - 1]!
          let cE := yas[yas.size - 2]!
          let dE := yas[yas.size - 1]!
          let e ← withLocalDeclD `x (mkConst ``Real) fun x =>
            withLocalDeclD `y (mkConst ``Real) fun y => do
              let pair ← mkAppM ``Prod.mk #[x, y]
              let applied := fProd.beta #[pair]
              let body ← Meta.transform applied (pre := fun sub => do
                match sub with
                | .proj ``Prod 0 e' =>
                  let (_, pas) := e'.getAppFnArgs
                  if e'.isAppOfArity ``Prod.mk 4 then return .continue pas[2]!
                  return .continue
                | .proj ``Prod 1 e' =>
                  let (_, pas) := e'.getAppFnArgs
                  if e'.isAppOfArity ``Prod.mk 4 then return .continue pas[3]!
                  return .continue
                | _ =>
                  if sub.isAppOfArity ``Prod.fst 3 then
                    let e' := sub.appArg!
                    let (_, pas) := e'.getAppFnArgs
                    if e'.isAppOfArity ``Prod.mk 4 then return .continue pas[2]!
                  if sub.isAppOfArity ``Prod.snd 3 then
                    let e' := sub.appArg!
                    let (_, pas) := e'.getAppFnArgs
                    if e'.isAppOfArity ``Prod.mk 4 then return .continue pas[3]!
                  return .continue)
              reify #[x, y] body
          return some (true, aE, bE, cE, dE, e)
    return none
  else
    return none

structure I2Cfg where
  orders : List Nat := [2, 4, 6]
  prec : Nat := 32
  maxBoxes : Nat := 16

def addBound2D [ExtTbl] (I : Expr) (lower upper : Option (ℚ × Bool)) (cfg : I2Cfg := {}) :
    TacticM Unit := do
  let some (isProd, aE, bE, cE, dE, e) ← parseIntegral2? I |
    throwError "integral2_bound: expected 2D integral `∫ x in a..b, ∫ y in c..d, f x y` or `∫ p in Set.Icc a b ×ˢ Set.Icc c d, f p`, got {I}"
  let some qa ← ratOf? aE | throwError "integral2_bound: x lower limit is not a rational numeral"
  let some qb ← ratOf? bE | throwError "integral2_bound: x upper limit is not a rational numeral"
  let some qc ← ratOf? cE | throwError "integral2_bound: y lower limit is not a rational numeral"
  let some qd ← ratOf? dE | throwError "integral2_bound: y upper limit is not a rational numeral"
  unless qa ≤ qb && qc ≤ qd do
    throwError "integral2_bound: requires a ≤ b and c ≤ d"
  let mut best : Option (RectCert × ℚ × ℚ × Nat) := none
  for ord in cfg.orders do
    if let some (cert, lo, hi, nLeaves) :=
        searchOrder e ord cfg.prec qa qb qc qd lower upper cfg.maxBoxes then
      let cost := nLeaves * (ord + 1) * (ord + 1) * (ord + 2)
      match best with
      | none => best := some (cert, lo, hi, cost)
      | some (_, _, _, bestCost) =>
        if cost < bestCost then best := some (cert, lo, hi, cost)
      if nLeaves ≤ 4 then break
  let some (cert, lo, hi, _) := best |
    throwError "integral2_bound: no 2D Taylor-model certificate with order in {cfg.orders} and ≤ {cfg.maxBoxes} cells; try increasing (maxBoxes := ...) or (order := ...)"
  let ql := match lower with
    | some (c, false) => c
    | some (c, true) => between c lo
    | none => ((lo.floor : ℤ) : ℚ) - 1
  let qh := match upper with
    | some (c, false) => c
    | some (c, true) => -between (-c) (-hi)
    | none => ((hi.ceil : ℤ) : ℚ) + 1
  let args := #[iexprToExpr e, toExpr qa, toExpr qb, toExpr qc, toExpr qd, toExpr ql, toExpr qh,
    rectCertToExpr cert]
  let chkApp ← mkAppM ``checkRectCert args
  let ty := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) chkApp (mkConst ``Bool.true)
  let pm ← mkFreshExprMVar ty
  let saved ← getGoals
  setGoals [pm.mvarId!]
  RealFP.closeCheckEager
  setGoals saved
  let thmName := if isProd then ``setIntegral_rect_bounds_of_checkRectCert
    else ``integral2_bounds_of_checkRectCert
  let pf ← mkAppM thmName (args.push pm)
  let goal ← getMainGoal
  let g ← goal.assert `hI2 (← inferType pf) pf
  let (_, g) ← g.intro1P
  replaceMainGoal [g]

def closeTac2D : TacticM Unit := do
  let h := mkIdent `hI2
  let h1 := mkIdent `hI2_1
  let h2 := mkIdent `hI2_2
  evalTactic (← `(tactic|
    (simp only [Interval64.KF.IExpr.denote, Interval64.KF.IExpr.denoteList,
      List.getD_cons_zero, List.getD_cons_succ] at $h:ident
     push_cast at $h:ident
     obtain ⟨$h1:ident, $h2:ident⟩ := $h:ident
     first
     | linarith
     | (norm_num at $h1:ident $h2:ident ⊢; linarith)
     | (constructor <;> first | linarith | (norm_num at $h1:ident $h2:ident ⊢; linarith)))))

def parseIneq2D (t : Expr) : TacticM (Option (Expr × Option (ℚ × Bool) × Option (ℚ × Bool))) := do
  let t ← whnfR (← instantiateMVars t)
  match t.getAppFnArgs with
  | (``LE.le, #[_, _, l, r]) | (``LT.lt, #[_, _, l, r]) =>
    let strict := t.isAppOf ``LT.lt
    if let some c ← ratOf? l then return some (r, some (c, strict), none)
    else if let some c ← ratOf? r then return some (l, none, some (c, strict))
    else return none
  | _ => return none

partial def core2D [ExtTbl] (cfg : I2Cfg := {}) : TacticM Unit := do
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  match t.getAppFnArgs with
  | (``And, #[p, q]) =>
    if let (some (I1, lo1, up1), some (I2, lo2, up2)) := (← parseIneq2D p, ← parseIneq2D q) then
      if (← isDefEq I1 I2) then
        if lo1.isSome && up2.isSome then
          addBound2D I1 lo1 up2 cfg; closeTac2D; return
        if up1.isSome && lo2.isSome then
          addBound2D I1 lo2 up1 cfg; closeTac2D; return
    evalTactic (← `(tactic| constructor))
    let gs ← getGoals
    for g in gs do
      setGoals [g]; core2D cfg
  | (``LE.le, #[_, _, l, r]) | (``LT.lt, #[_, _, l, r]) =>
    let strict := t.isAppOf ``LT.lt
    if let some c ← ratOf? l then addBound2D r (some (c, strict)) none cfg
    else if let some c ← ratOf? r then addBound2D l none (some (c, strict)) cfg
    else throwError "integral2_bound: one side must be a rational numeral"
    closeTac2D
  | _ => throwError "integral2_bound: unsupported goal {t}"

/-- `integral2_bound` : kernel-checked bounds on 2D rectangle integrals
(`∫ x in a..b, ∫ y in c..d, f x y` or `∫ p in Set.Icc a b ×ˢ Set.Icc c d, f p`). -/
syntax (name := integral2BoundTac) "integral2_bound" (ppSpace intervalOpt)* : tactic

@[tactic integral2BoundTac] def evalIntegral2Bound : Tactic := fun stx => do
  let mut cfg : I2Cfg := {}
  let mut trust : Name := `inherit
  for o in stx[1].getArgs do
    let k := o[1].getId
    let n := o[3].isNatLit?
    if k == `trust then trust := o[3].getId
    else if k == `order then
      let some K := n | throwErrorAt o "integral2_bound: (order := K) needs a numeral"
      cfg := { cfg with orders := [K] }
    else if k == `maxBoxes then
      let some m := n | throwErrorAt o "integral2_bound: (maxBoxes := n) needs a numeral"
      cfg := { cfg with maxBoxes := m }
    else throwErrorAt o "integral2_bound: option `{k}` does not apply (integral2_bound takes `trust`, `order`, `maxBoxes`)"
  RealFP.requireNative
  RealFP.withTrust trust do
  evalTactic (← `(tactic| try simp only [Set.mem_Icc]))
  withRegistered (core2D cfg)

end RealFP.Integral2DTactic
