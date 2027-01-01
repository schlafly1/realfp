/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The `complex_zero_count` tactic: proves exact root counts (with multiplicity) of
complex-rational polynomials `polyOfCoeffs cs` in an open disk or open rectangle.

It runs the untrusted adaptive binary-split search `buildWindTree` in Meta to build a
`WindTree` certificate, then closes the goal via `poly_roots_in_disk_of_cert` or
`poly_roots_in_rect_of_cert` with a single `decide +kernel` (standard axioms only).
-/
import Lean
import RealFPMathlib.ComplexZeroCount

open Lean Meta Elab Tactic
open RealFP.ComplexZeroCount

namespace RealFP.ComplexZeroCountTactic

/-- Convert a `Fin 4` to a Lean `Expr`. -/
private def fin4ToExpr (hp : Fin 4) : Expr :=
  match hp.val with
  | 0 => mkAppN (mkConst `OfNat.ofNat [0]) #[mkApp (mkConst `Fin) (mkRawNatLit 4), mkRawNatLit 0,
      mkApp (mkConst `Fin.instOfNat) (mkRawNatLit 3)]
  | 1 => mkAppN (mkConst `OfNat.ofNat [0]) #[mkApp (mkConst `Fin) (mkRawNatLit 4), mkRawNatLit 1,
      mkApp (mkConst `Fin.instOfNat) (mkRawNatLit 3)]
  | 2 => mkAppN (mkConst `OfNat.ofNat [0]) #[mkApp (mkConst `Fin) (mkRawNatLit 4), mkRawNatLit 2,
      mkApp (mkConst `Fin.instOfNat) (mkRawNatLit 3)]
  | _ => mkAppN (mkConst `OfNat.ofNat [0]) #[mkApp (mkConst `Fin) (mkRawNatLit 4), mkRawNatLit 3,
      mkApp (mkConst `Fin.instOfNat) (mkRawNatLit 3)]

/-- Convert a `WindTree` to a Lean `Expr` for the kernel proof term. -/
def windTreeToExpr : WindTree → Expr
  | .leaf hp => mkApp (mkConst `RealFP.ComplexZeroCount.WindTree.leaf) (fin4ToExpr hp)
  | .split l r => mkApp2 (mkConst `RealFP.ComplexZeroCount.WindTree.split) (windTreeToExpr l) (windTreeToExpr r)

/-- Evaluate a closed expression of type `α` in Meta. -/
private unsafe def evalClosedUnsafe (α : Type) (typeName : Name) (e : Expr) : MetaM α :=
  evalExpr α (mkConst typeName) e

@[implemented_by evalClosedUnsafe]
private opaque evalClosed (α : Type) (typeName : Name) (e : Expr) : MetaM α

private unsafe def evalRatListUnsafe (e : Expr) : MetaM (List (ℚ × ℚ)) :=
  evalExpr (List (ℚ × ℚ)) (mkApp (mkConst `List [0]) (mkApp2 (mkConst `Prod [0, 0]) (mkConst `Rat) (mkConst `Rat))) e

@[implemented_by evalRatListUnsafe]
private opaque evalRatList (e : Expr) : MetaM (List (ℚ × ℚ))

/-- Extract a rational literal from an `Expr` of type `ℝ`, `ℂ`, or `ℚ`. -/
private partial def extractRat (e : Expr) : MetaM (Option ℚ) := do
  let e := e.consumeMData
  if e.isAppOfArity `Zero.zero 2 then return some 0
  if e.isAppOfArity `One.one 2 then return some 1
  if e.isAppOfArity `Rat.cast 3 then
    let q ← evalClosed ℚ `Rat e.appArg!
    return some q
  if e.isAppOfArity `OfNat.ofNat 3 then
    if let some n := e.getArg! 1 |>.rawNatLit? then
      return some (n : ℚ)
  if e.isAppOfArity `Neg.neg 3 then
    if let some q ← extractRat e.appArg! then return some (-q)
  if e.isAppOfArity `HDiv.hDiv 6 then
    if let some a ← extractRat (e.getArg! 4) then
      if let some b ← extractRat (e.getArg! 5) then
        if b ≠ 0 then return some (a / b)
  if e.isAppOfArity `HAdd.hAdd 6 then
    if let some a ← extractRat (e.getArg! 4) then
      if let some b ← extractRat (e.getArg! 5) then
        return some (a + b)
  if e.isAppOfArity `HSub.hSub 6 then
    if let some a ← extractRat (e.getArg! 4) then
      if let some b ← extractRat (e.getArg! 5) then
        return some (a - b)
  if e.isAppOfArity `HMul.hMul 6 then
    if let some a ← extractRat (e.getArg! 4) then
      if let some b ← extractRat (e.getArg! 5) then
        return some (a * b)
  if e.isAppOfArity `Complex.ofReal 1 then
    return ← extractRat e.appArg!
  return none

/-- Extract `(cr, ci)` from a complex center expression `(cr : ℂ) + (ci : ℂ) * I`, `0`, or `(cr : ℂ)`. -/
private def extractComplexRat (e : Expr) : MetaM (Option (ℚ × ℚ)) := do
  let e := e.consumeMData
  if let some cr ← extractRat e then
    return some (cr, 0)
  if e.isAppOfArity `HAdd.hAdd 6 then
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    if let some cr ← extractRat lhs then
      if rhs.isAppOfArity `HMul.hMul 6 then
        if let some ci ← extractRat (rhs.getArg! 4) then
          return some (cr, ci)
  if e.isAppOfArity `HSub.hSub 6 then
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    if let some cr ← extractRat lhs then
      if rhs.isAppOfArity `HMul.hMul 6 then
        if let some ci ← extractRat (rhs.getArg! 4) then
          return some (cr, -ci)
  return none

private def ratToExpr (q : ℚ) : Expr :=
  let numExpr : Expr :=
    if q.num ≥ 0 then mkAppN (mkConst `OfNat.ofNat [0]) #[mkConst `Rat, mkRawNatLit q.num.toNat,
      mkApp (mkConst `Rat.instOfNat) (mkRawNatLit q.num.toNat)]
    else mkAppN (mkConst `Neg.neg [0]) #[mkConst `Rat, mkConst `Rat.instNeg,
      mkAppN (mkConst `OfNat.ofNat [0]) #[mkConst `Rat, mkRawNatLit (-q.num).toNat,
        mkApp (mkConst `Rat.instOfNat) (mkRawNatLit (-q.num).toNat)]]
  if q.den == 1 then numExpr
  else
    let denExpr := mkAppN (mkConst `OfNat.ofNat [0]) #[mkConst `Rat, mkRawNatLit q.den,
      mkApp (mkConst `Rat.instOfNat) (mkRawNatLit q.den)]
    mkAppN (mkConst `HDiv.hDiv [0, 0, 0]) #[mkConst `Rat, mkConst `Rat, mkConst `Rat,
      mkApp2 (mkConst `instHDiv [0]) (mkConst `Rat) (mkConst `Rat.instDiv),
      numExpr, denExpr]

/--
`complex_zero_count` (with optional `maxDepth := d`) proves exact root-count goals of the form
- `((polyOfCoeffs cs).roots.filter (fun r => ‖r - c‖ < R)).card = N`
- `((polyOfCoeffs cs).roots.filter (fun r => x₀ < r.re ∧ r.re < x₁ ∧ y₀ < r.im ∧ r.im < y₁)).card = N`
by running `buildWindTree` in Meta and verifying the certificate in the kernel with `decide +kernel`.
-/
syntax (name := complexZeroCountTac) "complex_zero_count" (num)? : tactic

@[tactic complexZeroCountTac]
def evalComplexZeroCount : Tactic := fun stx => withMainContext do
  let maxDepth : Nat :=
    match stx[1].getOptional? with
    | some n => n.toNat
    | none => 14
  let goal ← getMainTarget
  -- Expect `(Multiset.filter pred (polyOfCoeffs cs).roots).card = N`
  let some (_, lhs, rhs) := goal.eq?
    | throwError "complex_zero_count: goal must be an equality `...card = N`"
  let nVal ← evalClosed ℕ `Nat rhs
  -- Extract `Multiset.filter pred (Polynomial.roots (polyOfCoeffs cs))`
  unless lhs.isAppOfArity `Multiset.card 2 do
    throwError "complex_zero_count: LHS must be `(...).card`"
  let filt := lhs.appArg!
  unless filt.isAppOfArity `Multiset.filter 4 do
    throwError "complex_zero_count: expected `Multiset.filter pred p.roots`"
  let pred := filt.getArg! 1
  let rootsExpr := filt.getArg! 3
  unless rootsExpr.isAppOfArity `Polynomial.roots 4 do
    throwError "complex_zero_count: expected `(polyOfCoeffs cs).roots`"
  let polyExpr := rootsExpr.appArg!
  unless polyExpr.isAppOfArity `RealFP.ComplexZeroCount.polyOfCoeffs 1 do
    throwError "complex_zero_count: polynomial must be `polyOfCoeffs cs`"
  let csExpr := polyExpr.appArg!
  let cs ← evalRatList csExpr
  -- Inspect predicate body
  lambdaTelescope pred fun _ body => do
    -- Case 1: Disk `‖r - c‖ < R` or `‖r‖ < R`
    if body.isAppOfArity `LT.lt 4 then
      let normExpr := body.getArg! 2
      let rExpr := body.getArg! 3
      let some R ← extractRat rExpr
        | throwError "complex_zero_count: could not extract rational radius from {rExpr}"
      unless normExpr.isAppOfArity `Norm.norm 3 do
        throwError "complex_zero_count: expected `‖r - c‖ < R` or `‖r‖ < R`"
      let inner := normExpr.appArg!
      let (cr, ci) ←
        if inner.isAppOfArity `HSub.hSub 6 then
          match ← extractComplexRat (inner.getArg! 5) with
          | some p => pure p
          | none => throwError "complex_zero_count: could not extract rational center from {inner.getArg! 5}"
        else
          pure ((0 : ℚ), (0 : ℚ))
      let evalQ : ℚ → ℚ → KCBox := fun a b => evalPolyK cs (circleSegK cr ci R a b)
      let some t := buildWindTree evalQ maxDepth 0 1
        | throwError "complex_zero_count: failed to build winding certificate within depth {maxDepth} (root on or too close to boundary?)"
      unless t.checkLoop evalQ (nVal : ℤ) do
        throwError "complex_zero_count: winding tree check did not match {nVal} roots (wrong count or increase depth)"
      let tExpr := windTreeToExpr t
      let tStx ← PrettyPrinter.delab tExpr
      let crStx ← PrettyPrinter.delab (ratToExpr cr)
      let ciStx ← PrettyPrinter.delab (ratToExpr ci)
      let rStx ← PrettyPrinter.delab (ratToExpr R)
      let csStx ← PrettyPrinter.delab csExpr
      evalTactic (← `(tactic| (
        have hcert := (poly_roots_in_disk_of_cert $csStx $crStx $ciStx $rStx (by norm_num)
          $tStx $(Syntax.mkNumLit (toString nVal)) (by decide +kernel)).2
        simpa using hcert)))
      return
    -- Case 2: Rectangle `x₀ < r.re ∧ r.re < x₁ ∧ y₀ < r.im ∧ r.im < y₁`
    if body.isAppOfArity `And 2 then
      let c1 := body.getArg! 0
      let rest1 := body.getArg! 1
      if rest1.isAppOfArity `And 2 then
        let c2 := rest1.getArg! 0
        let rest2 := rest1.getArg! 1
        if rest2.isAppOfArity `And 2 then
          let c3 := rest2.getArg! 0
          let c4 := rest2.getArg! 1
          if c1.isAppOfArity `LT.lt 4 && c2.isAppOfArity `LT.lt 4 &&
             c3.isAppOfArity `LT.lt 4 && c4.isAppOfArity `LT.lt 4 then
            let some x₀ ← extractRat (c1.getArg! 2)
              | throwError "complex_zero_count: could not extract x₀"
            let some x₁ ← extractRat (c2.getArg! 3)
              | throwError "complex_zero_count: could not extract x₁"
            let some y₀ ← extractRat (c3.getArg! 2)
              | throwError "complex_zero_count: could not extract y₀"
            let some y₁ ← extractRat (c4.getArg! 3)
              | throwError "complex_zero_count: could not extract y₁"
            let evalQ : ℚ → ℚ → KCBox := fun a b => evalPolyK cs (rectSegK x₀ x₁ y₀ y₁ a b)
            let some t := buildWindTree evalQ maxDepth 0 1
              | throwError "complex_zero_count: failed to build rectangle winding certificate within depth {maxDepth}"
            unless t.checkLoop evalQ (nVal : ℤ) do
              throwError "complex_zero_count: rectangle winding tree check did not match {nVal} roots (wrong count or increase depth)"
            let tExpr := windTreeToExpr t
            let tStx ← PrettyPrinter.delab tExpr
            let x0Stx ← PrettyPrinter.delab (ratToExpr x₀)
            let x1Stx ← PrettyPrinter.delab (ratToExpr x₁)
            let y0Stx ← PrettyPrinter.delab (ratToExpr y₀)
            let y1Stx ← PrettyPrinter.delab (ratToExpr y₁)
            let csStx ← PrettyPrinter.delab csExpr
            evalTactic (← `(tactic| (
              have hcert := poly_roots_in_rect_of_cert $csStx $x0Stx $x1Stx $y0Stx $y1Stx
                (by norm_num) (by norm_num)
                $tStx $(Syntax.mkNumLit (toString nVal)) (by decide +kernel)
              simpa using hcert)))
            return
    throwError "complex_zero_count: unsupported filter predicate {body}"

end RealFP.ComplexZeroCountTactic
