import RealFPGrid.Tactic

/-! # `realfp_any_holds`: from `AnyHolds as xs` to the disjunction

A campaign (`grid/campaign_lean.py`) proves `holds (xs) (hxs : InBoxes xs bs) : AnyHolds as xs`,
where `as` is the list of reified atoms. The goal one wants is the disjunction of the atoms
written as ordinary propositions, `P₁ ∨ … ∨ Pₖ`. `realfp_any_holds h` closes such a goal from
`h : AnyHolds as xs` by matching each atom with its disjunct (the glue of `interval_grid`,
`RealFP.Grid.Tac.closeDisj`, with no disjunct rewritten as a difference). -/

namespace RealFP.Grid.Tac

open Lean Meta Elab Tactic

/-- The elements of a list expression: a `List.cons` chain, with definitions unfolded and
reducible expressions (`++`) reduced. -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let e ← whnf (← instantiateMVars e)
  match e.getAppFnArgs with
  | (``List.cons, #[_, a, t]) => return #[a] ++ (← listElems t)
  | (``List.nil, _) => return #[]
  | _ => throwError "realfp_any_holds: the atoms are not a list literal: {e}"

/-- `realfp_any_holds h`, with `h : AnyHolds as xs`, closes the goal `P₁ ∨ … ∨ Pₖ`, where the
atoms of `as` are the reified forms of `P₁, …, Pₖ` (in the same order). `as` may be a list
literal or a constant with a value. -/
elab "realfp_any_holds " h:term : tactic => withMainContext do
  let pf ← elabTerm h none
  let ty ← instantiateMVars (← inferType pf)
  unless ty.isAppOfArity ``RealFP.Grid.AnyHolds 2 do
    throwError "realfp_any_holds: {h} has type{indentExpr ty}\nexpected `AnyHolds as xs`"
  let args := ty.getAppArgs
  let as ← listElems args[0]!
  if as.isEmpty then throwError "realfp_any_holds: no atoms"
  closeDisj pf args[1]! as.toList (as.toList.map fun _ => false)

end RealFP.Grid.Tac
