/-
Small helpers shared by the SOS and LP tactics (realfp_sos, realfp_lp): evaluate a closed real
numeral, build a list expression, parse a rational literal, resolve a path relative to the Lean
file, test for type R. They were in RealFPMathlib.SOS.Tactic (same names, same namespace
RealFP.SOS.Tac); they live here so that realfp_lp does not import the SOS/Gram/Matrix
development (about 0.7 GB less resident memory per lean process; docs/LP.md "Memory").
-/
import Mathlib.Tactic.NormNum.Core
import Mathlib.Basic.Real.Basic

open Lean Meta Elab Tactic

namespace RealFP.SOS.Tac

def ratOf? (e : Expr) : MetaM (Option ℚ) := do
  if e.hasFVar || e.hasMVar then return none
  try
    let r ← Mathlib.Meta.NormNum.derive (u := Level.zero) (α := mkConst ``Real) e
    return r.toRat
  catch _ => return none

def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

def parseRat (s : String) : Except String ℚ :=
  match s.splitOn "/" with
  | [a] => match a.toInt? with | some i => .ok i | none => .error s!"bad number {s}"
  | [a, b] => match a.toInt?, b.toNat? with
    | some i, some d => if d = 0 then .error s!"bad number {s}" else .ok ((i : ℚ) / d)
    | _, _ => .error s!"bad number {s}"
  | _ => .error s!"bad number {s}"

def relPath (p : String) : MetaM System.FilePath := do
  if p.startsWith "/" then return p
  let dir := (← getFileName) |> System.FilePath.mk |>.parent |>.getD "."
  return dir / p

def isReal (e : Expr) : MetaM Bool := do
  return (← instantiateMVars (← inferType e)).isConstOf ``Real

end RealFP.SOS.Tac
