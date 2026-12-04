/-
`loh_cert% fs p mode iters t0 h bs0 N`: the steps of a Lohner-style ODE enclosure
(`lohSearch`), computed natively at elaboration time and inserted as a literal, for `lohCheck`
under `decide +kernel`. Untrusted: the checker verifies every step.
-/
import Interval64.Kernel.ODELohner
import Interval64.Kernel.MatrixCert

namespace Interval64.KF
open Lean Elab Term Meta

elab "loh_cert% " fs:term:max p:term:max mode:term:max iters:term:max t0:term:max h:term:max
    bs0:term:max N:term:max : term => do
  let ratT := Lean.mkConst ``Rat
  let natT := Lean.mkConst ``Nat
  let listT := fun (t : Expr) => mkApp (Lean.mkConst ``List [Level.zero]) t
  let prodT := fun (a b : Expr) => mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) a b
  let fsE ← elabTermEnsuringType fs (listT (Lean.mkConst ``IExpr))
  let pE ← elabTermEnsuringType p natT
  let mE ← elabTermEnsuringType mode natT
  let itE ← elabTermEnsuringType iters natT
  let t0E ← elabTermEnsuringType t0 ratT
  let hE ← elabTermEnsuringType h ratT
  let bsE ← elabTermEnsuringType bs0 (listT (prodT ratT ratT))
  let nE ← elabTermEnsuringType N natT
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars (← mkAppM ``lohSearch #[fsE, pE, mE, itE, t0E, hE, bsE, nE])
  let kl := listT (Lean.mkConst ``KI)
  let ql := listT ratT
  let ty := listT (prodT kl (prodT kl (prodT kl (prodT ql (prodT (listT ql) (listT ql))))))
  let v ← unsafe evalExpr (List (List KI × List KI × List KI × List Rat × List (List Rat) ×
    List (List Rat))) ty e
  return toExpr v

/-- `loh_certV% fs p mode iters t0 t1 hs tol bs0 N`: adaptive steps (`lohSearchV`) as a literal
for `lohCheckV`. Untrusted. `tol` is a `Float`. -/
elab "loh_certV% " fs:term:max p:term:max mode:term:max iters:term:max t0:term:max t1:term:max
    hs:term:max tol:term:max bs0:term:max N:term:max : term => do
  let ratT := Lean.mkConst ``Rat
  let natT := Lean.mkConst ``Nat
  let listT := fun (t : Expr) => mkApp (Lean.mkConst ``List [Level.zero]) t
  let prodT := fun (a b : Expr) => mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) a b
  let fsE ← elabTermEnsuringType fs (listT (Lean.mkConst ``IExpr))
  let pE ← elabTermEnsuringType p natT
  let mE ← elabTermEnsuringType mode natT
  let itE ← elabTermEnsuringType iters natT
  let t0E ← elabTermEnsuringType t0 ratT
  let t1E ← elabTermEnsuringType t1 ratT
  let hsE ← elabTermEnsuringType hs (listT ratT)
  let tolE ← elabTermEnsuringType tol (Lean.mkConst ``Float)
  let bsE ← elabTermEnsuringType bs0 (listT (prodT ratT ratT))
  let nE ← elabTermEnsuringType N natT
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars
    (← mkAppM ``lohSearchV #[fsE, pE, mE, itE, t0E, t1E, hsE, tolE, bsE, nE])
  let kl := listT (Lean.mkConst ``KI)
  let ql := listT ratT
  let ty := listT (prodT natT
    (prodT kl (prodT kl (prodT kl (prodT ql (prodT (listT ql) (listT ql)))))))
  let v ← unsafe evalExpr (List (Nat × List KI × List KI × List KI × List Rat × List (List Rat) ×
    List (List Rat))) ty e
  return toExpr v

end Interval64.KF
