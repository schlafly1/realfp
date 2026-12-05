/-
`loh_splitP% fs p mode iters t0 t1 hs tol bs0 N wmax smode depth`: a split certificate
(`lohSplitSearchP`) computed natively at elaboration time and inserted as a literal, for
`lohSplitCheckP` in kernel mode (no separate abort width: `wcap = wmax`). Untrusted: the checker verifies every piece.
-/
import Interval128.ODESplit
import Interval64.Kernel.ODEPolyCert

namespace Interval64.KF
open Lean Elab Term Meta

elab "loh_splitP% " fs:term:max p:term:max mode:term:max iters:term:max t0:term:max
    t1:term:max hs:term:max tol:term:max bs0:term:max N:term:max wmax:term:max smode:term:max
    depth:term:max : term => do
  let ratT := Lean.mkConst ``Rat
  let natT := Lean.mkConst ``Nat
  let fltT := Lean.mkConst ``Float
  let listT := fun (t : Expr) => mkApp (Lean.mkConst ``List [Level.zero]) t
  let prodT := fun (a b : Expr) => mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) a b
  let fsE ← elabTermEnsuringType fs (listT (Lean.mkConst ``IExpr))
  let pE ← elabTermEnsuringType p natT
  let mE ← elabTermEnsuringType mode natT
  let itE ← elabTermEnsuringType iters natT
  let t0E ← elabTermEnsuringType t0 ratT
  let t1E ← elabTermEnsuringType t1 ratT
  let hsE ← elabTermEnsuringType hs (listT ratT)
  let tolE ← elabTermEnsuringType tol fltT
  let bsE ← elabTermEnsuringType bs0 (listT (prodT ratT ratT))
  let nE ← elabTermEnsuringType N natT
  let wE ← elabTermEnsuringType wmax fltT
  let smE ← elabTermEnsuringType smode natT
  let dE ← elabTermEnsuringType depth natT
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars
    (← mkAppM ``lohSplitSearchP #[fsE, pE, mE, itE, t0E, t1E, hsE, tolE, bsE, nE, wE, smE, dE, wE])
  let kl := listT (Lean.mkConst ``KI)
  let ql := listT ratT
  let stepT := prodT natT
    (prodT kl (prodT kl (prodT kl (prodT ql (prodT (listT ql) (listT ql))))))
  let ty := mkApp (Lean.mkConst ``SplitCert) (listT stepT)
  let v ← unsafe evalExpr (SplitCert (List (Nat × List KI × List KI × List KI × List Rat ×
    List (List Rat) × List (List Rat)))) ty e
  return toExpr v

end Interval64.KF
