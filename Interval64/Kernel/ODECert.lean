/-
`ode_cert% fs ord iters t0 bs0 ts`: the boxes of an ODE enclosure (`odeSearchC`), computed
natively at elaboration time and inserted as a literal, for `odeCheckC` under `decide +kernel`.
Untrusted: the checker verifies every box.
-/
import Interval64.Kernel.ODE
import Interval64.Kernel.MatrixCert

namespace Interval64.KF
open Lean Elab Term Meta

elab "ode_cert% " fs:term:max ord:term:max iters:term:max t0:term:max bs0:term:max ts:term:max :
    term => do
  let ratT := Lean.mkConst ``Rat
  let fsE ← elabTermEnsuringType fs (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``IExpr))
  let ordE ← elabTermEnsuringType ord (Lean.mkConst ``Nat)
  let itE ← elabTermEnsuringType iters (Lean.mkConst ``Nat)
  let t0E ← elabTermEnsuringType t0 ratT
  let bsE ← elabTermEnsuringType bs0
    (mkApp (Lean.mkConst ``List [Level.zero]) (mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) ratT ratT))
  let tsE ← elabTermEnsuringType ts (mkApp (Lean.mkConst ``List [Level.zero]) ratT)
  let e ← instantiateMVars (← mkAppM ``odeSearchC
    #[fsE, ordE, itE, t0E, ← mkAppM ``boxes #[bsE], tsE])
  let ty := mkApp (Lean.mkConst ``List [Level.zero])
    (mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero])
      (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``KI))
      (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``KI)))
  let v ← unsafe evalExpr (List (List KI × List KI)) ty e
  return toExpr v

end Interval64.KF
