/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

`burgers_cert% ν h N s C nSteps scale X0`: precomputed step certificate for
`burgersCertCheck` under `decide +kernel`. Untrusted: the kernel verifies the precomp
and every step box independently.
-/
import RealFPMathlib.PDE.BurgersInt

namespace RealFP.PDE
open Lean Elab Term Meta

instance : ToExpr II where
  toTypeExpr := Lean.mkConst ``II
  toExpr x := mkApp2 (Lean.mkConst ``II.mk) (toExpr x.lo) (toExpr x.hi)

instance : ToExpr BurgersIntPrecomp where
  toTypeExpr := Lean.mkConst ``BurgersIntPrecomp
  toExpr p :=
    mkAppN (Lean.mkConst ``BurgersIntPrecomp.mk) #[
      toExpr p.E, toExpr p.P1, toExpr p.P2, toExpr p.Etube, toExpr p.P1tube,
      toExpr p.lamI, toExpr p.halfI, toExpr p.quarterI, toExpr p.invPow,
      toExpr p.tailRad2, toExpr p.tailL1, toExpr p.powHalf, toExpr p.wLowFac,
      toExpr p.invTwo, toExpr p.invN1, toExpr p.twoPowS, toExpr p.nuC, toExpr p.CI
    ]

elab "burgers_cert% " ν:term:max h:term:max N:term:max s:term:max C:term:max
    nSteps:term:max scale:term:max X0:term:max : term => do
  let ratT := Lean.mkConst ``Rat
  let natT := Lean.mkConst ``Nat
  let νE ← elabTermEnsuringType ν ratT
  let hE ← elabTermEnsuringType h ratT
  let NE ← elabTermEnsuringType N natT
  let sE ← elabTermEnsuringType s natT
  let CE ← elabTermEnsuringType C ratT
  let nStepsE ← elabTermEnsuringType nSteps natT
  let scaleE ← elabTermEnsuringType scale natT
  let X0E ← elabTermEnsuringType X0
    (mkApp (Lean.mkConst ``List [Level.zero]) (mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) ratT ratT))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars (← mkAppM ``burgersCertSearch
    #[νE, hE, NE, sE, CE, nStepsE, scaleE, X0E])
  let listII := mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``II)
  let stepPair := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) listII listII
  let ty := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero])
    (Lean.mkConst ``BurgersIntPrecomp)
    (mkApp (Lean.mkConst ``List [Level.zero]) stepPair)
  let v ← unsafe evalExpr (BurgersIntPrecomp × List (List II × List II)) ty e
  return toExpr v

end RealFP.PDE
