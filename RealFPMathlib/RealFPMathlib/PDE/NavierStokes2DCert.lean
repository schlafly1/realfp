/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

`ns2d_cert% ν h M s C nSteps scale X0`: precomputed step certificate for
`ns2dCertCheck` under `decide +kernel`. Untrusted: the kernel verifies the precomp
and every step box independently.
-/
import RealFPMathlib.PDE.NavierStokes2DInt

namespace RealFP.PDE
open Lean Elab Term Meta

private local instance : ToExpr II where
  toTypeExpr := Lean.mkConst ``II
  toExpr x := mkApp2 (Lean.mkConst ``II.mk) (toExpr x.lo) (toExpr x.hi)

private local instance : ToExpr NS2DPrecomp where
  toTypeExpr := Lean.mkConst ``NS2DPrecomp
  toExpr p :=
    mkAppN (Lean.mkConst ``NS2DPrecomp.mk) #[
      toExpr p.E, toExpr p.P1, toExpr p.P2, toExpr p.Etube, toExpr p.P1tube,
      toExpr p.lamI, toExpr p.invFourSq, toExpr p.invInf, toExpr p.powInf,
      toExpr p.l1DivL2, toExpr p.wLowFac, toExpr p.tailRadFac,
      toExpr p.tailL1, toExpr p.invM1, toExpr p.invM1Sq, toExpr p.twoDivM1,
      toExpr p.twoPowS, toExpr p.invFour, toExpr p.fourI, toExpr p.nuC, toExpr p.CI
    ]

elab "ns2d_cert% " ν:term:max h:term:max M:term:max s:term:max C:term:max
    nSteps:term:max scale:term:max X0:term:max : term => do
  let ratT := Lean.mkConst ``Rat
  let natT := Lean.mkConst ``Nat
  let νE ← elabTermEnsuringType ν ratT
  let hE ← elabTermEnsuringType h ratT
  let ME ← elabTermEnsuringType M natT
  let sE ← elabTermEnsuringType s natT
  let CE ← elabTermEnsuringType C ratT
  let nStepsE ← elabTermEnsuringType nSteps natT
  let scaleE ← elabTermEnsuringType scale natT
  let X0E ← elabTermEnsuringType X0
    (mkApp (Lean.mkConst ``List [Level.zero]) (mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) ratT ratT))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars (← mkAppM ``ns2dCertSearch
    #[νE, hE, ME, sE, CE, nStepsE, scaleE, X0E])
  let listII := mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``II)
  let stepPair := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) listII listII
  let ty := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero])
    (Lean.mkConst ``NS2DPrecomp)
    (mkApp (Lean.mkConst ``List [Level.zero]) stepPair)
  let v ← unsafe evalExpr (NS2DPrecomp × List (List II × List II)) ty e
  return toExpr v

end RealFP.PDE
