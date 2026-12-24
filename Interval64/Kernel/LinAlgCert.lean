import Interval64.Kernel.LinAlg
import Interval64.Kernel.MatrixCert
import Lean

/-! ### Elaboration macros for kernel linear-algebra certificates

* `lin_cert% n m A B` → literal `LinCertK`
* `det_cert% n A` → literal `DetCertK`
* `eig_cert% n A` → literal `EigCertK`

Each macro evaluates the untrusted float solver + intermediate `KI` arrays natively at
elaboration time and splices the result as a literal term; the kernel then checks every
entry once via `decide +kernel`.
-/

namespace Interval64.KF.KLin
open Lean Elab Term Meta Interval64.KF Interval64.KF.KM

instance : ToExpr LinCertK where
  toExpr c := mkAppN (mkConst ``LinCertK.mk)
    #[toExpr c.R, toExpr c.Xt, toExpr c.D, toExpr c.C, toExpr c.res, toExpr c.Z, toExpr c.rho]
  toTypeExpr := mkConst ``LinCertK

instance : ToExpr DetCertK where
  toExpr c := mkAppN (mkConst ``DetCertK.mk)
    #[toExpr c.sw, toExpr c.XL, toExpr c.XU, toExpr c.a, toExpr c.T1]
  toTypeExpr := mkConst ``DetCertK

instance : ToExpr EigCertK where
  toExpr c := mkAppN (mkConst ``EigCertK.mk)
    #[toExpr c.X, toExpr c.XMat, toExpr c.AX, toExpr c.lin, toExpr c.C]
  toTypeExpr := mkConst ``EigCertK

/-- `lin_cert% n m A B` elaborates to the literal `mkLinCertK n m A B : LinCertK`. -/
elab "lin_cert% " n:term:max m:term:max A:term:max B:term:max : term => do
  let arrKI := mkApp (mkConst ``Array [Level.zero]) (mkConst ``KI)
  let nE ← elabTermEnsuringType n (mkConst ``Nat)
  let mE ← elabTermEnsuringType m (mkConst ``Nat)
  let AE ← elabTermEnsuringType A arrKI
  let BE ← elabTermEnsuringType B arrKI
  let e ← instantiateMVars (mkApp4 (mkConst ``mkLinCertK) nE mE AE BE)
  let v ← unsafe evalExpr LinCertK (mkConst ``LinCertK) e
  return toExpr v

/-- `det_cert% n A` elaborates to the literal `mkDetCertK n A : DetCertK`. -/
elab "det_cert% " n:term:max A:term:max : term => do
  let arrKI := mkApp (mkConst ``Array [Level.zero]) (mkConst ``KI)
  let nE ← elabTermEnsuringType n (mkConst ``Nat)
  let AE ← elabTermEnsuringType A arrKI
  let e ← instantiateMVars (mkApp2 (mkConst ``mkDetCertK) nE AE)
  let v ← unsafe evalExpr DetCertK (mkConst ``DetCertK) e
  return toExpr v

/-- `eig_cert% n A` elaborates to the literal `mkEigCertK n A : EigCertK`. -/
elab "eig_cert% " n:term:max A:term:max : term => do
  let arrKI := mkApp (mkConst ``Array [Level.zero]) (mkConst ``KI)
  let nE ← elabTermEnsuringType n (mkConst ``Nat)
  let AE ← elabTermEnsuringType A arrKI
  let e ← instantiateMVars (mkApp2 (mkConst ``mkEigCertK) nE AE)
  let v ← unsafe evalExpr EigCertK (mkConst ``EigCertK) e
  return toExpr v

end Interval64.KF.KLin
