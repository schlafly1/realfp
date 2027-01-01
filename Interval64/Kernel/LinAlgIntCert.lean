/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Untrusted certificate generators and elaboration macros for scaled-integer kernel linear algebra
(`Interval64.KLinInt`).

All witness matrices are computed in `Float` at elaboration time and spliced as `List (List Int)`
literals; the Lean kernel verifies every certificate purely via `decide +kernel`.
-/
import Interval64.Kernel.LinAlgInt
import Interval64.LinEig
import Interval64.LinEigNs
import Lean

namespace Interval64.KLinInt

/-! ### Float rounding and untrusted matrix helpers -/

/-- Round a `Float` to the nearest `Int` (for values with `|x| < 2^62`). -/
def roundFloatToInt (x : Float) : Int :=
  if x >= 0.0 then Int.ofNat (x + 0.5).toUInt64.toNat
  else -Int.ofNat ((-x) + 0.5).toUInt64.toNat

/-- Convert a `List (List Int)` matrix (scaled by `S`) to an `n × n` `Array (Array Float)`. -/
def toFloatMat (n : Nat) (SA : Nat) (A : List (List Int)) : Array (Array Float) :=
  let sF := Float.ofNat SA
  Array.ofFn fun i : Fin n =>
    let row := A.getD i.1 []
    Array.ofFn fun j : Fin n => Float.ofInt (row.getD j.1 0) / sF

/-- Convert an `n × n` `Array (Array Float)` to `List (List Int)` scaled by `S`. -/
def fromFloatMat (n : Nat) (S : Nat) (M : Array (Array Float)) : List (List Int) :=
  let sF := Float.ofNat S
  List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
    roundFloatToInt ((M[i.1]![j.1]!) * sF)

/-- Convert an `n`-element `Array Float` to `List Int` scaled by `S`. -/
def fromFloatVec (n : Nat) (S : Nat) (v : Array Float) : List Int :=
  let sF := Float.ofNat S
  List.ofFn fun i : Fin n => roundFloatToInt ((v[i.1]!) * sF)

/-- Approximate inverse via Gauss-Jordan with partial pivoting in `Float`. -/
def approxInvFloat (n : Nat) (A : Array (Array Float)) : Array (Array Float) :=
  Id.run do
    let mut M : Array (Array Float) := Array.ofFn fun i : Fin n =>
      Array.ofFn fun j : Fin (2 * n) =>
        if j.1 < n then A[i.1]![j.1]!
        else if j.1 - n == i.1 then 1.0 else 0.0
    for k in [:n] do
      let mut pivRow := k
      let mut pivMax := Float.abs (M[k]![k]!)
      for i in [k+1:n] do
        let v := Float.abs (M[i]![k]!)
        if v > pivMax then
          pivMax := v
          pivRow := i
      if pivRow != k then
        let tmp := M[k]!
        M := M.set! k (M[pivRow]!)
        M := M.set! pivRow tmp
      let piv := M[k]![k]!
      if piv != 0.0 then
        for j in [:2*n] do
          M := M.modify k fun row => row.set! j ((row[j]!) / piv)
        for i in [:n] do
          if i != k then
            let f := M[i]![k]!
            if f != 0.0 then
              for j in [:2*n] do
                let v := (M[i]![j]!) - f * (M[k]![j]!)
                M := M.modify i fun row => row.set! j v
    return Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => M[i.1]![n + j.1]!

/-- Approximate inverse of a scaled-integer matrix `A/SA`, returned scaled by `SR`. -/
def mkApproxInvInt (n SA SR : Nat) (A : List (List Int)) : List (List Int) :=
  fromFloatMat n SR (approxInvFloat n (toFloatMat n SA A))

/-- Approximate solution `x ≈ (A/SA)⁻¹ (b/SB)`, returned scaled by `SX`. -/
def mkApproxSolveVecInt (n SA SB SX : Nat) (A : List (List Int)) (b : List Int) : List Int :=
  Id.run do
    let R := approxInvFloat n (toFloatMat n SA A)
    let sbF := Float.ofNat SB
    let bF : Array Float := Array.ofFn fun i : Fin n => Float.ofInt (b.getD i.1 0) / sbF
    let xF : Array Float := Array.ofFn fun i : Fin n => Id.run do
      let mut s := 0.0
      for j in [:n] do
        s := s + (R[i.1]![j]!) * (bF[j]!)
      return s
    return fromFloatVec n SX xF

/-- Approximate multi-RHS solution `X ≈ (A/SA)⁻¹ (B/SB)` (returned as transpose `XT`, scaled by `SX`). -/
def mkApproxSolveMatTInt (n m SA SB SX : Nat) (A BT : List (List Int)) : List (List Int) :=
  Id.run do
    let R := approxInvFloat n (toFloatMat n SA A)
    let sbF := Float.ofNat SB
    let mut out : List (List Int) := []
    for l in [:m] do
      let bCol := BT.getD l []
      let bF : Array Float := Array.ofFn fun i : Fin n => Float.ofInt (bCol.getD i.1 0) / sbF
      let xF : Array Float := Array.ofFn fun i : Fin n => Id.run do
        let mut s := 0.0
        for j in [:n] do
          s := s + (R[i.1]![j]!) * (bF[j]!)
        return s
      out := out ++ [fromFloatVec n SX xF]
    return out

/-- Approximate `L⁻¹` (unit lower triangular, scaled by `SL`) and `U⁻¹` (upper triangular,
    scaled by `SU`) from unpivoted LU factorization `A = L * U`. -/
def mkApproxLUInvInt (n SA SL SU : Nat) (A : List (List Int)) :
    List (List Int) × List (List Int) :=
  Id.run do
    let AF := toFloatMat n SA A
    let mut L : Array (Array Float) := Array.ofFn fun i : Fin n =>
      Array.ofFn fun j : Fin n => if i.1 == j.1 then 1.0 else 0.0
    let mut U : Array (Array Float) := AF
    for k in [:n] do
      let piv := U[k]![k]!
      if piv != 0.0 then
        for i in [k+1:n] do
          let f := (U[i]![k]!) / piv
          L := L.modify i fun row => row.set! k f
          for j in [k:n] do
            let v := (U[i]![j]!) - f * (U[k]![j]!)
            U := U.modify i fun row => row.set! j v
    -- Invert unit lower triangular L (exact lower triangular)
    let mut Linv : Array (Array Float) := Array.ofFn fun i : Fin n =>
      Array.ofFn fun j : Fin n => if i.1 == j.1 then 1.0 else 0.0
    for i in [1:n] do
      for j in [:i] do
        let mut s := 0.0
        for k in [j:i] do
          s := s + (L[i]![k]!) * (Linv[k]![j]!)
        Linv := Linv.modify i fun row => row.set! j (-s)
    -- Invert upper triangular U
    let mut Uinv : Array (Array Float) := Array.ofFn fun _ : Fin n =>
      Array.ofFn fun _ : Fin n => 0.0
    for idx in [:n] do
      let i := n - 1 - idx
      let d := U[i]![i]!
      if d != 0.0 then
        Uinv := Uinv.modify i fun row => row.set! i (1.0 / d)
        for j in [i+1:n] do
          let mut s := 0.0
          for k in [i+1:j+1] do
            s := s + (U[i]![k]!) * (Uinv[k]![j]!)
          Uinv := Uinv.modify i fun row => row.set! j (-s / d)
    -- Scale and force exact triangular zero/unit entries
    let slF := Float.ofNat SL
    let suF := Float.ofNat SU
    let LinvI : List (List Int) := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
      if i.1 == j.1 then (SL : Int)
      else if j.1 > i.1 then 0
      else roundFloatToInt ((Linv[i.1]![j.1]!) * slF)
    let UinvI : List (List Int) := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
      if j.1 < i.1 then 0
      else roundFloatToInt ((Uinv[i.1]![j.1]!) * suF)
    return (LinvI, UinvI)

/-- Approximate unit lower triangular `R ≈ L⁻¹` from LDLᵀ factorization of symmetric SPD `A/SA`,
    scaled by `SR` (diagonal exact `SR`, upper triangle exact `0`). -/
def mkApproxLDLTInvInt (n SA SR : Nat) (A : List (List Int)) : List (List Int) :=
  (mkApproxLUInvInt n SA SR 1 A).1

/-- Approximate orthogonal eigenvector transpose `QT` (scaled by `SQ`) and eigenvalues `lams`
    (scaled by `SLam`) for symmetric `A/SA`, using `Interval64.Lin.approxEigF`. -/
def mkApproxSymEigInt (n SA SQ SLam : Nat) (A : List (List Int)) :
    List (List Int) × List Int :=
  Id.run do
    let sF := Float.ofNat SA
    let aFlat : FloatArray := Interval64.FloatArray.ofFn (n * n) fun idx =>
      let i := idx / n
      let j := idx % n
      Float.ofInt ((A.getD i []).getD j 0) / sF
    let raw := Interval64.Lin.approxEigF n aFlat
    -- approxEigF returns n eigenvalues followed by n×n eigenvector matrix X (columns are eigenvectors)
    let lamsF : Array Float := Array.ofFn fun i : Fin n => raw.get! i.1
    let sqF := Float.ofNat SQ
    let sLamF := Float.ofNat SLam
    -- QT[i][j] = X[j][i]
    let QT : List (List Int) := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
      roundFloatToInt ((raw.get! (n + j.1 * n + i.1)) * sqF)
    let lams : List Int := List.ofFn fun i : Fin n => roundFloatToInt ((lamsF[i.1]!) * sLamF)
    return (QT, lams)

/-- Compute certified tight radii `radNums` (at denominator `radDen`) for `symEigIntCheck`. -/
def mkSymEigRadii (n SA SLam radDen : Nat) (A QT : List (List Int)) (lams : List Int) : List Nat :=
  let G := mulMatT QT QT
  let QTA := mulMatT QT A
  let M := mulMatT QTA QT
  let saI : Int := SA
  let sLamI : Int := SLam
  List.ofFn fun i : Fin n =>
    let gRow := G.getD i.1 []
    let mRow := M.getD i.1 []
    let lam := lams.getD i.1 0
    Id.run do
      let mut gDiag : Int := 0
      let mut gOff : Nat := 0
      let mut resSum : Nat := 0
      for j in [:n] do
        let g := gRow.getD j 0
        let m := mRow.getD j 0
        resSum := resSum + (sLamI * m - saI * lam * g).natAbs
        if j == i.1 then gDiag := g else gOff := gOff + g.natAbs
      let gMarg := (gDiag - (gOff : Int)).toNat
      if gMarg == 0 then return 0
      else return ceilDivNat (resSum * radDen) (SLam * SA * gMarg)

/-- Complex matrix inverse `(Are + i Aim)⁻¹` via real `2n × 2n` block embedding. -/
def approxCInvFloat (n : Nat) (Are Aim : Array (Array Float)) :
    Array (Array Float) × Array (Array Float) :=
  let big : Array (Array Float) := Array.ofFn fun i : Fin (2 * n) =>
    Array.ofFn fun j : Fin (2 * n) =>
      if i.1 < n && j.1 < n then Are[i.1]![j.1]!
      else if i.1 < n && j.1 >= n then -(Aim[i.1]![j.1 - n]!)
      else if i.1 >= n && j.1 < n then Aim[i.1 - n]![j.1]!
      else Are[i.1 - n]![j.1 - n]!
  let invBig := approxInvFloat (2 * n) big
  let Rre := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => invBig[i.1]![j.1]!
  let Rim := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => invBig[i.1 + n]![j.1]!
  (Rre, Rim)

/-- Certificate bundle for nonsymmetric / complex eigenvalues. -/
structure NsEigIntCert where
  QreT : List (List Int)
  QimT : List (List Int)
  Rre  : List (List Int)
  Rim  : List (List Int)
  lamRe : List Int
  lamIm : List Int
  radNums : List Nat

/-- Compute complex eigenvalue certificate for general real matrix `A/SA` using
    `Interval64.Lin.approxEigNsF`. -/
def mkNsEigIntCert (n SA SQ SR SLam radDen : Nat) (A : List (List Int)) : NsEigIntCert :=
  Id.run do
    let sF := Float.ofNat SA
    let aFlat : FloatArray := Interval64.FloatArray.ofFn (n * n) fun idx =>
      let i := idx / n
      let j := idx % n
      Float.ofInt ((A.getD i []).getD j 0) / sF
    let raw := Interval64.Lin.approxEigNsF n aFlat
    let Xr := Interval64.Lin.nsXr n raw
    let Xi := Interval64.Lin.nsXi n raw
    let vals := Interval64.Lin.nsEigVals n raw
    let QreF : Array (Array Float) := Array.ofFn fun i : Fin n =>
      Array.ofFn fun j : Fin n => Xr.get! (i.1 * n + j.1)
    let QimF : Array (Array Float) := Array.ofFn fun i : Fin n =>
      Array.ofFn fun j : Fin n => Xi.get! (i.1 * n + j.1)
    let (RreF, RimF) := approxCInvFloat n QreF QimF
    let sqF := Float.ofNat SQ
    let sLamF := Float.ofNat SLam
    let QreT : List (List Int) := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
      roundFloatToInt ((QreF[j.1]![i.1]!) * sqF)
    let QimT : List (List Int) := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
      roundFloatToInt ((QimF[j.1]![i.1]!) * sqF)
    let Rre := fromFloatMat n SR RreF
    let Rim := fromFloatMat n SR RimF
    let lamRe : List Int := List.ofFn fun i : Fin n => roundFloatToInt ((vals[i.1]!).1 * sLamF)
    let lamIm : List Int := List.ofFn fun i : Fin n => roundFloatToInt ((vals[i.1]!).2 * sLamF)
    -- Compute tight radii
    let (Gre, Gim) := mulCMatT Rre Rim QreT QimT
    let AQreT := mulMatT QreT A
    let AQimT := mulMatT QimT A
    let (Mre, Mim) := mulCMatT Rre Rim AQreT AQimT
    let saI : Int := SA
    let sLamI : Int := SLam
    let radNums : List Nat := List.ofFn fun i : Fin n => Id.run do
      let greR := Gre.getD i.1 []; let gimR := Gim.getD i.1 []
      let mreR := Mre.getD i.1 []; let mimR := Mim.getD i.1 []
      let lr := lamRe.getD i.1 0; let li := lamIm.getD i.1 0
      let mut gDiag : Nat := 0
      let mut gOff : Nat := 0
      let mut resSum : Nat := 0
      for j in [:n] do
        let gr := greR.getD j 0; let gi := gimR.getD j 0
        let mr := mreR.getD j 0; let mi := mimR.getD j 0
        let rRe := (sLamI * mr - saI * (lr * gr - li * gi)).natAbs
        let rIm := (sLamI * mi - saI * (lr * gi + li * gr)).natAbs
        resSum := resSum + rRe + rIm
        if j == i.1 then gDiag := gr.natAbs else gOff := gOff + gr.natAbs + gi.natAbs
      if gDiag <= gOff then return 0
      else return ceilDivNat (resSum * radDen) (SLam * SA * (gDiag - gOff))
    return ⟨QreT, QimT, Rre, Rim, lamRe, lamIm, radNums⟩

/-- Solve a sparse tridiagonal or general sparse system in `Float` (using dense conversion for
    moderate `n`, or Gauss-Seidel/Jacobi iteration for large diagonally-dominant sparse `n`). -/
def mkSparseApproxSolveVecInt (n SA SB SX : Nat) (spA : List (List (Nat × Int))) (b : List Int)
    (iters : Nat := 80) : List Int :=
  Id.run do
    let saF := Float.ofNat SA
    let sbF := Float.ofNat SB
    let bF : Array Float := Array.ofFn fun i : Fin n => Float.ofInt (b.getD i.1 0) / sbF
    let rows : Array (Array (Nat × Float)) := Array.ofFn fun i : Fin n =>
      ((spA.getD i.1 []).map fun (c, v) => (c, Float.ofInt v / saF)).toArray
    let mut x : Array Float := Array.replicate n 0.0
    for _ in [:iters] do
      for i in [:n] do
        let mut diag := 1.0
        let mut sum := 0.0
        for (c, v) in rows[i]! do
          if c == i then diag := v
          else sum := sum + v * (x[c]!)
        if diag != 0.0 then
          x := x.set! i (((bF[i]!) - sum) / diag)
    return fromFloatVec n SX x

/-- Convert a sparse matrix to dense `List (List Int)` (for small/medium `n` certificate generation). -/
def sparseToDenseInt (n : Nat) (spA : List (List (Nat × Int))) : List (List Int) :=
  List.ofFn fun i : Fin n =>
    let row := spA.getD i.1 []
    List.ofFn fun j : Fin n =>
      match row.find? (fun p => p.1 == j.1) with
      | some (_, v) => v
      | none => 0

/-! ### Elaboration macros -/

open Lean Elab Term Meta

instance : ToExpr NsEigIntCert where
  toExpr c := mkAppN (Lean.mkConst ``NsEigIntCert.mk)
    #[toExpr c.QreT, toExpr c.QimT, toExpr c.Rre, toExpr c.Rim,
      toExpr c.lamRe, toExpr c.lamIm, toExpr c.radNums]
  toTypeExpr := Lean.mkConst ``NsEigIntCert

/-- `int_mat% t` evaluates `t : List (List Int)` at elaboration time and splices a literal. -/
elab "int_mat% " t:term:max : term => do
  let ty := mkApp (Lean.mkConst ``List [Level.zero]) (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Int))
  let e ← elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← unsafe evalExpr (List (List Int)) ty e
  return toExpr v

/-- `int_vec% t` evaluates `t : List Int` at elaboration time and splices a literal. -/
elab "int_vec% " t:term:max : term => do
  let ty := mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Int)
  let e ← elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← unsafe evalExpr (List Int) ty e
  return toExpr v

/-- `nat_vec% t` evaluates `t : List Nat` at elaboration time and splices a literal. -/
elab "nat_vec% " t:term:max : term => do
  let ty := mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Nat)
  let e ← elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← unsafe evalExpr (List Nat) ty e
  return toExpr v

/-- `int_sp_mat% t` evaluates `t : List (List (Nat × Int))` at elaboration time and splices a literal. -/
elab "int_sp_mat% " t:term:max : term => do
  let pairTy := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``Int)
  let ty := mkApp (Lean.mkConst ``List [Level.zero]) (mkApp (Lean.mkConst ``List [Level.zero]) pairTy)
  let e ← elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← unsafe evalExpr (List (List (Nat × Int))) ty e
  return toExpr v

/-- `nseig_int_cert% t` evaluates `t : NsEigIntCert` at elaboration time and splices a literal. -/
elab "nseig_int_cert% " t:term:max : term => do
  let ty := Lean.mkConst ``NsEigIntCert
  let e ← elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← unsafe evalExpr NsEigIntCert ty e
  return toExpr v

end Interval64.KLinInt
