/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Roger Schlafly
-/
/-
Kernel-checked large-scale linear algebra examples (`RealFPMathlib.KLinAlgInt` and
`RealFPMathlib.KLinAlgIntExpm`).

Every theorem below is verified by the Lean kernel via `decide +kernel` with only the
standard three axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`,
and no `native_decide`.
-/
import RealFPMathlib.KLinAlgInt
import RealFPMathlib.KLinAlgIntExpm
import Interval64.Kernel.LinAlgIntCert

open Interval64.KLinInt RealFP.KLinInt Matrix NormedSpace

namespace RealFP.Examples.KLinAlgInt

/-! ### Helper matrix constructors (evaluated at elaboration time via `int_mat%` / `int_sp_mat%`) -/

/-- Dense `n × n` tridiagonal matrix `4 I - offdiag(1)` (scale `SA = 1`). -/
def tridiagDense (n : Nat) : List (List Int) :=
  List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
    if i.1 == j.1 then 4
    else if i.1 + 1 == j.1 || j.1 + 1 == i.1 then -1
    else 0

/-- Dense `n × n` non-diagonally-dominant SPD matrix `L * Lᵀ` (`L` has 2 on diag/subdiag, 1 on sub-subdiag). -/
def nonDiagDomSPD (n : Nat) : List (List Int) :=
  let L : List (List Int) := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
    if i.1 == j.1 then 2
    else if i.1 == j.1 + 1 then 2
    else if i.1 == j.1 + 2 then 1
    else 0
  mulMatT L L

/-- Dense `m × n` overdetermined full-column-rank design matrix for least squares (scale `SA = 10`). -/
def lsqDesignMat (m n : Nat) : List (List Int) :=
  List.ofFn fun i : Fin m => List.ofFn fun j : Fin n =>
    if i.1 == j.1 then 10
    else if i.1 == j.1 + n then 5
    else if (i.1 + j.1) % 7 == 0 then 1
    else 0

/-- Dense `n × n` nonsymmetric matrix with complex conjugate eigenvalue pairs (scale `SA = 10`). -/
def nsBlockMat (n : Nat) : List (List Int) :=
  List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
    let blk := i.1 / 2
    let a : Int := -((blk : Int) + 2) * 10
    let b : Int := ((blk : Int) + 1) * 7
    if i.1 == j.1 then a
    else if i.1 % 2 == 0 && j.1 == i.1 + 1 then b
    else if i.1 % 2 == 1 && j.1 + 1 == i.1 then -b
    else if j.1 == i.1 + 2 then 1
    else 0

/-- Dense `n × n` scaled matrix for `NormedSpace.exp` (scale `SA = 10`). -/
def expmTestMat (n : Nat) : List (List Int) :=
  List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
    if i.1 == j.1 then -2
    else if i.1 + 1 == j.1 then 1
    else if j.1 + 1 == i.1 then 1
    else 0

/-- Sparse `n × n` tridiagonal matrix `4 I - offdiag(1)` in sorted row-list format. -/
def tridiagSparse (n : Nat) : List (List (Nat × Int)) :=
  List.ofFn fun i : Fin n =>
    let l1 := if i.1 > 0 then [(i.1 - 1, (-1 : Int))] else []
    let l2 := [(i.1, (4 : Int))]
    let l3 := if i.1 + 1 < n then [(i.1 + 1, (-1 : Int))] else []
    l1 ++ l2 ++ l3

/-- RHS vector `[1, 2, 3, 4, 5, 1, ...]`. -/
def rhsVec (n : Nat) : List Int :=
  List.ofFn fun i : Fin n => ((i.1 % 5 : Nat) : Int) + 1

/-! ### Goal 1: Scale (n = 8, 16, 32) -/

-- 1a. Direct before/after comparison: n = 8 tridiagonal linear solve
def A8 : List (List Int) := int_mat% (tridiagDense 8)
def b8 : List Int := int_vec% (rhsVec 8)
def R8 : List (List Int) := int_mat% (mkApproxInvInt 8 1 16777216 (tridiagDense 8))
def x8 : List Int := int_vec% (mkApproxSolveVecInt 8 1 1 16777216 (tridiagDense 8) (rhsVec 8))

theorem solve_tridiag_8 :
    (matOfList 8 8 1 A8).det ≠ 0 ∧
    ∀ i : Fin 8,
      |((matOfList 8 8 1 A8)⁻¹ *ᵥ vecOfList 8 1 b8) i - vecOfList 8 16777216 x8 i| ≤
        (1 : ℝ) / (1000000 : ℕ) :=
  linSolveVecIntCheck_sound (n := 8) (SA := 1) (SB := 1) (SR := 16777216) (SX := 16777216)
    (A := A8) (AT := A8) (R := R8) (b := b8) (x := x8)
    (rhoNum := 1000) (zMax := 16777216) (errNum := 1) (errDen := 1000000)
    (by decide +kernel)

-- 1b. n = 16 dense linear solve (A x = b) to 10⁻⁶
def A16 : List (List Int) := int_mat% (tridiagDense 16)
def b16 : List Int := int_vec% (rhsVec 16)
def R16 : List (List Int) := int_mat% (mkApproxInvInt 16 1 16777216 (tridiagDense 16))
def x16 : List Int := int_vec% (mkApproxSolveVecInt 16 1 1 16777216 (tridiagDense 16) (rhsVec 16))

theorem solve_tridiag_16 :
    (matOfList 16 16 1 A16).det ≠ 0 ∧
    ∀ i : Fin 16,
      |((matOfList 16 16 1 A16)⁻¹ *ᵥ vecOfList 16 1 b16) i - vecOfList 16 16777216 x16 i| ≤
        (1 : ℝ) / (1000000 : ℕ) :=
  linSolveVecIntCheck_sound (n := 16) (SA := 1) (SB := 1) (SR := 16777216) (SX := 16777216)
    (A := A16) (AT := A16) (R := R16) (b := b16) (x := x16)
    (rhoNum := 2000) (zMax := 16777216) (errNum := 1) (errDen := 1000000)
    (by decide +kernel)

-- 1c. n = 32 dense linear solve (A x = b) to 10⁻⁶
def A32 : List (List Int) := int_mat% (tridiagDense 32)
def b32 : List Int := int_vec% (rhsVec 32)
def R32 : List (List Int) := int_mat% (mkApproxInvInt 32 1 16777216 (tridiagDense 32))
def x32 : List Int := int_vec% (mkApproxSolveVecInt 32 1 1 16777216 (tridiagDense 32) (rhsVec 32))

theorem solve_tridiag_32 :
    (matOfList 32 32 1 A32).det ≠ 0 ∧
    ∀ i : Fin 32,
      |((matOfList 32 32 1 A32)⁻¹ *ᵥ vecOfList 32 1 b32) i - vecOfList 32 16777216 x32 i| ≤
        (1 : ℝ) / (1000000 : ℕ) :=
  linSolveVecIntCheck_sound (n := 32) (SA := 1) (SB := 1) (SR := 16777216) (SX := 16777216)
    (A := A32) (AT := A32) (R := R32) (b := b32) (x := x32)
    (rhoNum := 4000) (zMax := 16777216) (errNum := 1) (errDen := 1000000)
    (by decide +kernel)

-- 1d. n = 16 dense matrix inverse A⁻¹ entrywise enclosure to 10⁻⁶
def I16 : List (List Int) := int_mat% (eyeScaledInt 16 1)
def Xinv16T : List (List Int) := int_mat% (transposeGo 16 (mkApproxInvInt 16 1 16777216 (tridiagDense 16)))

theorem inv_tridiag_16 :
    (matOfList 16 16 1 A16).det ≠ 0 ∧
    ∀ i j : Fin 16,
      |((matOfList 16 16 1 A16)⁻¹ * (matOfList 16 16 1 I16)ᵀ) i j -
        (matOfList 16 16 16777216 Xinv16T)ᵀ i j| ≤ (1 : ℝ) / (1000000 : ℕ) :=
  linSolveMatIntCheck_sound (n := 16) (m := 16) (SA := 1) (SB := 1) (SR := 16777216) (SX := 16777216)
    (A := A16) (AT := A16) (R := R16) (BT := I16) (XT := Xinv16T)
    (rhoNum := 2000) (zMax := 16777216) (errNum := 1) (errDen := 1000000)
    (by decide +kernel)

-- 1e. n = 16 determinant enclosure via LU certificate
def lu16L : List (List Int) := int_mat% ((mkApproxLUInvInt 16 1 1048576 1048576 (tridiagDense 16)).1)
def lu16U : List (List Int) := int_mat% ((mkApproxLUInvInt 16 1 1048576 1048576 (tridiagDense 16)).2)

theorem det_tridiag_16 :
    let ρ : ℝ := (134217728 : ℝ) / ((1048576 * 1048576 * 1 : ℕ) : ℝ)
    let uDet : ℝ := (diagProdInt lu16U : ℝ) / (1048576 : ℝ) ^ 16
    (1 - ρ) ^ 16 ≤ uDet * (matOfList 16 16 1 A16).det ∧
    uDet * (matOfList 16 16 1 A16).det ≤ (1 + ρ) ^ 16 :=
  detIntCheck_sound (n := 16) (SA := 1) (SL := 1048576) (SU := 1048576)
    (A := A16) (AT := A16) (Linv := lu16L) (Uinv := lu16U) (rhoNum := 134217728)
    (by decide +kernel)

-- 1f. n = 16 positive-definiteness via LDLᵀ congruence on a NON-diagonally-dominant SPD matrix
def SPD16 : List (List Int) := int_mat% (nonDiagDomSPD 16)
def Rspd16 : List (List Int) := int_mat% (mkApproxLDLTInvInt 16 1 65536 (nonDiagDomSPD 16))

theorem posDef_congr_16 : (matOfList 16 16 1 SPD16).PosDef :=
  posDefCongrIntCheck_sound (n := 16) (SA := 1) (SR := 65536) (by decide)
    (A := SPD16) (R := Rspd16) (by decide +kernel)

-- 1g. n = 32 positive-definiteness via Gershgorin (O(n²))
theorem posDef_gersh_32 : (matOfList 32 32 1 A32).PosDef :=
  posDefGershIntCheck_sound (n := 32) (SA := 1) (by decide) (A := A32) (by decide +kernel)

-- 1h. n = 16 symmetric eigenvalue enclosures (generalized Gershgorin on Qᵀ A Q, Qᵀ Q)
def symQ16T : List (List Int) := int_mat% ((mkApproxSymEigInt 16 1 1048576 1048576 (tridiagDense 16)).1)
def symLam16 : List Int := int_vec% ((mkApproxSymEigInt 16 1 1048576 1048576 (tridiagDense 16)).2)
def symRad16 : List Nat := nat_vec% (mkSymEigRadii 16 1 1048576 1000000 (tridiagDense 16)
  (mkApproxSymEigInt 16 1 1048576 1048576 (tridiagDense 16)).1
  (mkApproxSymEigInt 16 1 1048576 1048576 (tridiagDense 16)).2)

theorem symEig_tridiag_16 (μ : ℝ)
    (hμ : Module.End.HasEigenvalue (toLin' (matOfList 16 16 1 A16)) μ) :
    ∃ i : Fin 16,
      |μ - (symLam16.getD i.1 0 : ℝ) / ((1048576 : ℕ) : ℝ)| ≤
        (symRad16.getD i.1 0 : ℝ) / ((1000000 : ℕ) : ℝ) :=
  symEigIntCheck_sound (n := 16) (SA := 1) (SQ := 1048576) (SLam := 1048576) (radDen := 1000000)
    (A := A16) (QT := symQ16T) (lams := symLam16) (radNums := symRad16)
    (by decide +kernel) hμ

/-! ### Goal 2: Least Squares (m = 32, n = 16) -/

def Alsq : List (List Int) := int_mat% (lsqDesignMat 32 16)
def AlsqT : List (List Int) := int_mat% (transposeGo 16 (lsqDesignMat 32 16))
def blsq : List Int := int_vec% (rhsVec 32)
def Rlsq : List (List Int) := int_mat% (mkApproxInvInt 16 100 16777216
  (mulMatT (transposeGo 16 (lsqDesignMat 32 16)) (transposeGo 16 (lsqDesignMat 32 16))))
def xlsq : List Int := int_vec% (mkApproxSolveVecInt 16 100 10 16777216
  (mulMatT (transposeGo 16 (lsqDesignMat 32 16)) (transposeGo 16 (lsqDesignMat 32 16)))
  (mulVecInt (transposeGo 16 (lsqDesignMat 32 16)) (rhsVec 32)))

theorem lsq_32x16 :
    let AM := matOfList 32 16 10 Alsq
    let bV := vecOfList 32 1 blsq
    Function.Injective AM.mulVec ∧
    (AMᵀ * AM).det ≠ 0 ∧
    let xStar := (AMᵀ * AM)⁻¹ *ᵥ (AMᵀ *ᵥ bV)
    AMᵀ *ᵥ (AM *ᵥ xStar - bV) = 0 ∧
    (∀ y : Fin 16 → ℝ, ∑ i : Fin 32, (AM *ᵥ xStar - bV) i ^ 2 ≤ ∑ i : Fin 32, (AM *ᵥ y - bV) i ^ 2) ∧
    (∀ i : Fin 16, |xStar i - vecOfList 16 16777216 xlsq i| ≤ (1 : ℝ) / (100000 : ℕ)) :=
  lsqIntCheck_sound (m := 32) (n := 16) (SA := 10) (SB := 1) (SR := 16777216) (SX := 16777216)
    (A := Alsq) (AT := AlsqT) (R := Rlsq) (b := blsq) (x := xlsq)
    (rhoNum := 2000000) (zMax := 34359738368) (errNum := 1) (errDen := 100000)
    (by decide +kernel)

/-! ### Goal 3: Nonsymmetric / Complex Eigenvalues (n = 8, 16) -/

def Ans8 : List (List Int) := int_mat% (nsBlockMat 8)
def nsCert8 : NsEigIntCert := nseig_int_cert% (mkNsEigIntCert 8 10 1048576 1048576 1048576 100000 (nsBlockMat 8))

theorem nsEig_8 (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (toLin' ((matOfList 8 8 10 Ans8).map Complex.ofReal)) μ) :
    ∃ i : Fin 8,
      ‖μ - (((nsCert8.lamRe.getD i.1 0 : ℝ) / ((1048576 : ℕ) : ℝ) : ℂ) +
            ((nsCert8.lamIm.getD i.1 0 : ℝ) / ((1048576 : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
        (nsCert8.radNums.getD i.1 0 : ℝ) / ((100000 : ℕ) : ℝ) :=
  nsEigIntCheck_sound (n := 8) (SA := 10) (SQ := 1048576) (SR := 1048576) (SLam := 1048576) (radDen := 100000)
    (A := Ans8) (QreT := nsCert8.QreT) (QimT := nsCert8.QimT)
    (Rre := nsCert8.Rre) (Rim := nsCert8.Rim)
    (lamRe := nsCert8.lamRe) (lamIm := nsCert8.lamIm) (radNums := nsCert8.radNums)
    (by decide +kernel) hμ

def Ans16 : List (List Int) := int_mat% (nsBlockMat 16)
def nsCert16 : NsEigIntCert := nseig_int_cert% (mkNsEigIntCert 16 10 1048576 1048576 1048576 100000 (nsBlockMat 16))

theorem nsEig_16 (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (toLin' ((matOfList 16 16 10 Ans16).map Complex.ofReal)) μ) :
    ∃ i : Fin 16,
      ‖μ - (((nsCert16.lamRe.getD i.1 0 : ℝ) / ((1048576 : ℕ) : ℝ) : ℂ) +
            ((nsCert16.lamIm.getD i.1 0 : ℝ) / ((1048576 : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
        (nsCert16.radNums.getD i.1 0 : ℝ) / ((100000 : ℕ) : ℝ) :=
  nsEigIntCheck_sound (n := 16) (SA := 10) (SQ := 1048576) (SR := 1048576) (SLam := 1048576) (radDen := 100000)
    (A := Ans16) (QreT := nsCert16.QreT) (QimT := nsCert16.QimT)
    (Rre := nsCert16.Rre) (Rim := nsCert16.Rim)
    (lamRe := nsCert16.lamRe) (lamIm := nsCert16.lamIm) (radNums := nsCert16.radNums)
    (by decide +kernel) hμ

/-! ### Goal 4: Matrix Exponential (n = 8, 16) -/

def Aexp8 : List (List Int) := int_mat% (expmTestMat 8)
def Mexp8 : List (List Int) := int_mat% ((expmIntCompute 8 10 1 12 4294967296 (expmTestMat 8)).getD ([], 0)).1

theorem expm_8 :
    ∀ i j : Fin 8,
      |NormedSpace.exp (matOfList 8 8 10 Aexp8) i j - matOfList 8 8 4294967296 Mexp8 i j| ≤
        (1 : ℝ) / (1000000 : ℕ) :=
  expmIntCheck_sound (n := 8) (SA := 10) (s := 1) (p := 12) (S := 4294967296)
    (A := Aexp8) (Mcert := Mexp8) (errNum := 1) (errDen := 1000000)
    (by decide +kernel)

def Aexp16 : List (List Int) := int_mat% (expmTestMat 16)
def Mexp16 : List (List Int) := int_mat% ((expmIntCompute 16 10 1 12 4294967296 (expmTestMat 16)).getD ([], 0)).1

theorem expm_16 :
    ∀ i j : Fin 16,
      |NormedSpace.exp (matOfList 16 16 10 Aexp16) i j - matOfList 16 16 4294967296 Mexp16 i j| ≤
        (1 : ℝ) / (1000000 : ℕ) :=
  expmIntCheck_sound (n := 16) (SA := 10) (s := 1) (p := 12) (S := 4294967296)
    (A := Aexp16) (Mcert := Mexp16) (errNum := 1) (errDen := 1000000)
    (by decide +kernel)

/-! ### Goal 5: Sparse Matrices (n = 32, 64, 128) -/

-- 5a. n = 64 sparse tridiagonal positive-definiteness & diagonally-dominant solve
def spA64 : List (List (Nat × Int)) := int_sp_mat% (tridiagSparse 64)
def spb64 : List Int := int_vec% (rhsVec 64)
def spx64 : List Int := int_vec% (mkSparseApproxSolveVecInt 64 1 1 268435456 (tridiagSparse 64) (rhsVec 64) 60)

theorem spPosDef_64 : (spMatOfList 64 64 1 spA64).PosDef :=
  spPosDefCheck_sound (n := 64) (SA := 1) (by decide) (spA := spA64)
    (by
      ext i j; simp only [transpose_apply, spMatOfList, of_apply]
      have h : ∀ a b : Fin 64, spLookup (spA64.getD b.1 []) a.1 = spLookup (spA64.getD a.1 []) b.1 := by
        decide +kernel
      rw [h])
    (by decide +kernel)

theorem spDiagDomSolve_64 :
    (spMatOfList 64 64 1 spA64).det ≠ 0 ∧
    ∀ i : Fin 64,
      |((spMatOfList 64 64 1 spA64)⁻¹ *ᵥ vecOfList 64 1 spb64) i - vecOfList 64 268435456 spx64 i| ≤
        (1 : ℝ) / (1000000 : ℕ) :=
  spDiagDomSolveCheck_sound (n := 64) (SA := 1) (SB := 1) (SX := 268435456)
    (spA := spA64) (b := spb64) (x := spx64)
    (rhoNum := 1) (rhoDen := 2) (errNum := 1) (errDen := 1000000)
    (by decide +kernel)

-- 5b. n = 128 sparse tridiagonal diagonally-dominant solve
def spA128 : List (List (Nat × Int)) := int_sp_mat% (tridiagSparse 128)
def spb128 : List Int := int_vec% (rhsVec 128)
def spx128 : List Int := int_vec% (mkSparseApproxSolveVecInt 128 1 1 268435456 (tridiagSparse 128) (rhsVec 128) 60)

theorem spDiagDomSolve_128 :
    (spMatOfList 128 128 1 spA128).det ≠ 0 ∧
    ∀ i : Fin 128,
      |((spMatOfList 128 128 1 spA128)⁻¹ *ᵥ vecOfList 128 1 spb128) i - vecOfList 128 268435456 spx128 i| ≤
        (1 : ℝ) / (1000000 : ℕ) :=
  spDiagDomSolveCheck_sound (n := 128) (SA := 1) (SB := 1) (SX := 268435456)
    (spA := spA128) (b := spb128) (x := spx128)
    (rhoNum := 1) (rhoDen := 2) (errNum := 1) (errDen := 1000000)
    (by decide +kernel)

-- 5c. n = 32 general sparse linear solve with dense approximate inverse R (O(n * nnz))
def spA32 : List (List (Nat × Int)) := int_sp_mat% (tridiagSparse 32)
def spb32 : List Int := int_vec% (rhsVec 32)
def spx32 : List Int := int_vec% (mkSparseApproxSolveVecInt 32 1 1 16777216 (tridiagSparse 32) (rhsVec 32) 60)

theorem spLinSolve_32 :
    (spMatOfList 32 32 1 spA32).det ≠ 0 ∧
    ∀ i : Fin 32,
      |((spMatOfList 32 32 1 spA32)⁻¹ *ᵥ vecOfList 32 1 spb32) i - vecOfList 32 16777216 spx32 i| ≤
        (1 : ℝ) / (1000000 : ℕ) :=
  spLinSolveVecCheck_sound (n := 32) (SA := 1) (SB := 1) (SR := 16777216) (SX := 16777216)
    (spA := spA32) (spAT := spA32) (R := R32) (b := spb32) (x := spx32)
    (rhoNum := 4000) (zMax := 16777216) (errNum := 1) (errDen := 1000000)
    (by
      ext i j; simp only [transpose_apply, spMatOfList, of_apply]
      have h : ∀ a b : Fin 32, spLookup (spA32.getD b.1 []) a.1 = spLookup (spA32.getD a.1 []) b.1 := by
        decide +kernel
      rw [h])
    (by decide +kernel)

/-! ### Goal 2b: Least squares via the augmented system -/

/-- Augmented matrix `[[10·I, A], [Aᵀ, 0]]` (`48 × 48`) for the `32 × 16` design matrix. -/
def KlsqAug : List (List Int) := int_mat% (augMatInt 32 16 10 (lsqDesignMat 32 16) (transposeGo 16 (lsqDesignMat 32 16)))
def RlsqAug : List (List Int) := int_mat% (mkApproxInvInt 48 10 16777216
  (augMatInt 32 16 10 (lsqDesignMat 32 16) (transposeGo 16 (lsqDesignMat 32 16))))
def zlsqAug : List Int := int_vec% (mkApproxSolveVecInt 48 10 1 16777216
  (augMatInt 32 16 10 (lsqDesignMat 32 16) (transposeGo 16 (lsqDesignMat 32 16)))
  (augRhsInt 16 (rhsVec 32)))

/-- `32 × 16` least squares certified through the augmented system `[[I, A], [Aᵀ, 0]]`. -/
theorem lsqAug_32x16 :
    let AM := matOfList 32 16 10 Alsq
    let bV := vecOfList 32 1 blsq
    Function.Injective AM.mulVec ∧
    (AMᵀ * AM).det ≠ 0 ∧
    let xStar := (AMᵀ * AM)⁻¹ *ᵥ (AMᵀ *ᵥ bV)
    AMᵀ *ᵥ (AM *ᵥ xStar - bV) = 0 ∧
    (∀ y : Fin 16 → ℝ, ∑ i : Fin 32, (AM *ᵥ xStar - bV) i ^ 2 ≤ ∑ i : Fin 32, (AM *ᵥ y - bV) i ^ 2) ∧
    (∀ j : Fin 16, |xStar j - vecOfList 48 16777216 zlsqAug (augR 32 16 j)| ≤ (1 : ℝ) / (100000 : ℕ)) :=
  lsqAugIntCheck_sound (m := 32) (n := 16) (SA := 10) (SB := 1) (SR := 16777216) (SX := 16777216)
    (A := Alsq) (AT := AlsqT) (R := RlsqAug) (b := blsq) (z := zlsqAug)
    (rhoNum := 1000) (zMax := 100000000) (errNum := 1) (errDen := 100000)
    (by decide +kernel)

/-- Ill-conditioned `5 × 4` least-squares matrix (`κ₂(A) ≈ 4.7·10⁹`, `κ₂(AᵀA) ≈ 2·10¹⁹`). -/
def Aill : List (List Int) :=
  [[1000000000, 3, 1, 2],
   [2000000000, 1, 4, 1],
   [1000000000, 2, 1, 3],
   [3000000000, 4, 2, 1],
   [1000000000, 1, 3, 2]]
def AillT : List (List Int) := int_mat% (transposeGo 4 Aill)
def bill : List Int := [1, 2, 3, 4, 5]
def RillAug : List (List Int) := int_mat% (mkApproxInvInt 9 1 1099511627776 (augMatInt 5 4 1 Aill (transposeGo 4 Aill)))
def zillAug : List Int := int_vec% (mkApproxSolveVecInt 9 1 1 1099511627776
  (augMatInt 5 4 1 Aill (transposeGo 4 Aill)) (augRhsInt 4 bill))
def RillN : List (List Int) := int_mat% (mkApproxInvInt 4 1 1099511627776
  (mulMatT (transposeGo 4 Aill) (transposeGo 4 Aill)))
def xillN : List Int := int_vec% (mkApproxSolveVecInt 4 1 1 1099511627776
  (mulMatT (transposeGo 4 Aill) (transposeGo 4 Aill)) (mulVecInt (transposeGo 4 Aill) bill))

/-- The normal-equations check rejects this certificate: the `Float` inverse of `AᵀA`
    (`κ ≈ 2·10¹⁹`) is inaccurate, even with `SR = 2⁴⁰` and any `rhoNum`. -/
theorem lsqNormal_ill_fails :
    lsqIntCheck 5 4 1 1 1099511627776 1099511627776 Aill AillT bill RillN xillN
      1099511627775 1000000000000000000000000 1 1 = false := by
  decide +kernel

/-- The augmented-system check certifies the same ill-conditioned least-squares problem. -/
theorem lsqAug_ill :
    let AM := matOfList 5 4 1 Aill
    let bV := vecOfList 5 1 bill
    Function.Injective AM.mulVec ∧
    (AMᵀ * AM).det ≠ 0 ∧
    let xStar := (AMᵀ * AM)⁻¹ *ᵥ (AMᵀ *ᵥ bV)
    AMᵀ *ᵥ (AM *ᵥ xStar - bV) = 0 ∧
    (∀ y : Fin 4 → ℝ, ∑ i : Fin 5, (AM *ᵥ xStar - bV) i ^ 2 ≤ ∑ i : Fin 5, (AM *ᵥ y - bV) i ^ 2) ∧
    (∀ j : Fin 4, |xStar j - vecOfList 9 1099511627776 zillAug (augR 5 4 j)| ≤ (1 : ℝ) / (100000 : ℕ)) :=
  lsqAugIntCheck_sound (m := 5) (n := 4) (SA := 1) (SB := 1) (SR := 1099511627776) (SX := 1099511627776)
    (A := Aill) (AT := AillT) (R := RillAug) (b := bill) (z := zillAug)
    (rhoNum := 6000000000) (zMax := 600000000000) (errNum := 1) (errDen := 100000)
    (by decide +kernel)


end RealFP.Examples.KLinAlgInt
