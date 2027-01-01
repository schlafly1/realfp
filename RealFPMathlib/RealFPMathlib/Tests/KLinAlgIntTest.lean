/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Roger Schlafly
-/
/-
Unit and negative tests for `Interval64.Kernel.LinAlgInt`, `RealFPMathlib.KLinAlgInt`,
and `RealFPMathlib.KLinAlgIntExpm`.
-/
import RealFPMathlib.KLinAlgInt
import RealFPMathlib.KLinAlgIntExpm

open Interval64.KLinInt RealFP.KLinInt Matrix NormedSpace

namespace RealFP.Tests.KLinAlgIntTest

/-- Negative test: singular 2×2 matrix is rejected by `invIntCheck`. -/
theorem reject_singular :
    invIntCheck 2 1 100 [[1, 1], [1, 1]] [[1, 1], [1, 1]] [[100, 0], [0, 100]] 99 = false := by
  decide +kernel

/-- Negative test: indefinite matrix is rejected by `posDefGershIntCheck`. -/
theorem reject_indefinite_gersh :
    posDefGershIntCheck 2 [[1, 2], [2, 1]] = false := by
  decide +kernel

/-- Negative test: non-symmetric matrix is rejected by `posDefCongrIntCheck`. -/
theorem reject_nonsym_congr :
    posDefCongrIntCheck 2 10 [[4, 1], [0, 4]] [[10, 0], [0, 10]] = false := by
  decide +kernel

/-- Negative test: wrong certificate for `expmIntCheck` is rejected. -/
theorem reject_bad_expm :
    expmIntCheck 2 1 0 4 1000 [[0, 0], [0, 0]] [[900, 0], [0, 1000]] 1 100 = false := by
  decide +kernel

/-- Exact identity check: `NormedSpace.exp 0 = 1` via `expmIntCheck_sound`. -/
theorem expm_zero_2 :
    ∀ i j : Fin 2,
      |NormedSpace.exp (matOfList 2 2 1 [[0, 0], [0, 0]]) i j -
        matOfList 2 2 1000 [[1000, 0], [0, 1000]] i j| ≤ (1 : ℝ) / (100 : ℕ) :=
  expmIntCheck_sound (n := 2) (SA := 1) (s := 0) (p := 4) (S := 1000)
    (A := [[0, 0], [0, 0]]) (Mcert := [[1000, 0], [0, 1000]]) (errNum := 1) (errDen := 100)
    (by decide +kernel)

/-- Sparse 3×3 diagonally-dominant solve exact check. -/
theorem sp_diag_dom_3 :
    (spMatOfList 3 3 1 [[(0, 4), (1, -1)], [(0, -1), (1, 4), (2, -1)], [(1, -1), (2, 4)]]).det ≠ 0 ∧
    ∀ i : Fin 3,
      |((spMatOfList 3 3 1 [[(0, 4), (1, -1)], [(0, -1), (1, 4), (2, -1)], [(1, -1), (2, 4)]])⁻¹ *ᵥ
          vecOfList 3 1 [3, 2, 3]) i - vecOfList 3 1 [1, 1, 1] i| ≤ (0 : ℝ) / (1 : ℕ) :=
  spDiagDomSolveCheck_sound (n := 3) (SA := 1) (SB := 1) (SX := 1)
    (spA := [[(0, 4), (1, -1)], [(0, -1), (1, 4), (2, -1)], [(1, -1), (2, 4)]])
    (b := [3, 2, 3]) (x := [1, 1, 1]) (rhoNum := 1) (rhoDen := 2) (errNum := 0) (errDen := 1)
    (by decide +kernel)

/-- Exact rational matrix matching via `ratMatExactOK_spec`. -/
theorem rat_exact_2 :
    ∀ i j : Fin 2,
      let (p, q) : Int × Nat := (fun r c : Nat => if r == c then (3, 2) else (1, 4)) i.1 j.1
      0 < q ∧ (p : ℝ) / (q : ℝ) = matOfList 2 2 4 [[6, 1], [1, 6]] i j :=
  (ratMatExactOK_spec (m := 2) (n := 2) (S := 4) (A := [[6, 1], [1, 6]])
    (f := fun r c => if r == c then (3, 2) else (1, 4))
    (by decide +kernel)).2.2

end RealFP.Tests.KLinAlgIntTest
