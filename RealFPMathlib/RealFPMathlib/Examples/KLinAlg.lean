/-
Kernel-checked linear algebra for small matrices (`docs/LINALG.md`).

Every certificate is computed natively at elaboration time (`lin_cert%`, `det_cert%`,
`eig_cert%`, `ki_lit%`) and checked purely by the Lean kernel via `decide +kernel` —
no `native_decide`, no `Lean.ofReduceBool`, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).

* **Linear solve:** `box3_solve_kernel`, `hilbert4_inv_kernel`, `hilbert5_solve_kernel`.
* **Determinant:** `box3_det_pos_kernel`, `hilbert4_det_kernel`, `hilbert5_det_kernel`.
* **Symmetric eigenvalues:** `sym2_posDef_kernel`, `sym2_bounds_kernel`,
  `box3_eig_bounds_kernel`, `hilbert4_posDef_kernel`.
-/
import RealFPMathlib.KLinAlg
import RealFPMathlib.Examples.MatrixPD

open Interval64 Interval64.KF Interval64.KF.KM Interval64.KF.KLin Interval64.Lin
open RealFP.KLin Matrix

namespace RealFP.Examples.KLinAlg

/-! ### Shared matrix definitions -/

def hq (i j : ℕ) : ℚ := 1 / ((i : ℚ) + j + 1)

theorem hilbert_eq (n : ℕ) : RealFP.Examples.MatrixPD.hilbert n =
    Matrix.of fun i j : Fin n => ((hq i j : ℚ) : ℝ) := by
  ext i j; simp [RealFP.Examples.MatrixPD.hilbert, hq]

/-- Tridiagonal box `A = [[4, 1, 0], [1, 3, 1], [0, 1, 2]]` with diagonal entries `± 1/10`. -/
def tlo (i j : ℕ) : ℚ :=
  if i = j then [4, 3, 2].getD i 0 - 1 / 10 else if i + 1 = j ∨ j + 1 = i then 1 else 0
def thi (i j : ℕ) : ℚ :=
  if i = j then [4, 3, 2].getD i 0 + 1 / 10 else if i + 1 = j ∨ j + 1 = i then 1 else 0

/-- `b = (1, 2 ± 1/100, 3)`. -/
def blo (i _ : ℕ) : ℚ := if i = 1 then 2 - 1 / 100 else [1, 2, 3].getD i 0
def bhi (i _ : ℕ) : ℚ := if i = 1 then 2 + 1 / 100 else [1, 2, 3].getD i 0

/-! ### 1. Kernel linear solve -/

def box3A : Array KI := ki_lit% (ofBoxMatFn 3 tlo thi)
def box3B : Array KI := ki_lit% (ofBoxRectFn 3 1 blo bhi)
def box3bnds : List Bound :=
  [(0, 0, 49 / 250, 31 / 125), (1, 0, 51 / 1000, 43 / 250), (2, 0, 1331 / 1000, 779 / 500)]

theorem box3_solve_check :
    solveWithinL 3 1 box3A box3B (lin_cert% 3 1 box3A box3B) box3bnds = true := by
  decide +kernel

/-- **3×3 interval box system** (kernel-checked): every `A' ∈ box3A`, `b' ∈ box3B` is
    invertible and its solution satisfies `box3bnds`. -/
theorem box3_solve_kernel {A' : Matrix (Fin 3) (Fin 3) ℝ} {b' x : Fin 3 → ℝ}
    (hA : ∀ i j : Fin 3, (tlo i j : ℝ) ≤ A' i j ∧ A' i j ≤ (thi i j : ℝ))
    (hb : ∀ i : Fin 3, (blo i 0 : ℝ) ≤ b' i ∧ b' i ≤ (bhi i 0 : ℝ))
    (hx : A' *ᵥ x = b') :
    A'.det ≠ 0 ∧ ∀ (i : Fin 3) (lo hi : ℚ),
      ((i : ℕ), 0, lo, hi) ∈ box3bnds → (lo : ℝ) ≤ x i ∧ x i ≤ (hi : ℝ) :=
  vec_bounds_of_solveWithinL box3_solve_check
    (toIMat_mem_of_boxMatOK (by decide +kernel) hA)
    (toIRect_vec_mem_of_boxRectOK (by decide +kernel) hb) hx

/-- Exact solution of `H₅ x = (1, …, 1)`. -/
def h5sol (i : ℕ) : ℚ := [5, -120, 630, -1120, 630].getD i 0
def h5bnds : List Bound :=
  (List.range 5).map fun i => (i, 0, h5sol i - 1 / 100, h5sol i + 1 / 100)

def H5 : Array KI := ki_lit% (ofRatFn 5 hq)
def ones5 : Array KI := ki_lit% (ofRatRectFn 5 1 fun _ _ => 1)

theorem h5_solve_check :
    solveWithinL 5 1 H5 ones5 (lin_cert% 5 1 H5 ones5) h5bnds = true := by
  decide +kernel

/-- **`H₅ x = 1`** (kernel-checked): `H₅` is invertible and every entry of the solution is
    within `1/100` of `(5, -120, 630, -1120, 630)`. -/
theorem hilbert5_solve_kernel {x : Fin 5 → ℝ}
    (hx : RealFP.Examples.MatrixPD.hilbert 5 *ᵥ x = fun _ => 1) (i : Fin 5) :
    |x i - h5sol i| ≤ 1 / 100 := by
  rw [hilbert_eq] at hx
  obtain ⟨-, hb⟩ := vec_bounds_of_solveWithinL h5_solve_check
    (toIMat_mem_of_ratMatOK (by decide +kernel))
    (fun j => by simpa using toIRect_vec_mem_of_ratRectOK (f := fun _ _ => (1 : ℚ)) (by decide +kernel) j)
    hx
  have h := hb i (h5sol i - 1 / 100) (h5sol i + 1 / 100)
    (List.mem_map.2 ⟨i, List.mem_range.2 i.isLt, rfl⟩)
  push_cast at h
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- Exact `H₄⁻¹` (integers). -/
def h4inv : List (List ℚ) :=
  [[16, -120, 240, -140],
   [-120, 1200, -2700, 1680],
   [240, -2700, 6480, -4200],
   [-140, 1680, -4200, 2800]]

def h4e (i j : ℕ) : ℚ := (h4inv.getD i []).getD j 0

def h4invBnds : List Bound :=
  (List.range 4).flatMap fun i => (List.range 4).map fun j =>
    (i, j, h4e i j - 1 / 1000, h4e i j + 1 / 1000)

def H4 : Array KI := ki_lit% (ofRatFn 4 hq)
def I4 : Array KI := ki_lit% (eyeK 4)

theorem h4_inv_check :
    solveWithinL 4 4 H4 (eyeK 4) (lin_cert% 4 4 H4 I4) h4invBnds = true := by
  decide +kernel

/-- **`H₄⁻¹`** (kernel-checked): every entry of `H₄⁻¹` is within `1/1000` of the exact
    integer inverse. -/
theorem hilbert4_inv_kernel (i j : Fin 4) :
    |(RealFP.Examples.MatrixPD.hilbert 4)⁻¹ i j - h4e i j| ≤ 1 / 1000 := by
  rw [hilbert_eq]
  obtain ⟨-, hb⟩ := inv_bounds_of_solveWithinL h4_inv_check
    (toIMat_mem_of_ratMatOK (f := hq) (by decide +kernel))
  have h := hb i j (h4e i j - 1 / 1000) (h4e i j + 1 / 1000)
    (List.mem_flatMap.2 ⟨i, List.mem_range.2 i.isLt,
      List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩⟩)
  have h' : ((h4e i j : ℚ) : ℝ) - 1 / 1000 ≤ (Matrix.of fun i j : Fin 4 => ((hq i j : ℚ) : ℝ))⁻¹ i j ∧
      (Matrix.of fun i j : Fin 4 => ((hq i j : ℚ) : ℝ))⁻¹ i j ≤ ((h4e i j : ℚ) : ℝ) + 1 / 1000 := by
    push_cast at h; exact h
  rw [abs_le]; constructor <;> linarith [h'.1, h'.2]

/-! ### 2. Kernel determinant -/

theorem box3_det_check :
    detWithinL 3 box3A (det_cert% 3 box3A) 13 24 = true := by
  decide +kernel

/-- **3×3 interval box determinant** (kernel-checked): every `A' ∈ box3A` has
    `13 ≤ det A' ≤ 24` (and in particular `0 < det A'`). -/
theorem box3_det_pos_kernel {A' : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j : Fin 3, (tlo i j : ℝ) ≤ A' i j ∧ A' i j ≤ (thi i j : ℝ)) :
    (13 : ℝ) ≤ A'.det ∧ A'.det ≤ 24 := by
  have h := det_bounds_of_detWithinL box3_det_check
    (toIMat_mem_of_boxMatOK (by decide +kernel) hA)
  norm_num at h
  exact h

theorem h4_det_check :
    detWithinL 4 H4 (det_cert% 4 H4) (1 / 6048001) (1 / 6047999) = true := by
  decide +kernel

/-- **`det H₄`** (kernel-checked; exact value `1 / 6048000`). -/
theorem hilbert4_det_kernel :
    ((1 / 6048001 : ℚ) : ℝ) ≤ (RealFP.Examples.MatrixPD.hilbert 4).det ∧
      (RealFP.Examples.MatrixPD.hilbert 4).det ≤ ((1 / 6047999 : ℚ) : ℝ) := by
  rw [hilbert_eq]
  exact det_bounds_of_detWithinL h4_det_check (toIMat_mem_of_ratMatOK (by decide +kernel))

theorem h5_det_check :
    detWithinL 5 H5 (det_cert% 5 H5) (1 / 266717000000) (1 / 266716600000) = true := by
  decide +kernel

/-- **`det H₅`** (kernel-checked; exact value `1 / 266716800000`). -/
theorem hilbert5_det_kernel :
    ((1 / 266717000000 : ℚ) : ℝ) ≤ (RealFP.Examples.MatrixPD.hilbert 5).det ∧
      (RealFP.Examples.MatrixPD.hilbert 5).det ≤ ((1 / 266716600000 : ℚ) : ℝ) := by
  rw [hilbert_eq]
  exact det_bounds_of_detWithinL h5_det_check (toIMat_mem_of_ratMatOK (by decide +kernel))

/-! ### 3. Kernel symmetric eigenvalues -/

def a2 (i j : ℕ) : ℚ := if i = j then 2 else 1
def A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (a2 i j : ℝ)
def A2K : Array KI := ki_lit% (ofRatFn 2 a2)

def a2bnds : List EigBound :=
  [(0, (999999 / 1000000 : ℚ), (1000001 / 1000000 : ℚ)),
   (1, (2999999 / 1000000 : ℚ), (3000001 / 1000000 : ℚ))]

theorem a2_pd_check : eigIsPDL 2 A2K (eig_cert% 2 A2K) = true := by decide +kernel
theorem a2_eig_check : eigWithinL 2 A2K (eig_cert% 2 A2K) a2bnds = true := by decide +kernel
theorem a2_min_check : lamMinGeL 2 A2K (eig_cert% 2 A2K) (999999 / 1000000) = true := by decide +kernel
theorem a2_max_check : lamMaxLeL 2 A2K (eig_cert% 2 A2K) (3000001 / 1000000) = true := by decide +kernel

/-- **`!![2, 1; 1, 2]` is positive definite** (kernel-checked via `eigIsPDL`). -/
theorem sym2_posDef_kernel : A2.PosDef :=
  posDef_of_eigIsPDL a2_pd_check
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [A2, a2])
    (toIMat_mem_of_ratMatOK (by decide +kernel))

/-- **Eigenvalue enclosure of `!![2, 1; 1, 2]`** (kernel-checked): every eigenvalue lies in
    `[1 - 10⁻⁶, 1 + 10⁻⁶]` or `[3 - 10⁻⁶, 3 + 10⁻⁶]`. -/
theorem sym2_bounds_kernel {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A2) μ) :
    (((999999 / 1000000 : ℚ) : ℝ) ≤ μ ∧ μ ≤ ((1000001 / 1000000 : ℚ) : ℝ)) ∨
    (((2999999 / 1000000 : ℚ) : ℝ) ≤ μ ∧ μ ≤ ((3000001 / 1000000 : ℚ) : ℝ)) := by
  have hcov : ∀ i : Fin 2, ∃ lo hi : ℚ, ((i : ℕ), lo, hi) ∈ a2bnds := by
    intro i; fin_cases i
    · exact ⟨999999 / 1000000, 1000001 / 1000000, by simp [a2bnds]⟩
    · exact ⟨2999999 / 1000000, 3000001 / 1000000, by simp [a2bnds]⟩
  obtain ⟨b, hb, hlo, hhi⟩ :=
    ev_bounds_of_eigWithinL a2_eig_check (toIMat_mem_of_ratMatOK (by decide +kernel)) hμ hcov
  simp only [a2bnds, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · left; exact ⟨hlo, hhi⟩
  · right; exact ⟨hlo, hhi⟩

/-- `3×3` symmetric box: `[[4, 1, 0], [1, 3, 1], [0, 1, 2]]` with entries `± 10⁻³`. -/
def s3mid (i j : ℕ) : ℚ :=
  if i = j then [4, 3, 2].getD i 0 else if i + 1 = j ∨ j + 1 = i then 1 else 0
def s3lo (i j : ℕ) : ℚ := s3mid i j - 1 / 1000
def s3hi (i j : ℕ) : ℚ := s3mid i j + 1 / 1000
def S3K : Array KI := ki_lit% (ofBoxMatFn 3 s3lo s3hi)

theorem s3_min_check : lamMinGeL 3 S3K (eig_cert% 3 S3K) 1 = true := by decide +kernel
theorem s3_max_check : lamMaxLeL 3 S3K (eig_cert% 3 S3K) 5 = true := by decide +kernel

/-- **3×3 symmetric interval box eigenvalues** (kernel-checked): every matrix in `S3K` has
    all eigenvalues in `[1, 5]`. -/
theorem box3_eig_bounds_kernel {A' : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j : Fin 3, (s3lo i j : ℝ) ≤ A' i j ∧ A' i j ≤ (s3hi i j : ℝ))
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    (1 : ℝ) ≤ μ ∧ μ ≤ 5 := by
  have hm := toIMat_mem_of_boxMatOK (A := S3K) (by decide +kernel) hA
  have h1 := lamMin_ge_of_lamMinGeL s3_min_check hm hμ
  have h2 := lamMax_le_of_lamMaxLeL s3_max_check hm hμ
  norm_num at h1 h2
  exact ⟨h1, h2⟩

theorem h4_pd_check : eigIsPDL 4 H4 (eig_cert% 4 H4) = true := by decide +kernel

/-- **`H₄` is positive definite** (kernel-checked via `eigIsPDL`; `λ_min ≈ 9.67·10⁻⁵`). -/
theorem hilbert4_posDef_kernel : (RealFP.Examples.MatrixPD.hilbert 4).PosDef := by
  rw [hilbert_eq]
  have hsym : (Matrix.of fun i j : Fin 4 => ((hq i j : ℚ) : ℝ))ᵀ =
      Matrix.of fun i j : Fin 4 => ((hq i j : ℚ) : ℝ) := by
    ext i j; simp [hq, add_comm]
  exact posDef_of_eigIsPDL h4_pd_check hsym (toIMat_mem_of_ratMatOK (by decide +kernel))

end RealFP.Examples.KLinAlg
