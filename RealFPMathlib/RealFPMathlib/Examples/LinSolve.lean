/-
Verified linear systems (`docs/LINALG.md`). Each check is `native_decide` on
`Interval64.Lin.solveWithin` (the certificate `R ≈ A⁻¹`, `Xt`, `δ` is computed natively and
then checked with directed rounding); the real-number statements follow from
`RealFP.Lin.vec_bounds_of_solveWithin` / `inv_bounds_of_solveWithin` (standard axioms only).

* `hilbert8_solve` : the solution of `H₈ x = 1` is within `1/2` of the exact integer solution.
* `hilbert6_inv` : every entry of `H₆⁻¹` is within `1/100` of the exact integer inverse.
* `box3_solve` : bounds for every `A' x = b'` with `A'`, `b'` in an interval box.
* `rand100_det_ne_zero` : a pseudo-random `100 × 100` integer matrix is invertible.
* `hilbert6_det`, `rand50_det`, `box3_det_pos` : determinant enclosures (`detWithin`).
-/
import RealFPMathlib.LinSolve
import RealFPMathlib.LinDet
import RealFPMathlib.Examples.MatrixPD

open Interval64 Interval64.Lin RealFP.Lin RealFP.Mat Matrix

namespace RealFP.Examples.LinSolve

/-- The Hilbert matrix, entries `1 / (i + j + 1)`. -/
def hq (i j : ℕ) : ℚ := 1 / ((i : ℚ) + j + 1)

theorem hilbert_eq (n : ℕ) : RealFP.Examples.MatrixPD.hilbert n =
    Matrix.of fun i j : Fin n => ((hq i j : ℚ) : ℝ) := by
  ext i j; simp [RealFP.Examples.MatrixPD.hilbert, hq]

/-! ### `H₈ x = 1` -/

/-- Exact solution of `H₈ x = (1, …, 1)`. -/
def h8sol (i : ℕ) : ℚ := [-8, 504, -7560, 46200, -138600, 216216, -168168, 51480].getD i 0

def h8bnds : List Bound := (List.range 8).map fun i => (i, 0, h8sol i - 1 / 2, h8sol i + 1 / 2)

theorem h8_check : solveWithin (ratMat 8 hq) (ratRect 8 1 fun _ _ => 1) h8bnds = true := by
  native_decide

/-- **`H₈ x = 1`**: `H₈` (condition number ≈ 1.5·10¹⁰) is invertible and every solution
    is within `1/2` of `(-8, 504, -7560, 46200, -138600, 216216, -168168, 51480)`. -/
theorem hilbert8_solve {x : Fin 8 → ℝ}
    (hx : RealFP.Examples.MatrixPD.hilbert 8 *ᵥ x = fun _ => 1) (i : Fin 8) :
    |x i - h8sol i| ≤ 1 / 2 := by
  rw [hilbert_eq] at hx
  obtain ⟨-, hb⟩ := vec_bounds_of_solveWithin h8_check rfl (ratMat_mem 8 hq)
    (b := fun _ => 1) (fun i => by simpa using ratRect_vec_mem 8 (fun _ _ => 1) i) hx
  have := hb i (h8sol i - 1 / 2) (h8sol i + 1 / 2)
    (List.mem_map.2 ⟨i, List.mem_range.2 i.isLt, rfl⟩)
  push_cast at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-! ### `H₆⁻¹` -/

/-- Exact `H₆⁻¹` (integers). -/
def h6inv : List (List ℚ) :=
  [[36, -630, 3360, -7560, 7560, -2772],
   [-630, 14700, -88200, 211680, -220500, 83160],
   [3360, -88200, 564480, -1411200, 1512000, -582120],
   [-7560, 211680, -1411200, 3628800, -3969000, 1552320],
   [7560, -220500, 1512000, -3969000, 4410000, -1746360],
   [-2772, 83160, -582120, 1552320, -1746360, 698544]]

def h6e (i j : ℕ) : ℚ := (h6inv.getD i []).getD j 0

def h6bnds : List Bound :=
  (List.range 6).flatMap fun i => (List.range 6).map fun j =>
    (i, j, h6e i j - 1 / 100, h6e i j + 1 / 100)

theorem h6_check : solveWithin (ratMat 6 hq) (IRect.eye (ratMat 6 hq).n) h6bnds = true := by
  native_decide

/-- **`H₆⁻¹`**: every entry is within `1/100` of the exact integer inverse. -/
theorem hilbert6_inv (i j : Fin 6) :
    |(RealFP.Examples.MatrixPD.hilbert 6)⁻¹ i j - h6e i j| ≤ 1 / 100 := by
  rw [hilbert_eq]
  obtain ⟨-, hb⟩ := inv_bounds_of_solveWithin h6_check (ratMat_mem 6 hq)
  have := hb i j (h6e i j - 1 / 100) (h6e i j + 1 / 100)
    (List.mem_flatMap.2 ⟨i, List.mem_range.2 i.isLt,
      List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩⟩)
  have h' : ((h6e i j : ℚ) : ℝ) - 1 / 100 ≤ (Matrix.of fun i j : Fin 6 => ((hq i j : ℚ) : ℝ))⁻¹ i j ∧
      (Matrix.of fun i j : Fin 6 => ((hq i j : ℚ) : ℝ))⁻¹ i j ≤ ((h6e i j : ℚ) : ℝ) + 1 / 100 := by
    push_cast at this; exact this
  rw [abs_le]; constructor <;> linarith [h'.1, h'.2]

/-! ### An interval system -/

/-- `A = [[4, 1, 0], [1, 3, 1], [0, 1, 2]]` with diagonal entries `± 1/10`. -/
def tlo (i j : ℕ) : ℚ :=
  if i = j then [4, 3, 2].getD i 0 - 1 / 10 else if i + 1 = j ∨ j + 1 = i then 1 else 0
def thi (i j : ℕ) : ℚ :=
  if i = j then [4, 3, 2].getD i 0 + 1 / 10 else if i + 1 = j ∨ j + 1 = i then 1 else 0
/-- `b = (1, 2 ± 1/100, 3)`. -/
def blo (i _ : ℕ) : ℚ := if i = 1 then 2 - 1 / 100 else [1, 2, 3].getD i 0
def bhi (i _ : ℕ) : ℚ := if i = 1 then 2 + 1 / 100 else [1, 2, 3].getD i 0

def box3bnds : List Bound :=
  [(0, 0, 49 / 250, 31 / 125), (1, 0, 51 / 1000, 43 / 250), (2, 0, 1331 / 1000, 779 / 500)]

theorem box3_check : solveWithin (boxMat 3 tlo thi) (boxRect 3 1 blo bhi) box3bnds = true := by
  native_decide

/-- **Interval system**: for every `A'` with `A' i j ∈ [tlo i j, thi i j]` and every
    `b'` with `b' i ∈ [blo i, bhi i]`, `A'` is invertible and the solution of `A' x = b'` has
    `x₀ ∈ [0.196, 0.248]`, `x₁ ∈ [0.051, 0.172]`, `x₂ ∈ [1.331, 1.558]`. -/
theorem box3_solve {A' : Matrix (Fin 3) (Fin 3) ℝ} {b x : Fin 3 → ℝ}
    (hA : ∀ i j : Fin 3, (tlo i j : ℝ) ≤ A' i j ∧ A' i j ≤ thi i j)
    (hb : ∀ i : Fin 3, (blo i 0 : ℝ) ≤ b i ∧ b i ≤ bhi i 0) (hx : A' *ᵥ x = b) :
    A'.det ≠ 0 ∧ (49 / 250 : ℝ) ≤ x 0 ∧ x 0 ≤ 31 / 125 ∧ (51 / 1000 : ℝ) ≤ x 1 ∧
      x 1 ≤ 43 / 250 ∧ (1331 / 1000 : ℝ) ≤ x 2 ∧ x 2 ≤ 779 / 500 := by
  obtain ⟨hd, hbd⟩ := vec_bounds_of_solveWithin box3_check rfl (boxMat_mem hA)
    (boxRect_vec_mem hb) hx
  have h0 := hbd ⟨0, by decide⟩ (49 / 250) (31 / 125) (by simp [box3bnds])
  have h1 := hbd ⟨1, by decide⟩ (51 / 1000) (43 / 250) (by simp [box3bnds])
  have h2 := hbd ⟨2, by decide⟩ (1331 / 1000) (779 / 500) (by simp [box3bnds])
  push_cast at h0 h1 h2
  exact ⟨hd, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

/-! ### A random dense matrix -/

/-- Integer hash in `[-1000, 1000]`. -/
def hsh (k : ℕ) : ℤ :=
  let m := 4294967296
  let x := (k * 0x9E3779B1 + 0x7F4A7C15) % m
  let x := x ^^^ (x >>> 15)
  let x := (x * 0x2C1B3C6D) % m
  let x := x ^^^ (x >>> 12)
  let x := (x * 0x297A2D39) % m
  let x := x ^^^ (x >>> 15)
  ((x % 2001 : ℕ) : ℤ) - 1000

def rq (n : ℕ) (i j : ℕ) : ℚ := hsh (i * n + j)

theorem rand100_check : solveCheck (ratMat 100 (rq 100)) (ratRect 100 1 fun _ _ => 1) = true := by
  native_decide

/-- **A pseudo-random `100 × 100` integer matrix (entries in `[-1000, 1000]`) is invertible.** -/
theorem rand100_det_ne_zero :
    (Matrix.of fun i j : Fin 100 => ((rq 100 i j : ℚ) : ℝ)).det ≠ 0 :=
  det_ne_zero_of_solveCheck rand100_check (ratMat_mem 100 (rq 100)) (ratRect_mem 100 1 _)

/-! ### Determinants -/

/-- `det H₆ = 1 / 186313420339200000`, so this is a relative error of `10⁻⁶`. -/
theorem h6det_check : detWithin (ratMat 6 hq) (1 / 186313420339200000 * (1 - 1 / 10 ^ 6))
    (1 / 186313420339200000 * (1 + 1 / 10 ^ 6)) = true := by
  native_decide

/-- **`det H₆`** is within relative error `10⁻⁶` of `1 / 186313420339200000`. -/
theorem hilbert6_det :
    ((1 / 186313420339200000 * (1 - 1 / 10 ^ 6) : ℚ) : ℝ) ≤
        (RealFP.Examples.MatrixPD.hilbert 6).det ∧
      (RealFP.Examples.MatrixPD.hilbert 6).det ≤ ((1 / 186313420339200000 * (1 + 1 / 10 ^ 6) : ℚ) : ℝ) := by
  rw [hilbert_eq]
  exact det_bounds_of_detWithin h6det_check (ratMat_mem 6 hq)

theorem rand50det_check : detWithin (ratMat 50 (rq 50)) (40825 * 10 ^ 165) (40826 * 10 ^ 165) = true := by
  native_decide

/-- **The pseudo-random `50 × 50` integer matrix has `det ∈ [4.0825·10¹⁶⁹, 4.0826·10¹⁶⁹]`.** -/
theorem rand50_det :
    ((40825 * 10 ^ 165 : ℚ) : ℝ) ≤ (Matrix.of fun i j : Fin 50 => ((rq 50 i j : ℚ) : ℝ)).det ∧
      (Matrix.of fun i j : Fin 50 => ((rq 50 i j : ℚ) : ℝ)).det ≤ ((40826 * 10 ^ 165 : ℚ) : ℝ) :=
  det_bounds_of_detWithin rand50det_check (ratMat_mem 50 (rq 50))

theorem box3det_check : detWithin (boxMat 3 tlo thi) 13 24 = true := by
  native_decide

/-- **Every matrix in the interval box `box3` has determinant in `[13, 24]`** (the centre has
    determinant `18`). -/
theorem box3_det_pos {A' : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j : Fin 3, (tlo i j : ℝ) ≤ A' i j ∧ A' i j ≤ thi i j) :
    (13 : ℝ) ≤ A'.det ∧ A'.det ≤ 24 := by
  have := det_bounds_of_detWithin box3det_check (boxMat_mem hA)
  push_cast at this
  exact this

end RealFP.Examples.LinSolve
