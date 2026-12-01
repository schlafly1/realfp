/-
Verified least squares and minimum-norm solutions (`docs/LINALG.md`). Each check is
`native_decide` on `Interval64.Lin.lsqWithin` / `mnWithin` (an approximate solution and an
approximate inverse of the augmented matrix are computed natively, then verified with directed
rounding); the real-number statements follow from `RealFP.Lin.lsq_ratFit`, `mn_ratFit`,
`lsq_bounds_of_lsqWithin` (standard axioms only).

* `line_fit` : the least-squares line through `(0,0), (1,1), (2,1), (3,3)` is `y = -1/10 + 9/10 t`.
* `poly5_fit` : a degree-5 polynomial fit to 21 noisy samples (Vandermonde, condition ≈ 10⁵).
* `hilbert12x8_fit` : least squares for the `12 × 8` Hilbert-like matrix (condition ≈ 10¹⁰).
* `rand60x20_fit` : a pseudo-random `60 × 20` integer matrix, `b = A 1`.
* `line_box_fit` : the line fit for every data matrix and right-hand side within `1/1000`.
* `mn_small`, `mn_hilbert6x12` : minimum-norm solutions of underdetermined systems.
-/
import RealFPMathlib.LinLsq
import RealFPMathlib.Examples.LinSolve

open Interval64 Interval64.Lin RealFP.Lin RealFP.Lsq Matrix

namespace RealFP.Examples.LinLsq

/-! ### A line fit with exact rational answer -/

def lineA (i j : ℕ) : ℚ := (i : ℚ) ^ j
def lineY (i : ℕ) : ℚ := [0, 1, 1, 3].getD i 0
def lineSol (j : ℕ) : ℚ := [-1 / 10, 9 / 10].getD j 0

theorem line_check : lsqWithin (ratRect 4 2 lineA) (ratRect 4 1 fun i _ => lineY i)
    ((List.range 2).map fun j => (j, 0, lineSol j - 1 / 10 ^ 12, lineSol j + 1 / 10 ^ 12)) = true := by
  native_decide

/-- **Line fit.** The data matrix has full column rank and its least-squares solution is
    `(-1/10, 9/10)` to within `10⁻¹²`. -/
theorem line_fit :
    (∀ z : Fin 2 → ℝ, (Matrix.of fun (i : Fin 4) (j : Fin 2) => ((lineA i j : ℚ) : ℝ)) *ᵥ z = 0 →
        z = 0) ∧
    ∀ x : Fin 2 → ℝ, IsLSQ (Matrix.of fun (i : Fin 4) (j : Fin 2) => ((lineA i j : ℚ) : ℝ))
        (fun i => ((lineY i : ℚ) : ℝ)) x → ∀ j : Fin 2, |x j - (lineSol j : ℝ)| ≤ 1 / 10 ^ 12 := by
  obtain ⟨hr, -, hb⟩ := lsq_ratFit (ε := 1 / 10 ^ 12) line_check
  refine ⟨hr, fun x hx j => ?_⟩
  have := hb x hx j
  simpa using this

/-! ### A degree-5 fit to noisy data -/

/-- Integer hash in `[-1000, 1000]`. -/
def hsh := RealFP.Examples.LinSolve.hsh

def tt (i : ℕ) : ℚ := (i : ℚ) / 20
def polyA (i j : ℕ) : ℚ := tt i ^ j
/-- `1 + t - 2t² + t³` plus noise `hsh(i) / 10⁴`. -/
def polyY (i : ℕ) : ℚ := 1 + tt i - 2 * tt i ^ 2 + tt i ^ 3 + (hsh i : ℚ) / 10 ^ 4
/-- The exact least-squares coefficients, to 10 decimals. -/
def polySol (j : ℕ) : ℚ :=
  ([9380193067, 16730420855, -51823181401, 63860537862, -31738533016, 3999806717].getD j 0 : ℚ) /
    10 ^ 10

theorem poly_check : lsqWithin (ratRect 21 6 polyA) (ratRect 21 1 fun i _ => polyY i)
    ((List.range 6).map fun j => (j, 0, polySol j - 1 / 10 ^ 8, polySol j + 1 / 10 ^ 8)) = true := by
  native_decide

/-- **Polynomial fit.** Every least-squares solution of the `21 × 6` Vandermonde system is within
    `10⁻⁸` of the exact coefficients (`0.9380193067…`, `1.6730420855…`, …). -/
theorem poly5_fit :
    (∀ z : Fin 6 → ℝ, (Matrix.of fun (i : Fin 21) (j : Fin 6) => ((polyA i j : ℚ) : ℝ)) *ᵥ z = 0 →
        z = 0) ∧
    ∀ x : Fin 6 → ℝ, IsLSQ (Matrix.of fun (i : Fin 21) (j : Fin 6) => ((polyA i j : ℚ) : ℝ))
        (fun i => ((polyY i : ℚ) : ℝ)) x → ∀ j : Fin 6, |x j - (polySol j : ℝ)| ≤ 1 / 10 ^ 8 := by
  obtain ⟨hr, -, hb⟩ := lsq_ratFit (ε := 1 / 10 ^ 8) poly_check
  exact ⟨hr, fun x hx j => by simpa using hb x hx j⟩

/-! ### Hilbert-like -/

def hq (i j : ℕ) : ℚ := 1 / ((i : ℚ) + j + 1)
/-- `b = H 1`, so the exact solution is `(1, …, 1)`. -/
def hY (n : ℕ) (i : ℕ) : ℚ := (List.range n).foldl (fun s j => s + hq i j) 0

theorem hilb_check : lsqWithin (ratRect 12 8 hq) (ratRect 12 1 fun i _ => hY 8 i)
    ((List.range 8).map fun j => (j, 0, 1 - 1 / 10 ^ 4, 1 + 1 / 10 ^ 4)) = true := by
  native_decide

/-- **`12 × 8` Hilbert-like matrix** (condition number ≈ 10¹⁰): the least-squares solution
    of `H x = H 1` is `1` to within `10⁻⁴` in every coordinate. -/
theorem hilbert12x8_fit :
    (∀ z : Fin 8 → ℝ, (Matrix.of fun (i : Fin 12) (j : Fin 8) => ((hq i j : ℚ) : ℝ)) *ᵥ z = 0 →
        z = 0) ∧
    ∀ x : Fin 8 → ℝ, IsLSQ (Matrix.of fun (i : Fin 12) (j : Fin 8) => ((hq i j : ℚ) : ℝ))
        (fun i => ((hY 8 i : ℚ) : ℝ)) x → ∀ j : Fin 8, |x j - 1| ≤ 1 / 10 ^ 4 := by
  obtain ⟨hr, -, hb⟩ := lsq_ratFit (sol := fun _ => 1) (ε := 1 / 10 ^ 4) hilb_check
  exact ⟨hr, fun x hx j => by simpa using hb x hx j⟩

/-! ### A pseudo-random matrix -/

def rq (i j : ℕ) : ℚ := hsh (i * 20 + j)
def rY (i : ℕ) : ℚ := (List.range 20).foldl (fun s j => s + rq i j) 0

theorem rand_check : lsqWithin (ratRect 60 20 rq) (ratRect 60 1 fun i _ => rY i)
    ((List.range 20).map fun j => (j, 0, 1 - 1 / 10 ^ 10, 1 + 1 / 10 ^ 10)) = true := by
  native_decide

/-- **Random `60 × 20` integer matrix** (entries in `[-1000, 1000]`): full column rank, and the
    least-squares solution of `A x = A 1` is `1` to within `10⁻¹⁰`. -/
theorem rand60x20_fit :
    (∀ z : Fin 20 → ℝ, (Matrix.of fun (i : Fin 60) (j : Fin 20) => ((rq i j : ℚ) : ℝ)) *ᵥ z = 0 →
        z = 0) ∧
    ∀ x : Fin 20 → ℝ, IsLSQ (Matrix.of fun (i : Fin 60) (j : Fin 20) => ((rq i j : ℚ) : ℝ))
        (fun i => ((rY i : ℚ) : ℝ)) x → ∀ j : Fin 20, |x j - 1| ≤ 1 / 10 ^ 10 := by
  obtain ⟨hr, -, hb⟩ := lsq_ratFit (sol := fun _ => 1) (ε := 1 / 10 ^ 10) rand_check
  exact ⟨hr, fun x hx j => by simpa using hb x hx j⟩

/-! ### An interval box -/

def boxLo (i j : ℕ) : ℚ := lineA i j - 1 / 1000
def boxHi (i j : ℕ) : ℚ := lineA i j + 1 / 1000
def boxBLo (i _ : ℕ) : ℚ := lineY i - 1 / 1000
def boxBHi (i _ : ℕ) : ℚ := lineY i + 1 / 1000

def boxBnds : List Bound := [(0, 0, -21 / 200, -19 / 200), (1, 0, 897 / 1000, 903 / 1000)]

theorem box_check : lsqWithin (boxRect 4 2 boxLo boxHi) (boxRect 4 1 boxBLo boxBHi) boxBnds = true := by
  native_decide

/-- **Line fit for a box of data.** For every `A'` and `b'` within `1/1000` (entrywise) of the
    line-fit data, `A'` has full column rank and the least-squares solution `x` has
    `x₀ ∈ [-0.105, -0.095]`, `x₁ ∈ [0.897, 0.903]`. -/
theorem line_box_fit {A' : Matrix (Fin 4) (Fin 2) ℝ} {b' : Fin 4 → ℝ}
    (hA : ∀ (i : Fin 4) (j : Fin 2), (boxLo i j : ℝ) ≤ A' i j ∧ A' i j ≤ boxHi i j)
    (hb : ∀ i : Fin 4, (boxBLo i 0 : ℝ) ≤ b' i ∧ b' i ≤ boxBHi i 0) :
    (∀ z : Fin 2 → ℝ, A' *ᵥ z = 0 → z = 0) ∧
    ∀ x : Fin 2 → ℝ, IsLSQ A' b' x →
      (-21 / 200 : ℝ) ≤ x 0 ∧ x 0 ≤ -19 / 200 ∧ (897 / 1000 : ℝ) ≤ x 1 ∧ x 1 ≤ 903 / 1000 := by
  obtain ⟨hr, -, -, -, hbd⟩ := lsq_bounds_of_lsqWithin box_check (boxRect_mem hA)
    (boxRect_vec_mem hb)
  refine ⟨hr, fun x hx => ?_⟩
  have h0 := hbd x hx ⟨0, by decide⟩ (-21 / 200) (-19 / 200) (by simp [boxBnds])
  have h1 := hbd x hx ⟨1, by decide⟩ (897 / 1000) (903 / 1000) (by simp [boxBnds])
  push_cast at h0 h1
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

/-! ### Minimum norm -/

def mnA (i j : ℕ) : ℚ := if i = 0 then 1 else (j : ℚ) + 1
def mnY (i : ℕ) : ℚ := if i = 0 then 1 else 2
def mnSol (j : ℕ) : ℚ := [2 / 5, 3 / 10, 1 / 5, 1 / 10].getD j 0

theorem mn_small_check : mnWithin (ratRect 2 4 mnA) (ratRect 2 1 fun i _ => mnY i)
    ((List.range 4).map fun j => (j, 0, mnSol j - 1 / 10 ^ 12, mnSol j + 1 / 10 ^ 12)) = true := by
  native_decide

/-- **Minimum norm.** The system `x₁+x₂+x₃+x₄ = 1`, `x₁+2x₂+3x₃+4x₄ = 2` has full row rank and
    its minimum-norm solution is `(2/5, 3/10, 1/5, 1/10)` (to within `10⁻¹²`). -/
theorem mn_small :
    (∀ z : Fin 2 → ℝ, (Matrix.of fun (i : Fin 2) (j : Fin 4) => ((mnA i j : ℚ) : ℝ))ᵀ *ᵥ z = 0 →
        z = 0) ∧
    ∀ x : Fin 4 → ℝ, IsMinNorm (Matrix.of fun (i : Fin 2) (j : Fin 4) => ((mnA i j : ℚ) : ℝ))
        (fun i => ((mnY i : ℚ) : ℝ)) x → ∀ j : Fin 4, |x j - (mnSol j : ℝ)| ≤ 1 / 10 ^ 12 := by
  obtain ⟨hr, -, hb⟩ := mn_ratFit (ε := 1 / 10 ^ 12) mn_small_check
  exact ⟨hr, fun x hx j => by simpa using hb x hx j⟩

def mhY (i : ℕ) : ℚ := 1 / ((i : ℚ) + 1)
def mhSol (j : ℕ) : ℚ :=
  ([9999985141, 494142, -3486775, 7610503, -2413065, -4947053, -1992660, 1703046, 3655190,
    3157202, 377502, -4198137].getD j 0 : ℚ) / 10 ^ 10

theorem mn_hilb_check : mnWithin (ratRect 6 12 hq) (ratRect 6 1 fun i _ => mhY i)
    ((List.range 12).map fun j => (j, 0, mhSol j - 1 / 10 ^ 6, mhSol j + 1 / 10 ^ 6)) = true := by
  native_decide

/-- **Minimum-norm solution of a `6 × 12` Hilbert-like system** `H z = (1, 1/2, …, 1/6)`:
    unique, and within `10⁻⁶` of the exact rational answer in every coordinate. -/
theorem mn_hilbert6x12 :
    (∀ z : Fin 6 → ℝ, (Matrix.of fun (i : Fin 6) (j : Fin 12) => ((hq i j : ℚ) : ℝ))ᵀ *ᵥ z = 0 →
        z = 0) ∧
    ∀ x : Fin 12 → ℝ, IsMinNorm (Matrix.of fun (i : Fin 6) (j : Fin 12) => ((hq i j : ℚ) : ℝ))
        (fun i => ((mhY i : ℚ) : ℝ)) x → ∀ j : Fin 12, |x j - (mhSol j : ℝ)| ≤ 1 / 10 ^ 6 := by
  obtain ⟨hr, -, hb⟩ := mn_ratFit (ε := 1 / 10 ^ 6) mn_hilb_check
  exact ⟨hr, fun x hx j => by simpa using hb x hx j⟩

/-! ### Rank and the pseudo-inverse norm -/

theorem hilb12x8_rank_check : fullColRankCheck (ratRect 12 8 hq) = true := by native_decide

/-- The `12 × 8` Hilbert-like matrix has full column rank (condition ≈ 10¹⁰). -/
theorem hilbert12x8_full_col_rank :
    ∀ z : Fin 8 → ℝ, (Matrix.of fun (i : Fin 12) (j : Fin 8) => ((hq i j : ℚ) : ℝ)) *ᵥ z = 0 →
      z = 0 :=
  fullColRank_of_check hilb12x8_rank_check (ratRect_mem 12 8 hq)

theorem hilb8x12_rank_check : fullRowRankCheck (ratRect 8 12 hq) = true := by native_decide

/-- The `8 × 12` Hilbert-like matrix has full row rank. -/
theorem hilbert8x12_full_row_rank :
    ∀ y : Fin 8 → ℝ, (Matrix.of fun (i : Fin 8) (j : Fin 12) => ((hq i j : ℚ) : ℝ))ᵀ *ᵥ y = 0 →
      y = 0 :=
  fullRowRank_of_check hilb8x12_rank_check (ratRect_mem 8 12 hq)

theorem poly_sigmin_check : sigMinGt (ratRect 21 6 polyA) (1 / 1000) = true := by native_decide

/-- **`σ_min ≥ 10⁻³` for the `21 × 6` Vandermonde matrix**, hence `‖A⁺‖₂ ≤ 10³`: every
    least-squares solution `x` of `A x ≈ b'` (any `b'`) has `‖x‖² ≤ 10⁶ ‖b'‖²`. -/
theorem poly5_pinv_norm {b' : Fin 21 → ℝ} {x : Fin 6 → ℝ}
    (hx : IsLSQ (Matrix.of fun (i : Fin 21) (j : Fin 6) => ((polyA i j : ℚ) : ℝ)) b' x) :
    (x ⬝ᵥ x) ≤ 10 ^ 6 * (b' ⬝ᵥ b') := by
  have h : (1 / 1000 : ℝ) ^ 2 * (x ⬝ᵥ x) ≤ b' ⬝ᵥ b' := by
    have := lsq_norm_bound (s := 1 / 1000) poly_sigmin_check (ratRect_mem 21 6 polyA) hx
    push_cast at this
    exact this
  norm_num at h
  linarith

end RealFP.Examples.LinLsq
