/-
LP weak duality over `ℝ` in Mathlib's matrix language (`docs/LP.md`), and the bridge from the
exact list check (`RealFP.LP.check`) to concrete matrix statements.

For `A : Matrix m n ℝ`, `x : n → ℝ` (`A *ᵥ x ≤ b` is componentwise):
* `le_of_dual`: `0 ≤ y`, `Aᵀ *ᵥ y = c`, `b ⬝ᵥ y ≤ v` ⇒ `A *ᵥ x ≤ b → c ⬝ᵥ x ≤ v`;
* `lt_of_dual`: the same with `b ⬝ᵥ y < v` and `<`;
* `le_of_dual_nonneg`: `x ≥ 0` and `c ≤ Aᵀ *ᵥ y`;
* `le_of_dual_eq`: equality constraints `A *ᵥ x = b`, `y` free;
* `not_feasible_of_farkas`: `0 ≤ y`, `Aᵀ *ᵥ y = 0`, `b ⬝ᵥ y < 0` ⇒ no `x` with `A *ᵥ x ≤ b`;
* `isGreatest_of_dual`: a dual `y` and a primal `x₀` with equal values prove the optimum.

Concrete data: `matOf A`, `vecOf b` turn rational lists into real matrices and vectors, and
`le_of_checkM` / `lt_of_checkM` / `infeasible_of_checkM` turn a `decide +kernel` check into the
matrix statement.
-/
import RealFPMathlib.LP.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Matrix

namespace RealFP.LP

variable {m n : Type*} [Fintype m] [Fintype n]

theorem dot_le_dot_of_nonneg {u v w : m → ℝ} (hu : 0 ≤ u) (h : v ≤ w) : u ⬝ᵥ v ≤ u ⬝ᵥ w :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hu i)

/-- `c ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x)` when `Aᵀ *ᵥ y = c`. -/
theorem dot_eq_of_dual {A : Matrix m n ℝ} {y : m → ℝ} {c : n → ℝ} (hA : Aᵀ *ᵥ y = c)
    (x : n → ℝ) : c ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := by
  rw [← hA, mulVec_transpose, dotProduct_mulVec]

/-- **Weak duality**: `y ≥ 0`, `Aᵀy = c`, `bᵀy ≤ v` bound `cᵀx` on `{x | Ax ≤ b}`. -/
theorem le_of_dual {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {y : m → ℝ} {v : ℝ}
    (hy : 0 ≤ y) (hA : Aᵀ *ᵥ y = c) (hb : b ⬝ᵥ y ≤ v) {x : n → ℝ} (hx : A *ᵥ x ≤ b) :
    c ⬝ᵥ x ≤ v := by
  rw [dot_eq_of_dual hA]
  calc y ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ b := dot_le_dot_of_nonneg hy hx
    _ = b ⬝ᵥ y := dotProduct_comm _ _
    _ ≤ v := hb

/-- Strict weak duality: `bᵀy < v` gives `cᵀx < v`. -/
theorem lt_of_dual {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {y : m → ℝ} {v : ℝ}
    (hy : 0 ≤ y) (hA : Aᵀ *ᵥ y = c) (hb : b ⬝ᵥ y < v) {x : n → ℝ} (hx : A *ᵥ x ≤ b) :
    c ⬝ᵥ x < v :=
  lt_of_le_of_lt (le_of_dual hy hA le_rfl hx) hb

/-- Weak duality for `x ≥ 0`: `y ≥ 0`, `c ≤ Aᵀy`, `bᵀy ≤ v`. -/
theorem le_of_dual_nonneg {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {y : m → ℝ} {v : ℝ}
    (hy : 0 ≤ y) (hA : c ≤ Aᵀ *ᵥ y) (hb : b ⬝ᵥ y ≤ v) {x : n → ℝ} (hx0 : 0 ≤ x)
    (hx : A *ᵥ x ≤ b) : c ⬝ᵥ x ≤ v := by
  calc c ⬝ᵥ x = x ⬝ᵥ c := dotProduct_comm _ _
    _ ≤ x ⬝ᵥ (Aᵀ *ᵥ y) := dot_le_dot_of_nonneg hx0 hA
    _ = (Aᵀ *ᵥ y) ⬝ᵥ x := dotProduct_comm _ _
    _ ≤ v := le_of_dual hy rfl hb hx

/-- Weak duality for equality constraints (`y` of any sign). -/
theorem le_of_dual_eq {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {y : m → ℝ} {v : ℝ}
    (hA : Aᵀ *ᵥ y = c) (hb : b ⬝ᵥ y ≤ v) {x : n → ℝ} (hx : A *ᵥ x = b) : c ⬝ᵥ x ≤ v := by
  rw [dot_eq_of_dual hA, hx, dotProduct_comm]; exact hb

/-- **Farkas**: `y ≥ 0`, `Aᵀy = 0`, `bᵀy < 0` ⇒ `Ax ≤ b` has no solution. -/
theorem not_feasible_of_farkas {A : Matrix m n ℝ} {b : m → ℝ} {y : m → ℝ}
    (hy : 0 ≤ y) (hA : Aᵀ *ᵥ y = 0) (hb : b ⬝ᵥ y < 0) : ¬ ∃ x, A *ᵥ x ≤ b := by
  rintro ⟨x, hx⟩
  have := lt_of_dual hy hA hb hx
  simp at this

/-- **Optimality**: a dual bound attained by a feasible point is the maximum. -/
theorem isGreatest_of_dual {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {y : m → ℝ} {v : ℝ}
    (hy : 0 ≤ y) (hA : Aᵀ *ᵥ y = c) (hb : b ⬝ᵥ y ≤ v) {x₀ : n → ℝ} (hx₀ : A *ᵥ x₀ ≤ b)
    (hv : c ⬝ᵥ x₀ = v) : IsGreatest {t | ∃ x, A *ᵥ x ≤ b ∧ c ⬝ᵥ x = t} v :=
  ⟨⟨x₀, hx₀, hv⟩, by rintro t ⟨x, hx, rfl⟩; exact le_of_dual hy hA hb hx⟩

/-! ### Concrete rational data -/

/-- The `m × n` real matrix with entries from a list of rational rows (`0` outside). -/
noncomputable def matOf (m n : ℕ) (A : List (List ℚ)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => ((A.getD i []).getD j 0 : ℝ)

/-- The real vector of length `n` with entries from a rational list (`0` outside). -/
noncomputable def vecOf (n : ℕ) (b : List ℚ) : Fin n → ℝ := fun j => (b.getD j 0 : ℝ)

/-- The rows `Aᵢ · x ≤ bᵢ`, `i < m`, for the list check. -/
def rowsOf (m : ℕ) (A : List (List ℚ)) (b : List ℚ) : List Row :=
  (List.range m).map fun i => ⟨A.getD i [], b.getD i 0, .le⟩

/-- A vector `x : Fin n → ℝ` as a point `ℕ → ℝ` (`0` past `n`). -/
noncomputable def extend {n : ℕ} (x : Fin n → ℝ) : ℕ → ℝ :=
  fun j => if h : j < n then x ⟨j, h⟩ else 0

theorem veval_eq_sum_range : ∀ (a : List ℚ) (y : ℕ → ℝ) (N : ℕ), a.length ≤ N →
    veval a y = ∑ j ∈ Finset.range N, ((a.getD j 0 : ℚ) : ℝ) * y j
  | [], y, N, _ => by simp
  | p :: a, y, N, h => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Finset.sum_range_succ', veval_cons,
      veval_eq_sum_range a (fun i => y (i + 1)) N (by simp at h; omega)]
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

theorem veval_extend {n : ℕ} (a : List ℚ) (x : Fin n → ℝ) :
    veval a (extend x) = ∑ j : Fin n, ((a.getD j 0 : ℚ) : ℝ) * x j := by
  rw [veval_eq_sum_range a _ (n + a.length) (by omega), Finset.sum_range_add,
    ← Fin.sum_univ_eq_sum_range]
  have : ∑ k ∈ Finset.range a.length, ((a.getD (n + k) 0 : ℚ) : ℝ) * extend x (n + k) = 0 :=
    Finset.sum_eq_zero fun k _ => by simp [extend]
  rw [this, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [extend, j.isLt]

theorem mulVec_matOf {m n : ℕ} (A : List (List ℚ)) (x : Fin n → ℝ) (i : Fin m) :
    (matOf m n A *ᵥ x) i = veval (A.getD i []) (extend x) := by
  rw [veval_extend]; rfl

theorem dot_vecOf {n : ℕ} (c : List ℚ) (x : Fin n → ℝ) :
    vecOf n c ⬝ᵥ x = veval c (extend x) := by
  rw [veval_extend]; rfl

theorem rowsOf_holds {m n : ℕ} {A : List (List ℚ)} {b : List ℚ} {x : Fin n → ℝ}
    (hx : matOf m n A *ᵥ x ≤ vecOf m b) : ∀ r ∈ rowsOf m A b, r.holds (extend x) := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  have := hx ⟨i, List.mem_range.1 hi⟩
  rw [mulVec_matOf] at this
  exact this

/-- A checked certificate proves `A x ≤ b → c ⬝ᵥ x ≤ v` for concrete rational `A, b, c`. -/
theorem le_of_checkM {m n : ℕ} {A : List (List ℚ)} {b c : List ℚ} {v : ℚ} {ys : List ℚ}
    (h : check (rowsOf m A b) ⟨c, v, .le⟩ ys = true) (x : Fin n → ℝ)
    (hx : matOf m n A *ᵥ x ≤ vecOf m b) : vecOf n c ⬝ᵥ x ≤ v := by
  have := check_sound h (extend x) (rowsOf_holds hx)
  rw [dot_vecOf]; exact this

/-- Strict version of `le_of_checkM`. -/
theorem lt_of_checkM {m n : ℕ} {A : List (List ℚ)} {b c : List ℚ} {v : ℚ} {ys : List ℚ}
    (h : check (rowsOf m A b) ⟨c, v, .lt⟩ ys = true) (x : Fin n → ℝ)
    (hx : matOf m n A *ᵥ x ≤ vecOf m b) : vecOf n c ⬝ᵥ x < v := by
  have := check_sound h (extend x) (rowsOf_holds hx)
  rw [dot_vecOf]; exact this

/-- A checked Farkas certificate (goal `0 < 0`) proves `A x ≤ b` infeasible. -/
theorem infeasible_of_checkM {m n : ℕ} {A : List (List ℚ)} {b : List ℚ} {ys : List ℚ}
    (h : check (rowsOf m A b) ⟨[], 0, .lt⟩ ys = true) :
    ¬ ∃ x : Fin n → ℝ, matOf m n A *ᵥ x ≤ vecOf m b := by
  rintro ⟨x, hx⟩
  have := check_sound h (extend x) (rowsOf_holds hx)
  simp [Row.holds] at this

/-- The rows `-x_j ≤ 0`, `j < n`. -/
def nonnegRows (n : ℕ) : List Row :=
  (List.range n).map fun j => ⟨addAt j (-1) [], 0, .le⟩

theorem nonnegRows_holds {n : ℕ} {x : Fin n → ℝ} (hx : 0 ≤ x) :
    ∀ r ∈ nonnegRows n, r.holds (extend x) := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
  have hj' := List.mem_range.1 hj
  show veval (addAt j (-1) []) (extend x) ≤ ((0 : ℚ) : ℝ)
  rw [veval_addAt]
  simp only [extend, hj', dite_true, Rat.cast_neg, Rat.cast_one, Rat.cast_zero, neg_one_mul,
    veval_nil, add_zero, neg_nonpos]
  exact hx _

/-- `le_of_checkM` for `x ≥ 0` (the rows `-x_j ≤ 0` follow `A x ≤ b`; their multipliers give
    `Aᵀy ≥ c`). -/
theorem le_of_checkM_nonneg {m n : ℕ} {A : List (List ℚ)} {b c : List ℚ} {v : ℚ} {ys : List ℚ}
    (h : check (rowsOf m A b ++ nonnegRows n) ⟨c, v, .le⟩ ys = true) (x : Fin n → ℝ)
    (hx0 : 0 ≤ x) (hx : matOf m n A *ᵥ x ≤ vecOf m b) : vecOf n c ⬝ᵥ x ≤ v := by
  have := check_sound h (extend x) fun r hr => by
    rcases List.mem_append.1 hr with hr | hr
    · exact rowsOf_holds hx r hr
    · exact nonnegRows_holds hx0 r hr
  rw [dot_vecOf]; exact this

end RealFP.LP
