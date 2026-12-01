/-
Verified eigenvalue counting, tight bounds and eigenvector enclosures (`docs/LINALG.md`).
Each check is `native_decide` on `Interval64.Lin.eigCountIn` / `eigSeparated` /
`eigVecCheck`; the real-number statements follow from `RealFP.Lin` (standard axioms only).

* `c3_cluster` : `!![2,1,0; 1,2,0; 0,0,3]` has exactly one eigenvalue in `(0, 2)` and exactly
  two (a double eigenvalue `3`) in `(2, 4)`, even in `(299/100, 301/100)`.
* `sym2_tight` : `!![2, 1; 1, 2]` has exactly one eigenvalue in `(1 - 10⁻¹², 1 + 10⁻¹²)`.
* `sym2_evec` : the eigenvalue of `!![2, 1; 1, 2]` in `(2, 4)` has an eigenvector within
  `10⁻¹⁵` (Euclidean norm) of the float vector `(0.7071067811865476, 0.7071067811865476)`.
* `box2_isolated` : every symmetric real matrix in a 10⁻⁶-box around `!![2, 1; 1, 2]` has
  exactly one eigenvalue in `(1 - 10⁻⁵, 1 + 10⁻⁵)` and one in `(3 - 10⁻⁵, 3 + 10⁻⁵)`.
* `hilbert12_separated` : all 12 eigenvalues of the 12 × 12 Hilbert matrix are simple
  (one in each interval between consecutive separation points).
-/
import RealFPMathlib.LinCount
import RealFPMathlib.Examples.LinEig

open Interval64 Interval64.Lin RealFP.Lin RealFP.Mat Matrix Finset

namespace RealFP.Examples.LinCount

open RealFP.Examples.LinEig (a2 A2 A2_symm boxLo boxHi hq)

/-! ### A double eigenvalue -/

def c3q (i j : ℕ) : ℚ :=
  if i = j then (if i < 2 then 2 else 3) else if i + j = 1 then 1 else 0

def C3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (c3q i j : ℝ)

theorem C3_symm : C3ᵀ = C3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [C3, c3q]

theorem c3_low_check : eigCountIn (ratMat 3 c3q) 0 2 1 = true := by native_decide
theorem c3_high_check : eigCountIn (ratMat 3 c3q) 2 4 2 = true := by native_decide
theorem c3_tight_check : eigCountIn (ratMat 3 c3q) (299 / 100) (301 / 100) 2 = true := by
  native_decide

/-- One eigenvalue in `(0, 2)`, two (with multiplicity) in `(2, 4)` and in `(2.99, 3.01)`. -/
theorem c3_cluster :
    (univ.filter fun i => ((0 : ℚ) : ℝ) < (isHermitian_of_symm C3_symm).eigenvalues i ∧
        (isHermitian_of_symm C3_symm).eigenvalues i < ((2 : ℚ) : ℝ)).card = 1 ∧
    (univ.filter fun i => ((2 : ℚ) : ℝ) < (isHermitian_of_symm C3_symm).eigenvalues i ∧
        (isHermitian_of_symm C3_symm).eigenvalues i < ((4 : ℚ) : ℝ)).card = 2 ∧
    (univ.filter fun i => ((299 / 100 : ℚ) : ℝ) < (isHermitian_of_symm C3_symm).eigenvalues i ∧
        (isHermitian_of_symm C3_symm).eigenvalues i < ((301 / 100 : ℚ) : ℝ)).card = 2 :=
  ⟨eigCountIn_sound c3_low_check C3_symm (ratMat_mem 3 c3q),
   eigCountIn_sound c3_high_check C3_symm (ratMat_mem 3 c3q),
   eigCountIn_sound c3_tight_check C3_symm (ratMat_mem 3 c3q)⟩

/-! ### Tight bound and eigenvector for `!![2, 1; 1, 2]` -/

theorem sym2_tight_check :
    eigCountIn (ratMat 2 a2) (1 - 1 / 10 ^ 12) (1 + 1 / 10 ^ 12) 1 = true := by native_decide

/-- Exactly one eigenvalue in `(1 - 10⁻¹², 1 + 10⁻¹²)`. -/
theorem sym2_tight :
    (univ.filter fun i => (((1 - 1 / 10 ^ 12 : ℚ)) : ℝ) < (isHermitian_of_symm A2_symm).eigenvalues i ∧
        (isHermitian_of_symm A2_symm).eigenvalues i < ((1 + 1 / 10 ^ 12 : ℚ) : ℝ)).card = 1 :=
  eigCountIn_sound sym2_tight_check A2_symm (ratMat_mem 2 a2)

def x2 : FloatArray := ⟨#[0.7071067811865476, 0.7071067811865476]⟩

theorem sym2_evec_check :
    eigVecCheck (ratMat 2 a2) (eigX (ratMat 2 a2)) 1 2 3 4 x2 (1 / 10 ^ 15) = true := by
  native_decide

/-- The eigenvalue in `(2, 4)` is simple, is the larger one, and has an eigenvector within
    `10⁻¹⁵` of `x2`. -/
theorem sym2_evec : ∃ i0 : Fin 2,
    (univ.filter fun i => ((2 : ℚ) : ℝ) < (isHermitian_of_symm A2_symm).eigenvalues i ∧
        (isHermitian_of_symm A2_symm).eigenvalues i < ((4 : ℚ) : ℝ)) = {i0} ∧
    (univ.filter fun i => (isHermitian_of_symm A2_symm).eigenvalues i < ((2 : ℚ) : ℝ)).card = 1 ∧
    ∃ v : Fin 2 → ℝ, A2 *ᵥ v = (isHermitian_of_symm A2_symm).eigenvalues i0 • v ∧
      (rvec 2 x2 - v) ⬝ᵥ (rvec 2 x2 - v) ≤ ((1 / 10 ^ 15 : ℚ) : ℝ) ^ 2 :=
  eigVecCheck_sound sym2_evec_check A2_symm (ratMat_mem 2 a2)

/-! ### Interval box -/

theorem box_lo_check :
    eigCountIn (boxMat 2 boxLo boxHi) (1 - 1 / 10 ^ 5) (1 + 1 / 10 ^ 5) 1 = true := by
  native_decide

theorem box_hi_check :
    eigCountIn (boxMat 2 boxLo boxHi) (3 - 1 / 10 ^ 5) (3 + 1 / 10 ^ 5) 1 = true := by
  native_decide

/-- Every symmetric real matrix in the 10⁻⁶-box around `!![2, 1; 1, 2]` has exactly one eigenvalue
    near `1` and exactly one near `3`. -/
theorem box2_isolated {A' : Matrix (Fin 2) (Fin 2) ℝ} (hsym : A'ᵀ = A')
    (hA : (boxMat 2 boxLo boxHi).Mem A') :
    (univ.filter fun i => ((1 - 1 / 10 ^ 5 : ℚ) : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < ((1 + 1 / 10 ^ 5 : ℚ) : ℝ)).card = 1 ∧
    (univ.filter fun i => ((3 - 1 / 10 ^ 5 : ℚ) : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < ((3 + 1 / 10 ^ 5 : ℚ) : ℝ)).card = 1 :=
  ⟨eigCountIn_sound box_lo_check hsym hA, eigCountIn_sound box_hi_check hsym hA⟩

/-! ### Hilbert 12: simple spectrum -/

/-- The `n × n` Hilbert matrix with rational entries `1 / (i + j + 1)`. -/
def Hq (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ((hq i j : ℚ) : ℝ)

theorem Hq_symm (n : ℕ) : (Hq n)ᵀ = Hq n := by
  ext i j
  simp only [Hq, Matrix.transpose_apply, Matrix.of_apply, hq]
  rw [add_comm (j : ℚ) (i : ℚ)]

theorem h12_sep_check : eigSeparated (ratMat 12 hq) = true := by native_decide

/-- Each interval between consecutive separation points contains exactly one eigenvalue of `H₁₂`. -/
theorem hilbert12_separated (k : ℕ) (hk : k < 12) :
    ∃ h1 : k < (eigSepPoints (ratMat 12 hq)).length,
      ∃ h2 : k + 1 < (eigSepPoints (ratMat 12 hq)).length,
      (univ.filter fun i =>
        ((eigSepPoints (ratMat 12 hq))[k] : ℝ) <
          (isHermitian_of_symm (Hq_symm 12)).eigenvalues i ∧
        (isHermitian_of_symm (Hq_symm 12)).eigenvalues i <
          ((eigSepPoints (ratMat 12 hq))[k+1] : ℝ)).card = 1 :=
  eigSeparated_sound h12_sep_check (Hq_symm 12) (ratMat_mem 12 hq) k hk

end RealFP.Examples.LinCount
