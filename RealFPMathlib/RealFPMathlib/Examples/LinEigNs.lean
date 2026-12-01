/-
Verified eigenvalue enclosures for general (nonsymmetric) real matrices, complex eigenvalues
included (`docs/LINALG.md`). Each check is `native_decide` on `Interval64.Lin.schurCheck` /
`hurwitzCheck` / `rhoLe` / `reLe`; the statements about complex eigenvalues follow from
`RealFP.Lin` (standard axioms only).

* `rot_schur` : every eigenvalue of `[[0, -9/10], [9/10, 0]]` (the eigenvalues are `±0.9 i`) has
  `|λ| < 1`; `rot_rho` : `|λ| ≤ 0.9 + 10⁻⁹`.
* `comp_hurwitz` : the companion matrix of `x³ + 6x² + 11x + 6` is Hurwitz (`Re λ < 0`), and
  `comp_box_hurwitz` : so is every real matrix within `10⁻⁶` entrywise of it.
* `cplx_reLe` : every eigenvalue of `[[1, -2], [2, 1]]` (`1 ± 2i`) has `Re λ ≤ 1 + 10⁻⁹` and
  `|λ| ≤ 2.237`; the Hurwitz check on it correctly fails.
* `m5_schur` : a 5 × 5 nonsymmetric matrix has spectral radius below 1.
-/
import RealFPMathlib.LinEigNs

open Interval64 Interval64.Lin RealFP.Lin RealFP.Mat Matrix

namespace RealFP.Examples.LinEigNs

/-! ### Rotation scaled by 0.9: eigenvalues `± 0.9 i` -/

def rq (i j : ℕ) : ℚ := if i = 0 ∧ j = 1 then -9 / 10 else if i = 1 ∧ j = 0 then 9 / 10 else 0

def R2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (rq i j : ℝ)

theorem rot_schur_check : schurCheck (ratMat 2 rq) = true := by native_decide

theorem rot_rho_check : rhoLe (ratMat 2 rq) (9 / 10 + 1 / 10 ^ 9) = true := by native_decide

/-- Every complex eigenvalue of `[[0, -9/10], [9/10, 0]]` has modulus below 1. -/
theorem rot_schur {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (R2.map Complex.ofReal)) μ) :
    ‖μ‖ < 1 :=
  schur_sound rot_schur_check (ratMat_mem 2 rq) hμ

/-- Every complex eigenvalue has modulus at most `0.9 + 10⁻⁹` (the true spectral radius is `0.9`). -/
theorem rot_rho {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (R2.map Complex.ofReal)) μ) :
    ‖μ‖ ≤ ((9 / 10 + 1 / 10 ^ 9 : ℚ) : ℝ) :=
  rhoLe_sound rot_rho_check (ratMat_mem 2 rq) hμ

/-- The matrix has no real eigenvalue... of modulus 1 or more, and the Hurwitz check (which needs
    `Re λ < 0`) correctly fails: the eigenvalues are purely imaginary. -/
theorem rot_not_hurwitz : hurwitzCheck (ratMat 2 rq) = false := by native_decide

/-! ### Companion matrix of `x³ + 6x² + 11x + 6 = (x + 1)(x + 2)(x + 3)` -/

def cq (i j : ℕ) : ℚ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 1
  else if i = 2 then (if j = 0 then -6 else if j = 1 then -11 else -6) else 0

def C3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (cq i j : ℝ)

theorem comp_hurwitz_check : hurwitzCheck (ratMat 3 cq) = true := by native_decide

/-- Every complex eigenvalue of the companion matrix has negative real part. -/
theorem comp_hurwitz {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (C3.map Complex.ofReal)) μ) :
    μ.re < 0 :=
  hurwitz_sound comp_hurwitz_check (ratMat_mem 3 cq) hμ

def cLo (i j : ℕ) : ℚ := cq i j - 1 / 10 ^ 6
def cHi (i j : ℕ) : ℚ := cq i j + 1 / 10 ^ 6

theorem comp_box_hurwitz_check : hurwitzCheck (boxMat 3 cLo cHi) = true := by native_decide

/-- Every real matrix within `10⁻⁶` (entrywise) of the companion matrix is Hurwitz. -/
theorem comp_box_hurwitz {A' : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j : Fin 3, ((cLo i j : ℚ) : ℝ) ≤ A' i j ∧ A' i j ≤ ((cHi i j : ℚ) : ℝ))
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    μ.re < 0 :=
  hurwitz_sound comp_box_hurwitz_check (A' := A')
    (fun i j => by
      have := boxMat_mem (n := 3) (lo := cLo) (hi := cHi) (A' := A') hA
      exact this i j) hμ

/-! ### `[[1, -2], [2, 1]]`: eigenvalues `1 ± 2i` -/

def pq (i j : ℕ) : ℚ := if i = j then 1 else if i = 0 then -2 else 2

def P2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (pq i j : ℝ)

theorem cplx_re_check : reLe (ratMat 2 pq) (1 + 1 / 10 ^ 9) = true := by native_decide
theorem cplx_rho_check : rhoLe (ratMat 2 pq) (2237 / 1000) = true := by native_decide
theorem cplx_not_hurwitz : hurwitzCheck (ratMat 2 pq) = false := by native_decide
theorem cplx_rho_tight : rhoLe (ratMat 2 pq) (2236 / 1000) = false := by native_decide

/-- Every complex eigenvalue of `[[1, -2], [2, 1]]` has `Re λ ≤ 1 + 10⁻⁹` and `|λ| ≤ 2.237`
    (they are `1 ± 2i`, of modulus `√5 ≈ 2.2360680`). -/
theorem cplx_reLe {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (P2.map Complex.ofReal)) μ) :
    μ.re ≤ ((1 + 1 / 10 ^ 9 : ℚ) : ℝ) ∧ ‖μ‖ ≤ ((2237 / 1000 : ℚ) : ℝ) :=
  ⟨reLe_sound cplx_re_check (ratMat_mem 2 pq) hμ, rhoLe_sound cplx_rho_check (ratMat_mem 2 pq) hμ⟩

/-! ### A 5 × 5 nonsymmetric matrix -/

def mq (i j : ℕ) : ℚ := (((i * 7 + j * 3) % 11 : ℕ) - 5 : ℚ) / 10

def M5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => (mq i j : ℝ)

theorem m5_schur_check : schurCheck (ratMat 5 mq) = true := by native_decide

/-- Every complex eigenvalue of the 5 × 5 matrix `((7 i + 3 j) mod 11 - 5) / 10` has modulus
    below 1. -/
theorem m5_schur {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (M5.map Complex.ofReal)) μ) :
    ‖μ‖ < 1 :=
  schur_sound m5_schur_check (ratMat_mem 5 mq) hμ

end RealFP.Examples.LinEigNs
