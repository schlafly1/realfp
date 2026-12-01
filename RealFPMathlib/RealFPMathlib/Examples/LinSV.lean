/-
Verified singular-value bounds, 2-norms and condition numbers (`docs/LINALG.md`).
Each check is `native_decide` on `Interval64.Lin.svMaxLt` / `svMinGt` / `cond2Le`; the
real-number statements follow from `RealFP.Lin` (standard axioms only).

* `b2_norm` : `B = !![2, 1; 0, 2]` (not symmetric) has `‖B v‖₂ ≤ 2.57 ‖v‖₂` and
  `‖B v‖₂ ≥ 1.56 ‖v‖₂` (`σ = (√17 ± 1)/2 ≈ 2.5616, 1.5616`).
* `b2_cond` : `cond₂(B) ≤ 1.65`, as `‖B x‖ ‖y‖ ≤ 1.65 ‖x‖ ‖B y‖`.
* `hilbert6_smin` : `σ_min(H₆) > 10⁻⁷` (`σ_min = λ_min ≈ 1.08 · 10⁻⁷`), so `H₆` is invertible.
* `box2_cond` : every real matrix (symmetric or not) in the 10⁻⁶-box around `!![2, 1; 1, 2]` has
  `σ_min > 0.99`, `σ_max < 3.01` and `cond₂ ≤ 3.05`.
-/
import RealFPMathlib.LinSV
import RealFPMathlib.Examples.LinEig

open Interval64 Interval64.Lin RealFP.Lin RealFP.Mat Matrix

namespace RealFP.Examples.LinSV

open RealFP.Examples.LinEig (boxLo boxHi hq)

def b2 (i j : ℕ) : ℚ := if i = j then 2 else if i = 0 ∧ j = 1 then 1 else 0

def B2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (b2 i j : ℝ)

theorem b2_max_check : svMaxLt (ratMat 2 b2) (257 / 100) = true := by native_decide
theorem b2_min_check : svMinGt (ratMat 2 b2) (156 / 100) = true := by native_decide
theorem b2_cond_check : cond2Le (ratMat 2 b2) (156 / 100) (257 / 100) (165 / 100) = true := by
  native_decide

/-- `1.56 ‖v‖ ≤ ‖B v‖ ≤ 2.57 ‖v‖` (squared). -/
theorem b2_norm (v : Fin 2 → ℝ) :
    (B2 *ᵥ v) ⬝ᵥ (B2 *ᵥ v) ≤ ((257 / 100 : ℚ) : ℝ) ^ 2 * (v ⬝ᵥ v) ∧
    ((156 / 100 : ℚ) : ℝ) ^ 2 * (v ⬝ᵥ v) ≤ (B2 *ᵥ v) ⬝ᵥ (B2 *ᵥ v) :=
  ⟨svMaxLt_sound b2_max_check (ratMat_mem 2 b2) v, svMinGt_sound b2_min_check (ratMat_mem 2 b2) v⟩

/-- `cond₂(B) ≤ 1.65`. -/
theorem b2_cond (x y : Fin 2 → ℝ) :
    (B2 *ᵥ x) ⬝ᵥ (B2 *ᵥ x) * (y ⬝ᵥ y) ≤
      ((165 / 100 : ℚ) : ℝ) ^ 2 * (x ⬝ᵥ x) * ((B2 *ᵥ y) ⬝ᵥ (B2 *ᵥ y)) :=
  cond2Le_sound b2_cond_check (ratMat_mem 2 b2) x y

/-! ### Hilbert 6 -/

theorem h6_min_check : svMinGt (ratMat 6 hq) (1 / 10 ^ 7) = true := by native_decide

/-- `σ_min(H₆) > 10⁻⁷` and `H₆` is invertible. -/
theorem hilbert6_smin :
    (∀ v, ((1 / 10 ^ 7 : ℚ) : ℝ) ^ 2 * (v ⬝ᵥ v) ≤
      ((Matrix.of fun i j : Fin 6 => ((hq i j : ℚ) : ℝ)) *ᵥ v) ⬝ᵥ
        ((Matrix.of fun i j : Fin 6 => ((hq i j : ℚ) : ℝ)) *ᵥ v)) ∧
    (Matrix.of fun i j : Fin 6 => ((hq i j : ℚ) : ℝ)).det ≠ 0 :=
  ⟨svMinGt_sound h6_min_check (ratMat_mem 6 hq),
   det_ne_zero_of_svMinGt h6_min_check (ratMat_mem 6 hq)⟩

/-! ### Interval box -/

theorem box_cond_check :
    cond2Le (boxMat 2 boxLo boxHi) (99 / 100) (301 / 100) (305 / 100) = true := by native_decide

/-- Every real `A'` in the box: `cond₂(A') ≤ 3.05` and `A'` is invertible. -/
theorem box2_cond {A' : Matrix (Fin 2) (Fin 2) ℝ} (hA : (boxMat 2 boxLo boxHi).Mem A') :
    (∀ x y, (A' *ᵥ x) ⬝ᵥ (A' *ᵥ x) * (y ⬝ᵥ y) ≤
      ((305 / 100 : ℚ) : ℝ) ^ 2 * (x ⬝ᵥ x) * ((A' *ᵥ y) ⬝ᵥ (A' *ᵥ y))) ∧ A'.det ≠ 0 :=
  ⟨cond2Le_sound box_cond_check hA,
   det_ne_zero_of_svMinGt (by
     have h := box_cond_check
     simp only [cond2Le, Bool.and_eq_true] at h
     exact h.1.1) hA⟩

end RealFP.Examples.LinSV
