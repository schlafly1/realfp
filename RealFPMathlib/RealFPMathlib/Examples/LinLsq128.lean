/-
Verified least squares and minimum norm with a double-double residual (`docs/LINALG.md`):
problems whose condition number is beyond the binary64 check (`lsqWithin` fails), proved with
`lsqWithin128` / `mnWithin128` (`native_decide`) and `RealFP.Lin.lsq_ratFit128`, `mn_ratFit128`.

* `hilbert30x12_fit128` : least squares for the `30 × 12` Hilbert-like matrix (condition ≈ 10¹⁷).
* `hilbert40x16_fit128` : the same for `40 × 16` (condition ≈ 10²²).
* `mn_hilbert8x12_128` : the minimum-norm solution of `H z = 1` for the `8 × 12` Hilbert-like
  matrix (entries of `z` up to `10⁴`).
-/
import RealFPMathlib.LinLsq128
import RealFPMathlib.Examples.LinLsq

open Interval64 Interval64.Lin RealFP.Lin RealFP.Lsq Matrix

namespace RealFP.Examples.LinLsq128

open RealFP.Examples.LinLsq (hq hY)

theorem h30_check : lsqWithin128 (ratRect128 30 12 hq) (ratRect128 30 1 fun i _ => hY 12 i)
    ((List.range 12).map fun j => (j, 0, 1 - 1 / 10 ^ 9, 1 + 1 / 10 ^ 9)) = true := by
  native_decide

/-- **`30 × 12` Hilbert-like** (condition number ≈ 10¹⁷, beyond binary64): the least-squares
    solution of `H x = H 1` is `1` to within `10⁻⁹`. -/
theorem hilbert30x12_fit128 :
    (∀ z : Fin 12 → ℝ, (Matrix.of fun (i : Fin 30) (j : Fin 12) => ((hq i j : ℚ) : ℝ)) *ᵥ z = 0 →
        z = 0) ∧
    ∀ x : Fin 12 → ℝ, IsLSQ (Matrix.of fun (i : Fin 30) (j : Fin 12) => ((hq i j : ℚ) : ℝ))
        (fun i => ((hY 12 i : ℚ) : ℝ)) x → ∀ j : Fin 12, |x j - 1| ≤ 1 / 10 ^ 9 := by
  obtain ⟨hr, -, hb⟩ := lsq_ratFit128 (sol := fun _ => 1) (ε := 1 / 10 ^ 9) h30_check
  exact ⟨hr, fun x hx j => by simpa using hb x hx j⟩

theorem h40_check : lsqWithin128 (ratRect128 40 16 hq) (ratRect128 40 1 fun i _ => hY 16 i)
    ((List.range 16).map fun j => (j, 0, 1 - 1 / 10 ^ 6, 1 + 1 / 10 ^ 6)) = true := by
  native_decide

/-- **`40 × 16` Hilbert-like** (condition number ≈ 10²²): the least-squares solution is `1`
    to within `10⁻⁶`. -/
theorem hilbert40x16_fit128 :
    (∀ z : Fin 16 → ℝ, (Matrix.of fun (i : Fin 40) (j : Fin 16) => ((hq i j : ℚ) : ℝ)) *ᵥ z = 0 →
        z = 0) ∧
    ∀ x : Fin 16 → ℝ, IsLSQ (Matrix.of fun (i : Fin 40) (j : Fin 16) => ((hq i j : ℚ) : ℝ))
        (fun i => ((hY 16 i : ℚ) : ℝ)) x → ∀ j : Fin 16, |x j - 1| ≤ 1 / 10 ^ 6 := by
  obtain ⟨hr, -, hb⟩ := lsq_ratFit128 (sol := fun _ => 1) (ε := 1 / 10 ^ 6) h40_check
  exact ⟨hr, fun x hx j => by simpa using hb x hx j⟩

/-- Exact minimum-norm solution of `H z = 1` (`8 × 12`), to 12 decimals. -/
def mnSol (j : ℕ) : ℚ :=
  ([-2546000984231, 133662299075926, -1549432384262538, 6341309386756873, -8858114241314045,
    -1409862956172908, 6871934587331065, 5618088540115262, -1765573002520197,
    -7684052441324884, -5680459381884065, 8057812629414437].getD j 0 : ℚ) / 10 ^ 12

theorem mn8_check : mnWithin128 (ratRect128 8 12 hq) (ratRect128 8 1 fun _ _ => 1)
    ((List.range 12).map fun j => (j, 0, mnSol j - 1 / 10 ^ 6, mnSol j + 1 / 10 ^ 6)) = true := by
  native_decide

/-- **Minimum-norm solution of the `8 × 12` Hilbert-like system `H z = 1`**: unique, with
    entries up to `8·10³`, each within `10⁻⁶` of the exact value. -/
theorem mn_hilbert8x12_128 :
    (∀ z : Fin 8 → ℝ, (Matrix.of fun (i : Fin 8) (j : Fin 12) => ((hq i j : ℚ) : ℝ))ᵀ *ᵥ z = 0 →
        z = 0) ∧
    ∀ x : Fin 12 → ℝ, IsMinNorm (Matrix.of fun (i : Fin 8) (j : Fin 12) => ((hq i j : ℚ) : ℝ))
        (fun _ => 1) x → ∀ j : Fin 12, |x j - (mnSol j : ℝ)| ≤ 1 / 10 ^ 6 := by
  obtain ⟨hr, -, hb⟩ := mn_ratFit128 (y := fun _ => 1) (ε := 1 / 10 ^ 6) mn8_check
  exact ⟨hr, fun x hx j => by simpa using hb x (by simpa using hx) j⟩

end RealFP.Examples.LinLsq128
