import RealFPGrid

/-! Problem files for the showcases (`grid/showcase.sh`). `#grid_export` writes
`problems/NAME.problem` (for `realfp-grid`) and `problems/NAME.problem.lean.txt` (for
`grid/gen_lean.py`); it proves nothing. -/

/- R8: a ring of 8 Chebyshev "spins", `Σᵢ T₄(xᵢ) T₄(xᵢ₊₁ mod 8) ≥ −9` on `[−1, 1]⁸`
(`T₄(x) = (8x² − 8)x² + 1`; the true minimum is −8). -/
#grid_export "problems/r8.problem" :
  ∀ x0 ∈ Set.Icc (-1 : ℝ) 1, ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x3 ∈ Set.Icc (-1 : ℝ) 1, ∀ x4 ∈ Set.Icc (-1 : ℝ) 1, ∀ x5 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x6 ∈ Set.Icc (-1 : ℝ) 1, ∀ x7 ∈ Set.Icc (-1 : ℝ) 1,
    (-9 : ℝ) ≤
      ((8 * x0 ^ 2 - 8) * x0 ^ 2 + 1) * ((8 * x1 ^ 2 - 8) * x1 ^ 2 + 1) +
      ((8 * x1 ^ 2 - 8) * x1 ^ 2 + 1) * ((8 * x2 ^ 2 - 8) * x2 ^ 2 + 1) +
      ((8 * x2 ^ 2 - 8) * x2 ^ 2 + 1) * ((8 * x3 ^ 2 - 8) * x3 ^ 2 + 1) +
      ((8 * x3 ^ 2 - 8) * x3 ^ 2 + 1) * ((8 * x4 ^ 2 - 8) * x4 ^ 2 + 1) +
      ((8 * x4 ^ 2 - 8) * x4 ^ 2 + 1) * ((8 * x5 ^ 2 - 8) * x5 ^ 2 + 1) +
      ((8 * x5 ^ 2 - 8) * x5 ^ 2 + 1) * ((8 * x6 ^ 2 - 8) * x6 ^ 2 + 1) +
      ((8 * x6 ^ 2 - 8) * x6 ^ 2 + 1) * ((8 * x7 ^ 2 - 8) * x7 ^ 2 + 1) +
      ((8 * x7 ^ 2 - 8) * x7 ^ 2 + 1) * ((8 * x0 ^ 2 - 8) * x0 ^ 2 + 1)

/- M6: Reznick's AM–GM form in 6 variables, `x₆¹² + P(x₁² + ⋯ + x₅²) − 6x₆²P ≥ −1/4`,
`P = x₁²⋯x₅²` (the minimum is 0, attained, so a margin is needed). -/
#grid_export "problems/m6.problem" :
  ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (-1 : ℝ) 1, ∀ x3 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x4 ∈ Set.Icc (-1 : ℝ) 1, ∀ x5 ∈ Set.Icc (-1 : ℝ) 1, ∀ x6 ∈ Set.Icc (-1 : ℝ) 1,
    (-1 / 4 : ℝ) ≤
      x6 ^ 12 + x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2)
        - 6 * x6 ^ 2 * (x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2)

/- Nesbitt on `[1, 3]³` (small; tests the split workflow). -/
#grid_export "problems/nesbitt.problem" :
  ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 64 ≤ a / (b + c) + b / (c + a) + c / (a + b)

/- LSE6: log-sum-exp is at least the mean plus `log 6` (Jensen), here
`log (Σ exp xᵢ) − (Σ xᵢ)/6 ≥ log 6 − 1/32` on `[−2, 2]⁶` (equality on the whole diagonal);
`log 6 > 1.79` so the bound `1.79 − 1/32` is used. -/
#grid_export "problems/lse6.problem" :
  ∀ x1 ∈ Set.Icc (-2 : ℝ) 2, ∀ x2 ∈ Set.Icc (-2 : ℝ) 2, ∀ x3 ∈ Set.Icc (-2 : ℝ) 2,
  ∀ x4 ∈ Set.Icc (-2 : ℝ) 2, ∀ x5 ∈ Set.Icc (-2 : ℝ) 2, ∀ x6 ∈ Set.Icc (-2 : ℝ) 2,
    (179 / 100 - 1 / 32 : ℝ) ≤
      Real.log (Real.exp x1 + Real.exp x2 + Real.exp x3 + Real.exp x4 + Real.exp x5 + Real.exp x6)
        - (x1 + x2 + x3 + x4 + x5 + x6) / 6

/- SIN5: Jensen for the concave `sin` on `[0, 3]`:
`Σ sin xᵢ ≤ 5 sin ((Σ xᵢ) / 5) + 1/16` on `[0, 3]⁵` (equality on the diagonal). -/
#grid_export "problems/sin5.problem" :
  ∀ x1 ∈ Set.Icc (0 : ℝ) 3, ∀ x2 ∈ Set.Icc (0 : ℝ) 3, ∀ x3 ∈ Set.Icc (0 : ℝ) 3,
  ∀ x4 ∈ Set.Icc (0 : ℝ) 3, ∀ x5 ∈ Set.Icc (0 : ℝ) 3,
    Real.sin x1 + Real.sin x2 + Real.sin x3 + Real.sin x4 + Real.sin x5
      - 5 * Real.sin ((x1 + x2 + x3 + x4 + x5) / 5) ≤ 1 / 16

/-! Format-2 versions (`#grid_export_taylor`, `interval_grid (taylor := true)`: centred-form
leaves, `docs/TAYLOR.md`), same statements. -/

#grid_export_taylor "problems/lse6_tm.problem" :
  ∀ x1 ∈ Set.Icc (-2 : ℝ) 2, ∀ x2 ∈ Set.Icc (-2 : ℝ) 2, ∀ x3 ∈ Set.Icc (-2 : ℝ) 2,
  ∀ x4 ∈ Set.Icc (-2 : ℝ) 2, ∀ x5 ∈ Set.Icc (-2 : ℝ) 2, ∀ x6 ∈ Set.Icc (-2 : ℝ) 2,
    (179 / 100 - 1 / 32 : ℝ) ≤
      Real.log (Real.exp x1 + Real.exp x2 + Real.exp x3 + Real.exp x4 + Real.exp x5 + Real.exp x6)
        - (x1 + x2 + x3 + x4 + x5 + x6) / 6

#grid_export_taylor "problems/sin5_tm.problem" :
  ∀ x1 ∈ Set.Icc (0 : ℝ) 3, ∀ x2 ∈ Set.Icc (0 : ℝ) 3, ∀ x3 ∈ Set.Icc (0 : ℝ) 3,
  ∀ x4 ∈ Set.Icc (0 : ℝ) 3, ∀ x5 ∈ Set.Icc (0 : ℝ) 3,
    Real.sin x1 + Real.sin x2 + Real.sin x3 + Real.sin x4 + Real.sin x5
      - 5 * Real.sin ((x1 + x2 + x3 + x4 + x5) / 5) ≤ 1 / 16

#grid_export_taylor "problems/nesbitt_tm.problem" :
  ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 64 ≤ a / (b + c) + b / (c + a) + c / (a + b)

#grid_export_taylor "problems/m6_tm.problem" :
  ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (-1 : ℝ) 1, ∀ x3 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x4 ∈ Set.Icc (-1 : ℝ) 1, ∀ x5 ∈ Set.Icc (-1 : ℝ) 1, ∀ x6 ∈ Set.Icc (-1 : ℝ) 1,
    (-1 / 4 : ℝ) ≤
      x6 ^ 12 + x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2)
        - 6 * x6 ^ 2 * (x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2)

#grid_export_taylor "problems/r8_tm.problem" :
  ∀ x0 ∈ Set.Icc (-1 : ℝ) 1, ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x3 ∈ Set.Icc (-1 : ℝ) 1, ∀ x4 ∈ Set.Icc (-1 : ℝ) 1, ∀ x5 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x6 ∈ Set.Icc (-1 : ℝ) 1, ∀ x7 ∈ Set.Icc (-1 : ℝ) 1,
    (-9 : ℝ) ≤
      ((8 * x0 ^ 2 - 8) * x0 ^ 2 + 1) * ((8 * x1 ^ 2 - 8) * x1 ^ 2 + 1) +
      ((8 * x1 ^ 2 - 8) * x1 ^ 2 + 1) * ((8 * x2 ^ 2 - 8) * x2 ^ 2 + 1) +
      ((8 * x2 ^ 2 - 8) * x2 ^ 2 + 1) * ((8 * x3 ^ 2 - 8) * x3 ^ 2 + 1) +
      ((8 * x3 ^ 2 - 8) * x3 ^ 2 + 1) * ((8 * x4 ^ 2 - 8) * x4 ^ 2 + 1) +
      ((8 * x4 ^ 2 - 8) * x4 ^ 2 + 1) * ((8 * x5 ^ 2 - 8) * x5 ^ 2 + 1) +
      ((8 * x5 ^ 2 - 8) * x5 ^ 2 + 1) * ((8 * x6 ^ 2 - 8) * x6 ^ 2 + 1) +
      ((8 * x6 ^ 2 - 8) * x6 ^ 2 + 1) * ((8 * x7 ^ 2 - 8) * x7 ^ 2 + 1) +
      ((8 * x7 ^ 2 - 8) * x7 ^ 2 + 1) * ((8 * x0 ^ 2 - 8) * x0 ^ 2 + 1)

/-! Format-3 versions (`#grid_export_taylor2`, `interval_grid (taylor := 2)`: second-order
leaves, `docs/TAYLOR.md`), same statements. -/

#grid_export_taylor2 "problems/lse6_q2.problem" :
  ∀ x1 ∈ Set.Icc (-2 : ℝ) 2, ∀ x2 ∈ Set.Icc (-2 : ℝ) 2, ∀ x3 ∈ Set.Icc (-2 : ℝ) 2,
  ∀ x4 ∈ Set.Icc (-2 : ℝ) 2, ∀ x5 ∈ Set.Icc (-2 : ℝ) 2, ∀ x6 ∈ Set.Icc (-2 : ℝ) 2,
    (179 / 100 - 1 / 32 : ℝ) ≤
      Real.log (Real.exp x1 + Real.exp x2 + Real.exp x3 + Real.exp x4 + Real.exp x5 + Real.exp x6)
        - (x1 + x2 + x3 + x4 + x5 + x6) / 6

#grid_export_taylor2 "problems/sin5_q2.problem" :
  ∀ x1 ∈ Set.Icc (0 : ℝ) 3, ∀ x2 ∈ Set.Icc (0 : ℝ) 3, ∀ x3 ∈ Set.Icc (0 : ℝ) 3,
  ∀ x4 ∈ Set.Icc (0 : ℝ) 3, ∀ x5 ∈ Set.Icc (0 : ℝ) 3,
    Real.sin x1 + Real.sin x2 + Real.sin x3 + Real.sin x4 + Real.sin x5
      - 5 * Real.sin ((x1 + x2 + x3 + x4 + x5) / 5) ≤ 1 / 16

#grid_export_taylor2 "problems/nesbitt_q2.problem" :
  ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 64 ≤ a / (b + c) + b / (c + a) + c / (a + b)

#grid_export_taylor2 "problems/m6_q2.problem" :
  ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (-1 : ℝ) 1, ∀ x3 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x4 ∈ Set.Icc (-1 : ℝ) 1, ∀ x5 ∈ Set.Icc (-1 : ℝ) 1, ∀ x6 ∈ Set.Icc (-1 : ℝ) 1,
    (-1 / 4 : ℝ) ≤
      x6 ^ 12 + x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2)
        - 6 * x6 ^ 2 * (x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2)

#grid_export_taylor2 "problems/r8_q2.problem" :
  ∀ x0 ∈ Set.Icc (-1 : ℝ) 1, ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x3 ∈ Set.Icc (-1 : ℝ) 1, ∀ x4 ∈ Set.Icc (-1 : ℝ) 1, ∀ x5 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x6 ∈ Set.Icc (-1 : ℝ) 1, ∀ x7 ∈ Set.Icc (-1 : ℝ) 1,
    (-9 : ℝ) ≤
      ((8 * x0 ^ 2 - 8) * x0 ^ 2 + 1) * ((8 * x1 ^ 2 - 8) * x1 ^ 2 + 1) +
      ((8 * x1 ^ 2 - 8) * x1 ^ 2 + 1) * ((8 * x2 ^ 2 - 8) * x2 ^ 2 + 1) +
      ((8 * x2 ^ 2 - 8) * x2 ^ 2 + 1) * ((8 * x3 ^ 2 - 8) * x3 ^ 2 + 1) +
      ((8 * x3 ^ 2 - 8) * x3 ^ 2 + 1) * ((8 * x4 ^ 2 - 8) * x4 ^ 2 + 1) +
      ((8 * x4 ^ 2 - 8) * x4 ^ 2 + 1) * ((8 * x5 ^ 2 - 8) * x5 ^ 2 + 1) +
      ((8 * x5 ^ 2 - 8) * x5 ^ 2 + 1) * ((8 * x6 ^ 2 - 8) * x6 ^ 2 + 1) +
      ((8 * x6 ^ 2 - 8) * x6 ^ 2 + 1) * ((8 * x7 ^ 2 - 8) * x7 ^ 2 + 1) +
      ((8 * x7 ^ 2 - 8) * x7 ^ 2 + 1) * ((8 * x0 ^ 2 - 8) * x0 ^ 2 + 1)

/-! Format-3 problems for the split workflow (`grid/showcase.sh … K K1`, `gen_lean.py` with
`TopQ` / `proveTopQ2_le/ge`): LSE6 with margin `log 6 − 1.79 ≈ 0.0018`, M6 with −1/32. -/

#grid_export_taylor2 "problems/lse6_d0_q2.problem" :
  ∀ x1 ∈ Set.Icc (-2 : ℝ) 2, ∀ x2 ∈ Set.Icc (-2 : ℝ) 2, ∀ x3 ∈ Set.Icc (-2 : ℝ) 2,
  ∀ x4 ∈ Set.Icc (-2 : ℝ) 2, ∀ x5 ∈ Set.Icc (-2 : ℝ) 2, ∀ x6 ∈ Set.Icc (-2 : ℝ) 2,
    (179 / 100 : ℝ) ≤
      Real.log (Real.exp x1 + Real.exp x2 + Real.exp x3 + Real.exp x4 + Real.exp x5 + Real.exp x6)
        - (x1 + x2 + x3 + x4 + x5 + x6) / 6

#grid_export_taylor2 "problems/m6_d32_q2.problem" :
  ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (-1 : ℝ) 1, ∀ x3 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x4 ∈ Set.Icc (-1 : ℝ) 1, ∀ x5 ∈ Set.Icc (-1 : ℝ) 1, ∀ x6 ∈ Set.Icc (-1 : ℝ) 1,
    (-1 / 32 : ℝ) ≤
      x6 ^ 12 + x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2)
        - 6 * x6 ^ 2 * (x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2)
