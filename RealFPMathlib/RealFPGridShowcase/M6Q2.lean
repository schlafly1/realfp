import RealFPGridShowcase.Gen.M6Q2.Main

/-! M6 ≥ −1/32 from a split format-3 (second-order) certificate, 8·10⁷ leaves
(`grid/showcase.sh m6_d32_q2 M6Q2 16 8 gpu64`; docs/TAYLOR.md). -/

theorem m6_ge_q2_split :
  ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (-1 : ℝ) 1, ∀ x3 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x4 ∈ Set.Icc (-1 : ℝ) 1, ∀ x5 ∈ Set.Icc (-1 : ℝ) 1, ∀ x6 ∈ Set.Icc (-1 : ℝ) 1,
    (-1 / 32 : ℝ) ≤
      x6 ^ 12 + x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2)
        - 6 * x6 ^ 2 * (x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2) := by
  interval_grid (use := RealFPGridShowcase.Gen.M6Q2.bound)

#print axioms m6_ge_q2_split
