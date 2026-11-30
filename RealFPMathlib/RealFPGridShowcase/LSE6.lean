import RealFPGridShowcase.Gen.LSE6.Main

/-! LSE6: log-sum-exp ≥ mean + log 6 − 1/32 on `[−2, 2]⁶` (`grid/showcase.sh lse6 LSE6 16 8 gpu64`;
docs/GPU.md, "Showcases"). Equality holds on the whole diagonal, so plain bisection needs
about 5.8·10⁸ leaves. -/

theorem lse6_ge :
  ∀ x1 ∈ Set.Icc (-2 : ℝ) 2, ∀ x2 ∈ Set.Icc (-2 : ℝ) 2, ∀ x3 ∈ Set.Icc (-2 : ℝ) 2,
  ∀ x4 ∈ Set.Icc (-2 : ℝ) 2, ∀ x5 ∈ Set.Icc (-2 : ℝ) 2, ∀ x6 ∈ Set.Icc (-2 : ℝ) 2,
    (179 / 100 - 1 / 32 : ℝ) ≤
      Real.log (Real.exp x1 + Real.exp x2 + Real.exp x3 + Real.exp x4 + Real.exp x5 + Real.exp x6)
        - (x1 + x2 + x3 + x4 + x5 + x6) / 6 := by
  interval_grid (use := RealFPGridShowcase.Gen.LSE6.bound)

#print axioms lse6_ge
