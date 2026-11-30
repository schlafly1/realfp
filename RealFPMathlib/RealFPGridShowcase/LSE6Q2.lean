import RealFPGridShowcase.Gen.LSE6Q2.Main

/-! LSE6 with margin `log 6 − 1.79 ≈ 0.0018` from a split format-3 (second-order) certificate
(`grid/showcase.sh lse6_d0_q2 LSE6Q2 12 6 cpu`; docs/TAYLOR.md). Single certificate:
`Taylor2.lean`. -/

theorem lse6_ge_q2_split :
  ∀ x1 ∈ Set.Icc (-2 : ℝ) 2, ∀ x2 ∈ Set.Icc (-2 : ℝ) 2, ∀ x3 ∈ Set.Icc (-2 : ℝ) 2,
  ∀ x4 ∈ Set.Icc (-2 : ℝ) 2, ∀ x5 ∈ Set.Icc (-2 : ℝ) 2, ∀ x6 ∈ Set.Icc (-2 : ℝ) 2,
    (179 / 100 : ℝ) ≤
      Real.log (Real.exp x1 + Real.exp x2 + Real.exp x3 + Real.exp x4 + Real.exp x5 + Real.exp x6)
        - (x1 + x2 + x3 + x4 + x5 + x6) / 6 := by
  interval_grid (use := RealFPGridShowcase.Gen.LSE6Q2.bound)

#print axioms lse6_ge_q2_split
