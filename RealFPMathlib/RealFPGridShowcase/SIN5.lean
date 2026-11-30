import RealFPGridShowcase.Gen.SIN5.Main

/-! SIN5: Jensen for the concave `sin` on `[0, 3]`, `Σ sin xᵢ ≤ 5 sin ((Σ xᵢ)/5) + 1/16` on
`[0, 3]⁵` (`grid/showcase.sh sin5 SIN5 16 8 gpu64`; docs/GPU.md, "Showcases"). Equality holds on
the whole diagonal, so plain bisection needs about 3.6·10⁸ leaves. -/

theorem sin5_le :
  ∀ x1 ∈ Set.Icc (0 : ℝ) 3, ∀ x2 ∈ Set.Icc (0 : ℝ) 3, ∀ x3 ∈ Set.Icc (0 : ℝ) 3,
  ∀ x4 ∈ Set.Icc (0 : ℝ) 3, ∀ x5 ∈ Set.Icc (0 : ℝ) 3,
    Real.sin x1 + Real.sin x2 + Real.sin x3 + Real.sin x4 + Real.sin x5
      - 5 * Real.sin ((x1 + x2 + x3 + x4 + x5) / 5) ≤ 1 / 16 := by
  interval_grid (use := RealFPGridShowcase.Gen.SIN5.bound)

#print axioms sin5_le
