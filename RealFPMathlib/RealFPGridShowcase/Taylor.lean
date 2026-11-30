import RealFPGrid

/-! # Showcases with centred-form (first-order Taylor model) leaves

`interval_grid (taylor := true)` (`docs/TAYLOR.md`): the same statements as `LSE6.lean`,
`SIN5.lean`, `M6.lean`, but the certificate's leaves may use the mean-value form
`f(X) ⊆ f(m) + Σᵢ ∂ᵢf(X)·(Xᵢ − mᵢ)` instead of the natural interval extension. Plain
bisection needs 10⁸–10¹⁰ leaves (and the split/`gen_lean.py` workflow); here each
certificate is one `native_decide` check of a few hundred kB.

Build: `realfp-grid` must be found (`$REALFP_GRID`, PATH, or `grid/build/`); it writes
`problems/*_tm.cert` (git-ignored) on the first build, later builds only check.
`lake build RealFPGridShowcase.Taylor`. Timings: `docs/TAYLOR.md`. -/

/-- LSE6 (`LSE6.lean`: 5.8·10⁸ plain leaves): 2.9·10⁵ leaves. -/
theorem lse6_ge_tm :
  ∀ x1 ∈ Set.Icc (-2 : ℝ) 2, ∀ x2 ∈ Set.Icc (-2 : ℝ) 2, ∀ x3 ∈ Set.Icc (-2 : ℝ) 2,
  ∀ x4 ∈ Set.Icc (-2 : ℝ) 2, ∀ x5 ∈ Set.Icc (-2 : ℝ) 2, ∀ x6 ∈ Set.Icc (-2 : ℝ) 2,
    (179 / 100 - 1 / 32 : ℝ) ≤
      Real.log (Real.exp x1 + Real.exp x2 + Real.exp x3 + Real.exp x4 + Real.exp x5 + Real.exp x6)
        - (x1 + x2 + x3 + x4 + x5 + x6) / 6 := by
  interval_grid (taylor := true) (cert := "problems/lse6_tm.cert")

/-- SIN5 (`SIN5.lean`: 3.6·10⁸ plain leaves): 3.3·10⁴ leaves. -/
theorem sin5_le_tm :
  ∀ x1 ∈ Set.Icc (0 : ℝ) 3, ∀ x2 ∈ Set.Icc (0 : ℝ) 3, ∀ x3 ∈ Set.Icc (0 : ℝ) 3,
  ∀ x4 ∈ Set.Icc (0 : ℝ) 3, ∀ x5 ∈ Set.Icc (0 : ℝ) 3,
    Real.sin x1 + Real.sin x2 + Real.sin x3 + Real.sin x4 + Real.sin x5
      - 5 * Real.sin ((x1 + x2 + x3 + x4 + x5) / 5) ≤ 1 / 16 := by
  interval_grid (taylor := true) (cert := "problems/sin5_tm.cert")

/-- M6 (`M6.lean`: 6.5·10⁹ plain leaves): 2.9·10⁶ leaves. -/
theorem m6_ge_tm :
  ∀ x1 ∈ Set.Icc (-1 : ℝ) 1, ∀ x2 ∈ Set.Icc (-1 : ℝ) 1, ∀ x3 ∈ Set.Icc (-1 : ℝ) 1,
  ∀ x4 ∈ Set.Icc (-1 : ℝ) 1, ∀ x5 ∈ Set.Icc (-1 : ℝ) 1, ∀ x6 ∈ Set.Icc (-1 : ℝ) 1,
    (-1 / 4 : ℝ) ≤
      x6 ^ 12 + x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2)
        - 6 * x6 ^ 2 * (x1 ^ 2 * x2 ^ 2 * x3 ^ 2 * x4 ^ 2 * x5 ^ 2) := by
  interval_grid (taylor := true) (cert := "problems/m6_tm.cert")

/-- Nesbitt with margin 2⁻¹⁶ (plain bisection: about 10¹¹ leaves, not attempted). -/
theorem nesbitt_tm : ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 65536 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (taylor := true) (cert := "problems/nesbitt_tm.cert")

#print axioms lse6_ge_tm
#print axioms sin5_le_tm
#print axioms m6_ge_tm
#print axioms nesbitt_tm
