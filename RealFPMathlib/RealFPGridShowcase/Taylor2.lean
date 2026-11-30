import RealFPGrid

/-! # Showcases with second-order (Taylor model of order 2) leaves

`interval_grid (taylor := 2)` (`docs/TAYLOR.md`): a leaf may also enclose `f` by
`f(p) + ∇f(p)·u + ½ uᵀHu` (`p` the centre, `u = x − p`, `H` the interval Hessian on the box,
bounded below by Gershgorin's theorem). Tighter margins than `Taylor.lean`.

Build: `realfp-grid` must be found (`$REALFP_GRID`, PATH, or `grid/build/`); it writes
`problems/*_q2.cert` (git-ignored) on the first build, later builds only check.
`lake build RealFPGridShowcase.Taylor2`. Timings: `docs/TAYLOR.md`. -/

/-- LSE6 with margin `log 6 − 1.79 ≈ 0.0018`. -/
theorem lse6_ge_q2 :
  ∀ x1 ∈ Set.Icc (-2 : ℝ) 2, ∀ x2 ∈ Set.Icc (-2 : ℝ) 2, ∀ x3 ∈ Set.Icc (-2 : ℝ) 2,
  ∀ x4 ∈ Set.Icc (-2 : ℝ) 2, ∀ x5 ∈ Set.Icc (-2 : ℝ) 2, ∀ x6 ∈ Set.Icc (-2 : ℝ) 2,
    (179 / 100 : ℝ) ≤
      Real.log (Real.exp x1 + Real.exp x2 + Real.exp x3 + Real.exp x4 + Real.exp x5 + Real.exp x6)
        - (x1 + x2 + x3 + x4 + x5 + x6) / 6 := by
  interval_grid (taylor := 2) (cert := "problems/lse6_q2.cert")

/-- SIN5 with margin 1/128. -/
theorem sin5_le_q2 :
  ∀ x1 ∈ Set.Icc (0 : ℝ) 3, ∀ x2 ∈ Set.Icc (0 : ℝ) 3, ∀ x3 ∈ Set.Icc (0 : ℝ) 3,
  ∀ x4 ∈ Set.Icc (0 : ℝ) 3, ∀ x5 ∈ Set.Icc (0 : ℝ) 3,
    Real.sin x1 + Real.sin x2 + Real.sin x3 + Real.sin x4 + Real.sin x5
      - 5 * Real.sin ((x1 + x2 + x3 + x4 + x5) / 5) ≤ 1 / 128 := by
  interval_grid (taylor := 2) (cert := "problems/sin5_q2.cert")

/-- Nesbitt with margin 2⁻²⁰. -/
theorem nesbitt_q2 : ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 1048576 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (taylor := 2) (cert := "problems/nesbitt_q2.cert")

#print axioms lse6_ge_q2
#print axioms sin5_le_q2
#print axioms nesbitt_q2
