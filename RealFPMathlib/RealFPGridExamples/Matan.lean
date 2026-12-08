import RealFPGrid

/-! `interval_grid` with Flyspeck's `matan` (`RealFP.matan`, grid tape `fn 13`). `matan` has no
derivative rule, so the leaves are natural enclosures (`matanI`: decreasing on `(-1, ∞)`, series
near 0); the checker runs it through the Lean closure on the CPU. -/

namespace RealFP.Grid.MatanExamples

/-- `matan x ≥ 1 / (1 + x/3)` up to `1/1000` on `[-9/10, 3]` (the argument crosses 0:
`matan x = 1 - x/3 + x²/5 - …`). -/
theorem matan_ge_pade : ∀ x ∈ Set.Icc (-9/10 : ℝ) 3,
    1 / (1 + x / 3) - matan x ≤ 1 / 1000 := by
  interval_grid (cert := "certs/matan_ge_pade.cert")

/-- `matan` is decreasing: `(matan x - matan y) (x - y) ≤ 1/1000` on `[-1/2, 1]²`. -/
theorem matan_antitone : ∀ x ∈ Set.Icc (-1/2 : ℝ) 1, ∀ y ∈ Set.Icc (-1/2 : ℝ) 1,
    (matan x - matan y) * (x - y) ≤ 1 / 1000 := by
  interval_grid (cert := "certs/matan_antitone.cert")

end RealFP.Grid.MatanExamples

#print axioms RealFP.Grid.MatanExamples.matan_ge_pade
#print axioms RealFP.Grid.MatanExamples.matan_antitone
