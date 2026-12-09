import RealFPGrid

/-! Format 4c (`docs/CertificateFormats.md`, "Format 4c"): `interval_grid (split := widest)`.
The certificate bits are those of format 4, but the decoder splits the split variable of largest
binary64 width `hi - lo` (ties to the first in the rotation from `l % ds`; parameters are never
split) instead of the first splittable one in the rotation. The problem file gets the line
`splitrule widest`; the proof is `RealFP.Grid.proveVR` with `sr = 1` and is checked on the CPU
(`native_decide`); the GPU axiom covers `sr = 0` only and is not used. -/

namespace RealFP.Grid.SplitWidestExamples

/-- An anisotropic box: `x` is 16 times wider than `y`. -/
theorem aniso_widest : ∀ x ∈ Set.Icc (0 : ℝ) 16, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    x * y - x ^ 2 / 16 ≤ 4 + 1 / 10 := by
  interval_grid (tool := none) (split := widest)

/-- A strict disjunction (the shape of the Flyspeck cases). -/
theorem annulus_widest : ∀ x ∈ Set.Icc (-4 : ℝ) 4, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    1 / 4 < x ^ 2 + y ^ 2 ∨ x ^ 2 + y ^ 2 < 1 / 2 + x ^ 2 := by
  interval_grid (tool := none) (split := widest)

/-- With a parameter: `hm` is never split. -/
theorem param_widest : ∀ x ∈ Set.Icc (0 : ℝ) 4, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    ∀ hm ∈ Set.Icc (12317544220903 / 10 ^ 13 : ℝ) (12317544220904 / 10 ^ 13),
    hm * (x * y - x ^ 2 / 4) ≤ 5 / 4 := by
  interval_grid (tool := none) (param := hm) (split := widest)

/-- Through the tool (when built; else the built-in search), certificate file next to this one. -/
theorem nesbitt_widest : ∀ a ∈ Set.Icc (1 : ℝ) 4, ∀ b ∈ Set.Icc (1 : ℝ) 2, ∀ c ∈ Set.Icc (1 : ℝ) 2,
    3 / 2 - 1 / 100 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (cert := "certs/nesbitt_widest.cert") (check := cpu) (split := widest)

end RealFP.Grid.SplitWidestExamples

-- no `sorryAx` and no GPU axiom: the usual three and native_decide's `Lean.ofReduceBool`
#print axioms RealFP.Grid.SplitWidestExamples.aniso_widest
#print axioms RealFP.Grid.SplitWidestExamples.annulus_widest
#print axioms RealFP.Grid.SplitWidestExamples.param_widest
#print axioms RealFP.Grid.SplitWidestExamples.nesbitt_widest
