import RealFPGrid

/-! Opt-in GPU certificate check (`docs/GPU.md`, "Opt-in GPU certificate check"): these theorems
are proved with `interval_grid … (check := gpu)`, so `#print axioms` shows
`RealFP.Grid.gpu_check_trusted` (GPU arithmetic is trusted). They are the only theorems in the
grid libraries allowed to use that axiom (`RealFPGridExamples/AxiomAudit.lean`). Without a GPU the
check runs on the CPU (same proof term, same axioms). -/

open Real

namespace RealFP.Grid.GpuExamples

/-- Annulus as a format-4 disjunction, checked on the GPU. -/
theorem annulus_gpu : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    1 / 4 ≤ x ^ 2 + y ^ 2 ∨ x ^ 2 + y ^ 2 ≤ 1 / 2 := by
  interval_grid (tool := none) (check := gpu)

/-- A single inequality with `arctan` (proved as a one-disjunct format-4 goal). -/
theorem atan_gpu : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    Real.arctan (x * y) ≤ 8 / 10 := by
  interval_grid (tool := none) (check := gpu)

/-- The same statement checked on the CPU: no GPU axiom. -/
theorem atan_cpu : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    Real.arctan (x * y) ≤ 8 / 10 := by
  interval_grid (tool := none) (mono := true)

/-- Format 4c (`(split := widest)`) checked on the GPU (`proveVGpuR`). -/
theorem skew_gpu_widest : ∀ x ∈ Set.Icc (0 : ℝ) 4, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    Real.arctan (x * y / 4) ≤ 8 / 10 := by
  interval_grid (tool := none) (check := gpu) (split := widest)

end RealFP.Grid.GpuExamples
