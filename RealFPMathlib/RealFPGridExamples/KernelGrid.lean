import RealFPGrid

/-! `interval_grid (kernel := true)`: a format-4 (or 4c) certificate, decoded by the tactic and
checked by the kernel (`decide +kernel` on `RealFP.Grid.checkVK`, `RealFPGrid/Kernel.lean`). No
`native_decide`: `#print axioms` shows `propext`, `Classical.choice`, `Quot.sound` at most (the
`#guard_msgs` below fail the build otherwise). Small trees only; no second-order leaves. -/

namespace RealFP.Grid.KernelExamples

/-- A disjunction (annulus). -/
theorem annulus_k : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    1 / 4 ≤ x ^ 2 + y ^ 2 ∨ x ^ 2 + y ^ 2 ≤ 1 / 2 := by
  interval_grid (tool := none) (kernel := true)

/-- One inequality: centred leaves and monotonicity nodes. -/
theorem xy_k : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    x * y - x ^ 2 ≤ 1 / 4 + 1 / 100 := by
  interval_grid (tool := none) (kernel := true)

/-- Transcendental functions, a strict disjunct, the widest split rule (format 4c). -/
theorem trig_k : ∀ x ∈ Set.Icc (0 : ℝ) 4, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    Real.sin x * Real.exp (y - 1) < 9 / 10 ∨ 1 ≤ x := by
  interval_grid (tool := none) (kernel := true) (split := widest)

/-- A parameter (never split). -/
theorem param_k : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ h ∈ Set.Icc (99 / 100 : ℝ) (101 / 100),
    h * (x - x ^ 2 / 2) ≤ 1 / 2 + 1 / 50 := by
  interval_grid (tool := none) (kernel := true) (param := h)

/-- info: 'RealFP.Grid.KernelExamples.annulus_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms annulus_k
/-- info: 'RealFP.Grid.KernelExamples.xy_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xy_k
/-- info: 'RealFP.Grid.KernelExamples.trig_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trig_k
/-- info: 'RealFP.Grid.KernelExamples.param_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms param_k
/-- info: 'RealFP.Grid.checkVK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RealFP.Grid.checkVK_sound

end RealFP.Grid.KernelExamples
