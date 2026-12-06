import RealFPGrid

/-! Fast mode (`docs/Flyspeck.md`): `set_option realfp.grid.fast true` (or `(fast := true)`, or
`REALFP_GRID_FAST=1` for a whole build) makes every `interval_grid` use format 4, the tool's
`--engine fast` (GPU breadth-first search for big problems, CPU depth-first search with
monotonicity nodes otherwise), the certificate cache and `(check := auto)` (the GPU check only for
certificates of at least `realfp.grid.gpuMinHex` hex digits, when a GPU is usable; otherwise
`native_decide` on the CPU, no GPU axiom). Without a GPU, or without the tool, everything falls
back to the CPU.

The certificates are cached in `RealFPGridExamples/certs/fast/` (`realfp.grid.cacheDir`, relative
to the working directory: the package root `RealFPMathlib/` under `lake build`) or in the files
given by `(cert := …)`. `REALFP_GRID_CHECK=cpu` rechecks all of them on the CPU. -/

namespace RealFP.Grid.FastExamples

set_option realfp.grid.cacheDir "RealFPGridExamples/certs/fast"

section
set_option realfp.grid.fast true

/-- A strict disjunction (the shape of the Flyspeck cases), fast mode from the option. -/
theorem annulus_fast : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    1 / 4 < x ^ 2 + y ^ 2 ∨ x ^ 2 + y ^ 2 < 1 / 2 := by
  interval_grid

/-- A single inequality: fast mode proves it as a one-disjunct format-4 goal. -/
theorem atan_fast : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    Real.arctan (x * y) ≤ 8 / 10 := by
  interval_grid

/-- Hypotheses in the context, a strict goal. -/
theorem hyps_fast (x y : ℝ) (h1 : 0 ≤ x) (h1' : x ≤ 1) (h2 : 0 ≤ y) (h2' : y ≤ 1) :
    x * y - x ^ 2 < 1 / 4 + 1 / 1000 := by
  interval_grid

end

/-- Fast mode for one goal, with its own certificate file. -/
theorem nesbitt_fast : ∀ a ∈ Set.Icc (1 : ℝ) 2, ∀ b ∈ Set.Icc (1 : ℝ) 2, ∀ c ∈ Set.Icc (1 : ℝ) 2,
    7 / 5 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (fast := true) (cert := "certs/fast/nesbitt_fast.cert")

set_option realfp.grid.gpuMinHex 1 in
/-- `(check := auto)` with a threshold of 1 hex digit: the GPU check (axiom
`RealFP.Grid.gpu_check_trusted`) when the tool sees a GPU, else the CPU check (no axiom). The
grid axiom audit allows the GPU axiom in `RealFP.Grid.FastExamples.gpu_*` only. -/
theorem gpu_auto : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    x * y - x ^ 2 ≤ 1 / 4 := by
  interval_grid (fast := true)

end RealFP.Grid.FastExamples

-- which theorems of this file trust the GPU (none without a GPU)
#grid_trust_report
