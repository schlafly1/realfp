import RealFPGrid
open Real

/-! Fast-mode worked example (docs/Flyspeck.md): Flyspeck 8293089898, a big case (about 9·10⁷
leaves, a 112 MB certificate). Under fast mode `interval_grid` searches it on the GPU (breadth
first, no monotonicity nodes) and checks the certificate on the GPU (axiom
`RealFP.Grid.gpu_check_trusted`); `scripts/grid_recheck_cpu.sh` rechecks it on the CPU from the
cache. Run from RealFPMathlib/ with a CUDA build of realfp-grid:
  lake lean ../experimental/grid-flyspeck-bench/FastFlyspeck8293.lean -/

namespace FS
/-- Flyspeck `delta_x` (sphere.hl). -/
noncomputable def dX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1*x4*(-x1+x2+x3-x4+x5+x6) + x2*x5*(x1-x2+x3+x4-x5+x6) + x3*x6*(x1+x2-x3+x4+x5-x6)
    - x2*x3*x4 - x1*x3*x5 - x1*x2*x6 - x4*x5*x6
/-- Flyspeck `delta_x4`. -/
noncomputable def d4X (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x2*x3 - x1*x4 + x2*x5 + x3*x6 - x5*x6 + x1*(-x1+x2+x3-x4+x5+x6)
/-- Flyspeck `dihatn_x = π/2 + atn(-Δ4/√(4 x1 Δ))` (sphere.hl); equals `dih_x` when `Δ > 0`,
`x1 > 0` (Flyspeck `dih_x_dihatn_x`, fs_functional_equation.hl). -/
noncomputable def dihX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  π / 2 + Real.arctan (-d4X x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * dX x1 x2 x3 x4 x5 x6))
end FS
open FS
set_option maxHeartbeats 0
namespace FS
noncomputable def dihY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := dihX (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2)
noncomputable def ly (y : ℝ) : ℝ := 1 - (y - 2) / (52/100)
noncomputable def const1 : ℝ := (3 * Real.arccos (1/3) - π) / π
/-- Flyspeck `taum` (sphere.hl) with `dihatn` for `dih`. -/
noncomputable def taum (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (dihY y1 y2 y3 y4 y5 y6 + dihY y2 y3 y1 y5 y6 y4 + dihY y3 y1 y2 y6 y4 y5 - π) * (1 + const1)
  - const1 * (ly y1 * dihY y1 y2 y3 y4 y5 y6 + ly y2 * dihY y2 y3 y1 y5 y6 y4 + ly y3 * dihY y3 y1 y2 y6 y4 y5)
end FS

set_option realfp.grid.fast true
set_option trace.interval true

/-- Flyspeck 8293089898: `4 x1 delta_y < 0.833 delta4_y² ∨ taum > -0.026` (margins 1/1000 and
1/10000; `dihatn` for `dih`), y1..y4, y6 ∈ [2, 2.52], y5 ∈ [3.01, 3.9]. First-order leaves for
both disjuncts (fast mode's default order 1). -/
theorem fs_8293089898 : ∀ y1 ∈ Set.Icc (2:ℝ) (252/100), ∀ y2 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y3 ∈ Set.Icc (2:ℝ) (252/100), ∀ y4 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y5 ∈ Set.Icc (301/100:ℝ) (39/10), ∀ y6 ∈ Set.Icc (2:ℝ) (252/100),
    4 * (y1^2 * dX (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2)) <
        833/1000 * d4X (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2) ^ 2 - 1/1000 ∨
      -26/1000 + 1/10000 < taum y1 y2 y3 y4 y5 y6 := by
  intro y1 h1 y2 h2 y3 h3 y4 h4 y5 h5 y6 h6; simp only [taum, dihY, ly, const1, dihX, dX, d4X]
  interval_grid

#grid_trust_report
