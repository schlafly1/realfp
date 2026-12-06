import RealFPGrid
open Real

/-! Fast-mode worked example (docs/Flyspeck.md): three public Flyspeck inequalities
(github.com/flyspeck/flyspeck, text_formalization/nonlinear) stated as theorems, all proved by
plain `interval_grid` under `set_option realfp.grid.fast true`. Run from RealFPMathlib/:
  lake lean ../experimental/grid-flyspeck-bench/FastFlyspeck.lean
(certificates cached in RealFPMathlib/.realfp-grid-cache/), then raise the trust level with
  ../scripts/grid_recheck_cpu.sh ../experimental/grid-flyspeck-bench/FastFlyspeck.lean -/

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

/-- Flyspeck 6789182745: `dih_y y1 y2 y3 2 y5 y6 < 1.109` (with margin 1/2000). -/
theorem fs_6789182745 : ∀ y1 ∈ Set.Icc (2:ℝ) (252/100), ∀ y2 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y3 ∈ Set.Icc (2:ℝ) (252/100), ∀ y5 ∈ Set.Icc (301/100:ℝ) (3237/1000),
    ∀ y6 ∈ Set.Icc (301/100:ℝ) (3237/1000),
    dihX (y1^2) (y2^2) (y3^2) 4 (y5^2) (y6^2) < 1109/1000 - 1/2000 := by
  intro y1 h1 y2 h2 y3 h3 y5 h5 y6 h6; simp only [dihX, dX, d4X]; interval_grid

/-- Flyspeck 2485876245b: `delta4_y > 0 ∨ delta_y < 0` (with margins 1/100), a disjunction. -/
theorem fs_2485876245b : ∀ y1 ∈ Set.Icc (2:ℝ) (252/100), ∀ y2 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y3 ∈ Set.Icc (2:ℝ) (252/100), ∀ y4 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y5 ∈ Set.Icc (301/100:ℝ) (504/100), ∀ y6 ∈ Set.Icc (2:ℝ) (301/100),
    1/100 < d4X (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2) ∨
      dX (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2) < -1/100 := by
  intro y1 h1 y2 h2 y3 h3 y4 h4 y5 h5 y6 h6; simp only [dX, d4X]; interval_grid

/-- Flyspeck 7175074394: `delta_y > 20 ∨ 4 x1 delta_y < 0.110186 delta4_y²` (y4 = y6 = 2; margin
1/1000). -/
theorem fs_7175074394 : ∀ y1 ∈ Set.Icc (2:ℝ) (252/100), ∀ y2 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y3 ∈ Set.Icc (2:ℝ) (252/100), ∀ y5 ∈ Set.Icc (301/100:ℝ) (3237/1000),
    20 + 1/1000 < dX (y1^2) (y2^2) (y3^2) 4 (y5^2) 4 ∨
    4 * (y1^2 * dX (y1^2) (y2^2) (y3^2) 4 (y5^2) 4) <
      110186/1000000 * d4X (y1^2) (y2^2) (y3^2) 4 (y5^2) 4 ^ 2 - 1/1000 := by
  intro y1 h1 y2 h2 y3 h3 y5 h5; simp only [dX, d4X]; interval_grid

#grid_trust_report
