import RealFPGrid
open Real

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
set_option trace.interval true
set_option trace.interval true
set_option maxHeartbeats 0
set_option maxHeartbeats 0
-- 6789182745: dih_y y1 y2 y3 2 y5 y6 < 1.109 (proved: ≤ 1.109 - 1/2000)
local macro "G6789" : term => `(∀ y1 ∈ Set.Icc (2:ℝ) (252/100), ∀ y2 ∈ Set.Icc (2:ℝ) (252/100),
  ∀ y3 ∈ Set.Icc (2:ℝ) (252/100), ∀ y5 ∈ Set.Icc (301/100:ℝ) (3237/1000), ∀ y6 ∈ Set.Icc (301/100:ℝ) (3237/1000),
  dihX (y1^2) (y2^2) (y3^2) 4 (y5^2) (y6^2) ≤ 1109/1000 - 1/2000)
example : G6789 := by
  intro y1 h1 y2 h2 y3 h3 y5 h5 y6 h6; simp only [dihX, dX, d4X]; interval_grid (tool := none) (mono := true) (orders := "0")
example : G6789 := by
  intro y1 h1 y2 h2 y3 h3 y5 h5 y6 h6; simp only [dihX, dX, d4X]; interval_grid (tool := none) (mono := true) (orders := "1")
example : G6789 := by
  intro y1 h1 y2 h2 y3 h3 y5 h5 y6 h6; simp only [dihX, dX, d4X]; interval_grid (tool := cpu) (taylor := 1)
example : G6789 := by
  intro y1 h1 y2 h2 y3 h3 y5 h5 y6 h6; simp only [dihX, dX, d4X]; interval_grid (tool := cpu)
