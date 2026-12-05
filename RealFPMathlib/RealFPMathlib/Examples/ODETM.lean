/-
Taylor models for wide initial boxes (`tmCheckP`, `RealFPMathlib/ODETM.lean`); see
`docs/ODE.md`.

* `vdp_exuTM` (native): every Van der Pol solution starting in the box `[1.95, 2.05] × [-0.05,
  0.05]` exists and is unique on `[0, 1]`, and `x(1)` is in `[1.4295, 1.5868] × [-0.8204,
  -0.7400]`. Order 12, Taylor-model degree 4, 50 steps. Plain `lohCheckP` (an interval box with
  a Lohner matrix) gives a wider box here (see `docs/ODE.md`).
* `ho_exuTM` (native): the harmonic oscillator from the box `[0.5, 1.5] × [-0.5, 0.5]` to
  `t = 10`; the computed box (width `1.38`) is the exact hull, so the goal is that hull plus `10⁻³`.
-/
import RealFPMathlib.ODETMExist
import RealFPMathlib.Examples.ODELohner

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODETM

open RealFP.Examples.ODELohner

def vdpBox : List (ℚ × ℚ) := [(39 / 20, 41 / 20), (-1 / 20, 1 / 20)]

def vdpGoalTM : List (ℚ × ℚ) := [(14295 / 10000, 15868 / 10000), (-8204 / 10000, -7400 / 10000)]

theorem vdp_checkTM : tmCheckP vdpFs 12 4 0 (dyadicSteps (1 / 50) 6) vdpBox
    (tmSearch vdpFs 12 4 1 8 0 1 (dyadicSteps (1 / 50) 6) 1e-14 vdpBox 100000) 1 vdpGoalTM
    [(-3, 3), (-3, 3)] = true := by
  native_decide

theorem vdp_lipTM : lipOK vdpFs 0 1 [(-3, 3), (-3, 3)] 20 30 = true := by
  decide +kernel

/-- For each starting point `x0` in `vdpBox`, the Van der Pol system `y'' = (1 - y²) y' - y` has a
solution on `[0, 1]` from `x0`, it is the only one, it stays in `[-3, 3]²`, and `x(1)` is in
`vdpGoalTM`. -/
theorem vdp_exuTM (x0 : Fin 2 → ℝ) (hx0 : InRatBox x0 vdpBox) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField vdpFs t (x t)) t) ∧
      InRatBox (x 1) vdpGoalTM ∧ (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) [(-3, 3), (-3, 3)]) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField vdpFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := tmP_exists_unique vdp_checkTM (by simp) vdp_lipTM (n := 2) rfl x0 hx0
  simpa using h

def hoBox : List (ℚ × ℚ) := [(1 / 2, 3 / 2), (-1 / 2, 1 / 2)]

def hoGoalTM : List (ℚ × ℚ) := [(-1531 / 1000, -147 / 1000), (-148 / 1000, 1236 / 1000)]

theorem ho_checkTM : tmCheckP hoFs 12 1 0 (dyadicSteps (1 / 10) 6) hoBox
    (tmSearch hoFs 12 1 1 8 0 10 (dyadicSteps (1 / 10) 6) 1e-14 hoBox 100000) 10 hoGoalTM
    [(-3, 3), (-3, 3)] = true := by
  native_decide

theorem ho_lipTM : lipOK hoFs 0 10 [(-3, 3), (-3, 3)] 1 3 = true := by
  decide +kernel

/-- For each starting point in `hoBox`, `y'' = -y` has a unique solution on `[0, 10]`, it stays
in `[-3, 3]²`, and `x(10)` is in `hoGoalTM`. -/
theorem ho_exuTM (x0 : Fin 2 → ℝ) (hx0 : InRatBox x0 hoBox) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt x (odeField hoFs t (x t)) t) ∧
      InRatBox (x 10) hoGoalTM ∧ (∀ t ∈ Icc (0 : ℝ) 10, InRatBox (x t) [(-3, 3), (-3, 3)]) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt y (odeField hoFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 10) := by
  have h := tmP_exists_unique ho_checkTM (by simp) ho_lipTM (n := 2) rfl x0 hx0
  simpa using h

end RealFP.Examples.ODETM
