/-
Double-double Taylor models and double-double output boxes (`Interval128/ODETM128.lean`,
`RealFPMathlib/ODETM128Cut.lean`); see `docs/ODE.md`.

* `lorenz_exuQ1` (native, about 70 s with `lorenz_checkPD_floor`): the Lorenz solution from `(15, 15, 36)` exists and is
  unique on `[0, 1]`, and `x(1)` is within `10⁻²⁴` of the high-precision reference (goal width
  `2.1·10⁻²⁴`; the computed double-double box has width `2.2·10⁻²⁶`). `lohCheckPD` with the same
  certificate cannot prove this goal: its output box is binary64 (width `7·10⁻¹⁵`)
  (`lorenz_checkPD_floor`).
* `vdp_exuTMD` (native): `vdp_exuTM` with the double-double Taylor-model checker `tmCheckPD`.
-/
import RealFPMathlib.ODETM128Cut
import RealFPMathlib.Examples.ODEPoly128
import RealFPMathlib.Examples.ODETM

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODE128

open RealFP.Examples.ODELohner RealFP.Examples.ODEPoly128 RealFP.Examples.ODETM

/-- The goal box at `t = 1`: the reference value (`scripts/lorenz_reference.py`; two mpmath
Taylor-series runs agree to 40 digits) `± 10⁻²⁴`. -/
def lorenzGoalQ1 : List (ℚ × ℚ) :=
  [(-69453541599034593197304824 / 10000000000000000000000000,
      -69453541599034593197304803 / 10000000000000000000000000),
    (29971546266290307394410007 / 10000000000000000000000000,
      29971546266290307394410028 / 10000000000000000000000000),
    (351443503057224191779666138 / 10000000000000000000000000,
      351443503057224191779666159 / 10000000000000000000000000)]

/-- The certificate: `lohSearchPD` at order 24 (236 steps). -/
def lorenzCertQ1 : List LStepV :=
  lohSearchPD lorenzFs 24 1 8 0 1 (dyadicSteps (1 / 50) 6) 1e-26 [(15, 15), (15, 15), (36, 36)]
    100000

theorem lorenz_checkQ1 : lohCheckPQ lorenzFs 24 0 (dyadicSteps (1 / 50) 6)
    [(15, 15), (15, 15), (36, 36)] lorenzCertQ1 1 lorenzGoalQ1 lorenzTubeL = true := by
  native_decide

/-- The binary64 output box of `lohCheckPD` is too wide for this goal. -/
theorem lorenz_checkPD_floor : lohCheckPD lorenzFs 24 0 (dyadicSteps (1 / 50) 6)
    [(15, 15), (15, 15), (36, 36)] lorenzCertQ1 1 lorenzGoalQ1 lorenzTubeL = false := by
  native_decide

theorem lorenz_lipL1 : lipOK lorenzFs 0 1 lorenzTubeL 30 900 = true := by
  decide +kernel

/-- The Lorenz system from `(15, 15, 36)` has a solution on `[0, 1]`, it is the only one, it
stays in `lorenzTubeL`, and `x(1)` is in `lorenzGoalQ1` (width `2.1·10⁻²⁴`). -/
theorem lorenz_exuQ1 :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![15, 15, 36] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField lorenzFs t (x t)) t) ∧
      InRatBox (x 1) lorenzGoalQ1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) lorenzTubeL) ∧
      ∀ y : ℝ → Fin 3 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField lorenzFs t (y t)) t) →
        y 0 = ![15, 15, 36] → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := lohPQ_exists_unique lorenz_checkQ1 (by simp [lorenzTubeL]) lorenz_lipL1 (n := 3) rfl
    ![15, 15, 36] (by intro i; fin_cases i <;> simp)
  simpa using h

theorem vdp_checkTMD : tmCheckPD vdpFs 12 4 0 (dyadicSteps (1 / 50) 6) vdpBox
    (tmSearchD vdpFs 12 4 1 8 0 1 (dyadicSteps (1 / 50) 6) 1e-14 vdpBox 100000) 1 vdpGoalTM
    [(-3, 3), (-3, 3)] = true := by
  native_decide

/-- `vdp_exuTM` through the double-double Taylor-model checker. -/
theorem vdp_exuTMD (x0 : Fin 2 → ℝ) (hx0 : InRatBox x0 vdpBox) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField vdpFs t (x t)) t) ∧
      InRatBox (x 1) vdpGoalTM ∧ (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) [(-3, 3), (-3, 3)]) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField vdpFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := tmPD_exists_unique vdp_checkTMD (by simp) vdp_lipTM (n := 2) rfl x0 hx0
  simpa using h

end RealFP.Examples.ODE128
