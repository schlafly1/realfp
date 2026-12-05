/-
Long ODE runs (native; the file builds in about 18 minutes); optional library `RealFPMathlibSlow`. See
`docs/ODE.md`.

* `lorenz_exuD20`: double-double Taylor steps (`lohCheckPD`, order 24, 4906 adaptive steps;
  about 10 minutes). The Lorenz system from `(15, 15, 36)` has a unique solution on `[0, 20]` and `x(20)`
  is within about `10⁻¹²` of the 80-digit reference (computed width about `7·10⁻¹⁵`). Plain
  `lohCheckP` (binary64 only) reaches width `3·10⁻³` at `t = 20`.
* `lorenz_exuTM`: Taylor models (`tmCheckP`, order 12, degree 3; about 6 minutes). For every
  starting point in the cube of side `10⁻³` around `(15, 15, 36)`, the solution on `[0, 2]` is
  unique and `x(2)` is in a box of width about `10⁻²` (computed width `8.1·10⁻³`, sampled hull
  `8.09·10⁻³`; plain `lohCheckP` gives `1.6·10⁻²`).
-/
import RealFPMathlib.Examples.ODEPoly128
import RealFPMathlib.Examples.ODETM

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODELong

open RealFP.Examples.ODELohner RealFP.Examples.ODEPoly128

/-- The goal box at `t = 20`: the reference value `± 10⁻¹²`. -/
def lorenzGoalD20 : List (ℚ × ℚ) :=
  [(14304146251275 / 1000000000000, 14304146251278 / 1000000000000),
    (9579369077481 / 1000000000000, 9579369077484 / 1000000000000),
    (39038325167738 / 1000000000000, 39038325167741 / 1000000000000)]

theorem lorenz_checkD20 : lohCheckPD lorenzFs 24 0 (dyadicSteps (1 / 50) 6)
    [(15, 15), (15, 15), (36, 36)]
    (lohSearchPD lorenzFs 24 1 8 0 20 (dyadicSteps (1 / 50) 6) 1e-26
      [(15, 15), (15, 15), (36, 36)] 1000000) 20 lorenzGoalD20 lorenzTubeL = true := by
  native_decide

theorem lorenz_lipL20 : lipOK lorenzFs 0 20 lorenzTubeL 30 900 = true := by
  decide +kernel

/-- The Lorenz system from `(15, 15, 36)` has a solution on `[0, 20]`, it is the only one, it
stays in `lorenzTubeL`, and `x(20)` is in `lorenzGoalD20`. -/
theorem lorenz_exuD20 :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![15, 15, 36] ∧
      (∀ t ∈ Icc (0 : ℝ) 20, HasDerivAt x (odeField lorenzFs t (x t)) t) ∧
      InRatBox (x 20) lorenzGoalD20 ∧ (∀ t ∈ Icc (0 : ℝ) 20, InRatBox (x t) lorenzTubeL) ∧
      ∀ y : ℝ → Fin 3 → ℝ, (∀ t ∈ Icc (0 : ℝ) 20, HasDerivAt y (odeField lorenzFs t (y t)) t) →
        y 0 = ![15, 15, 36] → EqOn y x (Icc (0 : ℝ) 20) := by
  have h := lohPD_exists_unique lorenz_checkD20 (by simp [lorenzTubeL]) lorenz_lipL20 (n := 3) rfl
    ![15, 15, 36] (by intro i; fin_cases i <;> simp)
  simpa using h

/-- The cube of side `10⁻³` around `(15, 15, 36)`. -/
def lorenzBoxW : List (ℚ × ℚ) :=
  [(15 - 1 / 2000, 15 + 1 / 2000), (15 - 1 / 2000, 15 + 1 / 2000), (36 - 1 / 2000, 36 + 1 / 2000)]

def lorenzGoalTM : List (ℚ × ℚ) :=
  [(34356 / 10000, 34438 / 10000), (52995 / 10000, 53102 / 10000), (156178 / 10000, 156307 / 10000)]

theorem lorenz_checkTM : tmCheckP lorenzFs 12 3 0 (dyadicSteps (1 / 50) 6) lorenzBoxW
    (tmSearch lorenzFs 12 3 1 8 0 2 (dyadicSteps (1 / 50) 6) 1e-14 lorenzBoxW 1000000) 2
    lorenzGoalTM lorenzTubeL = true := by
  native_decide

/-- For each starting point `x0` in `lorenzBoxW`, the Lorenz system has a unique solution on
`[0, 2]` from `x0`, it stays in `lorenzTubeL`, and `x(2)` is in `lorenzGoalTM`. -/
theorem lorenz_exuTM (x0 : Fin 3 → ℝ) (hx0 : InRatBox x0 lorenzBoxW) :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 2, HasDerivAt x (odeField lorenzFs t (x t)) t) ∧
      InRatBox (x 2) lorenzGoalTM ∧ (∀ t ∈ Icc (0 : ℝ) 2, InRatBox (x t) lorenzTubeL) ∧
      ∀ y : ℝ → Fin 3 → ℝ, (∀ t ∈ Icc (0 : ℝ) 2, HasDerivAt y (odeField lorenzFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 2) := by
  have h := tmP_exists_unique lorenz_checkTM (by simp [lorenzTubeL]) lorenz_lipL2 (n := 3) rfl
    x0 hx0
  simpa using h

end RealFP.Examples.ODELong
