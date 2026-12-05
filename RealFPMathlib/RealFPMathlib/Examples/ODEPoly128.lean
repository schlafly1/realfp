/-
Double-double Taylor steps (`lohCheckPD`, `RealFPMathlib/ODEPoly128.lean`); see `docs/ODE.md`.

The certificate format is that of `lohCheckP`, but the checker evaluates the Taylor polynomial at
the box centre and the affine Lohner update in `Interval128`, so rounding stays near `10⁻¹⁵`
instead of growing with the step count. The long run (`t = 20`) is in `RealFPMathlibSlow.ODELong`.

* `lorenz_exuD2` (native): the Lorenz system from `(15, 15, 36)` has a unique solution on `[0, 2]`
  and `x(2)` is within about `10⁻¹³` of the 80-digit reference (computed width about `2·10⁻¹⁵`).
-/
import RealFPMathlib.ODEPoly128Exist
import RealFPMathlib.Examples.ODELohner

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODEPoly128

open RealFP.Examples.ODELohner

/-- A box holding the Lorenz solution from `(15, 15, 36)` for `t ∈ [0, 60]`. -/
def lorenzTubeL : List (ℚ × ℚ) := [(-25, 25), (-30, 30), (0, 50)]

/-- The goal box at `t = 2`: the reference value `± 10⁻¹³`. -/
def lorenzGoalD2 : List (ℚ × ℚ) :=
  [(34397214644395 / 10000000000000, 34397214644398 / 10000000000000),
    (53048525843951 / 10000000000000, 53048525843954 / 10000000000000),
    (156242850390162 / 10000000000000, 156242850390165 / 10000000000000)]

theorem lorenz_checkD2 : lohCheckPD lorenzFs 16 0 (dyadicSteps (1 / 50) 6)
    [(15, 15), (15, 15), (36, 36)]
    (lohSearchPD lorenzFs 16 1 8 0 2 (dyadicSteps (1 / 50) 6) 1e-18
      [(15, 15), (15, 15), (36, 36)] 100000) 2 lorenzGoalD2 lorenzTubeL = true := by
  native_decide

theorem lorenz_lipL2 : lipOK lorenzFs 0 2 lorenzTubeL 30 900 = true := by
  decide +kernel

/-- The Lorenz system from `(15, 15, 36)` has a solution on `[0, 2]`, it is the only one, it
stays in `lorenzTubeL`, and `x(2)` is in `lorenzGoalD2`. -/
theorem lorenz_exuD2 :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![15, 15, 36] ∧
      (∀ t ∈ Icc (0 : ℝ) 2, HasDerivAt x (odeField lorenzFs t (x t)) t) ∧
      InRatBox (x 2) lorenzGoalD2 ∧ (∀ t ∈ Icc (0 : ℝ) 2, InRatBox (x t) lorenzTubeL) ∧
      ∀ y : ℝ → Fin 3 → ℝ, (∀ t ∈ Icc (0 : ℝ) 2, HasDerivAt y (odeField lorenzFs t (y t)) t) →
        y 0 = ![15, 15, 36] → EqOn y x (Icc (0 : ℝ) 2) := by
  have h := lohPD_exists_unique lorenz_checkD2 (by simp [lorenzTubeL]) lorenz_lipL2 (n := 3) rfl
    ![15, 15, 36] (by intro i; fin_cases i <;> simp)
  simpa using h

end RealFP.Examples.ODEPoly128
