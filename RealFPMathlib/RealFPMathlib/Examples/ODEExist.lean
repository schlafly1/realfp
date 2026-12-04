/-
Existence, uniqueness and enclosure from one checked certificate with variable steps
(`lohCheckV`) and a checked Jacobian bound on the tube (`lipOK`); see `docs/ODE.md`.

* `harmonic_exu` (kernel): `y'' = -y`, `y(0) = 1`, `y'(0) = 0` has a solution on `[0, 1]`, it is
  unique there, and its value at `1` is `(cos 1, -sin 1)` to about `10⁻⁷`.
* `pendulum_exu` (native): the pendulum `θ'' = -sin θ`, `θ(0) = 1`, `θ'(0) = 0` has a unique
  solution on `[0, 10]`; its state at `t = 10` and bounds on `[0, 10]`.
-/
import RealFPMathlib.ODEExist
import RealFPMathlib.Examples.ODELohner

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODEExist

open RealFP.Examples.ODELohner

/-! ### Harmonic oscillator, kernel -/

theorem ho_checkV : lohCheckV hoFs 6 0 [1 / 4, 1 / 8, 1 / 16] [(1, 1), (0, 0)]
    (loh_certV% hoFs 6 1 8 0 1 [1 / 4, 1 / 8, 1 / 16] 1e-9 [(1, 1), (0, 0)] 100) 1
    [(5403022 / 10000000, 5403024 / 10000000), (-8414711 / 10000000, -8414709 / 10000000)]
    [(-2, 2), (-2, 2)] = true := by
  decide +kernel

theorem ho_lip : lipOK hoFs 0 1 [(-2, 2), (-2, 2)] 1 2 = true := by
  decide +kernel

/-- `y'' = -y`, `y(0) = 1`, `y'(0) = 0` (as the system `x = (y, y')`): there is a solution on
`[0, 1]`, it is the only one, it stays in `[-2, 2]²`, and `x(1)` is in the stated box. -/
theorem harmonic_exu :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![1, 0] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField hoFs t (x t)) t) ∧
      InRatBox (x 1) [(5403022 / 10000000, 5403024 / 10000000),
        (-8414711 / 10000000, -8414709 / 10000000)] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) [(-2, 2), (-2, 2)]) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField hoFs t (y t)) t) →
        y 0 = ![1, 0] → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := lohV_exists_unique ho_checkV (by simp) ho_lip (n := 2) rfl ![1, 0] (by
    intro i; fin_cases i <;> simp)
  simpa using h

/-! ### Pendulum, native -/

theorem pend_checkV : lohCheckV pendFs 4 0 (dyadicSteps 1 10) [(1, 1), (0, 0)]
    (lohSearchV pendFs 4 1 8 0 10 (dyadicSteps 1 10) 1e-6 [(1, 1), (0, 0)] 100000) 10
    [(-99896 / 100000, -99894 / 100000), (-4204 / 100000, -4202 / 100000)]
    [(-101 / 100, 101 / 100), (-97 / 100, 97 / 100)] = true := by
  native_decide

theorem pend_lip : lipOK pendFs 0 10 [(-101 / 100, 101 / 100), (-97 / 100, 97 / 100)] 1 1 = true := by
  decide +kernel

/-- The pendulum `θ'' = -sin θ`, `θ(0) = 1`, `θ'(0) = 0` (as `x = (θ, θ')`): there is a solution on
`[0, 10]`, it is the only one, it stays in `[-1.01, 1.01] × [-0.97, 0.97]`, and `x(10)` is in the
stated box. -/
theorem pendulum_exu :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![1, 0] ∧
      (∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt x (odeField pendFs t (x t)) t) ∧
      InRatBox (x 10) [(-99896 / 100000, -99894 / 100000), (-4204 / 100000, -4202 / 100000)] ∧
      (∀ t ∈ Icc (0 : ℝ) 10, InRatBox (x t) [(-101 / 100, 101 / 100), (-97 / 100, 97 / 100)]) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt y (odeField pendFs t (y t)) t) →
        y 0 = ![1, 0] → EqOn y x (Icc (0 : ℝ) 10) := by
  have h := lohV_exists_unique pend_checkV (by simp) pend_lip (n := 2) rfl ![1, 0] (by
    intro i; fin_cases i <;> simp)
  simpa using h

end RealFP.Examples.ODEExist
