/-
High-order Taylor enclosures for polynomial fields (`lohCheckP`, `RealFPMathlib/ODEPoly.lean`);
see `docs/ODE.md`.

* `harmonic_exuP` (kernel): `y'' = -y`, `y(0) = 1`, `y'(0) = 0` has a unique solution on `[0, 1]`,
  and `x(1) = (cos 1, -sin 1)` to `10⁻⁹` (order 10, steps `1/4` and `1/8`).
* `lorenz_T10` (native): every solution of the Lorenz system from `(15, 15, 36)` is, at `t = 10`,
  in a box of width about `3·10⁻⁵` (order 16, adaptive steps; the computed enclosure has width
  about `2·10⁻⁶`).
* `lorenz_exu10` (native): the same solution exists, is unique and stays in a stated box on
  `[0, 10]`.
-/
import RealFPMathlib.ODEPolyExist
import RealFPMathlib.Examples.ODEExist
import Interval64.Kernel.ODEPolyCert

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODEPoly

open RealFP.Examples.ODELohner

/-! ### Harmonic oscillator, kernel -/

theorem ho_checkP : lohCheckP hoFs 10 0 [1 / 4, 1 / 8] [(1, 1), (0, 0)]
    (loh_certP% hoFs 10 1 8 0 1 [1 / 4, 1 / 8] 1e-12 [(1, 1), (0, 0)] 100) 1
    [(540302305 / 1000000000, 540302306 / 1000000000),
      (-841470985 / 1000000000, -841470984 / 1000000000)]
    [(-2, 2), (-2, 2)] = true := by
  decide +kernel

/-- `y'' = -y`, `y(0) = 1`, `y'(0) = 0` (as `x = (y, y')`): there is a solution on `[0, 1]`, it
is the only one, it stays in `[-2, 2]²`, and `x(1)` is in the stated box. -/
theorem harmonic_exuP :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![1, 0] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField hoFs t (x t)) t) ∧
      InRatBox (x 1) [(540302305 / 1000000000, 540302306 / 1000000000),
        (-841470985 / 1000000000, -841470984 / 1000000000)] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) [(-2, 2), (-2, 2)]) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField hoFs t (y t)) t) →
        y 0 = ![1, 0] → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := lohP_exists_unique ho_checkP (by simp) RealFP.Examples.ODEExist.ho_lip (n := 2) rfl
    ![1, 0] (by intro i; fin_cases i <;> simp)
  simpa using h

/-! ### Lorenz to `t = 10`, native -/

/-- The goal box at `t = 10`. -/
def lorenzGoal10 : List (ℚ × ℚ) :=
  [(-5909820 / 1000000, -5909793 / 1000000), (-11341420 / 1000000, -11341390 / 1000000),
    (9080165 / 1000000, 9080190 / 1000000)]

/-- A box holding the solution on `[0, 10]`. -/
def lorenzTube : List (ℚ × ℚ) := [(-20, 20), (-25, 25), (5, 45)]

theorem lorenz_checkP10 : lohCheckP lorenzFs 16 0 (dyadicSteps (1 / 50) 6)
    [(15, 15), (15, 15), (36, 36)]
    (lohSearchP lorenzFs 16 1 8 0 10 (dyadicSteps (1 / 50) 6) 1e-16
      [(15, 15), (15, 15), (36, 36)] 100000) 10 lorenzGoal10 lorenzTube = true := by
  native_decide

theorem lorenz_lip : lipOK lorenzFs 0 10 lorenzTube 25 700 = true := by
  decide +kernel

/-- Every solution of the Lorenz system (`σ = 10`, `ρ = 28`, `β = 8/3`) from `(15, 15, 36)`,
at `t = 10`. -/
theorem lorenz_T10 (x y z : ℝ → ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt x (10 * (y t - x t)) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt y (x t * (28 - z t) - y t) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt z (x t * y t - 8 / 3 * z t) t)
    (h0 : x 0 = 15) (h1 : y 0 = 15) (h2 : z 0 = 36) :
    ((-5909820 / 1000000 : ℝ) ≤ x 10 ∧ x 10 ≤ -5909793 / 1000000) ∧
    ((-11341420 / 1000000 : ℝ) ≤ y 10 ∧ y 10 ≤ -11341390 / 1000000) ∧
    ((9080165 / 1000000 : ℝ) ≤ z 10 ∧ z 10 ≤ 9080190 / 1000000) := by
  have h := (lohP_sound (n := 3) rfl lorenz_checkP10 (fun s => ![x s, y s, z s]) (by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 10 := by simpa using ht
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [odeField, lorenzFs, IExpr.denote] using hx t ht'
    · simpa [odeField, lorenzFs, IExpr.denote] using hy t ht'
    · simpa [odeField, lorenzFs, IExpr.denote] using hz t ht') (by
    intro i; fin_cases i <;> simp [h0, h1, h2])).1
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  simp only [lorenzGoal10] at e0 e1 e2
  norm_num at e0 e1 e2 ⊢
  exact ⟨e0, e1, e2⟩

/-- The Lorenz system from `(15, 15, 36)` has a solution on `[0, 10]`, it is the only one, it
stays in `lorenzTube`, and its value at `10` is in `lorenzGoal10`. -/
theorem lorenz_exu10 :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![15, 15, 36] ∧
      (∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt x (odeField lorenzFs t (x t)) t) ∧
      InRatBox (x 10) lorenzGoal10 ∧ (∀ t ∈ Icc (0 : ℝ) 10, InRatBox (x t) lorenzTube) ∧
      ∀ y : ℝ → Fin 3 → ℝ, (∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt y (odeField lorenzFs t (y t)) t) →
        y 0 = ![15, 15, 36] → EqOn y x (Icc (0 : ℝ) 10) := by
  have h := lohP_exists_unique lorenz_checkP10 (by simp [lorenzTube]) lorenz_lip (n := 3) rfl
    ![15, 15, 36] (by intro i; fin_cases i <;> simp)
  simpa using h

end RealFP.Examples.ODEPoly
