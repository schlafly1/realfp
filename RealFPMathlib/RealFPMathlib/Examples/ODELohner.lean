/-
Lohner-style ODE enclosures with Taylor steps of order `p` (`docs/ODE.md`). `lohCheck` with a
`loh_cert%` certificate is checked by the kernel (`decide +kernel`); with the search `lohSearch`
inside the checked term, by `native_decide`. The real statements follow from `RealFP.loh_sound`
(standard axioms only, plus `Lean.ofReduceBool` for the `native_decide` ones).

* `cos_sin_one_9` : `cos 1`, `sin 1` to about 9 digits from the harmonic oscillator (kernel,
  order 6, 10 steps).
* `pendulum_T10` : the pendulum `θ'' = -sin θ`, `θ(0) = 1`, `θ'(0) = 0`, at `t = 10` and a bound on
  `[0, 10]` (native, order 4, 200 steps).
* `vanderpol_T10` : Van der Pol (`μ = 1`), `y(0) = 2`, `y'(0) = 0`, at `t = 10` (native, order 4,
  2000 steps). The order-2 box method of `RealFPMathlib.ODE` fails beyond `t ≈ 4.5`.
* `lorenz_T1` : the Lorenz system (`σ = 10`, `ρ = 28`, `β = 8/3`) from `(15, 15, 36)` at `t = 1`
  (native, order 4, 1000 steps).
-/
import RealFPMathlib.ODELohner
import RealFPMathlib.Examples.ODE

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODELohner

/-! ### Harmonic oscillator, kernel -/

def hoFs : List IExpr := ode2Fs (.neg (.var 1))

theorem ho_check : lohCheck hoFs 6 0 (1 / 10) [(1, 1), (0, 0)]
    (loh_cert% hoFs 6 1 8 0 (1 / 10) [(1, 1), (0, 0)] 10) 1
    [(54030230 / 100000000, 54030231 / 100000000), (-84147099 / 100000000, -84147098 / 100000000)]
    [] = true := by
  decide +kernel

/-- Every solution of `y'' = -y`, `y(0) = 1`, `y'(0) = 0` at `t = 1`, to about `10⁻⁸`. -/
theorem harmonic_9 (y v : ℝ → ℝ) (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (-y t) t) (h0 : y 0 = 1) (h1 : v 0 = 0) :
    ((54030230 / 100000000 : ℝ) ≤ y 1 ∧ y 1 ≤ 54030231 / 100000000) ∧
      ((-84147099 / 100000000 : ℝ) ≤ v 1 ∧ v 1 ≤ -84147098 / 100000000) := by
  have h := (loh_sound ho_check (n := 2) rfl (fun s => ![y s, v s]) (by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    exact ode2_field (hy t ht') (by simpa [IExpr.denote] using hv t ht')) (by
    intro i; fin_cases i <;> simp [h0, h1])).1
  have h0' := h 0
  have h1' := h 1
  norm_num at h0' h1' ⊢
  exact ⟨h0', h1'⟩

/-- `cos 1 = 0.5403023058…` and `sin 1 = 0.8414709848…` to `10⁻⁸`. -/
theorem cos_sin_one_9 :
    ((54030230 / 100000000 : ℝ) ≤ Real.cos 1 ∧ Real.cos 1 ≤ 54030231 / 100000000) ∧
    ((84147098 / 100000000 : ℝ) ≤ Real.sin 1 ∧ Real.sin 1 ≤ 84147099 / 100000000) := by
  have h := harmonic_9 Real.cos (fun t => -Real.sin t) (fun t _ => Real.hasDerivAt_cos t)
    (fun t _ => (Real.hasDerivAt_sin t).neg) Real.cos_zero (by simp)
  refine ⟨h.1, ?_, ?_⟩ <;> linarith [h.2.1, h.2.2]

/-! ### Pendulum, native -/

def pendFs : List IExpr := ode2Fs (.neg (.sin (.var 1)))

theorem pendulum_check : lohCheck pendFs 4 0 (1 / 20) [(1, 1), (0, 0)]
    (lohSearch pendFs 4 1 8 0 (1 / 20) [(1, 1), (0, 0)] 200) 10
    [(-99897 / 100000, -99893 / 100000), (-4206 / 100000, -4201 / 100000)]
    [(-101 / 100, 101 / 100), (-97 / 100, 97 / 100)] = true := by
  native_decide

/-- Every solution of the pendulum `θ'' = -sin θ` with `θ(0) = 1`, `θ'(0) = 0`: the state at
`t = 10` to four or five digits, and bounds on the whole range `[0, 10]`. -/
theorem pendulum_T10 (θ ω : ℝ → ℝ) (hθ : ∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt θ (ω t) t)
    (hω : ∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt ω (-Real.sin (θ t)) t) (h0 : θ 0 = 1) (h1 : ω 0 = 0) :
    ((-99897 / 100000 : ℝ) ≤ θ 10 ∧ θ 10 ≤ -99893 / 100000) ∧
    ((-4206 / 100000 : ℝ) ≤ ω 10 ∧ ω 10 ≤ -4201 / 100000) ∧
    ∀ t ∈ Icc (0 : ℝ) 10, ((-101 / 100 : ℝ) ≤ θ t ∧ θ t ≤ 101 / 100) ∧
      ((-97 / 100 : ℝ) ≤ ω t ∧ ω t ≤ 97 / 100) := by
  have h := loh_sound pendulum_check (n := 2) rfl (fun s => ![θ s, ω s]) (by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 10 := by simpa using ht
    exact ode2_field (hθ t ht') (by simpa [IExpr.denote] using hω t ht')) (by
    intro i; fin_cases i <;> simp [h0, h1])
  have e0 := h.1 0
  have e1 := h.1 1
  norm_num at e0 e1 ⊢
  refine ⟨e0, e1, fun t ht ht2 => ?_⟩
  have hI : t ∈ Icc ((0 : ℚ) : ℝ) ((10 : ℚ) : ℝ) := by push_cast; exact ⟨ht, ht2⟩
  have t0 := h.2 (by simp) t hI 0
  have t1 := h.2 (by simp) t hI 1
  norm_num at t0 t1
  exact ⟨t0, t1⟩

/-! ### Van der Pol, native -/

def vdpFs : List IExpr := ode2Fs RealFP.Examples.ODE.vdpG

theorem vanderpol_check : lohCheck vdpFs 4 0 (1 / 200) [(2, 2), (0, 0)]
    (lohSearch vdpFs 4 1 8 0 (1 / 200) [(2, 2), (0, 0)] 2000) 10
    [(-20083409 / 10000000, -20083406 / 10000000), (32906 / 1000000, 32908 / 1000000)] [] = true := by
  native_decide

/-- Every solution of Van der Pol (`μ = 1`) with `y(0) = 2`, `y'(0) = 0`, at `t = 10`. -/
theorem vanderpol_T10 (y v : ℝ → ℝ) (hy : ∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt y (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt v ((1 - y t ^ 2) * v t - y t) t) (h0 : y 0 = 2)
    (h1 : v 0 = 0) :
    ((-20083409 / 10000000 : ℝ) ≤ y 10 ∧ y 10 ≤ -20083406 / 10000000) ∧
      ((32906 / 1000000 : ℝ) ≤ v 10 ∧ v 10 ≤ 32908 / 1000000) := by
  have h := (loh_sound vanderpol_check (n := 2) rfl (fun s => ![y s, v s]) (by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 10 := by simpa using ht
    exact ode2_field (hy t ht') (by
      simpa [IExpr.denote, RealFP.Examples.ODE.vdpG] using hv t ht')) (by
    intro i; fin_cases i <;> simp [h0, h1])).1
  have e0 := h 0
  have e1 := h 1
  norm_num at e0 e1 ⊢
  exact ⟨e0, e1⟩

/-! ### Lorenz, native -/

/-- `x' = σ(y - x)`, `y' = x(ρ - z) - y`, `z' = xy - βz` with `σ = 10`, `ρ = 28`, `β = 8/3`. -/
def lorenzFs : List IExpr :=
  [.mul (.rat 10) (.sub (.var 2) (.var 1)),
   .sub (.mul (.var 1) (.sub (.rat 28) (.var 3))) (.var 2),
   .sub (.mul (.var 1) (.var 2)) (.mul (.rat (8 / 3)) (.var 3))]

theorem lorenz_check : lohCheck lorenzFs 4 0 (1 / 1000) [(15, 15), (15, 15), (36, 36)]
    (lohSearch lorenzFs 4 1 8 0 (1 / 1000) [(15, 15), (15, 15), (36, 36)] 1000) 1
    [(-69454 / 10000, -69453 / 10000), (29971 / 10000, 29972 / 10000),
      (351443 / 10000, 351444 / 10000)] [] = true := by
  native_decide

/-- Every solution of the Lorenz system from `(15, 15, 36)` at `t = 1`. -/
theorem lorenz_T1 (x y z : ℝ → ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (10 * (y t - x t)) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (x t * (28 - z t) - y t) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (x t * y t - 8 / 3 * z t) t)
    (h0 : x 0 = 15) (h1 : y 0 = 15) (h2 : z 0 = 36) :
    ((-69454 / 10000 : ℝ) ≤ x 1 ∧ x 1 ≤ -69453 / 10000) ∧
    ((29971 / 10000 : ℝ) ≤ y 1 ∧ y 1 ≤ 29972 / 10000) ∧
    ((351443 / 10000 : ℝ) ≤ z 1 ∧ z 1 ≤ 351444 / 10000) := by
  have h := (loh_sound lorenz_check (n := 3) rfl (fun s => ![x s, y s, z s]) (by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [odeField, lorenzFs, IExpr.denote] using hx t ht'
    · simpa [odeField, lorenzFs, IExpr.denote] using hy t ht'
    · simpa [odeField, lorenzFs, IExpr.denote] using hz t ht') (by
    intro i; fin_cases i <;> simp [h0, h1, h2])).1
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  norm_num at e0 e1 e2 ⊢
  exact ⟨e0, e1, e2⟩

end RealFP.Examples.ODELohner
