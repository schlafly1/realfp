/-
Verified ODE enclosures (`docs/ODE.md`). `odeCheckC` + `ode_cert%` is checked by the kernel
(`decide +kernel`); `odeCheck` (search inside the checked term) by `native_decide`. The real
statements follow from `RealFP.odeC_sound` / `RealFP.ode_sound` (standard axioms only, plus
`Lean.ofReduceBool` for the `native_decide` ones).

* `exp_one_bounds` : `2.7182 ≤ e ≤ 2.7184` from `x' = x` (kernel, 200 steps).
* `cos_sin_one` : `cos 1`, `sin 1` to 4 digits from the harmonic oscillator (kernel, 100 steps).
* `pendulum_T3` : every solution of `θ'' = -sin θ`, `θ(0) = 1`, `θ'(0) = 0` at `t = 3`, and a
  bound on the whole range `[0, 3]` (native, 3000 steps).
* `vanderpol_T3` : Van der Pol (`μ = 1`), `x(0) = 2`, `x'(0) = 0`, at `t = 3` (native, 2000 steps).
-/
import RealFPMathlib.ODE

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODE

/-! ### `x' = x` -/

theorem exp_check : odeCheckC [.var 1] 2 0 [(1, 1)] (odeGrid 0 1 200)
    (ode_cert% [.var 1] 2 8 0 [(1, 1)] (odeGrid 0 1 200)) 1 [(27182 / 10000, 27184 / 10000)] []
    = true := by
  decide +kernel

/-- Every solution of `x' = x` with `x(0) = 1` has `2.7182 ≤ x(1) ≤ 2.7184`. -/
theorem exp_growth (x : ℝ → ℝ) (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (x t) t) (h0 : x 0 = 1) :
    (27182 / 10000 : ℝ) ≤ x 1 ∧ x 1 ≤ 27184 / 10000 := by
  have h := (odeC_sound exp_check (n := 1) rfl (fun t _ => x t) (by
    intro t ht
    refine hasDerivAt_pi.2 fun i => ?_
    simpa [odeField, IExpr.denote] using hx t (by simpa using ht)) (by
    intro i; simp [h0])).1 0
  norm_num at h ⊢
  exact h

/-- `e = exp 1` in particular. -/
theorem exp_one_bounds : (27182 / 10000 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 27184 / 10000 :=
  exp_growth Real.exp (fun t _ => Real.hasDerivAt_exp t) Real.exp_zero

/-! ### Harmonic oscillator `y'' = -y` -/

theorem ho_check : odeCheckC (ode2Fs (.neg (.var 1))) 2 0 [(1, 1), (0, 0)] (odeGrid 0 1 100)
    (ode_cert% (ode2Fs (.neg (.var 1))) 2 8 0 [(1, 1), (0, 0)] (odeGrid 0 1 100)) 1
    [(5402 / 10000, 5404 / 10000), (-8416 / 10000, -8414 / 10000)] [] = true := by
  decide +kernel

/-- Every solution of `y'' = -y`, `y(0) = 1`, `y'(0) = 0` at `t = 1`. -/
theorem harmonic (y v : ℝ → ℝ) (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (-y t) t) (h0 : y 0 = 1) (h1 : v 0 = 0) :
    ((5402 / 10000 : ℝ) ≤ y 1 ∧ y 1 ≤ 5404 / 10000) ∧
      ((-8416 / 10000 : ℝ) ≤ v 1 ∧ v 1 ≤ -8414 / 10000) := by
  have h := (odeC_sound ho_check (n := 2) rfl (fun s => ![y s, v s]) (by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    exact ode2_field (hy t ht') (by simpa [IExpr.denote] using hv t ht')) (by
    intro i; fin_cases i <;> simp [h0, h1])).1
  have h0' := h 0
  have h1' := h 1
  norm_num at h0' h1' ⊢
  exact ⟨h0', h1'⟩

/-- `cos 1` and `sin 1` to four digits. -/
theorem cos_sin_one : ((5402 / 10000 : ℝ) ≤ Real.cos 1 ∧ Real.cos 1 ≤ 5404 / 10000) ∧
    ((8414 / 10000 : ℝ) ≤ Real.sin 1 ∧ Real.sin 1 ≤ 8416 / 10000) := by
  have h := harmonic Real.cos (fun t => -Real.sin t) (fun t _ => Real.hasDerivAt_cos t)
    (fun t _ => (Real.hasDerivAt_sin t).neg) Real.cos_zero (by simp)
  refine ⟨h.1, ?_, ?_⟩ <;> linarith [h.2.1, h.2.2]

/-! ### Pendulum `θ'' = -sin θ` (native) -/

theorem pendulum_check : odeCheck (ode2Fs (.neg (.sin (.var 1)))) 2 8 0 [(1, 1), (0, 0)]
    (odeGrid 0 3 3000) 3 [(-94876 / 100000, -94874 / 100000), (-29120 / 100000, -29117 / 100000)]
    [(-95 / 100, 10001 / 10000), (-96 / 100, 1 / 1000)] = true := by
  native_decide

/-- Every solution of the pendulum `θ'' = -sin θ` with `θ(0) = 1`, `θ'(0) = 0`: the state at
`t = 3` to four or five digits, and bounds on the whole range `[0, 3]`. -/
theorem pendulum_T3 (θ ω : ℝ → ℝ) (hθ : ∀ t ∈ Icc (0 : ℝ) 3, HasDerivAt θ (ω t) t)
    (hω : ∀ t ∈ Icc (0 : ℝ) 3, HasDerivAt ω (-Real.sin (θ t)) t) (h0 : θ 0 = 1) (h1 : ω 0 = 0) :
    ((-94876 / 100000 : ℝ) ≤ θ 3 ∧ θ 3 ≤ -94874 / 100000) ∧
    ((-29120 / 100000 : ℝ) ≤ ω 3 ∧ ω 3 ≤ -29117 / 100000) ∧
    ∀ t ∈ Icc (0 : ℝ) 3, ((-95 / 100 : ℝ) ≤ θ t ∧ θ t ≤ 10001 / 10000) ∧
      ((-96 / 100 : ℝ) ≤ ω t ∧ ω t ≤ 1 / 1000) := by
  have h := ode_sound pendulum_check (n := 2) rfl (fun s => ![θ s, ω s]) (by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 3 := by simpa using ht
    exact ode2_field (hθ t ht') (by simpa [IExpr.denote] using hω t ht')) (by
    intro i; fin_cases i <;> simp [h0, h1])
  have e0 := h.1 0
  have e1 := h.1 1
  norm_num at e0 e1 ⊢
  refine ⟨e0, e1, fun t ht ht2 => ?_⟩
  have hI : t ∈ Icc ((0 : ℚ) : ℝ) ((3 : ℚ) : ℝ) := by push_cast; exact ⟨ht, ht2⟩
  have t0 := h.2 (by simp) t hI 0
  have t1 := h.2 (by simp) t hI 1
  norm_num at t0 t1
  exact ⟨t0, t1⟩

/-! ### Van der Pol `y'' = (1 - y²) y' - y` (native) -/

/-- The Van der Pol right-hand side, `μ = 1`. -/
def vdpG : IExpr := .sub (.mul (.sub (.rat 1) (.pow (.var 1) 2)) (.var 2)) (.var 1)

theorem vanderpol_check : odeCheck (ode2Fs vdpG) 2 8 0 [(2, 2), (0, 0)] (odeGrid 0 3 2000) 3
    [(-1869 / 1000, -1863 / 1000), (-1031 / 1000, -1011 / 1000)] [] = true := by
  native_decide

/-- Every solution of Van der Pol (`μ = 1`) with `y(0) = 2`, `y'(0) = 0`, at `t = 3`. -/
theorem vanderpol_T3 (y v : ℝ → ℝ) (hy : ∀ t ∈ Icc (0 : ℝ) 3, HasDerivAt y (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 3, HasDerivAt v ((1 - y t ^ 2) * v t - y t) t) (h0 : y 0 = 2)
    (h1 : v 0 = 0) :
    ((-1869 / 1000 : ℝ) ≤ y 3 ∧ y 3 ≤ -1863 / 1000) ∧
      ((-1031 / 1000 : ℝ) ≤ v 3 ∧ v 3 ≤ -1011 / 1000) := by
  have h := (ode_sound vanderpol_check (n := 2) rfl (fun s => ![y s, v s]) (by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 3 := by simpa using ht
    exact ode2_field (hy t ht') (by simpa [IExpr.denote, vdpG] using hv t ht')) (by
    intro i; fin_cases i <;> simp [h0, h1])).1
  have e0 := h 0
  have e1 := h 1
  norm_num at e0 e1 ⊢
  exact ⟨e0, e1⟩

end RealFP.Examples.ODE
