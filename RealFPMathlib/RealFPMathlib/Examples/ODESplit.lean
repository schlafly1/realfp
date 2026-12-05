/-
Split certificates (`splitCheck`, `RealFPMathlib/ODESplit.lean`); see `docs/ODE.md`.

* `sq_split_exu` (kernel): for every `x₀ ∈ [1/4, 1/2]`, `x' = x²` has a unique solution on
  `[0, 1]` from `x₀`, and `x(1) ∈ [0.333, 1.001]` (exact range `[1/3, 1]`). The certificate cuts
  the initial box into 3 pieces (`loh_splitP%`, order 8).
* `vdp_split_exu` (native): every Van der Pol solution from `[1.75, 2.25] × [-0.25, 0.25]`
  (side 0.5) exists and is unique on `[0, 1]`, and `x(1) ∈ [1.082, 1.873] × [-1.043, -0.625]`.
  64 pieces with `lohCheckP` leaves (order 12); computed hull widths 0.790, 0.417 against the
  sampled hull 0.782, 0.405 (one Taylor model: 0.869, 0.532; one `lohCheckP` box: 2.31, 10.9).
-/
import RealFPMathlib.ODESplit
import Interval128.ODESplitCert
import RealFPMathlib.Examples.ODETM

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODESplit

def sqFs : List IExpr := [.pow (.var 1) 2]

theorem sq_splitCheck : lohSplitCheckP sqFs 8 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (loh_splitP% sqFs 8 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 0.4 0 3) 1
    [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by
  decide +kernel

theorem sq_lip : lipOK sqFs 0 1 [(0, 2)] 4 4 = true := by
  decide +kernel

/-- For every `x₀ ∈ [1/4, 1/2]`, `x' = x²` has a unique solution on `[0, 1]` from `x₀`; it stays
in `[0, 2]` and `x(1) ∈ [0.333, 1.001]`. -/
theorem sq_split_exu (x0 : Fin 1 → ℝ) (hx0 : InRatBox x0 [(1 / 4, 1 / 2)]) :
    ∃ x : ℝ → Fin 1 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField sqFs t (x t)) t) ∧
      InRatBox (x 1) [(333 / 1000, 1001 / 1000)] ∧ (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) [(0, 2)]) ∧
      ∀ y : ℝ → Fin 1 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField sqFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := lohSplitP_exists_unique sq_splitCheck (by simp) sq_lip (n := 1) rfl x0 hx0
  simpa using h

open RealFP.Examples.ODELohner in
theorem vdp_splitCheck : lohSplitCheckP vdpFs 12 0 (dyadicSteps (1 / 100) 6)
    [(7 / 4, 9 / 4), (-1 / 4, 1 / 4)]
    (lohSplitSearchP vdpFs 12 1 8 0 1 (dyadicSteps (1 / 100) 6) 1e-14
      [(7 / 4, 9 / 4), (-1 / 4, 1 / 4)] 100000 0.1 0 6 0.1) 1
    [(1082 / 1000, 1873 / 1000), (-1043 / 1000, -625 / 1000)] [(-3, 3), (-3, 3)] = true := by
  native_decide

open RealFP.Examples.ODELohner in
/-- For every `x₀ ∈ [1.75, 2.25] × [-0.25, 0.25]`, the Van der Pol system has a unique solution on
`[0, 1]` from `x₀`; it stays in `[-3, 3]²` and `x(1) ∈ [1.082, 1.873] × [-1.043, -0.625]`. -/
theorem vdp_split_exu (x0 : Fin 2 → ℝ) (hx0 : InRatBox x0 [(7 / 4, 9 / 4), (-1 / 4, 1 / 4)]) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField vdpFs t (x t)) t) ∧
      InRatBox (x 1) [(1082 / 1000, 1873 / 1000), (-1043 / 1000, -625 / 1000)] ∧
      (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) [(-3, 3), (-3, 3)]) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField vdpFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := lohSplitP_exists_unique vdp_splitCheck (by simp)
    RealFP.Examples.ODETM.vdp_lipTM (n := 2) rfl x0 hx0
  simpa using h

end RealFP.Examples.ODESplit
