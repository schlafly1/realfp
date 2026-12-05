/-
Taylor models with a domain split in the middle of the run (`tmTreeCheck`,
`RealFPMathlib/ODETMCut.lean`); see `docs/ODE.md`.

* `vdp_cut_exu` (native): every Van der Pol solution from `[1.95, 2.05] × [-0.05, 0.05]` exists and
  is unique on `[0, 1]` and `x(1) ∈ [1.4296, 1.5856] × [-0.8203, -0.7420]`. The certificate cuts the
  `u`-domain once (2 leaves, 100 steps; order 12, degree 4); the single Taylor model of
  `vdp_exuTM` needs the wider goal `[1.4295, 1.5868] × [-0.8204, -0.7400]`.
-/
import RealFPMathlib.ODETMCut
import RealFPMathlib.Examples.ODETM

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODETMCut

open RealFP.Examples.ODELohner RealFP.Examples.ODETM

def vdpGoalCut : List (ℚ × ℚ) := [(14296 / 10000, 15856 / 10000), (-8203 / 10000, -7420 / 10000)]

/-- The search output: one domain cut (`rlim0 = 1e-30`, depth 1). -/
def vdpTree : TmTree :=
  tmCutSearch vdpFs 12 4 1 8 0 1 (dyadicSteps (1 / 50) 6) 1e-14 vdpBox 100000 1 1e-30 4 1e3

theorem vdp_cutCheck : tmTreeCheck vdpFs 12 4 0 (dyadicSteps (1 / 50) 6) vdpBox vdpTree 1
    vdpGoalCut [(-3, 3), (-3, 3)] = true := by
  native_decide

/-- For each `x0` in `vdpBox`, the Van der Pol system has a unique solution on `[0, 1]` from `x0`;
it stays in `[-3, 3]²` and `x(1)` is in `vdpGoalCut`. -/
theorem vdp_cut_exu (x0 : Fin 2 → ℝ) (hx0 : InRatBox x0 vdpBox) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField vdpFs t (x t)) t) ∧
      InRatBox (x 1) vdpGoalCut ∧ (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) [(-3, 3), (-3, 3)]) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField vdpFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := tmTree_exists_unique vdp_cutCheck (by simp) vdp_lipTM (n := 2) rfl x0 hx0
  simpa using h

end RealFP.Examples.ODETMCut
