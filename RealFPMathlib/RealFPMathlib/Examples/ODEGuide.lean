/-
Worked examples for the user guide in `docs/ODE.md` (every snippet there is taken from this file).

* `log_exu` (kernel): the logistic equation `x' = x (1 - x)` from `x₀ ∈ [0.30, 0.35]` has a
  unique solution on `[0, 1]` and `x(1) ∈ [0.537, 0.597]` (`lohCheckP`, certificate by `loh_certP%`).
* `duff_exu` (native): Duffing `y'' = -y - y³` from `[0.9, 1.1] × [-0.1, 0.1]` has a unique
  solution on `[0, 1]` and `x(1) ∈ [0.13, 0.34] × [-1.40, -1.00]` (Taylor model, `tmCheckP`).
* `duff_cut_exu` (native): the same with a Taylor-model domain cut (`tmTreeCheck`).
* `duff_split_exu` (native): the same with an initial-box split (`tmSplitCheck`).
-/
import Interval128.ODESplit
import RealFPMathlib.ODEPolyExist
import RealFPMathlib.ODETMExist
import RealFPMathlib.ODESplit
import RealFPMathlib.ODETMCut
import Interval64.Kernel.ODEPolyCert

open Interval64.KF RealFP Set

namespace RealFP.Examples.ODEGuide

/-! ### 1. A polynomial system, kernel mode -/

/-- `x' = x (1 - x)`; `var 0` is `t`, `var 1` is `x`. -/
def logFs : List IExpr := [.mul (.var 1) (.sub (.rat 1) (.var 1))]

def logBox : List (ℚ × ℚ) := [(3 / 10, 7 / 20)]
def logGoal : List (ℚ × ℚ) := [(537 / 1000, 597 / 1000)]
def logTube : List (ℚ × ℚ) := [(0, 1)]

/-- Order 8, steps `1/4, 1/8, 1/16, 1/32`, certificate inserted by `loh_certP%`. -/
theorem log_check : lohCheckP logFs 8 0 (dyadicSteps (1 / 4) 3) logBox
    (loh_certP% logFs 8 1 8 0 1 (dyadicSteps (1 / 4) 3) 1e-10 logBox 100) 1 logGoal logTube =
    true := by
  decide +kernel

theorem log_lip : lipOK logFs 0 1 logTube 2 2 = true := by
  decide +kernel

theorem log_exu (x0 : Fin 1 → ℝ) (hx0 : InRatBox x0 logBox) :
    ∃ x : ℝ → Fin 1 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField logFs t (x t)) t) ∧
      InRatBox (x 1) logGoal ∧ (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) logTube) ∧
      ∀ y : ℝ → Fin 1 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField logFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := lohP_exists_unique log_check (by simp [logTube]) log_lip (n := 1) rfl x0 hx0
  simpa using h

/-! ### 2. A second-order equation, Taylor model, native mode -/

/-- `y'' = -y - y³` as a first-order system for `(y, y')`. -/
def duffFs : List IExpr := ode2Fs (.neg (.add (.var 1) (.pow (.var 1) 3)))

def duffBox : List (ℚ × ℚ) := [(9 / 10, 11 / 10), (-1 / 10, 1 / 10)]
def duffGoal : List (ℚ × ℚ) := [(13 / 100, 34 / 100), (-140 / 100, -100 / 100)]
def duffTube : List (ℚ × ℚ) := [(-2, 2), (-2, 2)]
def duffSteps : List ℚ := dyadicSteps (1 / 20) 6

/-- Order 12, degree 4, search inside the checked term. -/
theorem duff_check : tmCheckP duffFs 12 4 0 duffSteps duffBox
    (tmSearch duffFs 12 4 1 8 0 1 duffSteps 1e-14 duffBox 10000) 1 duffGoal duffTube = true := by
  native_decide

theorem duff_lip : lipOK duffFs 0 1 duffTube 16 16 = true := by
  decide +kernel

theorem duff_exu (x0 : Fin 2 → ℝ) (hx0 : InRatBox x0 duffBox) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField duffFs t (x t)) t) ∧
      InRatBox (x 1) duffGoal ∧ (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) duffTube) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField duffFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := tmP_exists_unique duff_check (by simp [duffTube]) duff_lip (n := 2) rfl x0 hx0
  simpa using h

/-! ### 3. The same problem with a domain cut and with an initial-box split -/

/-- Taylor-model tree: at most one cut per path (`depth = 1`), `rlim0 = 1e-30` cuts at once. -/
def duffTree : TmTree :=
  tmCutSearch duffFs 12 4 1 8 0 1 duffSteps 1e-14 duffBox 10000 1 1e-30 4 1e3

theorem duff_cutCheck : tmTreeCheck duffFs 12 4 0 duffSteps duffBox duffTree 1 duffGoal duffTube =
    true := by
  native_decide

theorem duff_cut_exu (x0 : Fin 2 → ℝ) (hx0 : InRatBox x0 duffBox) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField duffFs t (x t)) t) ∧
      InRatBox (x 1) duffGoal ∧ (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) duffTube) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField duffFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := tmTree_exists_unique duff_cutCheck (by simp [duffTube]) duff_lip (n := 2) rfl x0 hx0
  simpa using h

/-- Initial-box split: leaves are Taylor-model runs, `wmax = 1/4`, `wcap = 1/2`, `smode = 0`, `depth = 2`. -/
def duffSplit : SplitCert (List TStepV) :=
  tmSplitSearch duffFs 12 4 1 8 0 1 duffSteps 1e-14 duffBox 10000 0.25 0 2 0.5

theorem duff_splitCheck : tmSplitCheck duffFs 12 4 0 duffSteps duffBox duffSplit 1 duffGoal
    duffTube = true := by
  native_decide

theorem duff_split_exu (x0 : Fin 2 → ℝ) (hx0 : InRatBox x0 duffBox) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField duffFs t (x t)) t) ∧
      InRatBox (x 1) duffGoal ∧ (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) duffTube) ∧
      ∀ y : ℝ → Fin 2 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField duffFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := tmSplit_exists_unique duff_splitCheck (by simp [duffTube]) duff_lip (n := 2) rfl x0 hx0
  simpa using h

/-! ### 4. Choosing the goal: print the search's final box -/

/-- Decimal view of a rational box. -/
def showBox (b : List (ℚ × ℚ)) : List (Float × Float) :=
  b.map fun p => (Float.ofInt p.1.num / p.1.den.toFloat, Float.ofInt p.2.num / p.2.den.toFloat)

-- `#eval showBox (ratBox (tmSearch duffFs 12 4 1 8 0 1 duffSteps 1e-14 duffBox 10000).getLast!.2.2.1)`
-- prints the box the search ends in; round it outward to get `duffGoal`. For a split or cut
-- certificate use `splitHull` / `tmTreeHull`.
#eval (splitLeaves duffSplit, splitSteps duffSplit)
#eval showBox (splitHull (·.2.2.1) duffSplit)
#eval showBox (tmTreeHull duffTree (duffBox.map fun _ => KI.ofRat 0))

end RealFP.Examples.ODEGuide
