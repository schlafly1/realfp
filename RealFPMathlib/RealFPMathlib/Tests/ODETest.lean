/-
Tests for the ODE checker: accepted and rejected certificates, and the shape checks.
-/
import RealFPMathlib.ODE
import RealFPMathlib.ODELohner
import Interval64.Kernel.ODEPolyCert
import Interval64.Kernel.ODETM
import Interval128.ODEPoly
import Interval128.ODESplitCert
import Interval128.ODETMCut
import Interval128.ODETM128

open Interval64.KF

namespace RealFP.Tests.ODE

def hoFs : List IExpr := [.var 2, .neg (.var 1)]

-- accepted: x' = x, e ∈ [2.716, 2.721]
example : odeCheck [.var 1] 2 8 0 [(1, 1)] (odeGrid 0 1 20) 1 [(2716 / 1000, 2721 / 1000)] []
    = true := by decide +kernel
-- rejected: bound too tight for 20 steps
example : odeCheck [.var 1] 2 8 0 [(1, 1)] (odeGrid 0 1 20) 1 [(27183 / 10000, 2721 / 1000)] []
    = false := by decide +kernel
-- rejected: wrong value (e is not in [2, 2.7])
example : odeCheck [.var 1] 2 8 0 [(1, 1)] (odeGrid 0 1 20) 1 [(2, 27 / 10)] [] = false := by
  decide +kernel
-- rejected: final time differs from the grid's last point
example : odeCheck [.var 1] 2 8 0 [(1, 1)] (odeGrid 0 1 20) 2 [(2716 / 1000, 2721 / 1000)] []
    = false := by decide +kernel
-- rejected: grid not increasing
example : odeCheck [.var 1] 2 8 0 [(1, 1)] [1, 1 / 2] (1 / 2) [(0, 10)] [] = false := by
  decide +kernel
-- rejected: wrong number of initial boxes / goal boxes
example : odeCheck hoFs 2 8 0 [(1, 1)] (odeGrid 0 1 4) 1 [(0, 2), (-2, 2)] [] = false := by
  decide +kernel
example : odeCheck hoFs 2 8 0 [(1, 1), (0, 0)] (odeGrid 0 1 4) 1 [(0, 2)] [] = false := by
  decide +kernel
-- the tube contains the start: x' = x on [0, 1], tube [1, 2.8] accepted, [1.5, 2.8] rejected
example : odeCheck [.var 1] 2 8 0 [(1, 1)] (odeGrid 0 1 20) 1 [(2716 / 1000, 2721 / 1000)]
    [(99 / 100, 28 / 10)] = true := by decide +kernel
example : odeCheck [.var 1] 2 8 0 [(1, 1)] (odeGrid 0 1 20) 1 [(2716 / 1000, 2721 / 1000)]
    [(15 / 10, 28 / 10)] = false := by decide +kernel
-- an order-1 run is accepted with a wider goal and agrees with the theorem shape
example : odeCheck [.var 1] 1 8 0 [(1, 1)] (odeGrid 0 1 20) 1 [(26 / 10, 29 / 10)] [] = true := by
  decide +kernel
-- certificate mode
example : odeCheckC [.var 1] 2 0 [(1, 1)] (odeGrid 0 1 20)
    (ode_cert% [.var 1] 2 8 0 [(1, 1)] (odeGrid 0 1 20)) 1 [(2716 / 1000, 2721 / 1000)] [] = true := by
  decide +kernel
-- certificate mode rejects an empty certificate
example : odeCheckC [.var 1] 2 0 [(1, 1)] (odeGrid 0 1 20) [] 1 [(0, 10)] [] = false := by
  decide +kernel

/-! ### Lohner / Taylor-`p` checker (`lohCheck`) -/

-- accepted: x' = x, order 4, 5 steps
example : lohCheck [.var 1] 4 0 (1 / 5) [(1, 1)] (loh_cert% [.var 1] 4 1 8 0 (1 / 5) [(1, 1)] 5) 1
    [(2718 / 1000, 27186 / 10000)] [] = true := by decide +kernel
-- rejected: bound too tight
example : lohCheck [.var 1] 4 0 (1 / 5) [(1, 1)] (loh_cert% [.var 1] 4 1 8 0 (1 / 5) [(1, 1)] 5) 1
    [(271828182 / 100000000, 271828183 / 100000000)] [] = false := by decide +kernel
-- rejected: wrong value
example : lohCheck [.var 1] 4 0 (1 / 5) [(1, 1)] (loh_cert% [.var 1] 4 1 8 0 (1 / 5) [(1, 1)] 5) 1
    [(2, 27 / 10)] [] = false := by decide +kernel
-- rejected: final time is not `t₀ + N·h`
example : lohCheck [.var 1] 4 0 (1 / 5) [(1, 1)] (loh_cert% [.var 1] 4 1 8 0 (1 / 5) [(1, 1)] 5) 2
    [(0, 100)] [] = false := by decide +kernel
-- rejected: order 0
example : lohCheck [.var 1] 0 0 (1 / 5) [(1, 1)] (loh_cert% [.var 1] 1 1 8 0 (1 / 5) [(1, 1)] 5) 1
    [(0, 100)] [] = false := by decide +kernel
-- rejected: wrong number of initial / goal boxes
example : lohCheck hoFs 4 0 (1 / 5) [(1, 1)] [] 0 [(0, 2), (-2, 2)] [] = false := by
  decide +kernel
example : lohCheck hoFs 4 0 (1 / 5) [(1, 1), (0, 0)] [] 0 [(0, 2)] [] = false := by
  decide +kernel
-- no steps: the initial box itself
example : lohCheck hoFs 4 0 (1 / 5) [(1, 1), (0, 0)] [] 0 [(1, 1), (0, 0)] [] = true := by
  decide +kernel
-- order 1 (Euler map, remainder `h·f(B)`) with a wider goal
example : lohCheck [.var 1] 1 0 (1 / 20) [(1, 1)] (loh_cert% [.var 1] 1 1 8 0 (1 / 20) [(1, 1)] 20)
    1 [(25 / 10, 29 / 10)] [] = true := by decide +kernel
-- harmonic oscillator, order 4, 5 steps: cos 1, -sin 1
example : lohCheck hoFs 4 0 (1 / 5) [(1, 1), (0, 0)]
    (loh_cert% hoFs 4 1 8 0 (1 / 5) [(1, 1), (0, 0)] 5) 1
    [(5402 / 10000, 5404 / 10000), (-8416 / 10000, -8414 / 10000)] [] = true := by decide +kernel
-- tube: accepted, and rejected when it misses the start
example : lohCheck [.var 1] 4 0 (1 / 5) [(1, 1)] (loh_cert% [.var 1] 4 1 8 0 (1 / 5) [(1, 1)] 5) 1
    [(2718 / 1000, 27186 / 10000)] [(9 / 10, 3)] = true := by decide +kernel
example : lohCheck [.var 1] 4 0 (1 / 5) [(1, 1)] (loh_cert% [.var 1] 4 1 8 0 (1 / 5) [(1, 1)] 5) 1
    [(2718 / 1000, 27186 / 10000)] [(15 / 10, 3)] = false := by decide +kernel
-- tampered certificates are rejected: a wrong end box, a matrix that is not the inverse
example : lohCheck [.var 1] 4 0 (1 / 5) [(1, 1)]
    ((loh_cert% [.var 1] 4 1 8 0 (1 / 5) [(1, 1)] 5).modifyHead
      fun s => (s.1, [KI.ofRatInterval 5 6], s.2.2)) 1 [(0, 100)] [] = false := by decide +kernel
example : lohCheck [.var 1] 4 0 (1 / 5) [(1, 1)]
    ((loh_cert% [.var 1] 4 1 8 0 (1 / 5) [(1, 1)] 5).modifyHead
      fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, [[2]], [[1]])) 1 [(0, 100)] [] = false := by
  decide +kernel

/-! ### Variable steps (`lohCheckV`) and Jacobian bounds (`lipOK`) -/

-- accepted: x' = x with steps from [1/5, 1/10, 1/20]
example : lohCheckV [.var 1] 4 0 [1 / 5, 1 / 10, 1 / 20] [(1, 1)]
    (loh_certV% [.var 1] 4 1 8 0 1 [1 / 5, 1 / 10, 1 / 20] 1e-3 [(1, 1)] 100) 1
    [(2718 / 1000, 2719 / 1000)] [(9 / 10, 3)] = true := by decide +kernel
-- rejected: wrong final time, too tight a goal
example : lohCheckV [.var 1] 4 0 [1 / 5, 1 / 10, 1 / 20] [(1, 1)]
    (loh_certV% [.var 1] 4 1 8 0 1 [1 / 5, 1 / 10, 1 / 20] 1e-3 [(1, 1)] 100) 2
    [(0, 100)] [] = false := by decide +kernel
example : lohCheckV [.var 1] 4 0 [1 / 5, 1 / 10, 1 / 20] [(1, 1)]
    (loh_certV% [.var 1] 4 1 8 0 1 [1 / 5, 1 / 10, 1 / 20] 1e-3 [(1, 1)] 100) 1
    [(271828182 / 100000000, 271828183 / 100000000)] [] = false := by decide +kernel
-- rejected: a step index outside the step list, a changed step size
example : lohCheckV [.var 1] 4 0 [1 / 5, 1 / 10, 1 / 20] [(1, 1)]
    ((loh_certV% [.var 1] 4 1 8 0 1 [1 / 5, 1 / 10, 1 / 20] 1e-3 [(1, 1)] 100).modifyHead
      fun s => (7, s.2)) 1 [(0, 100)] [] = false := by decide +kernel
example : lohCheckV [.var 1] 4 0 [1 / 5, 1 / 10, 1 / 20] [(1, 1)]
    ((loh_certV% [.var 1] 4 1 8 0 1 [1 / 5, 1 / 10, 1 / 20] 1e-3 [(1, 1)] 100).modifyHead
      fun s => (s.1 + 1, s.2)) 1 [(0, 100)] [] = false := by decide +kernel
-- lipOK: x' = x on [0, 1] × [0, 3]: |f| ≤ 3, |∂f/∂x| ≤ 1
example : lipOK [.var 1] 0 1 [(0, 3)] 1 3 = true := by decide +kernel
example : lipOK [.var 1] 0 1 [(0, 3)] (1 / 2) 3 = false := by decide +kernel
example : lipOK [.var 1] 0 1 [(0, 3)] 1 2 = false := by decide +kernel
example : lipOK [.var 1] 0 1 [(0, 3), (0, 3)] 1 3 = false := by decide +kernel
-- lipOK fails where the field is undefined on the tube (1/x at 0)
example : lipOK [.inv (.var 1)] 0 1 [(-1, 1)] 100 100 = false := by decide +kernel

/-! ### Polynomial fields (`lohCheckP`) -/

-- accepted: x' = x to order 12 with steps from [1/2, 1/4]: e to 10⁻¹⁰
example : lohCheckP [.var 1] 12 0 [1 / 2, 1 / 4] [(1, 1)]
    (loh_certP% [.var 1] 12 1 8 0 1 [1 / 2, 1 / 4] 1e-12 [(1, 1)] 100) 1
    [(27182818284 / 10000000000, 27182818286 / 10000000000)] [(9 / 10, 3)] = true := by
  decide +kernel
-- rejected: a wrong goal, a wrong final time, a changed step, order 0
example : lohCheckP [.var 1] 12 0 [1 / 2, 1 / 4] [(1, 1)]
    (loh_certP% [.var 1] 12 1 8 0 1 [1 / 2, 1 / 4] 1e-12 [(1, 1)] 100) 1
    [(27182818285 / 10000000000, 27182818286 / 10000000000)] [] = false := by decide +kernel
example : lohCheckP [.var 1] 12 0 [1 / 2, 1 / 4] [(1, 1)]
    (loh_certP% [.var 1] 12 1 8 0 1 [1 / 2, 1 / 4] 1e-12 [(1, 1)] 100) 2
    [(0, 100)] [] = false := by decide +kernel
example : lohCheckP [.var 1] 12 0 [1 / 2, 1 / 4] [(1, 1)]
    ((loh_certP% [.var 1] 12 1 8 0 1 [1 / 2, 1 / 4] 1e-12 [(1, 1)] 100).modifyHead
      fun s => (s.1 + 1, s.2)) 1 [(0, 100)] [] = false := by decide +kernel
example : lohCheckP [.var 1] 0 0 [1 / 2, 1 / 4] [(1, 1)]
    (loh_certP% [.var 1] 12 1 8 0 1 [1 / 2, 1 / 4] 1e-12 [(1, 1)] 100) 1
    [(0, 100)] [] = false := by decide +kernel
-- the same certificate for the order-12 checker is rejected at order 2
example : lohCheckP [.var 1] 2 0 [1 / 2, 1 / 4] [(1, 1)]
    (loh_certP% [.var 1] 12 1 8 0 1 [1 / 2, 1 / 4] 1e-12 [(1, 1)] 100) 1
    [(0, 100)] [] = false := by decide +kernel
-- rejected: a field that is not a polynomial
example : lohCheckP [.sin (.var 1)] 4 0 [1 / 2] [(1, 1)] [] 0 [(0, 2)] [] = false := by
  decide +kernel
-- polynomial arithmetic: (y₀ + 2)² - y₀² = 4 y₀ + 4, and d/dy₀ of it is 4
example : pClean (pAdd (pPow (pAdd (pVar 0) (pConst 2)) 2) (pScale (-1) (pPow (pVar 0) 2))) =
    [(4, [1]), (4, [])] := by decide +kernel
example : pDeriv [(4, []), (4, [1])] 0 = [(4, [0])] := by decide +kernel

/-! ### Double-double steps (`lohCheckPD`) and Taylor models (`tmCheckP`), native -/

/-- An untrusted `lohCheckPD` certificate for `x' = x` on `[0, 1]`. -/
def expCertD : List LStepV := lohSearchPD [.var 1] 16 1 8 0 1 [1 / 4, 1 / 8] 1e-18 [(1, 1)] 100

-- accepted: e to 10⁻¹³ (lohCheckP at order 12 gets 10⁻¹⁰ above)
example : lohCheckPD [.var 1] 16 0 [1 / 4, 1 / 8] [(1, 1)] expCertD 1
    [(27182818284590 / 10000000000000, 27182818284591 / 10000000000000)] [(9 / 10, 3)] = true := by
  native_decide
-- rejected: a goal that misses e, a wrong final time, a changed step, order 0
example : lohCheckPD [.var 1] 16 0 [1 / 4, 1 / 8] [(1, 1)] expCertD 1
    [(27182818284591 / 10000000000000, 3)] [] = false := by native_decide
example : lohCheckPD [.var 1] 16 0 [1 / 4, 1 / 8] [(1, 1)] expCertD 2 [(0, 100)] [] = false := by
  native_decide
example : lohCheckPD [.var 1] 16 0 [1 / 4, 1 / 8] [(1, 1)]
    (expCertD.modifyHead fun s => (s.1 + 1, s.2)) 1 [(0, 100)] [] = false := by native_decide
example : lohCheckPD [.var 1] 0 0 [1 / 4, 1 / 8] [(1, 1)] expCertD 1 [(0, 100)] [] = false := by
  native_decide

/-- An untrusted `tmCheckP` certificate for `x' = x` from `[1/2, 3/2]` on `[0, 1]`. -/
def expCertT : List TStepV := tmSearch [.var 1] 12 1 1 8 0 1 [1 / 4, 1 / 8] 1e-14 [(1 / 2, 3 / 2)] 100

-- accepted: x(1) ∈ [e/2, 3e/2] = [1.35914…, 4.07742…]
example : tmCheckP [.var 1] 12 1 0 [1 / 4, 1 / 8] [(1 / 2, 3 / 2)] expCertT 1
    [(1359 / 1000, 4078 / 1000)] [(1 / 4, 5)] = true := by native_decide
-- rejected: a goal inside the true range, a wrong final time, a changed step, order 0
example : tmCheckP [.var 1] 12 1 0 [1 / 4, 1 / 8] [(1 / 2, 3 / 2)] expCertT 1
    [(1360 / 1000, 4078 / 1000)] [] = false := by native_decide
example : tmCheckP [.var 1] 12 1 0 [1 / 4, 1 / 8] [(1 / 2, 3 / 2)] expCertT 2 [(0, 100)] [] =
    false := by native_decide
example : tmCheckP [.var 1] 12 1 0 [1 / 4, 1 / 8] [(1 / 2, 3 / 2)]
    (expCertT.modifyHead fun s => (s.1 + 1, s.2)) 1 [(0, 100)] [] = false := by native_decide
example : tmCheckP [.var 1] 0 1 0 [1 / 4, 1 / 8] [(1 / 2, 3 / 2)] expCertT 1 [(0, 100)] [] =
    false := by native_decide
-- the starting box must match: the certificate does not cover [0, 2]
example : tmCheckP [.var 1] 12 1 0 [1 / 4, 1 / 8] [(0, 2)] expCertT 1 [(1359 / 1000, 4078 / 1000)]
    [] = false := by native_decide

/-! ### Split certificates (`splitCheck`) -/

/-- `x' = x²`. -/
def sqFs : List IExpr := [.pow (.var 1) 2]

/-- Box bisection only (`smode = 0`). -/
def sqSplit0 : SplitCert (List LStepV) :=
  loh_splitP% sqFs 8 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 0.4 0 3

/-- Time cuts and bisection of the enclosure (`smode = 1`). -/
def sqSplit1 : SplitCert (List LStepV) :=
  loh_splitP% sqFs 8 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 0.4 1 3

-- the certificates really split (and the second one cuts in time)
example : splitLeaves sqSplit0 = 3 := by decide +kernel
example : (match sqSplit1 with | .seq .. => true | _ => false) = true := by decide +kernel
-- accepted: x(1) = x₀ / (1 - x₀) ∈ [1/3, 1] for x₀ ∈ [1/4, 1/2]
example : lohSplitCheckP sqFs 8 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)] sqSplit0 1
    [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by decide +kernel
example : lohSplitCheckP sqFs 8 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)] sqSplit1 1
    [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by decide +kernel
-- rejected: a goal that misses x(1) = 1/3, a wider start box, a missing half, a time cut
-- outside [t₀, t₁]
example : lohSplitCheckP sqFs 8 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)] sqSplit0 1
    [(334 / 1000, 1001 / 1000)] [] = false := by decide +kernel
example : lohSplitCheckP sqFs 8 0 (dyadicSteps (1 / 8) 4) [(1 / 5, 1 / 2)] sqSplit0 1
    [(333 / 1000, 1001 / 1000)] [] = false := by decide +kernel
example : lohSplitCheckP sqFs 8 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (match sqSplit0 with | .split d m l _ => .split d m l (.leaf []) | c => c) 1
    [(333 / 1000, 1001 / 1000)] [] = false := by decide +kernel
example : lohSplitCheckP sqFs 8 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (.seq 2 [(0, 2)] sqSplit0 sqSplit0) 1 [(0, 2)] [] = false := by decide +kernel
-- native: the same with Taylor-model and double-double leaves
example : tmSplitCheck sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (tmSplitSearch sqFs 8 2 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 0.4 1 3 0.4) 1
    [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by native_decide
example : lohSplitCheckPD sqFs 8 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (lohSplitSearchPD sqFs 8 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 0.4 0 3 0.4) 1
    [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by native_decide
example : tmSplitCheck sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (tmSplitSearch sqFs 8 2 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 0.4 1 3 0.4) 1
    [(334 / 1000, 1001 / 1000)] [] = false := by native_decide

/-! ### Taylor-model domain splits (`tmTreeCheck`) -/

-- the substitution is exact: u₀² + 3u₁ on u₀ ≤ 0 (u₀ = (v₀ - 1)/2) and on u₁ ≥ 0 (u₁ = (v₁ + 1)/2)
example : tmCutT 0 (-1) [[(1, [2]), (3, [0, 1])]] =
    [[(1 / 4, [2]), (-1 / 2, [1]), (1 / 4, [0]), (3, [0, 1])]] := by decide +kernel
example : tmCutT 1 1 [[(1, [2]), (3, [0, 1])]] = [[(1, [2]), (3 / 2, [0, 1]), (3 / 2, [0, 0])]] := by
  decide +kernel

/-- `x' = x²` from `[1/4, 1/2]` with forced domain cuts (`rlim0 = 1e-30`, depth 2). -/
def sqTree : TmTree :=
  tmCutSearch sqFs 8 2 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 2 1e-30 4 1e3

example : tmTreeSize sqTree = (4, 67) := by native_decide
example : (match sqTree with | .cut .. => true | _ => false) = true := by native_decide
-- accepted
example : tmTreeCheck sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)] sqTree 1
    [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by native_decide
example : tmTreeSplitCheck sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (.split 0 (3 / 8)
      (.leaf (tmCutSearch sqFs 8 2 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 3 / 8)] 100 1 1e-30 4 1e3))
      (.leaf (tmCutSearch sqFs 8 2 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(3 / 8, 1 / 2)] 100 1 1e-30 4 1e3)))
    1 [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by
  native_decide
-- rejected: a goal that misses x(1) = 1/3, a missing half, a wider start box, a tube too small
example : tmTreeCheck sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)] sqTree 1
    [(334 / 1000, 1001 / 1000)] [] = false := by native_decide
example : tmTreeCheck sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (match sqTree with | .cut d l _ => .cut d l .done | c => c) 1
    [(333 / 1000, 1001 / 1000)] [] = false := by native_decide
example : tmTreeCheck sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 5, 1 / 2)] sqTree 1
    [(333 / 1000, 1001 / 1000)] [] = false := by native_decide
example : tmTreeCheck sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)] sqTree 1
    [(333 / 1000, 1001 / 1000)] [(0, 9 / 10)] = false := by native_decide

/-! ### Double-double Taylor models and goals (`ODETM128`) -/

/-- `e` to 27 digits. -/
def eLo : ℚ := 271828182845904523536028747 / 100000000000000000000000000
def eHi : ℚ := 271828182845904523536028748 / 100000000000000000000000000

/-- An order-24 `lohSearchPD` certificate for `x' = x` on `[0, 1]`. -/
def expCertQ : List LStepV := lohSearchPD [.var 1] 24 1 8 0 1 [1 / 8, 1 / 16] 1e-28 [(1, 1)] 100

-- accepted by the double-double goal (width 10⁻²⁶), not by the binary64 output box
example : lohCheckPQ [.var 1] 24 0 [1 / 8, 1 / 16] [(1, 1)] expCertQ 1 [(eLo, eHi)] [(9 / 10, 3)]
    = true := by native_decide
example : lohCheckPD [.var 1] 24 0 [1 / 8, 1 / 16] [(1, 1)] expCertQ 1 [(eLo, eHi)] [(9 / 10, 3)]
    = false := by native_decide
-- rejected: a goal just above e, a wrong final time, a changed step
example : lohCheckPQ [.var 1] 24 0 [1 / 8, 1 / 16] [(1, 1)] expCertQ 1 [(eHi, 3)] [] = false := by
  native_decide
example : lohCheckPQ [.var 1] 24 0 [1 / 8, 1 / 16] [(1, 1)] expCertQ 2 [(0, 100)] [] = false := by
  native_decide
example : lohCheckPQ [.var 1] 24 0 [1 / 8, 1 / 16] [(1, 1)]
    (expCertQ.modifyHead fun s => (s.1 + 1, s.2)) 1 [(0, 100)] [] = false := by native_decide

/-- A `tmSearchD` certificate for `x' = x` from the point `1`, order 24. -/
def expCertTD : List TStepV := tmSearchD [.var 1] 24 1 1 8 0 1 [1 / 8, 1 / 16] 1e-28 [(1, 1)] 100

example : tmCheckPD [.var 1] 24 1 0 [1 / 8, 1 / 16] [(1, 1)] expCertTD 1 [(eLo, eHi)] [(9 / 10, 3)]
    = true := by native_decide
example : tmCheckPD [.var 1] 24 1 0 [1 / 8, 1 / 16] [(1, 1)] expCertTD 1 [(eHi, 3)] [] = false := by
  native_decide

/-- `tmSearchD` from `[1/2, 3/2]`; binary64 certificates (`expCertT`) are accepted as well. -/
def expCertTD2 : List TStepV :=
  tmSearchD [.var 1] 12 1 1 8 0 1 [1 / 4, 1 / 8] 1e-14 [(1 / 2, 3 / 2)] 100

example : tmCheckPD [.var 1] 12 1 0 [1 / 4, 1 / 8] [(1 / 2, 3 / 2)] expCertTD2 1
    [(1359 / 1000, 4078 / 1000)] [(1 / 4, 5)] = true := by native_decide
example : tmCheckPD [.var 1] 12 1 0 [1 / 4, 1 / 8] [(1 / 2, 3 / 2)] expCertT 1
    [(1359 / 1000, 4078 / 1000)] [(1 / 4, 5)] = true := by native_decide
-- rejected: a goal inside the true range, order 0, the wrong start box
example : tmCheckPD [.var 1] 12 1 0 [1 / 4, 1 / 8] [(1 / 2, 3 / 2)] expCertTD2 1
    [(1360 / 1000, 4078 / 1000)] [] = false := by native_decide
example : tmCheckPD [.var 1] 0 1 0 [1 / 4, 1 / 8] [(1 / 2, 3 / 2)] expCertTD2 1 [(0, 100)] [] =
    false := by native_decide
example : tmCheckPD [.var 1] 12 1 0 [1 / 4, 1 / 8] [(0, 2)] expCertTD2 1
    [(1359 / 1000, 4078 / 1000)] [] = false := by native_decide

/-- `x' = x²` from `[1/4, 1/2]`, double-double steps, forced domain cuts. -/
def sqTreeD : TmTree :=
  tmCutSearchD sqFs 8 2 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 2 1e-30 4 1e3

example : tmTreeSize sqTreeD = (4, 67) := by native_decide
example : tmTreeCheckD sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)] sqTreeD 1
    [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by native_decide
example : tmTreeCheckD sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)] sqTreeD 1
    [(334 / 1000, 1001 / 1000)] [] = false := by native_decide
example : tmTreeCheckD sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (match sqTreeD with | .cut d l _ => .cut d l .done | c => c) 1
    [(333 / 1000, 1001 / 1000)] [] = false := by native_decide
example : tmTreeSplitCheckD sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (.split 0 (3 / 8)
      (.leaf (tmCutSearchD sqFs 8 2 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 3 / 8)] 100 1 1e-30 4 1e3))
      (.leaf (tmCutSearchD sqFs 8 2 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(3 / 8, 1 / 2)] 100 1 1e-30 4 1e3)))
    1 [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by
  native_decide
example : tmSplitCheckD sqFs 8 2 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (tmSplitSearchD sqFs 8 2 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 0.4 1 3 0.4) 1
    [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by native_decide
example : lohSplitCheckPQ sqFs 8 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (lohSplitSearchPD sqFs 8 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 0.4 0 3 0.4) 1
    [(333 / 1000, 1001 / 1000)] [(0, 2)] = true := by native_decide
example : lohSplitCheckPQ sqFs 8 0 (dyadicSteps (1 / 8) 4) [(1 / 4, 1 / 2)]
    (lohSplitSearchPD sqFs 8 1 8 0 1 (dyadicSteps (1 / 8) 4) 1e-10 [(1 / 4, 1 / 2)] 100 0.4 0 3 0.4) 1
    [(334 / 1000, 1001 / 1000)] [] = false := by native_decide

end RealFP.Tests.ODE
