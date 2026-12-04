/-
Tests for the ODE checker: accepted and rejected certificates, and the shape checks.
-/
import RealFPMathlib.ODE
import RealFPMathlib.ODELohner
import Interval64.Kernel.ODEPolyCert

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

end RealFP.Tests.ODE
