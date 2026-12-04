/-
Tests for the ODE checker: accepted and rejected certificates, and the shape checks.
-/
import RealFPMathlib.ODE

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

end RealFP.Tests.ODE
