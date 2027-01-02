/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Fast kernel-checked unit tests for the PDE Burgers checkers (`decide +kernel`, standard axioms only).
-/
import RealFPMathlib.PDE.BurgersCert
import RealFPMathlib.PDE.NavierStokes2DCert

namespace RealFP.Tests.PDE

open RealFP RealFP.PDE

private def sinInit8 : List (ℚ × ℚ) := (1, 1) :: List.replicate 7 (0, 0)

private noncomputable def cert_short : BurgersIntPrecomp × List (List II × List II) :=
  burgers_cert% (mkRat 1 2) (mkRat 1 20) 8 3 1 4 (10 ^ 12) sinInit8

-- Accepted: 4 steps at ν = 0.5, T = 0.2, N = 8
theorem burgers_short_ok :
    burgersCertCheck (mkRat 1 2) (mkRat 1 20) 8 3 1 (10 ^ 12) sinInit8
      ([(mkRat 89 100, mkRat 92 100), (mkRat (-10) 100, mkRat (-5) 100)] ++ List.replicate 6 (-1, 1))
      cert_short = true := by
  decide +kernel

-- Rejected: target bound too tight / misses true solution
theorem burgers_short_reject_tight :
    burgersCertCheck (mkRat 1 2) (mkRat 1 20) 8 3 1 (10 ^ 12) sinInit8
      ([(mkRat 95 100, mkRat 99 100)] ++ List.replicate 7 (-1, 1))
      cert_short = false := by
  decide +kernel

-- Rejected: invalid viscosity ν = 0
theorem burgers_reject_zero_nu :
    burgersCertCheck 0 (mkRat 1 20) 8 3 1 (10 ^ 12) sinInit8
      (List.replicate 8 (-1, 1)) cert_short = false := by
  decide +kernel

-- Rejected: invalid decay exponent s = 1 (needs s ≥ 2)
theorem burgers_reject_small_s :
    burgersCertCheck (mkRat 1 2) (mkRat 1 20) 8 1 1 (10 ^ 12) sinInit8
      (List.replicate 8 (-1, 1)) cert_short = false := by
  decide +kernel

-- Rejected: tampered step box in certificate
theorem burgers_reject_tampered :
    burgersCertCheck (mkRat 1 2) (mkRat 1 20) 8 3 1 (10 ^ 12) sinInit8
      (List.replicate 8 (-1, 1))
      (cert_short.1, (List.replicate 8 iiZero, List.replicate 8 iiZero) :: cert_short.2.tail)
      = false := by
  decide +kernel

/-! ### 2D Navier–Stokes vorticity kernel unit tests (M = 4, 2 steps) -/

private def nsInit4 : List (ℚ × ℚ) :=
  (mkRat 1 10, mkRat 1 10) :: List.replicate 3 (0, 0) ++
  (mkRat 1 10, mkRat 1 10) :: List.replicate 11 (0, 0)

set_option maxRecDepth 20000 in
private noncomputable def ns_cert_short : NS2DPrecomp × List (List II × List II) :=
  ns2d_cert% (mkRat 1 2) (mkRat 1 20) 4 3 (mkRat 1 100) 2 (10 ^ 12) nsInit4

-- Accepted: 2 steps at ν = 0.5, T = 0.1, M = 4 (w(1,1)(0.1) ≈ 0.09048, w(1,2)(0.1) > 0)
theorem ns2d_short_ok :
    ns2dCertCheck (mkRat 1 2) (mkRat 1 20) 4 3 (mkRat 1 100) (10 ^ 12) nsInit4
      ([(mkRat 89 1000, mkRat 92 1000), (mkRat 1 100000, mkRat 1 100)] ++ List.replicate 14 (-1, 1))
      ns_cert_short = true := by
  decide +kernel

-- Rejected: target bound misses w(1,1)(0.1) ≈ 0.0905
theorem ns2d_short_reject_tight :
    ns2dCertCheck (mkRat 1 2) (mkRat 1 20) 4 3 (mkRat 1 100) (10 ^ 12) nsInit4
      ([(mkRat 95 1000, mkRat 99 1000)] ++ List.replicate 15 (-1, 1))
      ns_cert_short = false := by
  decide +kernel

-- Rejected: invalid viscosity ν = 0
theorem ns2d_reject_zero_nu :
    ns2dCertCheck 0 (mkRat 1 20) 4 3 (mkRat 1 100) (10 ^ 12) nsInit4
      (List.replicate 16 (-1, 1)) ns_cert_short = false := by
  decide +kernel

-- Rejected: invalid decay exponent s = 2 (2D requires s ≥ 3)
theorem ns2d_reject_small_s :
    ns2dCertCheck (mkRat 1 2) (mkRat 1 20) 4 2 (mkRat 1 100) (10 ^ 12) nsInit4
      (List.replicate 16 (-1, 1)) ns_cert_short = false := by
  decide +kernel

-- Rejected: tampered step box in certificate
theorem ns2d_reject_tampered :
    ns2dCertCheck (mkRat 1 2) (mkRat 1 20) 4 3 (mkRat 1 100) (10 ^ 12) nsInit4
      (List.replicate 16 (-1, 1))
      (ns_cert_short.1, (List.replicate 16 iiZero, List.replicate 16 iiZero) :: ns_cert_short.2.tail)
      = false := by
  decide +kernel

end RealFP.Tests.PDE
