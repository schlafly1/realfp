/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel tests for `RealFP.zeta`, `RealFP.besselJ0`, and `RealFP.besselJ1`,
including pole handling, out-of-range fallback, symmetry, and `interval` tactic tests.
-/
import RealFPMathlib.Extensions.Zeta
import RealFPMathlib.Extensions.Bessel
import RealFPMathlib.Front

open Interval64 Interval64.KF Interval64.Zeta Interval64.Bessel RealFP

namespace RealFP.ZetaBesselTests

private def same (X Y : KI) : Bool := X.lo == Y.lo && X.hi == Y.hi

private def encloses (X : KI) (y : Rat) : Bool :=
  match Spec.bitsToRat? (UInt64.ofNat X.lo), Spec.bitsToRat? (UInt64.ofNat X.hi) with
  | some a, some b => decide (a ≤ y ∧ y ≤ b)
  | _, _ => false

theorem zeta_poles_and_domain :
    same (zetaK (KI.ofRat 1)) KI.whole = true ∧
    same (zetaK (KI.ofRat 0)) KI.whole = true ∧
    same (zetaK (KI.ofRat (-1))) KI.whole = true ∧
    same (zetaK (KI.ofRatInterval (1/2) 2)) KI.whole = true ∧
    same (zetaK (KI.ofRatInterval 1 2)) KI.whole = true ∧
    same (zetaK (KI.ofRatInterval (-2) 0)) KI.whole = true := by
  decide +kernel

theorem zeta_values_and_large :
    encloses (zetaK (KI.ofRat 2)) (1644934 / 1000000) = false ∧
    same (zetaK (KI.ofRat 2)) KI.whole = false ∧
    same (zetaK (KI.ofRat 3)) KI.whole = false ∧
    encloses (zetaK (KI.ofRat 64)) 1 = true ∧
    encloses (zetaK (KI.ofRat 100)) 1 = true := by
  decide +kernel

theorem bessel_exact_and_fallback :
    encloses (besselJ0K (KI.ofRat 0)) 1 = true ∧
    encloses (besselJ1K (KI.ofRat 0)) 0 = true ∧
    same (besselJ0K (KI.ofRat 40)) unitKI = true ∧
    same (besselJ1K (KI.ofRat (-50))) unitKI = true ∧
    same (besselJ0K (KI.ofRatInterval 30 35)) unitKI = true ∧
    same (besselJ1K (KI.ofRatInterval (-35) (-30))) unitKI = true := by
  decide +kernel

theorem bessel_negative_symmetry :
    (0.76519 : ℝ) < besselJ0 (-1) ∧ besselJ0 (-1) < (0.76520 : ℝ) ∧
    (-0.44006 : ℝ) < besselJ1 (-1) ∧ besselJ1 (-1) < (-0.44005 : ℝ) := by
  interval

theorem zeta_near_pole_sound :
    (100.57 : ℝ) < zeta (1.01 : ℝ) ∧ zeta (1.01 : ℝ) < (100.58 : ℝ) := by
  interval

theorem besselJ0_moderate_x :
    (-0.24594 : ℝ) < besselJ0 10 ∧ besselJ0 10 < (-0.24593 : ℝ) := by
  interval

end RealFP.ZetaBesselTests
