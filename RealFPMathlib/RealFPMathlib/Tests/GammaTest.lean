/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel tests for the Gamma and log-Gamma enclosures, including poles and negative arguments.
-/
import RealFPMathlib.Extensions.Gamma
import RealFPMathlib.Front

open Interval64 Interval64.KF Interval64.Gamma RealFP

namespace RealFP.GammaTests

private def same (X Y : KI) : Bool := X.lo == Y.lo && X.hi == Y.hi

private def encloses (X : KI) (y : Rat) : Bool :=
  match Spec.bitsToRat? (UInt64.ofNat X.lo), Spec.bitsToRat? (UInt64.ofNat X.hi) with
  | some a, some b => decide (a ≤ y ∧ y ≤ b)
  | _, _ => false

theorem poles :
    same (gammaK (KI.ofRat 0)) KI.whole = true ∧
    same (gammaK (KI.ofRat (-1))) KI.whole = true ∧
    same (gammaK (KI.ofRat (-170))) KI.whole = true ∧
    same (gammaK (KI.ofRatInterval (-3/2) (-1/2))) KI.whole = true ∧
    same (gammaK (KI.ofRatInterval (-1/2) (1/2))) KI.whole = true ∧
    same (gammaK (KI.ofRatInterval 0 1)) KI.whole = true ∧
    same (lgammaK (KI.ofRat 0)) KI.whole = true ∧
    same (lgammaK (KI.ofRatInterval (-1/2) 1)) KI.whole = true := by
  decide +kernel

theorem integers_and_signs :
    encloses (gammaK (KI.ofRat 1)) 1 = true ∧
    encloses (gammaK (KI.ofRat 2)) 1 = true ∧
    encloses (gammaK (KI.ofRat 5)) 24 = true ∧
    encloses (lgammaK (KI.ofRat 1)) 0 = true ∧
    encloses (gammaK (KI.ofRat (-1/2))) (-3544907/1000000) = false ∧
    same (gammaK (KI.ofRat (-1/2))) KI.whole = false ∧
    same (gammaK (KI.ofRatInterval (-7/4) (-5/4))) KI.whole = false := by
  decide +kernel

theorem negative_interval :
    ∀ x ∈ Set.Icc (-7/4 : ℝ) (-5/4), 2 ≤ Real.Gamma x ∧ Real.Gamma x ≤ 5 := by
  interval

theorem near_minimum :
    ∀ x ∈ Set.Icc (1.45 : ℝ) 1.47, 0.8854 ≤ Real.Gamma x ∧ Real.Gamma x ≤ 0.8857 := by
  interval

theorem log_gamma_interval :
    ∀ x ∈ Set.Icc (1 : ℝ) 2, -0.13 ≤ lgamma x ∧ lgamma x ≤ 0.000000000001 := by
  interval

example : gammaK (KI.ofRat 0) = KI.whole := by decide +kernel

end RealFP.GammaTests
