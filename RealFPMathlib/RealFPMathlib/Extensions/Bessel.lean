/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Soundness of `Interval64.Bessel.besselJ0K` and `Interval64.Bessel.besselJ1K` against
Mathlib's `Complex.besselJ`, and `@[realfp_fn]` registration of `RealFP.besselJ0`
and `RealFP.besselJ1`.

All proofs are fully kernel-checked with only the standard three Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import RealFPMathlib.Registry
import RealFPMathlib.Transc
import RealFPMathlib.IntervalSound
import RealFPMathlib.Ext
import Interval64.Bessel

namespace RealFP

open Interval64 Interval64.Spec Interval64.Transc Interval64.Gamma Interval64.Bessel Interval64.KF
open Interval64Proofs.Value Real Filter Topology

/-- Real-valued Bessel function of the first kind `J_n(x) = Re(Complex.besselJ n x)`
for integer order `n : ℕ`. -/
noncomputable def besselJ (n : ℕ) (x : ℝ) : ℝ := (Complex.besselJ (n : ℂ) (x : ℂ)).re

/-- Real-valued Bessel function `J_0(x)`. -/
noncomputable def besselJ0 (x : ℝ) : ℝ := besselJ 0 x

/-- Real-valued Bessel function `J_1(x)`. -/
noncomputable def besselJ1 (x : ℝ) : ℝ := besselJ 1 x

namespace BesselProof

/-! ### Power series identity `J_n(x) = (x/2)^n * ∑' k, (-1)^k * (x^2/4)^k / (k! * (n+k)!)` -/

private noncomputable def besselTerm (n : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  u ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (n + k) : ℝ))

private lemma besselTerm_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ besselTerm n u k := by
  unfold besselTerm; positivity

private lemma besselTerm_zero (n : ℕ) (u : ℝ) :
    besselTerm n u 0 = 1 / (Nat.factorial n : ℝ) := by
  simp [besselTerm]

private lemma besselTerm_succ (n : ℕ) (u : ℝ) (k : ℕ) :
    besselTerm n u (k + 1) = besselTerm n u k * u / (((k + 1) * (n + k + 1) : ℕ) : ℝ) := by
  unfold besselTerm
  rw [pow_succ, Nat.factorial_succ k, show n + (k + 1) = (n + k) + 1 by omega,
      Nat.factorial_succ (n + k)]
  push_cast
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnk : ((n + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have hnkf : (Nat.factorial (n + k) : ℝ) ≠ 0 := by positivity
  field_simp [hk, hnk, hkf, hnkf]

theorem summable_besselTerm (n : ℕ) (u : ℝ) : Summable (fun k : ℕ => besselTerm n |u| k) := by
  have hexp : Summable (fun k : ℕ => |u| ^ k / (Nat.factorial k : ℝ)) :=
    Real.summable_pow_div_factorial |u|
  refine Summable.of_nonneg_of_le (fun k => besselTerm_nonneg n (abs_nonneg u) k) (fun k => ?_) hexp
  unfold besselTerm
  have h1 : (1 : ℝ) ≤ (Nat.factorial (n + k) : ℝ) := by exact_mod_cast Nat.factorial_pos (n + k)
  have hkf : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hkf (by positivity)) hkf]
  have hpow : 0 ≤ |u| ^ k := pow_nonneg (abs_nonneg u) k
  calc |u| ^ k * (Nat.factorial k : ℝ)
      = (|u| ^ k * (Nat.factorial k : ℝ)) * 1 := (mul_one _).symm
    _ ≤ (|u| ^ k * (Nat.factorial k : ℝ)) * (Nat.factorial (n + k) : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hpow hkf.le)
    _ = |u| ^ k * ((Nat.factorial k : ℝ) * (Nat.factorial (n + k) : ℝ)) := by ring

theorem summable_alt_besselTerm (n : ℕ) (u : ℝ) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * besselTerm n u k) := by
  refine Summable.of_norm ?_
  refine (summable_besselTerm n u).congr fun k => ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, besselTerm,
    abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial k : ℝ) * (Nat.factorial (n + k) : ℝ))]

private lemma complex_besselJ_eq_ofReal (n : ℕ) (x : ℝ) :
    Complex.besselJ (n : ℂ) (x : ℂ) =
      (((x / 2) ^ n * ∑' k : ℕ, (-1 : ℝ) ^ k * besselTerm n (x ^ 2 / 4) k : ℝ) : ℂ) := by
  unfold Complex.besselJ Complex.regularizedHGFun Complex.regularizedHGFunSeries
  rw [FormalMultilinearSeries.sum]
  have hpref : ((x : ℂ) / 2) ^ (n : ℂ) = (((x / 2) ^ n : ℝ) : ℂ) := by
    rw [Complex.cpow_natCast]; push_cast; rfl
  rw [hpref, Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun k => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq]
  unfold Complex.regularizedHGFunCoeff besselTerm
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton]
  have hgam : Complex.Gamma ((n : ℂ) + 1 + (k : ℂ)) = ((Nat.factorial (n + k) : ℝ) : ℂ) := by
    have heq : (n : ℂ) + 1 + (k : ℂ) = ((n + k : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [heq, Complex.Gamma_nat_eq_factorial]; push_cast; rfl
  rw [hgam]
  have hpow : (-((x : ℂ) / 2) ^ 2) ^ k = ((-1 : ℂ) ^ k) * ((((x ^ 2 / 4) ^ k : ℝ) : ℂ)) := by
    rw [neg_eq_neg_one_mul, mul_pow]
    congr 1
    have : ((x : ℂ) / 2) ^ 2 = (((x ^ 2 / 4 : ℝ) : ℂ)) := by push_cast; ring
    rw [this]; push_cast; rfl
  rw [hpow]; push_cast; ring

theorem besselJ_eq_tsum (n : ℕ) (x : ℝ) :
    besselJ n x = (x / 2) ^ n * ∑' k : ℕ, (-1 : ℝ) ^ k * besselTerm n (x ^ 2 / 4) k := by
  unfold besselJ
  rw [complex_besselJ_eq_ofReal, Complex.ofReal_re]

theorem ofReal_besselJ (n : ℕ) (x : ℝ) : (besselJ n x : ℂ) = Complex.besselJ (n : ℂ) (x : ℂ) := by
  rw [besselJ_eq_tsum, complex_besselJ_eq_ofReal]

/-! ### Bessel's integral for `J_0` and `J_1` via Wallis's formula -/

private lemma integral_sin_pow_two_mul (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * k) =
      π * (Nat.factorial (2 * k) : ℝ) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * (k + 1)) =
        ((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ) * ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * k) := by
      have h := integral_sin_pow (a := (0 : ℝ)) (b := π) (n := 2 * k)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, h]
      simp [Real.sin_zero, Real.sin_pi, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hstep, ih]
    have hfact2 : (Nat.factorial (2 * (k + 1)) : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfact1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfact2, hfact1, pow_succ]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2k2 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h4, hfk, hk1, h2k2]
    push_cast; ring

theorem besselJ0_eq_integral (x : ℝ) :
    besselJ0 x = (1 / π) * ∫ θ in (0 : ℝ)..π, Real.cos (x * Real.sin θ) := by
  unfold besselJ0
  rw [besselJ_eq_tsum, pow_zero, one_mul]
  -- Expand cos(x sin θ) as its power series and integrate term-by-term
  have hcos : ∀ θ : ℝ, HasSum
      (fun k : ℕ => (-1 : ℝ) ^ k * (x * Real.sin θ) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))
      (Real.cos (x * Real.sin θ)) :=
    fun θ => Real.hasSum_cos (x * Real.sin θ)
  have hbound : ∀ k : ℕ, ∀ θ : ℝ,
      ‖(-1 : ℝ) ^ k * (x * Real.sin θ) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)‖ ≤
        |x| ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
    intro k θ
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_mul, mul_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial (2 * k) : ℝ))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsin : |Real.sin θ| ^ (2 * k) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
    nlinarith [pow_nonneg (abs_nonneg x) (2 * k)]
  have hsum_bound : Summable (fun k : ℕ => |x| ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) :=
    (Real.summable_pow_div_factorial |x|).comp_injective (mul_right_injective₀ (by norm_num : 2 ≠ 0))
  have hsum_int : HasSum
      (fun k : ℕ => ∫ θ in (0 : ℝ)..π, (-1 : ℝ) ^ k * (x * Real.sin θ) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))
      (∫ θ in (0 : ℝ)..π, Real.cos (x * Real.sin θ)) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun k _ => |x| ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))
      (fun k => (by fun_prop : Continuous (fun θ : ℝ => (-1 : ℝ) ^ k * (x * Real.sin θ) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))).aestronglyMeasurable)
      (fun k => Filter.Eventually.of_forall (hbound k))
      (Filter.Eventually.of_forall fun _ => hsum_bound)
      (MeasureTheory.integrable_const _)
      (Filter.Eventually.of_forall hcos)
  have hterm_int : ∀ k : ℕ,
      (1 / π) * (∫ θ in (0 : ℝ)..π, (-1 : ℝ) ^ k * (x * Real.sin θ) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) =
        (-1 : ℝ) ^ k * besselTerm 0 (x ^ 2 / 4) k := by
    intro k
    have hpull : (fun θ : ℝ => (-1 : ℝ) ^ k * (x * Real.sin θ) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) =
        fun θ : ℝ => ((-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) * Real.sin θ ^ (2 * k) := by
      ext θ; rw [mul_pow]; ring
    rw [hpull, intervalIntegral.integral_const_mul, integral_sin_pow_two_mul]
    unfold besselTerm
    simp only [zero_add, div_pow, pow_mul]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hf2k : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hpi, hf2k, hfk, h4]
  rw [← (hsum_int.mul_left (1 / π)).tsum_eq]
  exact (tsum_congr hterm_int).symm

theorem besselJ1_eq_integral (x : ℝ) :
    besselJ1 x = (1 / π) * ∫ θ in (0 : ℝ)..π, Real.sin θ * Real.sin (x * Real.sin θ) := by
  unfold besselJ1
  rw [besselJ_eq_tsum, pow_one]
  have hsin : ∀ θ : ℝ, HasSum
      (fun k : ℕ => (-1 : ℝ) ^ k * x ^ (2 * k + 1) * Real.sin θ ^ (2 * k + 2) / (Nat.factorial (2 * k + 1) : ℝ))
      (Real.sin θ * Real.sin (x * Real.sin θ)) := by
    intro θ
    have h := (Real.hasSum_sin (x * Real.sin θ)).mul_left (Real.sin θ)
    refine h.congr_fun fun k => ?_
    rw [mul_pow]; ring
  have hbound : ∀ k : ℕ, ∀ θ : ℝ,
      ‖(-1 : ℝ) ^ k * x ^ (2 * k + 1) * Real.sin θ ^ (2 * k + 2) / (Nat.factorial (2 * k + 1) : ℝ)‖ ≤
        |x| ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) := by
    intro k θ
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial (2 * k + 1) : ℝ))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsin1 : |Real.sin θ| ^ (2 * k + 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
    nlinarith [pow_nonneg (abs_nonneg x) (2 * k + 1)]
  have hsum_bound : Summable (fun k : ℕ => |x| ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
    exact (Real.summable_pow_div_factorial |x|).comp_injective hinj
  have hsum_int : HasSum
      (fun k : ℕ => ∫ θ in (0 : ℝ)..π,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) * Real.sin θ ^ (2 * k + 2) / (Nat.factorial (2 * k + 1) : ℝ))
      (∫ θ in (0 : ℝ)..π, Real.sin θ * Real.sin (x * Real.sin θ)) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun k _ => |x| ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))
      (fun k => (by fun_prop : Continuous (fun θ : ℝ => (-1 : ℝ) ^ k * x ^ (2 * k + 1) * Real.sin θ ^ (2 * k + 2) / (Nat.factorial (2 * k + 1) : ℝ))).aestronglyMeasurable)
      (fun k => Filter.Eventually.of_forall (hbound k))
      (Filter.Eventually.of_forall fun _ => hsum_bound)
      (MeasureTheory.integrable_const _)
      (Filter.Eventually.of_forall hsin)
  have hterm_int : ∀ k : ℕ,
      (1 / π) * (∫ θ in (0 : ℝ)..π,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) * Real.sin θ ^ (2 * k + 2) / (Nat.factorial (2 * k + 1) : ℝ)) =
        (x / 2) * ((-1 : ℝ) ^ k * besselTerm 1 (x ^ 2 / 4) k) := by
    intro k
    have hpull : (fun θ : ℝ =>
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) * Real.sin θ ^ (2 * k + 2) / (Nat.factorial (2 * k + 1) : ℝ)) =
        fun θ : ℝ => ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) *
          Real.sin θ ^ (2 * (k + 1)) := by
      ext θ; rw [show 2 * (k + 1) = 2 * k + 2 by omega]; ring
    rw [hpull, intervalIntegral.integral_const_mul, integral_sin_pow_two_mul (k + 1)]
    unfold besselTerm
    have hf2k2 : (Nat.factorial (2 * (k + 1)) : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfk1 : (Nat.factorial (1 + k) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [show 1 + k = k + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfk1' : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf2k2, hfk1, hfk1', pow_succ (4 : ℝ) k, div_pow, pow_succ x (2 * k), pow_mul]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hf2k1 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := by positivity
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hpi, hf2k1, hfk, hk1, h4]
    push_cast; ring
  rw [← (hsum_int.mul_left (1 / π)).tsum_eq, ← tsum_mul_left]
  exact (tsum_congr hterm_int).symm

/-! ### Global bounds `|J_0| ≤ 1`, `|J_1| ≤ 1` and Lipschitz bounds `|J_0(x)-J_0(y)| ≤ |x-y|`, `|J_1(x)-J_1(y)| ≤ |x-y|/2` -/

theorem abs_besselJ0_le_one (x : ℝ) : |besselJ0 x| ≤ 1 := by
  rw [besselJ0_eq_integral, abs_mul, abs_of_pos (one_div_pos.2 Real.pi_pos)]
  have hle : |∫ θ in (0 : ℝ)..π, Real.cos (x * Real.sin θ)| ≤ ∫ θ in (0 : ℝ)..π, (1 : ℝ) := by
    refine intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le |>.trans ?_
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((by fun_prop : Continuous (fun θ => |Real.cos (x * Real.sin θ)|)).intervalIntegrable 0 π)
      intervalIntegrable_const fun θ _ => Real.abs_cos_le_one _
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
  rw [one_div, inv_mul_le_iff₀ Real.pi_pos, mul_one]
  exact hle

theorem abs_besselJ1_le_one (x : ℝ) : |besselJ1 x| ≤ 1 := by
  rw [besselJ1_eq_integral, abs_mul, abs_of_pos (one_div_pos.2 Real.pi_pos)]
  have hle : |∫ θ in (0 : ℝ)..π, Real.sin θ * Real.sin (x * Real.sin θ)| ≤ ∫ θ in (0 : ℝ)..π, (1 : ℝ) := by
    refine intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le |>.trans ?_
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((by fun_prop : Continuous (fun θ => |Real.sin θ * Real.sin (x * Real.sin θ)|)).intervalIntegrable 0 π)
      intervalIntegrable_const fun θ _ => ?_
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
  rw [one_div, inv_mul_le_iff₀ Real.pi_pos, mul_one]
  exact hle

theorem abs_besselJ0_sub_le (x y : ℝ) : |besselJ0 x - besselJ0 y| ≤ |x - y| := by
  rw [besselJ0_eq_integral, besselJ0_eq_integral, ← mul_sub,
      ← intervalIntegral.integral_sub ((by fun_prop : Continuous (fun θ => Real.cos (x * Real.sin θ))).intervalIntegrable 0 π)
        ((by fun_prop : Continuous (fun θ => Real.cos (y * Real.sin θ))).intervalIntegrable 0 π),
      abs_mul, abs_of_pos (one_div_pos.2 Real.pi_pos)]
  have hle : |∫ θ in (0 : ℝ)..π, (Real.cos (x * Real.sin θ) - Real.cos (y * Real.sin θ))| ≤
      ∫ θ in (0 : ℝ)..π, |x - y| := by
    refine intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le |>.trans ?_
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((by fun_prop : Continuous (fun θ => |Real.cos (x * Real.sin θ) - Real.cos (y * Real.sin θ)|)).intervalIntegrable 0 π)
      intervalIntegrable_const fun θ _ => ?_
    calc |Real.cos (x * Real.sin θ) - Real.cos (y * Real.sin θ)|
        ≤ |x * Real.sin θ - y * Real.sin θ| := Real.abs_cos_sub_cos_le _ _
      _ = |x - y| * |Real.sin θ| := by rw [← sub_mul, abs_mul]
      _ ≤ |x - y| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _)
      _ = |x - y| := mul_one _
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  rw [one_div, inv_mul_le_iff₀ Real.pi_pos]
  exact hle

theorem abs_besselJ1_sub_le (x y : ℝ) : |besselJ1 x - besselJ1 y| ≤ |x - y| / 2 := by
  rw [besselJ1_eq_integral, besselJ1_eq_integral, ← mul_sub,
      ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun θ => Real.sin θ * Real.sin (x * Real.sin θ))).intervalIntegrable 0 π)
        ((by fun_prop : Continuous (fun θ => Real.sin θ * Real.sin (y * Real.sin θ))).intervalIntegrable 0 π),
      abs_mul, abs_of_pos (one_div_pos.2 Real.pi_pos)]
  have hle : |∫ θ in (0 : ℝ)..π, (Real.sin θ * Real.sin (x * Real.sin θ) - Real.sin θ * Real.sin (y * Real.sin θ))| ≤
      ∫ θ in (0 : ℝ)..π, |x - y| * Real.sin θ ^ 2 := by
    refine intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le |>.trans ?_
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((by fun_prop : Continuous (fun θ => |Real.sin θ * Real.sin (x * Real.sin θ) - Real.sin θ * Real.sin (y * Real.sin θ)|)).intervalIntegrable 0 π)
      ((by fun_prop : Continuous (fun θ => |x - y| * Real.sin θ ^ 2)).intervalIntegrable 0 π) fun θ _ => ?_
    rw [← mul_sub, abs_mul]
    calc |Real.sin θ| * |Real.sin (x * Real.sin θ) - Real.sin (y * Real.sin θ)|
        ≤ |Real.sin θ| * |x * Real.sin θ - y * Real.sin θ| :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)
      _ = |x - y| * |Real.sin θ| ^ 2 := by rw [← sub_mul, abs_mul]; ring
      _ = |x - y| * Real.sin θ ^ 2 := by rw [sq_abs]
  have hsin2 : ∫ θ in (0 : ℝ)..π, Real.sin θ ^ 2 = π / 2 := by
    have h := integral_sin_pow_two_mul 1
    rw [mul_one, pow_one] at h
    rw [h]; norm_num [Nat.factorial]; ring
  rw [intervalIntegral.integral_const_mul, hsin2] at hle
  rw [one_div, inv_mul_le_iff₀ Real.pi_pos]
  linarith [hle, show |x - y| * (π / 2) = π * (|x - y| / 2) by ring]

/-! ### Leibniz alternating-series tail bound for `besselTerm` -/

private lemma alt_series_tail_bounds {a : ℕ → ℝ}
    (ha_sum : Summable (fun k => (-1 : ℝ) ^ k * a k))
    (K : ℕ) (hKeven : Even K) (hanti : ∀ k ≥ K, a (k + 1) ≤ a k) :
    (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * a k) - a (K + 1) ≤ (∑' k, (-1 : ℝ) ^ k * a k) ∧
    (∑' k, (-1 : ℝ) ^ k * a k) ≤ ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * a k := by
  have hsplit := ha_sum.sum_add_tsum_nat_add (K + 1)
  have hsum_tail : Summable (fun j => (-1 : ℝ) ^ (j + (K + 1)) * a (j + (K + 1))) :=
    (summable_nat_add_iff (K + 1)).2 ha_sum
  obtain ⟨m, rfl⟩ := hKeven
  -- For any M, partial sum of 2*M terms of tail is ≤ 0, and of 2*M+1 terms is ≥ -a(K+1)
  have hpair_le : ∀ M : ℕ, ∑ j ∈ Finset.range (2 * M),
      (-1 : ℝ) ^ (j + (m + m + 1)) * a (j + (m + m + 1)) ≤ 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * M + (m + m + 1)) = -1 := by
        rw [show 2 * M + (m + m + 1) = 2 * (M + m) + 1 by omega, pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * M + 1 + (m + m + 1)) = 1 := by
        rw [show 2 * M + 1 + (m + m + 1) = 2 * (M + m + 1) by omega, pow_mul]; norm_num
      have hdec : a (2 * M + 1 + (m + m + 1)) ≤ a (2 * M + (m + m + 1)) := by
        have := hanti (2 * M + (m + m + 1)) (by omega)
        simpa only [show 2 * M + (m + m + 1) + 1 = 2 * M + 1 + (m + m + 1) by omega] using this
      rw [h1, h2]
      linarith
  have hpair_ge : ∀ M : ℕ, -a (m + m + 1) ≤ ∑ j ∈ Finset.range (2 * M + 1),
      (-1 : ℝ) ^ (j + (m + m + 1)) * a (j + (m + m + 1)) := by
    intro M
    induction M with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton]
      have h1 : (-1 : ℝ) ^ (m + m + 1) = -1 := by
        rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [h1]; linarith
    | succ M ih =>
      rw [show 2 * (M + 1) + 1 = (2 * M + 2) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * M + 1 + (m + m + 1)) = 1 := by
        rw [show 2 * M + 1 + (m + m + 1) = 2 * (M + m + 1) by omega, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * M + 2 + (m + m + 1)) = -1 := by
        rw [show 2 * M + 2 + (m + m + 1) = 2 * (M + m + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      have hdec : a (2 * M + 2 + (m + m + 1)) ≤ a (2 * M + 1 + (m + m + 1)) := by
        have := hanti (2 * M + 1 + (m + m + 1)) (by omega)
        simpa only [show 2 * M + 1 + (m + m + 1) + 1 = 2 * M + 2 + (m + m + 1) by omega] using this
      rw [h1, h2]
      linarith
  have htend := hsum_tail.hasSum.tendsto_sum_nat
  have htend_even : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range (2 * M),
      (-1 : ℝ) ^ (j + (m + m + 1)) * a (j + (m + m + 1))) atTop
      (𝓝 (∑' j, (-1 : ℝ) ^ (j + (m + m + 1)) * a (j + (m + m + 1)))) :=
    htend.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
  have htend_odd : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range (2 * M + 1),
      (-1 : ℝ) ^ (j + (m + m + 1)) * a (j + (m + m + 1))) atTop
      (𝓝 (∑' j, (-1 : ℝ) ^ (j + (m + m + 1)) * a (j + (m + m + 1)))) :=
    htend.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
  have htail_le : (∑' j, (-1 : ℝ) ^ (j + (m + m + 1)) * a (j + (m + m + 1))) ≤ 0 :=
    le_of_tendsto htend_even (Eventually.of_forall hpair_le)
  have htail_ge : -a (m + m + 1) ≤ ∑' j, (-1 : ℝ) ^ (j + (m + m + 1)) * a (j + (m + m + 1)) :=
    ge_of_tendsto htend_odd (Eventually.of_forall hpair_ge)
  constructor <;> linarith

/-! ### Fixed-point `seriesLoop` and `besselJnBounds` soundness -/

private lemma natDivLo_le_real (a b : ℕ) (hb : 0 < b) :
    (natDivLo a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold natDivLo
  rw [le_div_iff₀ (Nat.cast_pos.2 hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma le_natDivHi_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (natDivHi a b : ℝ) := by
  unfold natDivHi
  rw [div_le_iff₀ (Nat.cast_pos.2 hb)]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have h1 : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod (a + b - 1) b
    have h2 : (a + b - 1) % b < b := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm]
    omega
  exact_mod_cast h

private lemma fpMulLo_le_real (a b p : ℕ) :
    (fpMulLo a b p : ℝ) / (2 : ℝ) ^ p ≤ ((a : ℝ) / (2 : ℝ) ^ p) * ((b : ℝ) / (2 : ℝ) ^ p) := by
  unfold fpMulLo
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ h2p (mul_pos h2p h2p)]
  have h := natDivLo_le_real (a * b) (2 ^ p) (by positivity)
  unfold natDivLo at h
  rw [le_div_iff₀ (by positivity)] at h
  push_cast at h
  nlinarith

private lemma le_fpMulHi_real (a b p : ℕ) :
    ((a : ℝ) / (2 : ℝ) ^ p) * ((b : ℝ) / (2 : ℝ) ^ p) ≤ (fpMulHi a b p : ℝ) / (2 : ℝ) ^ p := by
  unfold fpMulHi
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h2p h2p) h2p]
  have h := le_natDivHi_real (a * b) (2 ^ p) (by positivity)
  unfold natDivHi at h
  rw [div_le_iff₀ (by positivity), Nat.add_sub_assoc Nat.one_le_two_pow] at h
  push_cast at h
  nlinarith

private lemma fact_eq_factorial : ∀ n : ℕ, Interval64.Bessel.fact n = Nat.factorial n
  | 0 => rfl
  | n + 1 => by simp [Interval64.Bessel.fact, Nat.factorial_succ, fact_eq_factorial n]

private lemma seriesLoop_spec (n p uLo uHi : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (huLo : (uLo : ℝ) / (2 : ℝ) ^ p ≤ u) (huHi : u ≤ (uHi : ℝ) / (2 : ℝ) ^ p) :
    ∀ fuel (k tLo tHi : ℕ) (sLo sHi : ℤ),
      (tLo : ℝ) / (2 : ℝ) ^ p ≤ besselTerm n u k →
      besselTerm n u k ≤ (tHi : ℝ) / (2 : ℝ) ^ p →
      (sLo : ℝ) / (2 : ℝ) ^ p ≤ (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * besselTerm n u j) →
      (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * besselTerm n u j) ≤ (sHi : ℝ) / (2 : ℝ) ^ p →
      let res := seriesLoop n p uLo uHi fuel k tLo tHi sLo sHi
      (res.1 : ℝ) / (2 : ℝ) ^ p ≤ (∑ j ∈ Finset.range (k + fuel), (-1 : ℝ) ^ j * besselTerm n u j) ∧
      (∑ j ∈ Finset.range (k + fuel), (-1 : ℝ) ^ j * besselTerm n u j) ≤ (res.2.1 : ℝ) / (2 : ℝ) ^ p ∧
      besselTerm n u (k + fuel) ≤ (res.2.2 : ℝ) / (2 : ℝ) ^ p := by
  intro fuel
  induction fuel with
  | zero =>
    intro k tLo tHi sLo sHi _ htHi hsLo hsHi
    simpa [seriesLoop] using ⟨hsLo, hsHi, htHi⟩
  | succ fuel ih =>
    intro k tLo tHi sLo sHi htLo htHi hsLo hsHi
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    set denom := (k + 1) * (n + k + 1)
    have hden_pos : 0 < denom := by positivity
    have hdenR : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.2 hden_pos
    -- Next term bounds
    have htLo' : (natDivLo (fpMulLo tLo uLo p) denom : ℝ) / (2 : ℝ) ^ p ≤ besselTerm n u (k + 1) := by
      rw [besselTerm_succ]
      have h1 := natDivLo_le_real (fpMulLo tLo uLo p) denom hden_pos
      have h2 := fpMulLo_le_real tLo uLo p
      have h3 : ((tLo : ℝ) / (2 : ℝ) ^ p) * ((uLo : ℝ) / (2 : ℝ) ^ p) ≤ besselTerm n u k * u :=
        mul_le_mul htLo huLo (by positivity) (besselTerm_nonneg n hu0 k)
      have h4 : (natDivLo (fpMulLo tLo uLo p) denom : ℝ) / (2 : ℝ) ^ p ≤
          ((fpMulLo tLo uLo p : ℝ) / (2 : ℝ) ^ p) / (denom : ℝ) := by
        rw [div_div, mul_comm ((2 : ℝ) ^ p) (denom : ℝ), ← div_div]
        exact div_le_div_of_nonneg_right h1 h2p.le
      exact h4.trans (div_le_div_of_nonneg_right (h2.trans h3) hdenR.le)
    have htHi' : besselTerm n u (k + 1) ≤ (natDivHi (fpMulHi tHi uHi p) denom : ℝ) / (2 : ℝ) ^ p := by
      rw [besselTerm_succ]
      have h1 := le_natDivHi_real (fpMulHi tHi uHi p) denom hden_pos
      have h2 := le_fpMulHi_real tHi uHi p
      have h3 : besselTerm n u k * u ≤ ((tHi : ℝ) / (2 : ℝ) ^ p) * ((uHi : ℝ) / (2 : ℝ) ^ p) :=
        mul_le_mul htHi huHi hu0 (by positivity)
      have h4 : ((fpMulHi tHi uHi p : ℝ) / (2 : ℝ) ^ p) / (denom : ℝ) ≤
          (natDivHi (fpMulHi tHi uHi p) denom : ℝ) / (2 : ℝ) ^ p := by
        rw [div_div, mul_comm ((2 : ℝ) ^ p) (denom : ℝ), ← div_div]
        exact div_le_div_of_nonneg_right h1 h2p.le
      exact (div_le_div_of_nonneg_right (h3.trans h2) hdenR.le).trans h4
    -- Next partial sum bounds
    have hsLo' : ((if k % 2 == 0 then sLo + (tLo : ℤ) else sLo - (tHi : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ p ≤
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * besselTerm n u j := by
      rw [Finset.sum_range_succ]
      by_cases he : k % 2 = 0
      · have hpow : (-1 : ℝ) ^ k = 1 := by
          obtain ⟨m, rfl⟩ := Nat.even_iff.2 he; rw [← two_mul, pow_mul]; norm_num
        simp only [he, beq_self_eq_true, ↓reduceIte, Int.cast_add, Int.cast_natCast, add_div, hpow, one_mul]
        linarith
      · have hpow : (-1 : ℝ) ^ k = -1 := by
          have hodd : k % 2 = 1 := by omega
          obtain ⟨m, rfl⟩ := Nat.odd_iff.2 hodd; rw [pow_succ, pow_mul]; norm_num
        have hbeq : (k % 2 == 0) = false := beq_false_of_ne he
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_natCast, sub_div, hpow]
        linarith
    have hsHi' : (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * besselTerm n u j) ≤
        ((if k % 2 == 0 then sHi + (tHi : ℤ) else sHi - (tLo : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ p := by
      rw [Finset.sum_range_succ]
      by_cases he : k % 2 = 0
      · have hpow : (-1 : ℝ) ^ k = 1 := by
          obtain ⟨m, rfl⟩ := Nat.even_iff.2 he; rw [← two_mul, pow_mul]; norm_num
        simp only [he, beq_self_eq_true, ↓reduceIte, Int.cast_add, Int.cast_natCast, add_div, hpow, one_mul]
        linarith
      · have hpow : (-1 : ℝ) ^ k = -1 := by
          have hodd : k % 2 = 1 := by omega
          obtain ⟨m, rfl⟩ := Nat.odd_iff.2 hodd; rw [pow_succ, pow_mul]; norm_num
        have hbeq : (k % 2 == 0) = false := beq_false_of_ne he
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_natCast, sub_div, hpow]
        linarith
    have hstep := ih (k + 1) _ _ _ _ htLo' htHi' hsLo' hsHi'
    rw [show k + 1 + fuel = k + (fuel + 1) by omega] at hstep
    exact hstep

private lemma mkDyadic_cast_real (m : ℤ) (p : ℕ) :
    ((mkDyadic m p : ℚ) : ℝ) = (m : ℝ) / (2 : ℝ) ^ p := by
  have h := RealFP.Transc.mkDyadic_eq m p
  exact_mod_cast h

theorem besselJnBounds_spec (n : ℕ) (hn : n = 0 ∨ n = 1) (q : ℚ) (p : ℕ) :
    ((besselJnBounds n q p).1 : ℝ) ≤ besselJ n (q : ℝ) ∧
    besselJ n (q : ℝ) ≤ ((besselJnBounds n q p).2 : ℝ) := by
  have habs_le1 : |besselJ n (q : ℝ)| ≤ 1 := by
    rcases hn with rfl | rfl
    · exact abs_besselJ0_le_one (q : ℝ)
    · exact abs_besselJ1_le_one (q : ℝ)
  have hbound1 : (-1 : ℝ) ≤ besselJ n (q : ℝ) ∧ besselJ n (q : ℝ) ≤ 1 := abs_le.1 habs_le1
  unfold besselJnBounds
  dsimp only
  by_cases hbig : (32 : ℚ) < (if q < 0 then -q else q)
  · simp only [hbig, ↓reduceIte]
    push_cast; exact hbound1
  · simp only [hbig, ↓reduceIte]
    set qa : ℚ := if q < 0 then -q else q
    have hqa_eq : (qa : ℝ) = |(q : ℝ)| := by
      dsimp only [qa]
      split_ifs with h
      · rw [Rat.cast_neg, abs_of_neg (by exact_mod_cast h)]
      · rw [abs_of_nonneg (by exact_mod_cast (not_lt.1 h))]
    set m : ℕ := qa.ceil.toNat
    set p' : ℕ := p + 4 * m
    set scale : ℕ := 2 ^ p'
    set u : ℚ := (q * q) / 4
    have hu_nn : (0 : ℚ) ≤ u := div_nonneg (mul_self_nonneg q) (by norm_num)
    have huR_nn : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_nn
    have hu_num_nn : 0 ≤ u.num := Rat.num_nonneg.2 hu_nn
    have hu_eq : (u : ℝ) = (u.num.toNat : ℝ) / (u.den : ℝ) := by
      rw [Rat.cast_def, ← Int.toNat_of_nonneg hu_num_nn]; push_cast; rfl
    have h2p' : (0 : ℝ) < (2 : ℝ) ^ p' := by positivity
    have huLo : (natDivLo (u.num.toNat * scale) u.den : ℝ) / (2 : ℝ) ^ p' ≤ (u : ℝ) := by
      have h := natDivLo_le_real (u.num.toNat * scale) u.den u.den_pos
      rw [hu_eq, div_le_iff₀ h2p']
      calc (natDivLo (u.num.toNat * scale) u.den : ℝ)
          ≤ ((u.num.toNat * scale : ℕ) : ℝ) / (u.den : ℝ) := h
        _ = (u.num.toNat : ℝ) / (u.den : ℝ) * (2 : ℝ) ^ p' := by
            dsimp only [scale]; push_cast; ring
    have huHi : (u : ℝ) ≤ (natDivHi (u.num.toNat * scale) u.den : ℝ) / (2 : ℝ) ^ p' := by
      have h := le_natDivHi_real (u.num.toNat * scale) u.den u.den_pos
      rw [hu_eq, le_div_iff₀ h2p']
      calc (u.num.toNat : ℝ) / (u.den : ℝ) * (2 : ℝ) ^ p'
          = ((u.num.toNat * scale : ℕ) : ℝ) / (u.den : ℝ) := by
            dsimp only [scale]; push_cast; ring
        _ ≤ (natDivHi (u.num.toNat * scale) u.den : ℝ) := h
    have hnf_pos : 0 < Interval64.Bessel.fact n := by rw [fact_eq_factorial]; exact Nat.factorial_pos n
    have ht0Lo : (natDivLo scale (Interval64.Bessel.fact n) : ℝ) / (2 : ℝ) ^ p' ≤ besselTerm n (u : ℝ) 0 := by
      rw [besselTerm_zero, ← fact_eq_factorial n, div_le_iff₀ h2p']
      have h := natDivLo_le_real scale (Interval64.Bessel.fact n) hnf_pos
      calc (natDivLo scale (Interval64.Bessel.fact n) : ℝ)
          ≤ (scale : ℝ) / (Interval64.Bessel.fact n : ℝ) := h
        _ = 1 / (Interval64.Bessel.fact n : ℝ) * (2 : ℝ) ^ p' := by
            dsimp only [scale]; push_cast; ring
    have ht0Hi : besselTerm n (u : ℝ) 0 ≤ (natDivHi scale (Interval64.Bessel.fact n) : ℝ) / (2 : ℝ) ^ p' := by
      rw [besselTerm_zero, ← fact_eq_factorial n, le_div_iff₀ h2p']
      have h := le_natDivHi_real scale (Interval64.Bessel.fact n) hnf_pos
      calc 1 / (Interval64.Bessel.fact n : ℝ) * (2 : ℝ) ^ p'
          = (scale : ℝ) / (Interval64.Bessel.fact n : ℝ) := by
            dsimp only [scale]; push_cast; ring
        _ ≤ (natDivHi scale (Interval64.Bessel.fact n) : ℝ) := h
    set steps := besselSteps q
    have hloop := seriesLoop_spec n p' (natDivLo (u.num.toNat * scale) u.den)
      (natDivHi (u.num.toNat * scale) u.den) huR_nn huLo huHi steps 0
      (natDivLo scale (Interval64.Bessel.fact n)) (natDivHi scale (Interval64.Bessel.fact n))
      0 0 ht0Lo ht0Hi (by simp) (by simp)
    simp only [zero_add] at hloop
    -- steps = 2 * halfK + 1, so K = 2 * halfK is even and (K + 1) * (n + K + 1) ≥ u
    set halfK := max 10 (m + 8)
    have hsteps_eq : steps = 2 * halfK + 1 := rfl
    have hanti : ∀ k ≥ 2 * halfK, besselTerm n (u : ℝ) (k + 1) ≤ besselTerm n (u : ℝ) k := by
      intro k hk
      rw [besselTerm_succ, div_le_iff₀ (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (besselTerm_nonneg n huR_nn k)
      have hqa_le_m : |(q : ℝ)| ≤ (m : ℝ) := by
        rw [← hqa_eq]
        have hqa_nn : (0 : ℚ) ≤ qa := by dsimp only [qa]; split_ifs <;> linarith
        have h1 : qa ≤ (qa.ceil : ℚ) := Rat.le_ceil
        have h2 : (0 : ℤ) ≤ qa.ceil := by
          exact_mod_cast (hqa_nn.trans h1)
        have h3 : (qa.ceil : ℚ) = (m : ℚ) := by
          dsimp only [m]; exact_mod_cast (Int.toNat_of_nonneg h2).symm
        exact_mod_cast h3 ▸ h1
      have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by
        have : m ≤ 2 * halfK := by dsimp only [halfK]; omega
        exact_mod_cast (this.trans hk)
      have hu_le : (u : ℝ) ≤ (m : ℝ) ^ 2 := by
        dsimp only [u]; push_cast
        have hsq : (q : ℝ) * (q : ℝ) = |(q : ℝ)| ^ 2 := by rw [sq_abs, sq]
        rw [hsq]; nlinarith [abs_nonneg (q : ℝ)]
      have hk_sq : (m : ℝ) ^ 2 ≤ (((k + 1) * (n + k + 1) : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have htail := alt_series_tail_bounds (summable_alt_besselTerm n (u : ℝ))
      (2 * halfK) ⟨halfK, by omega⟩ hanti
    rw [← hsteps_eq] at htail
    set res := seriesLoop n p' (natDivLo (u.num.toNat * scale) u.den)
      (natDivHi (u.num.toNat * scale) u.den) steps 0
      (natDivLo scale (Interval64.Bessel.fact n)) (natDivHi scale (Interval64.Bessel.fact n)) 0 0
    have hrawLo : ((mkDyadic (res.1 - (res.2.2 : ℤ)) p' : ℚ) : ℝ) ≤
        ∑' k : ℕ, (-1 : ℝ) ^ k * besselTerm n (u : ℝ) k := by
      rw [mkDyadic_cast_real, Int.cast_sub, Int.cast_natCast, sub_div]
      linarith [hloop.1, hloop.2.2, htail.1]
    have hrawHi : (∑' k : ℕ, (-1 : ℝ) ^ k * besselTerm n (u : ℝ) k) ≤
        ((mkDyadic res.2.1 p' : ℚ) : ℝ) := by
      rw [mkDyadic_cast_real]
      linarith [hloop.2.1, htail.2]
    have hu_cast : (u : ℝ) = (q : ℝ) ^ 2 / 4 := by dsimp only [u]; push_cast; ring
    have hJ : besselJ n (q : ℝ) = ((q : ℝ) / 2) ^ n * ∑' k : ℕ, (-1 : ℝ) ^ k * besselTerm n (u : ℝ) k := by
      rw [besselJ_eq_tsum, hu_cast]
    have hmul : (((if 0 ≤ (q / 2) ^ n then ((q / 2) ^ n * mkDyadic (res.1 - ↑res.2.2) p', (q / 2) ^ n * mkDyadic res.2.1 p')
        else ((q / 2) ^ n * mkDyadic res.2.1 p', (q / 2) ^ n * mkDyadic (res.1 - ↑res.2.2) p')).1 : ℚ) : ℝ) ≤ besselJ n (q : ℝ) ∧
        besselJ n (q : ℝ) ≤
        (((if 0 ≤ (q / 2) ^ n then ((q / 2) ^ n * mkDyadic (res.1 - ↑res.2.2) p', (q / 2) ^ n * mkDyadic res.2.1 p')
        else ((q / 2) ^ n * mkDyadic res.2.1 p', (q / 2) ^ n * mkDyadic (res.1 - ↑res.2.2) p')).2 : ℚ) : ℝ) := by
      rw [hJ]
      split_ifs with hp
      · have hpR : (0 : ℝ) ≤ ((q : ℝ) / 2) ^ n := by exact_mod_cast hp
        dsimp only; push_cast
        exact ⟨mul_le_mul_of_nonneg_left hrawLo hpR, mul_le_mul_of_nonneg_left hrawHi hpR⟩
      · have hpR : ((q : ℝ) / 2) ^ n ≤ 0 := by exact_mod_cast (not_le.1 hp).le
        dsimp only; push_cast
        exact ⟨mul_le_mul_of_nonpos_left hrawHi hpR, mul_le_mul_of_nonpos_left hrawLo hpR⟩
    constructor
    · rw [Rat.cast_max]; exact max_le (by push_cast; exact hbound1.1) hmul.1
    · rw [Rat.cast_min]; exact le_min (by push_cast; exact hbound1.2) hmul.2

/-! ### Binary64 point-bound soundness and `besselJ0K_sound`, `besselJ1K_sound` -/

private theorem bitsToEVal_eq_of_bitsToRat? {b : UInt64} {q : ℚ} (h : bitsToRat? b = some q) :
    bitsToEVal b = some (.rat q) := by
  unfold bitsToRat? at h
  unfold bitsToEVal
  cases hu : unpackBits b with
  | notANumber => simp [hu, toRat?] at h
  | infinity s => simp [hu, toRat?] at h
  | zero s => simp [hu, toRat?] at h; subst h; rfl
  | finite s m e hm => simp [hu, toRat?] at h; subst h; rfl

private theorem negOneBits_loR {y : ℝ} (hy : -1 ≤ y) : loR (bitsToEVal negOneBits) y := by
  have h : bitsToRat? negOneBits = some (-1) := by decide +kernel
  rw [bitsToEVal_eq_of_bitsToRat? h]; simpa using hy

private theorem posOneBits_hiR {y : ℝ} (hy : y ≤ 1) : hiR (bitsToEVal posOneBits) y := by
  have h : bitsToRat? posOneBits = some 1 := by decide +kernel
  rw [bitsToEVal_eq_of_bitsToRat? h]; simpa using hy

private theorem mem_toI_of_loR_hiR {lo hi : UInt64} {y : ℝ}
    (hlo : loR (bitsToEVal lo) y) (hhi : hiR (bitsToEVal hi) y) :
    y ∈ (toI ⟨lo.toNat, hi.toNat⟩).toSet := by
  show loR (bitsToEVal (Float.ofBits (UInt64.ofNat lo.toNat)).toBits) y ∧
       hiR (bitsToEVal (Float.ofBits (UInt64.ofNat hi.toNat)).toBits) y
  rw [UInt64.ofNat_toNat, UInt64.ofNat_toNat]
  exact ⟨RealFP.Transc.loR_ofBits hlo, RealFP.Transc.hiR_ofBits hhi⟩

private theorem mem_unitKI_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    y ∈ (toI unitKI).toSet :=
  mem_toI_of_loR_hiR (negOneBits_loR (abs_le.1 hy).1) (posOneBits_hiR (abs_le.1 hy).2)

theorem besselJ0DownBits_loR {b : UInt64} {q : ℚ} (hb : bitsToRat? b = some q) :
    loR (bitsToEVal (besselJ0DownBits b)) (besselJ0 (q : ℝ)) := by
  show loR (bitsToEVal (besselJ0DownBitsSpec b)) (besselJ0 (q : ℝ))
  unfold besselJ0DownBitsSpec
  rw [hb]; dsimp only
  by_cases h : (32 : ℚ) < (if q < 0 then -q else q)
  · simp only [h, ↓reduceIte]; exact negOneBits_loR (abs_le.1 (abs_besselJ0_le_one _)).1
  · simp only [h, ↓reduceIte]; exact RealFP.Transc.ofRatDown_loR (besselJnBounds_spec 0 (Or.inl rfl) q 64).1

theorem besselJ0UpBits_hiR {b : UInt64} {q : ℚ} (hb : bitsToRat? b = some q) :
    hiR (bitsToEVal (besselJ0UpBits b)) (besselJ0 (q : ℝ)) := by
  show hiR (bitsToEVal (besselJ0UpBitsSpec b)) (besselJ0 (q : ℝ))
  unfold besselJ0UpBitsSpec
  rw [hb]; dsimp only
  by_cases h : (32 : ℚ) < (if q < 0 then -q else q)
  · simp only [h, ↓reduceIte]; exact posOneBits_hiR (abs_le.1 (abs_besselJ0_le_one _)).2
  · simp only [h, ↓reduceIte]; exact RealFP.Transc.ofRatUp_hiR (besselJnBounds_spec 0 (Or.inl rfl) q 64).2

theorem besselJ1DownBits_loR {b : UInt64} {q : ℚ} (hb : bitsToRat? b = some q) :
    loR (bitsToEVal (besselJ1DownBits b)) (besselJ1 (q : ℝ)) := by
  show loR (bitsToEVal (besselJ1DownBitsSpec b)) (besselJ1 (q : ℝ))
  unfold besselJ1DownBitsSpec
  rw [hb]; dsimp only
  by_cases h : (32 : ℚ) < (if q < 0 then -q else q)
  · simp only [h, ↓reduceIte]; exact negOneBits_loR (abs_le.1 (abs_besselJ1_le_one _)).1
  · simp only [h, ↓reduceIte]; exact RealFP.Transc.ofRatDown_loR (besselJnBounds_spec 1 (Or.inr rfl) q 64).1

theorem besselJ1UpBits_hiR {b : UInt64} {q : ℚ} (hb : bitsToRat? b = some q) :
    hiR (bitsToEVal (besselJ1UpBits b)) (besselJ1 (q : ℝ)) := by
  show hiR (bitsToEVal (besselJ1UpBitsSpec b)) (besselJ1 (q : ℝ))
  unfold besselJ1UpBitsSpec
  rw [hb]; dsimp only
  by_cases h : (32 : ℚ) < (if q < 0 then -q else q)
  · simp only [h, ↓reduceIte]; exact posOneBits_hiR (abs_le.1 (abs_besselJ1_le_one _)).2
  · simp only [h, ↓reduceIte]; exact RealFP.Transc.ofRatUp_hiR (besselJnBounds_spec 1 (Or.inr rfl) q 64).2

theorem besselJ0K_sound (X : KI) (hW : WF X) (hloN : isNaN X.lo = false) (hhiN : isNaN X.hi = false)
    (x : ℝ) (hx : x ∈ (toI X).toSet) :
    besselJ0 x ∈ (toI (besselJ0K X)).toSet := by
  unfold besselJ0K; dsimp only
  cases ha : bitsToRat? (UInt64.ofNat X.lo) with
  | none => simp only [toI_whole]; exact mem_toSet_whole _
  | some qa =>
    cases hb : bitsToRat? (UInt64.ofNat X.hi) with
    | none => simp only [toI_whole]; exact mem_toSet_whole _
    | some qb =>
      dsimp only
      by_cases hord : decide (qa ≤ qb) = true
      · simp only [hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hlo_eq := bitsToEVal_eq_of_bitsToRat? ha
        have hhi_eq := bitsToEVal_eq_of_bitsToRat? hb
        have hxb : (qa : ℝ) ≤ x ∧ x ≤ (qb : ℝ) := by
          have h1 : loR (bitsToEVal (toF X.lo).toBits) x := hx.1
          have h2 : hiR (bitsToEVal (toF X.hi).toBits) x := hx.2
          rw [toBits_toF_of_not_nan hW.1 hloN, hlo_eq] at h1
          rw [toBits_toF_of_not_nan hW.2 hhiN, hhi_eq] at h2
          exact ⟨h1, h2⟩
        by_cases heq : (qa == qb) = true
        · simp only [heq, ↓reduceIte]
          have hqeq : qa = qb := by simpa using heq
          have hx_eq : x = (qa : ℝ) := by subst hqeq; linarith
          rw [hx_eq]
          exact mem_toI_of_loR_hiR (besselJ0DownBits_loR ha) (besselJ0UpBits_hiR ha)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          by_cases hbig : (decide (qa < -32) || decide (32 < qb)) = true
          · simp only [hbig, ↓reduceIte]
            exact mem_unitKI_of_abs_le_one (abs_besselJ0_le_one x)
          · simp only [hbig, Bool.false_eq_true, ↓reduceIte]
            set mb := ofRatDown ((qa + qb) / 2)
            cases hm : bitsToRat? mb with
            | none => exact mem_unitKI_of_abs_le_one (abs_besselJ0_le_one x)
            | some qm =>
              cases hjLo : bitsToRat? (besselJ0DownBits mb) with
              | none => exact mem_unitKI_of_abs_le_one (abs_besselJ0_le_one x)
              | some jLo =>
                cases hjHi : bitsToRat? (besselJ0UpBits mb) with
                | none => exact mem_unitKI_of_abs_le_one (abs_besselJ0_le_one x)
                | some jHi =>
                  dsimp only
                  have hJmLo : (jLo : ℝ) ≤ besselJ0 (qm : ℝ) := by
                    have h := besselJ0DownBits_loR hm
                    rw [bitsToEVal_eq_of_bitsToRat? hjLo] at h; exact h
                  have hJmHi : besselJ0 (qm : ℝ) ≤ (jHi : ℝ) := by
                    have h := besselJ0UpBits_hiR hm
                    rw [bitsToEVal_eq_of_bitsToRat? hjHi] at h; exact h
                  have hdist : |x - (qm : ℝ)| ≤ ((max (qm - qa) (qb - qm) : ℚ) : ℝ) := by
                    rw [Rat.cast_max, Rat.cast_sub, Rat.cast_sub, abs_le]
                    constructor
                    · linarith [le_max_left ((qm : ℝ) - (qa : ℝ)) ((qb : ℝ) - (qm : ℝ))]
                    · linarith [le_max_right ((qm : ℝ) - (qa : ℝ)) ((qb : ℝ) - (qm : ℝ))]
                  have hlip := (abs_besselJ0_sub_le x (qm : ℝ)).trans hdist
                  have habs1 := abs_le.1 (abs_besselJ0_le_one x)
                  have hlo_r : ((max (-1 : ℚ) (jLo - max (qm - qa) (qb - qm)) : ℚ) : ℝ) ≤ besselJ0 x := by
                    rw [Rat.cast_max, Rat.cast_neg, Rat.cast_one, Rat.cast_sub]
                    exact max_le habs1.1 (by linarith [(abs_le.1 hlip).1])
                  have hhi_r : besselJ0 x ≤ ((min (1 : ℚ) (jHi + max (qm - qa) (qb - qm)) : ℚ) : ℝ) := by
                    rw [Rat.cast_min, Rat.cast_one, Rat.cast_add]
                    exact le_min habs1.2 (by linarith [(abs_le.1 hlip).2])
                  exact mem_toI_of_loR_hiR
                    (RealFP.Transc.ofRatDown_loR hlo_r) (RealFP.Transc.ofRatUp_hiR hhi_r)
      · simp only [hord, Bool.not_false, ↓reduceIte, toI_whole]; exact mem_toSet_whole _

theorem besselJ1K_sound (X : KI) (hW : WF X) (hloN : isNaN X.lo = false) (hhiN : isNaN X.hi = false)
    (x : ℝ) (hx : x ∈ (toI X).toSet) :
    besselJ1 x ∈ (toI (besselJ1K X)).toSet := by
  unfold besselJ1K; dsimp only
  cases ha : bitsToRat? (UInt64.ofNat X.lo) with
  | none => simp only [toI_whole]; exact mem_toSet_whole _
  | some qa =>
    cases hb : bitsToRat? (UInt64.ofNat X.hi) with
    | none => simp only [toI_whole]; exact mem_toSet_whole _
    | some qb =>
      dsimp only
      by_cases hord : decide (qa ≤ qb) = true
      · simp only [hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hlo_eq := bitsToEVal_eq_of_bitsToRat? ha
        have hhi_eq := bitsToEVal_eq_of_bitsToRat? hb
        have hxb : (qa : ℝ) ≤ x ∧ x ≤ (qb : ℝ) := by
          have h1 : loR (bitsToEVal (toF X.lo).toBits) x := hx.1
          have h2 : hiR (bitsToEVal (toF X.hi).toBits) x := hx.2
          rw [toBits_toF_of_not_nan hW.1 hloN, hlo_eq] at h1
          rw [toBits_toF_of_not_nan hW.2 hhiN, hhi_eq] at h2
          exact ⟨h1, h2⟩
        by_cases heq : (qa == qb) = true
        · simp only [heq, ↓reduceIte]
          have hqeq : qa = qb := by simpa using heq
          have hx_eq : x = (qa : ℝ) := by subst hqeq; linarith
          rw [hx_eq]
          exact mem_toI_of_loR_hiR (besselJ1DownBits_loR ha) (besselJ1UpBits_hiR ha)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          by_cases hbig : (decide (qa < -32) || decide (32 < qb)) = true
          · simp only [hbig, ↓reduceIte]
            exact mem_unitKI_of_abs_le_one (abs_besselJ1_le_one x)
          · simp only [hbig, Bool.false_eq_true, ↓reduceIte]
            set mb := ofRatDown ((qa + qb) / 2)
            cases hm : bitsToRat? mb with
            | none => exact mem_unitKI_of_abs_le_one (abs_besselJ1_le_one x)
            | some qm =>
              cases hjLo : bitsToRat? (besselJ1DownBits mb) with
              | none => exact mem_unitKI_of_abs_le_one (abs_besselJ1_le_one x)
              | some jLo =>
                cases hjHi : bitsToRat? (besselJ1UpBits mb) with
                | none => exact mem_unitKI_of_abs_le_one (abs_besselJ1_le_one x)
                | some jHi =>
                  dsimp only
                  have hJmLo : (jLo : ℝ) ≤ besselJ1 (qm : ℝ) := by
                    have h := besselJ1DownBits_loR hm
                    rw [bitsToEVal_eq_of_bitsToRat? hjLo] at h; exact h
                  have hJmHi : besselJ1 (qm : ℝ) ≤ (jHi : ℝ) := by
                    have h := besselJ1UpBits_hiR hm
                    rw [bitsToEVal_eq_of_bitsToRat? hjHi] at h; exact h
                  have hdist : |x - (qm : ℝ)| / 2 ≤ ((max (qm - qa) (qb - qm) / 2 : ℚ) : ℝ) := by
                    rw [Rat.cast_div, Rat.cast_max, Rat.cast_sub, Rat.cast_sub, Rat.cast_ofNat]
                    have hab : |x - (qm : ℝ)| ≤ max ((qm : ℝ) - (qa : ℝ)) ((qb : ℝ) - (qm : ℝ)) := by
                      rw [abs_le]
                      constructor
                      · linarith [le_max_left ((qm : ℝ) - (qa : ℝ)) ((qb : ℝ) - (qm : ℝ))]
                      · linarith [le_max_right ((qm : ℝ) - (qa : ℝ)) ((qb : ℝ) - (qm : ℝ))]
                    linarith
                  have hlip := (abs_besselJ1_sub_le x (qm : ℝ)).trans hdist
                  have habs1 := abs_le.1 (abs_besselJ1_le_one x)
                  have hlo_r : ((max (-1 : ℚ) (jLo - max (qm - qa) (qb - qm) / 2) : ℚ) : ℝ) ≤ besselJ1 x := by
                    rw [Rat.cast_max, Rat.cast_neg, Rat.cast_one, Rat.cast_sub]
                    exact max_le habs1.1 (by linarith [(abs_le.1 hlip).1])
                  have hhi_r : besselJ1 x ≤ ((min (1 : ℚ) (jHi + max (qm - qa) (qb - qm) / 2) : ℚ) : ℝ) := by
                    rw [Rat.cast_min, Rat.cast_one, Rat.cast_add]
                    exact le_min habs1.2 (by linarith [(abs_le.1 hlip).2])
                  exact mem_toI_of_loR_hiR
                    (RealFP.Transc.ofRatDown_loR hlo_r) (RealFP.Transc.ofRatUp_hiR hhi_r)
      · simp only [hord, Bool.not_false, ↓reduceIte, toI_whole]; exact mem_toSet_whole _

end BesselProof

/-! ### `@[realfp_fn]` registration for `RealFP.besselJ0` and `RealFP.besselJ1` -/

/-- Extension entry for `RealFP.besselJ0` (`J_0`). -/
def besselJ0Ext : ExtFn := { name := "besselJ0", evK := besselJ0K }

/-- Extension entry for `RealFP.besselJ1` (`J_1`). -/
def besselJ1Ext : ExtFn := { name := "besselJ1", evK := besselJ1K }

/-- Soundness of `besselJ0Ext` for `RealFP.besselJ0`; registers `besselJ0` for all realfp tactics. -/
@[realfp_fn] theorem besselJ0_sound : ExtSound besselJ0 (fun _ => False) besselJ0Ext where
  enc X hW hlo hhi _ x hx := BesselProof.besselJ0K_sound X hW hlo hhi x hx
  dom _ _ _ _ h := by simp [besselJ0Ext] at h
  deriv_extFree := rfl
  deriv _ h := h.elim

/-- Soundness of `besselJ1Ext` for `RealFP.besselJ1`; registers `besselJ1` for all realfp tactics. -/
@[realfp_fn] theorem besselJ1_sound : ExtSound besselJ1 (fun _ => False) besselJ1Ext where
  enc X hW hlo hhi _ x hx := BesselProof.besselJ1K_sound X hW hlo hhi x hx
  dom _ _ _ _ h := by simp [besselJ1Ext] at h
  deriv_extFree := rfl
  deriv _ h := h.elim

end RealFP
