/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Rigorous kernel-checked enclosures for Mathlib's `Real.Gamma` and `RealFP.lgamma`
(`Real.log ∘ Real.Gamma`), registered via `@[realfp_fn]`.

Mathematical method (standard axioms only, no complex analysis):
1. Let `g(x) = log Γ(x) - ((x - 1/2) log x - x + (1/2) log(2π))` for `x > 0`.
   Then `g(x) - g(x + 1) = Δ(x) := (x + 1/2) log((x + 1)/x) - 1`, and `g(x) → 0` as `x → ∞`
   (proved from Mathlib's `BohrMollerup` log-convexity and `Stirling.tendsto_stirlingSeq_sqrt_pi`).
2. For the 6-term and 7-term Stirling polynomials `S_6(x)` and `S_7(x)`, the second derivatives
   of `h_6(x) = Δ(x) - (S_6(x) - S_6(x + 1))` and `h_7(x) = (S_7(x) - S_7(x + 1)) - Δ(x)` are
   pure rational functions whose numerators have all nonnegative coefficients on `x > 0`.
   Integrating twice from `+∞` and telescoping `∑_{j=0}^{n-1} Δ(x + j) = g(x) - g(x + n)`
   gives `S_6(x) ≤ g(x) ≤ S_7(x)` for every `x > 0` (accuracy `< 1.4 × 10⁻¹⁸` for `x ≥ 16`).
3. Interval evaluation `lgammaK` / `gammaK` uses `Real.Gamma_strictAntiOn_Ioc`,
   `Real.Gamma_strictMonoOn_Ici`, `Real.convexOn_log_Gamma` (secant-slope lower bound across
   the minimum in `(1, 2)`), and `Real.Gamma_add_one` for negative non-integers.
-/
import Interval64.Gamma
import RealFPMathlib.Registry
import RealFPMathlib.Transc
import RealFPMathlib.IntervalSound
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds

open Real Set Filter Topology
open Interval64 Interval64.Spec Interval64.Transc Interval64.Gamma Interval64.KF

namespace RealFP

/-- Log-Gamma function `Real.log (Real.Gamma x)`, registered as a realfp extension
so large arguments (where `Γ(x)` overflows binary64) stay finite and tight. -/
noncomputable def lgamma (x : ℝ) : ℝ := Real.log (Real.Gamma x)

namespace GammaProof

/-! ### Part 1: Stirling's series bounds `S_6(x) ≤ g(x) ≤ S_7(x)` for all `x > 0` -/

/-- Stirling remainder `g(x) = log Γ(x) - ((x - 1/2) log x - x + (1/2) log(2π))`. -/
noncomputable def stirlingRem (x : ℝ) : ℝ :=
  Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2)

/-- First difference `Δ(x) = (x + 1/2) log((x + 1)/x) - 1`. -/
noncomputable def delta (x : ℝ) : ℝ :=
  (x + 1 / 2) * Real.log ((x + 1) / x) - 1

/-- 6-term Stirling series `S_6(x)` (lower bound on `stirlingRem x` for all `x > 0`). -/
noncomputable def stirlingS6 (x : ℝ) : ℝ :=
  1 / (12 * x) - 1 / (360 * x ^ 3) + 1 / (1260 * x ^ 5) - 1 / (1680 * x ^ 7)
    + 1 / (1188 * x ^ 9) - 691 / (360360 * x ^ 11)

/-- 7-term Stirling series `S_7(x)` (upper bound on `stirlingRem x` for all `x > 0`). -/
noncomputable def stirlingS7 (x : ℝ) : ℝ :=
  stirlingS6 x + 1 / (156 * x ^ 13)

theorem stirlingRem_sub_add_one {x : ℝ} (hx : 0 < x) :
    stirlingRem x - stirlingRem (x + 1) = delta x := by
  unfold stirlingRem delta
  have hx1 : 0 < x + 1 := by linarith
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' hGx.ne', Real.log_div hx1.ne' hx.ne']
  ring

theorem stirlingRem_sub_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    stirlingRem x - stirlingRem (x + n) = ∑ j ∈ Finset.range n, delta (x + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, ← add_assoc]
    have hxn : 0 < x + (n : ℝ) := by positivity
    have hstep := stirlingRem_sub_add_one hxn
    linarith

/-- If `h'' ≥ 0` on `(0, ∞)` and `h' → 0`, `h → 0` at `+∞`, then `0 ≤ h x` for all `x > 0`. -/
theorem nonneg_of_second_deriv_nonneg {h h' h'' : ℝ → ℝ}
    (hd1 : ∀ x > 0, HasDerivAt h (h' x) x)
    (hd2 : ∀ x > 0, HasDerivAt h' (h'' x) x)
    (h2nn : ∀ x > 0, 0 ≤ h'' x)
    (ht1 : Tendsto h' atTop (𝓝 0))
    (ht0 : Tendsto h atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) : 0 ≤ h x := by
  -- Step 1: h' is monotone on Ioi 0, so h' y ≤ 0 for all y > 0.
  have hm1 : MonotoneOn h' (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun y hy => (hd2 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd2 y (by rwa [interior_Ioi] at hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd2 y (by rwa [interior_Ioi] at hy)).deriv]; exact h2nn y (by rwa [interior_Ioi] at hy))
  have h1le : ∀ y > 0, h' y ≤ 0 := fun y hy => by
    have hEv : ∀ᶠ z in atTop, h' y ≤ h' z :=
      (eventually_ge_atTop y).mono fun z hz => hm1 hy (lt_of_lt_of_le hy hz) hz
    exact ge_of_tendsto ht1 hEv
  -- Step 2: h is antitone on Ioi 0, so 0 ≤ h x.
  have hm0 : AntitoneOn h (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun y hy => (hd1 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd1 y (by rwa [interior_Ioi] at hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd1 y (by rwa [interior_Ioi] at hy)).deriv]; exact h1le y (by rwa [interior_Ioi] at hy))
  have hEv0 : ∀ᶠ z in atTop, h z ≤ h x :=
    (eventually_ge_atTop x).mono fun z hz => hm0 hx (lt_of_lt_of_le hx hz) hz
  exact le_of_tendsto ht0 hEv0

/-- First derivative of `Δ(x)`. -/
noncomputable def delta' (x : ℝ) : ℝ :=
  Real.log ((x + 1) / x) - (x + 1 / 2) / (x * (x + 1))

theorem hasDerivAt_delta {x : ℝ} (hx : 0 < x) : HasDerivAt delta (delta' x) x := by
  unfold delta delta'
  have hx1 : 0 < x + 1 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t + 1 / 2) 1 x := (hasDerivAt_id x).add_const _
  have hdiv : HasDerivAt (fun t : ℝ => (t + 1) / t) (-1 / x ^ 2) x := by
    have := ((hasDerivAt_id x).add_const (1 : ℝ)).div (hasDerivAt_id x) hx.ne'
    convert this using 1
    · funext t; simp
    · simp only [id]; field_simp [hx.ne']; ring
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((t + 1) / t)) (-1 / (x * (x + 1))) x := by
    have := hdiv.log (div_pos hx1 hx).ne'
    convert this using 1; field_simp [hx.ne', hx1.ne']
  have hmul := (h1.mul hlog).sub_const (1 : ℝ)
  convert hmul using 1; field_simp [hx.ne', hx1.ne']; ring

theorem hasDerivAt_delta' {x : ℝ} (hx : 0 < x) :
    HasDerivAt delta' (1 / (2 * x ^ 2 * (x + 1) ^ 2)) x := by
  unfold delta'
  have hx1 : 0 < x + 1 := by linarith
  have hdiv : HasDerivAt (fun t : ℝ => (t + 1) / t) (-1 / x ^ 2) x := by
    have := ((hasDerivAt_id x).add_const (1 : ℝ)).div (hasDerivAt_id x) hx.ne'
    convert this using 1
    · funext t; simp
    · simp only [id]; field_simp [hx.ne']; ring
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((t + 1) / t)) (-1 / (x * (x + 1))) x := by
    have := hdiv.log (div_pos hx1 hx).ne'
    convert this using 1; field_simp [hx.ne', hx1.ne']
  have hnum : HasDerivAt (fun t : ℝ => t + 1 / 2) 1 x := (hasDerivAt_id x).add_const _
  have hden : HasDerivAt (fun t : ℝ => t * (t + 1)) (2 * x + 1) x := by
    have := (hasDerivAt_id x).mul ((hasDerivAt_id x).add_const (1 : ℝ))
    convert this using 1
    · funext t; simp
    · simp only [id]; ring
  have hq := hnum.div hden (mul_pos hx hx1).ne'
  convert hlog.sub hq using 1; field_simp [hx.ne', hx1.ne']; ring

theorem tendsto_delta_atTop : Tendsto delta atTop (𝓝 0) := by
  -- Use 1/(x+1) ≤ log((x+1)/x) ≤ 1/x on x > 0.
  refine squeeze_zero_norm' (a := fun x : ℝ => 1 / (2 * x)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx1 : 0 < x + 1 := by linarith
    have hle : Real.log ((x + 1) / x) ≤ 1 / x := by
      have := Real.log_le_sub_one_of_pos (div_pos hx1 hx)
      have h1 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
      linarith
    have hge : 1 / (x + 1) ≤ Real.log ((x + 1) / x) := by
      have h0 := Real.log_le_sub_one_of_pos (div_pos hx hx1)
      have h1 : Real.log (x / (x + 1)) = -Real.log ((x + 1) / x) := by
        rw [Real.log_div hx.ne' hx1.ne', Real.log_div hx1.ne' hx.ne']; ring
      have h2 : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
      linarith
    have hup : delta x ≤ 1 / (2 * x) := by
      unfold delta
      have h1 : (x + 1 / 2) * Real.log ((x + 1) / x) ≤ (x + 1 / 2) * (1 / x) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      have h2 : (x + 1 / 2) * (1 / x) - 1 = 1 / (2 * x) := by field_simp; ring
      linarith
    have hlo : -(1 / (2 * x)) ≤ delta x := by
      unfold delta
      have h1 : (x + 1 / 2) * (1 / (x + 1)) ≤ (x + 1 / 2) * Real.log ((x + 1) / x) :=
        mul_le_mul_of_nonneg_left hge (by linarith)
      have h2 : (x + 1 / 2) * (1 / (x + 1)) - 1 = -(1 / (2 * (x + 1))) := by field_simp; ring
      have h3 : 1 / (2 * (x + 1)) ≤ 1 / (2 * x) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hlo, hup⟩
  · exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)

theorem tendsto_delta'_atTop : Tendsto delta' atTop (𝓝 0) := by
  unfold delta'
  have h1 : Tendsto (fun x : ℝ => (x + 1) / x) atTop (𝓝 1) := by
    have : (fun x : ℝ => (x + 1) / x) =ᶠ[atTop] fun x : ℝ => 1 + 1 / x :=
      (eventually_gt_atTop (0 : ℝ)).mono fun x hx => by field_simp
    refine (Tendsto.congr' this.symm ?_)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hlog : Tendsto (fun x : ℝ => Real.log ((x + 1) / x)) atTop (𝓝 0) := by
    have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h0; exact h0
  have h2 : Tendsto (fun x : ℝ => (x + 1 / 2) / (x * (x + 1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => 1 / x) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hx]
    nlinarith
  simpa using hlog.sub h2

/-- Helper for derivatives of `c / x^k`. -/
theorem hasDerivAt_const_div_pow (c : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => c / t ^ k) (-(c * k) / x ^ (k + 1)) x := by
  cases k with
  | zero =>
    simpa using (hasDerivAt_const x c)
  | succ k =>
    have h := (hasDerivAt_const x c).div ((hasDerivAt_id x).pow (k + 1)) (pow_ne_zero (k + 1) hx)
    convert h using 1
    · funext t; simp
    · simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, zero_mul, zero_sub, mul_one]
      field_simp [hx]; ring

theorem tendsto_const_div_pow_atTop (c : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ => c / x ^ k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))

theorem tendsto_shift_atTop {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => f (x + 1)) atTop (𝓝 L) :=
  hf.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)

/-- First and second derivatives of `stirlingS6`. -/
noncomputable def stirlingS6' (x : ℝ) : ℝ :=
  -1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) - 1 / (252 * x ^ 6) + 1 / (240 * x ^ 8)
    - 1 / (132 * x ^ 10) + 691 / (32760 * x ^ 12)

noncomputable def stirlingS6'' (x : ℝ) : ℝ :=
  1 / (6 * x ^ 3) - 1 / (30 * x ^ 5) + 1 / (42 * x ^ 7) - 1 / (30 * x ^ 9)
    + 5 / (66 * x ^ 11) - 691 / (2730 * x ^ 13)

theorem hasDerivAt_stirlingS6 {x : ℝ} (hx : 0 < x) : HasDerivAt stirlingS6 (stirlingS6' x) x := by
  have hfn : stirlingS6 = fun t : ℝ => (1/12)/t^1 - (1/360)/t^3 + (1/1260)/t^5 - (1/1680)/t^7 + (1/1188)/t^9 - (691/360360)/t^11 := by
    funext t; unfold stirlingS6; ring
  rw [hfn]
  have h1 := hasDerivAt_const_div_pow (1 / 12) 1 hx.ne'
  have h3 := hasDerivAt_const_div_pow (1 / 360) 3 hx.ne'
  have h5 := hasDerivAt_const_div_pow (1 / 1260) 5 hx.ne'
  have h7 := hasDerivAt_const_div_pow (1 / 1680) 7 hx.ne'
  have h9 := hasDerivAt_const_div_pow (1 / 1188) 9 hx.ne'
  have h11 := hasDerivAt_const_div_pow (691 / 360360) 11 hx.ne'
  convert (((((h1.sub h3).add h5).sub h7).add h9).sub h11) using 1
  unfold stirlingS6'; field_simp [hx.ne']; ring

theorem hasDerivAt_stirlingS6' {x : ℝ} (hx : 0 < x) : HasDerivAt stirlingS6' (stirlingS6'' x) x := by
  have hfn : stirlingS6' = fun t : ℝ => (-1/12)/t^2 + (1/120)/t^4 - (1/252)/t^6 + (1/240)/t^8 - (1/132)/t^10 + (691/32760)/t^12 := by
    funext t; unfold stirlingS6'; ring
  rw [hfn]
  have h2 := hasDerivAt_const_div_pow (-1 / 12) 2 hx.ne'
  have h4 := hasDerivAt_const_div_pow (1 / 120) 4 hx.ne'
  have h6 := hasDerivAt_const_div_pow (1 / 252) 6 hx.ne'
  have h8 := hasDerivAt_const_div_pow (1 / 240) 8 hx.ne'
  have h10 := hasDerivAt_const_div_pow (1 / 132) 10 hx.ne'
  have h12 := hasDerivAt_const_div_pow (691 / 32760) 12 hx.ne'
  convert (((((h2.add h4).sub h6).add h8).sub h10).add h12) using 1
  unfold stirlingS6''; field_simp [hx.ne']; ring

noncomputable def stirlingS7' (x : ℝ) : ℝ := stirlingS6' x - 1 / (12 * x ^ 14)
noncomputable def stirlingS7'' (x : ℝ) : ℝ := stirlingS6'' x + 7 / (6 * x ^ 15)

theorem hasDerivAt_stirlingS7 {x : ℝ} (hx : 0 < x) : HasDerivAt stirlingS7 (stirlingS7' x) x := by
  have hfn : stirlingS7 = fun t : ℝ => stirlingS6 t + (1/156)/t^13 := by
    funext t; unfold stirlingS7; ring
  rw [hfn]
  have h13 := hasDerivAt_const_div_pow (1 / 156) 13 hx.ne'
  convert (hasDerivAt_stirlingS6 hx).add h13 using 1
  unfold stirlingS7'; field_simp [hx.ne']; ring

theorem hasDerivAt_stirlingS7' {x : ℝ} (hx : 0 < x) : HasDerivAt stirlingS7' (stirlingS7'' x) x := by
  have hfn : stirlingS7' = fun t : ℝ => stirlingS6' t - (1/12)/t^14 := by
    funext t; unfold stirlingS7'; ring
  rw [hfn]
  have h14 := hasDerivAt_const_div_pow (1 / 12) 14 hx.ne'
  convert (hasDerivAt_stirlingS6' hx).sub h14 using 1
  unfold stirlingS7''; field_simp [hx.ne']; ring

theorem tendsto_stirlingS6_atTop : Tendsto stirlingS6 atTop (𝓝 0) := by
  have heq : stirlingS6 = fun x : ℝ =>
      (1/12)/x^1 - (1/360)/x^3 + (1/1260)/x^5 - (1/1680)/x^7 + (1/1188)/x^9 - (691/360360)/x^11 := by
    funext x; unfold stirlingS6; ring
  rw [heq]
  have h := (((((tendsto_const_div_pow_atTop (1/12) 1 (by norm_num)).sub
    (tendsto_const_div_pow_atTop (1/360) 3 (by norm_num))).add
    (tendsto_const_div_pow_atTop (1/1260) 5 (by norm_num))).sub
    (tendsto_const_div_pow_atTop (1/1680) 7 (by norm_num))).add
    (tendsto_const_div_pow_atTop (1/1188) 9 (by norm_num))).sub
    (tendsto_const_div_pow_atTop (691/360360) 11 (by norm_num))
  simpa using h

theorem tendsto_stirlingS6'_atTop : Tendsto stirlingS6' atTop (𝓝 0) := by
  have heq : stirlingS6' = fun x : ℝ =>
      (-1/12)/x^2 + (1/120)/x^4 - (1/252)/x^6 + (1/240)/x^8 - (1/132)/x^10 + (691/32760)/x^12 := by
    funext x; unfold stirlingS6'; ring
  rw [heq]
  have h := (((((tendsto_const_div_pow_atTop (-1/12) 2 (by norm_num)).add
    (tendsto_const_div_pow_atTop (1/120) 4 (by norm_num))).sub
    (tendsto_const_div_pow_atTop (1/252) 6 (by norm_num))).add
    (tendsto_const_div_pow_atTop (1/240) 8 (by norm_num))).sub
    (tendsto_const_div_pow_atTop (1/132) 10 (by norm_num))).add
    (tendsto_const_div_pow_atTop (691/32760) 12 (by norm_num))
  simpa using h

theorem tendsto_stirlingS7_atTop : Tendsto stirlingS7 atTop (𝓝 0) := by
  have heq : stirlingS7 = fun x : ℝ => stirlingS6 x + (1/156)/x^13 := by
    funext x; unfold stirlingS7; ring
  rw [heq]
  simpa using tendsto_stirlingS6_atTop.add (tendsto_const_div_pow_atTop (1/156) 13 (by norm_num))

theorem tendsto_stirlingS7'_atTop : Tendsto stirlingS7' atTop (𝓝 0) := by
  have heq : stirlingS7' = fun x : ℝ => stirlingS6' x - (1/12)/x^14 := by
    funext x; unfold stirlingS7'; ring
  rw [heq]
  simpa using tendsto_stirlingS6'_atTop.sub (tendsto_const_div_pow_atTop (1/12) 14 (by norm_num))

/-- Key rational positivity for `S_6`: `Δ''(x) - (S_6''(x) - S_6''(x+1)) ≥ 0` for all `x > 0`. -/
theorem h6_second_deriv_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ 1 / (2 * x ^ 2 * (x + 1) ^ 2) - (stirlingS6'' x - stirlingS6'' (x + 1)) := by
  unfold stirlingS6''
  have hx1 : 0 < x + 1 := by linarith
  rw [show 1 / (2 * x ^ 2 * (x + 1) ^ 2) -
      ((1 / (6 * x ^ 3) - 1 / (30 * x ^ 5) + 1 / (42 * x ^ 7) - 1 / (30 * x ^ 9)
        + 5 / (66 * x ^ 11) - 691 / (2730 * x ^ 13)) -
       (1 / (6 * (x + 1) ^ 3) - 1 / (30 * (x + 1) ^ 5) + 1 / (42 * (x + 1) ^ 7) -
        1 / (30 * (x + 1) ^ 9) + 5 / (66 * (x + 1) ^ 11) - 691 / (2730 * (x + 1) ^ 13))) =
      (7601 + 98813 * x + 590603 * x ^ 2 + 2144311 * x ^ 3 + 5258266 * x ^ 4 + 9144850 * x ^ 5 +
       11494054 * x ^ 6 + 10392382 * x ^ 7 + 6539533 * x ^ 8 + 2627625 * x ^ 9 +
       525525 * x ^ 10) / (30030 * x ^ 13 * (x + 1) ^ 13) by
    field_simp [hx.ne', hx1.ne']; ring]
  positivity

/-- Key rational positivity for `S_7`: `(S_7''(x) - S_7''(x+1)) - Δ''(x) ≥ 0` for all `x > 0`. -/
theorem h7_second_deriv_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ (stirlingS7'' x - stirlingS7'' (x + 1)) - 1 / (2 * x ^ 2 * (x + 1) ^ 2) := by
  unfold stirlingS7'' stirlingS6''
  have hx1 : 0 < x + 1 := by linarith
  rw [show ((1 / (6 * x ^ 3) - 1 / (30 * x ^ 5) + 1 / (42 * x ^ 7) - 1 / (30 * x ^ 9)
        + 5 / (66 * x ^ 11) - 691 / (2730 * x ^ 13) + 7 / (6 * x ^ 15)) -
       (1 / (6 * (x + 1) ^ 3) - 1 / (30 * (x + 1) ^ 5) + 1 / (42 * (x + 1) ^ 7) -
        1 / (30 * (x + 1) ^ 9) + 5 / (66 * (x + 1) ^ 11) - 691 / (2730 * (x + 1) ^ 13) +
        7 / (6 * (x + 1) ^ 15))) - 1 / (2 * x ^ 2 * (x + 1) ^ 2) =
      (35035 + 525525 * x + 3671074 * x ^ 2 + 15826910 * x ^ 3 + 47026945 * x ^ 4 +
       101785775 * x ^ 5 + 165212684 * x ^ 6 + 203644532 * x ^ 7 + 190408205 * x ^ 8 +
       132824835 * x ^ 9 + 66391754 * x ^ 10 + 21723702 * x ^ 11 +
       3620617 * x ^ 12) / (30030 * x ^ 15 * (x + 1) ^ 15) by
    field_simp [hx.ne', hx1.ne']; ring]
  positivity

theorem stirlingS6_diff_le_delta {x : ℝ} (hx : 0 < x) :
    stirlingS6 x - stirlingS6 (x + 1) ≤ delta x := by
  have h := nonneg_of_second_deriv_nonneg
    (h := fun t => delta t - (stirlingS6 t - stirlingS6 (t + 1)))
    (h' := fun t => delta' t - (stirlingS6' t - stirlingS6' (t + 1)))
    (h'' := fun t => 1 / (2 * t ^ 2 * (t + 1) ^ 2) - (stirlingS6'' t - stirlingS6'' (t + 1)))
    (fun t ht => (hasDerivAt_delta ht).sub
      ((hasDerivAt_stirlingS6 ht).sub ((hasDerivAt_stirlingS6 (by linarith)).comp_add_const t 1)))
    (fun t ht => (hasDerivAt_delta' ht).sub
      ((hasDerivAt_stirlingS6' ht).sub ((hasDerivAt_stirlingS6' (by linarith)).comp_add_const t 1)))
    (fun t ht => h6_second_deriv_nonneg ht)
    (by simpa using tendsto_delta'_atTop.sub (tendsto_stirlingS6'_atTop.sub (tendsto_shift_atTop tendsto_stirlingS6'_atTop)))
    (by simpa using tendsto_delta_atTop.sub (tendsto_stirlingS6_atTop.sub (tendsto_shift_atTop tendsto_stirlingS6_atTop)))
    hx
  linarith

theorem delta_le_stirlingS7_diff {x : ℝ} (hx : 0 < x) :
    delta x ≤ stirlingS7 x - stirlingS7 (x + 1) := by
  have h := nonneg_of_second_deriv_nonneg
    (h := fun t => (stirlingS7 t - stirlingS7 (t + 1)) - delta t)
    (h' := fun t => (stirlingS7' t - stirlingS7' (t + 1)) - delta' t)
    (h'' := fun t => (stirlingS7'' t - stirlingS7'' (t + 1)) - 1 / (2 * t ^ 2 * (t + 1) ^ 2))
    (fun t ht => ((hasDerivAt_stirlingS7 ht).sub
      ((hasDerivAt_stirlingS7 (by linarith)).comp_add_const t 1)).sub (hasDerivAt_delta ht))
    (fun t ht => ((hasDerivAt_stirlingS7' ht).sub
      ((hasDerivAt_stirlingS7' (by linarith)).comp_add_const t 1)).sub (hasDerivAt_delta' ht))
    (fun t ht => h7_second_deriv_nonneg ht)
    (by simpa using (tendsto_stirlingS7'_atTop.sub (tendsto_shift_atTop tendsto_stirlingS7'_atTop)).sub tendsto_delta'_atTop)
    (by simpa using (tendsto_stirlingS7_atTop.sub (tendsto_shift_atTop tendsto_stirlingS7_atTop)).sub tendsto_delta_atTop)
    hx
  linarith

/-- `stirlingRem (n + 1) → 0` along natural numbers, from Mathlib's `Stirling.tendsto_stirlingSeq_sqrt_pi`. -/
theorem tendsto_stirlingRem_nat : Tendsto (fun n : ℕ => stirlingRem ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) - Real.log √π) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)) atTop (𝓝 (Real.log √π)) :=
      ((Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto).comp
        Stirling.tendsto_stirlingSeq_sqrt_pi
    simpa using h1.sub (tendsto_const_nhds (x := Real.log √π))
  have hdel : Tendsto (fun n : ℕ => delta (n : ℝ)) atTop (𝓝 0) :=
    tendsto_delta_atTop.comp tendsto_natCast_atTop_atTop
  have heq : (fun n : ℕ => stirlingRem ((n : ℝ) + 1)) =ᶠ[atTop]
      fun n : ℕ => (Real.log (Stirling.stirlingSeq n) - Real.log √π) - delta (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hfact : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
    unfold stirlingRem delta Stirling.stirlingSeq
    rw [hfact]
    have h2n : (0 : ℝ) < √(2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have hne : (0 : ℝ) < ((n : ℝ) / Real.exp 1) ^ n := by positivity
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
    rw [Real.log_div hnf.ne' (mul_pos h2n hne).ne', Real.log_mul h2n.ne' hne.ne',
      Real.log_sqrt (by positivity), Real.log_pow, Real.log_div hn0.ne' (Real.exp_pos 1).ne',
      Real.log_exp, Real.log_sqrt Real.pi_pos.le, Real.log_mul (by norm_num) hn0.ne',
      Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_div hn1.ne' hn0.ne']
    ring
  exact (Tendsto.congr' heq.symm (by simpa using hseq.sub hdel))

/-- `stirlingRem (x + n) → 0` as `n → ∞` for any fixed `x > 0`, using Mathlib's
`BohrMollerup` log-convexity bounds `f_add_nat_le` and `f_add_nat_ge`. -/
theorem tendsto_stirlingRem_add_nat {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => stirlingRem (x + n)) atTop (𝓝 0) := by
  -- Reduce to x ∈ (0, 1] by shifting x to its fractional part y = x - ⌊x⌋₊ (or 1 if integer).
  suffices hunit : ∀ y : ℝ, 0 < y → y ≤ 1 → Tendsto (fun n : ℕ => stirlingRem (y + n)) atTop (𝓝 0) by
    -- Write x = y + m with y ∈ (0, 1], m : ℕ
    let m : ℕ := ⌈x⌉₊ - 1
    have hceil : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx).ne'
    have hy0 : 0 < x - (m : ℝ) := by
      have : (m : ℝ) < x := by
        have hlt : (⌈x⌉₊ - 1 : ℕ) < ⌈x⌉₊ := by omega
        exact (Nat.lt_ceil.1 hlt)
      linarith
    have hy1 : x - (m : ℝ) ≤ 1 := by
      have : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have hm : (m : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by
        dsimp [m]; exact_mod_cast Nat.sub_add_cancel hceil
      linarith
    have hsub := (hunit (x - m) hy0 hy1).comp (tendsto_add_atTop_nat m)
    refine hsub.congr fun n => ?_
    dsimp [Function.comp]
    congr 1; push_cast; ring
  intro y hy0 hy1
  have hfeq : ∀ {z : ℝ}, 0 < z → (Real.log ∘ Real.Gamma) (z + 1) = (Real.log ∘ Real.Gamma) z + Real.log z := by
    intro z hz
    simp only [Function.comp_apply, Real.Gamma_add_one hz.ne', Real.log_mul hz.ne' (Real.Gamma_pos_of_pos hz).ne']
    ring
  -- For n ≥ 2:
  -- f_add_nat_le gives log Γ(n + y) ≤ log Γ(n) + y * log n
  -- f_add_nat_ge gives log Γ(n) + y * log(n - 1) ≤ log Γ(n + y)
  have hle : ∀ᶠ n : ℕ in atTop,
      stirlingRem (y + n) ≤ stirlingRem n + (n + y - 1 / 2) * Real.log (n / (n + y)) + y := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hny : (0 : ℝ) < (n : ℝ) + y := by linarith
    have hconv := Real.BohrMollerup.f_add_nat_le (n := n) Real.convexOn_log_Gamma hfeq (by omega) hy0 hy1
    simp only [Function.comp_apply] at hconv
    unfold stirlingRem
    rw [add_comm y (n : ℝ), Real.log_div hn0.ne' hny.ne']
    linarith
  have hge : ∀ᶠ n : ℕ in atTop,
      stirlingRem n + y * Real.log ((n - 1) / n) + (n + y - 1 / 2) * Real.log (n / (n + y)) + y ≤
        stirlingRem (y + n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hny : (0 : ℝ) < (n : ℝ) + y := by linarith
    have hconv := Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma hfeq hn hy0
    simp only [Function.comp_apply] at hconv
    unfold stirlingRem
    rw [add_comm y (n : ℝ), Real.log_div hn1.ne' hn0.ne', Real.log_div hn0.ne' hny.ne']
    linarith
  have hsr_n : Tendsto (fun n : ℕ => stirlingRem (n : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_stirlingRem_nat
    rw [← tendsto_add_atTop_iff_nat 1]
    exact h.congr fun n => by push_cast; rfl
  -- (n + y - 1/2) * log(n / (n + y)) + y → 0 as n → ∞
  have hmid : Tendsto (fun n : ℕ => ((n : ℝ) + y - 1 / 2) * Real.log ((n : ℝ) / ((n : ℝ) + y)) + y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => (y ^ 2 + y) / (n : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hny : (0 : ℝ) < (n : ℝ) + y := by linarith
      -- -y / n ≤ log(n / (n + y)) ≤ -y / (n + y)
      have hup_log : Real.log ((n : ℝ) / ((n : ℝ) + y)) ≤ -y / ((n : ℝ) + y) := by
        have := Real.log_le_sub_one_of_pos (div_pos hn0 hny)
        have h1 : (n : ℝ) / ((n : ℝ) + y) - 1 = -y / ((n : ℝ) + y) := by field_simp; ring
        linarith
      have hlo_log : -y / (n : ℝ) ≤ Real.log ((n : ℝ) / ((n : ℝ) + y)) := by
        have h0 := Real.log_le_sub_one_of_pos (div_pos hny hn0)
        have h1 : Real.log (((n : ℝ) + y) / (n : ℝ)) = -Real.log ((n : ℝ) / ((n : ℝ) + y)) := by
          rw [Real.log_div hny.ne' hn0.ne', Real.log_div hn0.ne' hny.ne']; ring
        have h2 : ((n : ℝ) + y) / (n : ℝ) - 1 = y / (n : ℝ) := by field_simp; ring
        have h3 : -(y / (n : ℝ)) = -y / (n : ℝ) := by ring
        linarith
      have hc : (0 : ℝ) ≤ (n : ℝ) + y - 1 / 2 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hU : ((n : ℝ) + y - 1 / 2) * Real.log ((n : ℝ) / ((n : ℝ) + y)) + y ≤ (y ^ 2 + y) / (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hup_log hc
        have h2 : ((n : ℝ) + y - 1 / 2) * (-y / ((n : ℝ) + y)) + y = y / (2 * ((n : ℝ) + y)) := by
          field_simp [hny.ne']; ring
        have h3 : y / (2 * ((n : ℝ) + y)) ≤ (y ^ 2 + y) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
        linarith
      have hL : -((y ^ 2 + y) / (n : ℝ)) ≤ ((n : ℝ) + y - 1 / 2) * Real.log ((n : ℝ) / ((n : ℝ) + y)) + y := by
        have h1 := mul_le_mul_of_nonneg_left hlo_log hc
        have h2 : ((n : ℝ) + y - 1 / 2) * (-y / (n : ℝ)) + y = -(y ^ 2 - y / 2) / (n : ℝ) := by
          field_simp [hn0.ne']; ring
        have h3 : -((y ^ 2 + y) / (n : ℝ)) ≤ -(y ^ 2 - y / 2) / (n : ℝ) := by
          rw [← neg_div, div_le_div_iff_of_pos_right hn0]; linarith
        linarith
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hL, hU⟩
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog1 : Tendsto (fun n : ℕ => y * Real.log (((n : ℝ) - 1) / (n : ℝ))) atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
      have heq : (fun n : ℕ => ((n : ℝ) - 1) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ => 1 - 1 / (n : ℝ) :=
        (eventually_ge_atTop 1).mono fun n hn => by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          field_simp
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      exact Tendsto.congr' heq.symm (by simpa using hsub)
    have hlg : Tendsto (fun n : ℕ => Real.log (((n : ℝ) - 1) / (n : ℝ))) atTop (𝓝 0) := by
      have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
      rw [Real.log_one] at h0; exact h0
    simpa using hlg.const_mul y
  have hloT : Tendsto (fun n : ℕ => stirlingRem n + y * Real.log ((n - 1) / n) +
      (n + y - 1 / 2) * Real.log (n / (n + y)) + y) atTop (𝓝 0) := by
    have h0 := (hsr_n.add hlog1).add hmid
    rw [zero_add, zero_add] at h0
    exact h0.congr fun n => by ring
  have hhiT : Tendsto (fun n : ℕ => stirlingRem n +
      (n + y - 1 / 2) * Real.log (n / (n + y)) + y) atTop (𝓝 0) := by
    have h0 := hsr_n.add hmid
    rw [zero_add] at h0
    exact h0.congr fun n => by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hloT hhiT hge hle

/-- **Main Stirling lower bound:** `S_6(x) ≤ g(x)` for all `x > 0`. -/
theorem stirlingS6_le_stirlingRem {x : ℝ} (hx : 0 < x) : stirlingS6 x ≤ stirlingRem x := by
  have htele : ∀ n : ℕ, stirlingS6 x - stirlingS6 (x + n) ≤ stirlingRem x - stirlingRem (x + n) := by
    intro n
    rw [stirlingRem_sub_add_nat hx n]
    have hsum : stirlingS6 x - stirlingS6 (x + n) = ∑ j ∈ Finset.range n, (stirlingS6 (x + j) - stirlingS6 (x + j + 1)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, ← add_assoc]; ring
    rw [hsum]
    exact Finset.sum_le_sum fun j _ => stirlingS6_diff_le_delta (by positivity)
  have hL : Tendsto (fun n : ℕ => stirlingS6 x - stirlingS6 (x + n)) atTop (𝓝 (stirlingS6 x)) := by
    have h0 := tendsto_stirlingS6_atTop.comp (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  have hR : Tendsto (fun n : ℕ => stirlingRem x - stirlingRem (x + n)) atTop (𝓝 (stirlingRem x)) := by
    simpa using tendsto_const_nhds.sub (tendsto_stirlingRem_add_nat hx)
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall htele)

/-- **Main Stirling upper bound:** `g(x) ≤ S_7(x)` for all `x > 0`. -/
theorem stirlingRem_le_stirlingS7 {x : ℝ} (hx : 0 < x) : stirlingRem x ≤ stirlingS7 x := by
  have htele : ∀ n : ℕ, stirlingRem x - stirlingRem (x + n) ≤ stirlingS7 x - stirlingS7 (x + n) := by
    intro n
    rw [stirlingRem_sub_add_nat hx n]
    have hsum : stirlingS7 x - stirlingS7 (x + n) = ∑ j ∈ Finset.range n, (stirlingS7 (x + j) - stirlingS7 (x + j + 1)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, ← add_assoc]; ring
    rw [hsum]
    exact Finset.sum_le_sum fun j _ => delta_le_stirlingS7_diff (by positivity)
  have hL : Tendsto (fun n : ℕ => stirlingRem x - stirlingRem (x + n)) atTop (𝓝 (stirlingRem x)) := by
    simpa using tendsto_const_nhds.sub (tendsto_stirlingRem_add_nat hx)
  have hR : Tendsto (fun n : ℕ => stirlingS7 x - stirlingS7 (x + n)) atTop (𝓝 (stirlingS7 x)) := by
    have h0 := tendsto_stirlingS7_atTop.comp (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall htele)

end GammaProof

/-! ## Part 2: Soundness of `Interval64.Gamma` and `@[realfp_fn]` registration -/

namespace GammaProof

open Interval64Proofs.Value Interval64Proofs.FloatBits

/-! ### Convexity consequences for `log Γ` and `Γ` on `(0, ∞)` -/

theorem log_Gamma_secant_le {u v w : ℝ} (hu : 0 < u) (huv : u < v) (hvw : v < w) :
    (Real.log (Gamma v) - Real.log (Gamma u)) / (v - u) ≤
      (Real.log (Gamma w) - Real.log (Gamma v)) / (w - v) := by
  have hvu : 0 < v - u := sub_pos.2 huv
  have hwv : 0 < w - v := sub_pos.2 hvw
  have hwu : 0 < w - u := sub_pos.2 (huv.trans hvw)
  set t := (v - u) / (w - u)
  have ht0 : 0 ≤ t := div_nonneg hvu.le hwu.le
  have ht1 : t ≤ 1 := (div_le_one hwu).2 (by linarith)
  have hv_eq : (1 - t) • u + t • w = v := by
    simp only [smul_eq_mul, t]; field_simp [hwu.ne']; ring
  have hconv := Real.convexOn_log_Gamma.2 hu (hu.trans (huv.trans hvw)) (sub_nonneg.2 ht1) ht0 (by ring)
  rw [hv_eq] at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hmul : (w - u) * Real.log (Gamma v) ≤
      (w - v) * Real.log (Gamma u) + (v - u) * Real.log (Gamma w) := by
    have h1 := mul_le_mul_of_nonneg_left hconv hwu.le
    have h2 : (w - u) * ((1 - t) * Real.log (Gamma u) + t * Real.log (Gamma w)) =
        (w - v) * Real.log (Gamma u) + (v - u) * Real.log (Gamma w) := by
      simp only [t]; field_simp [hwu.ne']; ring
    linarith
  rw [div_le_div_iff₀ hvu hwv]
  nlinarith

theorem log_Gamma_antiOn_Ioc {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Real.log (Gamma y) ≤ Real.log (Gamma x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have h12 : (1 : ℝ) < 2 := by norm_num
    have hsec : (Real.log (Gamma y) - Real.log (Gamma x)) / (y - x) ≤
        (Real.log (Gamma 2) - Real.log (Gamma 1)) / (2 - 1) := by
      rcases eq_or_lt_of_le hy with rfl | hy1
      · exact log_Gamma_secant_le hx hlt h12
      · exact (log_Gamma_secant_le hx hlt hy1).trans (log_Gamma_secant_le (hx.trans hlt) hy1 h12)
    have hg1 : Real.log (Gamma 1) = 0 := by simp [Real.Gamma_one]
    have hg2 : Real.log (Gamma 2) = 0 := by
      have : Gamma 2 = 1 := by norm_num [Real.Gamma_nat_eq_factorial]
      rw [this, Real.log_one]
    rw [hg1, hg2] at hsec
    simp only [sub_self, zero_div] at hsec
    have hyx : 0 < y - x := sub_pos.2 hlt
    have hle : Real.log (Gamma y) - Real.log (Gamma x) ≤ 0 := by
      by_contra h; push Not at h; linarith [div_pos h hyx]
    linarith

theorem log_Gamma_monoOn_Ici {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.log (Gamma x) ≤ Real.log (Gamma y) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have h12 : (1 : ℝ) < 2 := by norm_num
    have hsec : (Real.log (Gamma 2) - Real.log (Gamma 1)) / (2 - 1) ≤
        (Real.log (Gamma y) - Real.log (Gamma x)) / (y - x) := by
      rcases eq_or_lt_of_le hx with rfl | hx2
      · exact log_Gamma_secant_le one_pos h12 hlt
      · exact (log_Gamma_secant_le one_pos h12 hx2).trans (log_Gamma_secant_le (by positivity) hx2 hlt)
    have hg1 : Real.log (Gamma 1) = 0 := by simp [Real.Gamma_one]
    have hg2 : Real.log (Gamma 2) = 0 := by
      have : Gamma 2 = 1 := by norm_num [Real.Gamma_nat_eq_factorial]
      rw [this, Real.log_one]
    rw [hg1, hg2] at hsec
    simp only [sub_self, zero_div] at hsec
    have hyx : 0 < y - x := sub_pos.2 hlt
    have hge : 0 ≤ Real.log (Gamma y) - Real.log (Gamma x) := by
      by_contra h; push Not at h; linarith [div_neg_of_neg_of_pos h hyx]
    linarith

theorem Gamma_antiOn_Ioc {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Gamma y ≤ Gamma x := by
  have h := log_Gamma_antiOn_Ioc hx hxy hy
  rwa [Real.log_le_log_iff (Gamma_pos_of_pos (hx.trans_le hxy)) (Gamma_pos_of_pos hx)] at h

theorem Gamma_monoOn_Ici {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Gamma x ≤ Gamma y := by
  have h := log_Gamma_monoOn_Ici hx hxy
  rwa [Real.log_le_log_iff (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith))] at h

theorem log_Gamma_le_max {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.log (Gamma x) ≤ max (Real.log (Gamma a)) (Real.log (Gamma b)) := by
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · have : x = a := le_antisymm hxb hax
    subst this; exact le_max_left _ _
  · set t := (x - a) / (b - a)
    have hba : 0 < b - a := sub_pos.2 hab
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hax) hba.le
    have ht1 : t ≤ 1 := (div_le_one hba).2 (by linarith)
    have hx_eq : (1 - t) • a + t • b = x := by
      simp only [smul_eq_mul, t]; field_simp [hba.ne']; ring
    have hconv := Real.convexOn_log_Gamma.2 ha (ha.trans hab) (sub_nonneg.2 ht1) ht0 (by ring)
    rw [hx_eq] at hconv
    simp only [Function.comp_apply, smul_eq_mul] at hconv
    calc Real.log (Gamma x)
        ≤ (1 - t) * Real.log (Gamma a) + t * Real.log (Gamma b) := hconv
      _ ≤ (1 - t) * max (Real.log (Gamma a)) (Real.log (Gamma b)) +
          t * max (Real.log (Gamma a)) (Real.log (Gamma b)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max (Real.log (Gamma a)) (Real.log (Gamma b)) := by ring

theorem log_Gamma_secant_lower_left {a0 a b x : ℝ}
    (ha0 : 0 < a0) (ha0a : a0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.log (Gamma a) + min 0 ((Real.log (Gamma a) - Real.log (Gamma a0)) / (a - a0)) * (b - a) ≤
      Real.log (Gamma x) := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · have h1 : min 0 ((Real.log (Gamma a) - Real.log (Gamma a0)) / (a - a0)) * (b - a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (min_le_left _ _) (sub_nonneg.2 hxb)
    linarith
  · have hsec := log_Gamma_secant_le ha0 ha0a hlt
    have hxa : 0 < x - a := sub_pos.2 hlt
    have h1 : (Real.log (Gamma a) - Real.log (Gamma a0)) / (a - a0) * (x - a) ≤
        Real.log (Gamma x) - Real.log (Gamma a) :=
      (le_div_iff₀ hxa).1 hsec
    have h2 : min 0 ((Real.log (Gamma a) - Real.log (Gamma a0)) / (a - a0)) * (b - a) ≤
        min 0 ((Real.log (Gamma a) - Real.log (Gamma a0)) / (a - a0)) * (x - a) :=
      mul_le_mul_of_nonpos_left (by linarith) (min_le_left _ _)
    have h3 : min 0 ((Real.log (Gamma a) - Real.log (Gamma a0)) / (a - a0)) * (x - a) ≤
        (Real.log (Gamma a) - Real.log (Gamma a0)) / (a - a0) * (x - a) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hxa.le
    linarith

theorem log_Gamma_secant_lower_right {a b b0 x : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hbb0 : b < b0) :
    Real.log (Gamma b) - max 0 ((Real.log (Gamma b0) - Real.log (Gamma b)) / (b0 - b)) * (b - a) ≤
      Real.log (Gamma x) := by
  rcases eq_or_lt_of_le hxb with rfl | hlt
  · have h1 : 0 ≤ max 0 ((Real.log (Gamma b0) - Real.log (Gamma x)) / (b0 - x)) * (x - a) :=
      mul_nonneg (le_max_left _ _) (sub_nonneg.2 hax)
    linarith
  · have hsec := log_Gamma_secant_le (ha.trans_le hax) hlt hbb0
    have hbx : 0 < b - x := sub_pos.2 hlt
    have h1 : Real.log (Gamma b) - Real.log (Gamma x) ≤
        (Real.log (Gamma b0) - Real.log (Gamma b)) / (b0 - b) * (b - x) :=
      (div_le_iff₀ hbx).1 hsec
    have h2 : (Real.log (Gamma b0) - Real.log (Gamma b)) / (b0 - b) * (b - x) ≤
        max 0 ((Real.log (Gamma b0) - Real.log (Gamma b)) / (b0 - b)) * (b - x) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hbx.le
    have h3 : max 0 ((Real.log (Gamma b0) - Real.log (Gamma b)) / (b0 - b)) * (b - x) ≤
        max 0 ((Real.log (Gamma b0) - Real.log (Gamma b)) / (b0 - b)) * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_max_left _ _)
    linarith

/-! ### Rational constant and fixed-point Stirling bounds -/

private theorem exp_le_of_taylor_24 {x : ℝ} (hx : |x| ≤ 1) {hi : ℝ}
    (h : (∑ k ∈ Finset.range 24, x ^ k / (Nat.factorial k : ℝ)) +
        |x| ^ 24 * ((24 + 1 : ℕ) / ((Nat.factorial 24 : ℝ) * 24)) ≤ hi) :
    Real.exp x ≤ hi := by
  have hb := Real.exp_bound hx (n := 24) (by norm_num)
  have h1 := (abs_sub_le_iff.1 hb).1
  linarith

private theorem le_exp_of_taylor_24 {x : ℝ} (hx : |x| ≤ 1) {lo : ℝ}
    (h : lo ≤ (∑ k ∈ Finset.range 24, x ^ k / (Nat.factorial k : ℝ)) -
        |x| ^ 24 * ((24 + 1 : ℕ) / ((Nat.factorial 24 : ℝ) * 24))) :
    lo ≤ Real.exp x := by
  have hb := Real.exp_bound hx (n := 24) (by norm_num)
  have h1 := (abs_sub_le_iff.1 hb).2
  linarith

theorem halfLogTwoPi_bounds :
    (halfLogTwoPiLo : ℝ) ≤ (1 / 2 : ℝ) * Real.log (2 * π) ∧
    (1 / 2 : ℝ) * Real.log (2 * π) ≤ (halfLogTwoPiHi : ℝ) := by
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  -- Use x = (2 * halfLogTwoPiLo) / 16 ≈ 0.11487 so exp(2*lo) = (exp x)^16 ≤ 2π
  constructor
  · have hlo_eq : (2 : ℝ) * (halfLogTwoPiLo : ℝ) = ((16 : ℕ) : ℝ) * ((halfLogTwoPiLo : ℝ) / 8) := by norm_num; ring
    have hgoal : Real.exp (2 * (halfLogTwoPiLo : ℝ)) ≤ 2 * π := by
      rw [hlo_eq, Real.exp_natCast_mul]
      set u : ℝ := (halfLogTwoPiLo : ℝ) / 8
      have hu_val : u = (16951423941496644916 : ℝ) / (8 * (2 : ℝ) ^ 64) := by
        simp only [u, halfLogTwoPiLo]; rw [RealFP.Transc.mkDyadic_eq]; push_cast; ring
      have hu_abs : |u| ≤ 1 := by rw [hu_val]; norm_num
      have h1 : Real.exp u ≤ (1121724593521402519165 : ℝ) / (10 ^ 21 : ℝ) := by
        apply exp_le_of_taylor_24 hu_abs
        rw [hu_val]; norm_num [Finset.sum_range_succ, Nat.factorial]
      have h2 : ((1121724593521402519165 : ℝ) / (10 ^ 21 : ℝ)) ^ 16 ≤ 2 * (3.14159265358979323846 : ℝ) := by
        norm_num
      have h3 : (2 : ℝ) * 3.14159265358979323846 ≤ 2 * π := by linarith [Real.pi_gt_d20]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 16).trans (h2.trans h3)
    have := Real.log_le_log (Real.exp_pos _) hgoal
    rw [Real.log_exp] at this
    linarith
  · have hhi_eq : (2 : ℝ) * (halfLogTwoPiHi : ℝ) = ((16 : ℕ) : ℝ) * ((halfLogTwoPiHi : ℝ) / 8) := by norm_num; ring
    have hgoal : 2 * π ≤ Real.exp (2 * (halfLogTwoPiHi : ℝ)) := by
      rw [hhi_eq, Real.exp_natCast_mul]
      set u : ℝ := (halfLogTwoPiHi : ℝ) / 8
      have hu_val : u = (16951423941496644917 : ℝ) / (8 * (2 : ℝ) ^ 64) := by
        simp only [u, halfLogTwoPiHi]; rw [RealFP.Transc.mkDyadic_eq]; push_cast; ring
      have hu_abs : |u| ≤ 1 := by rw [hu_val]; norm_num
      have h1 : (1121724593521402519167 : ℝ) / (10 ^ 21 : ℝ) ≤ Real.exp u := by
        apply le_exp_of_taylor_24 hu_abs
        rw [hu_val]; norm_num [Finset.sum_range_succ, Nat.factorial]
      have h2 : 2 * (3.14159265358979323847 : ℝ) ≤ ((1121724593521402519167 : ℝ) / (10 ^ 21 : ℝ)) ^ 16 := by
        norm_num
      have h3 : 2 * π ≤ (2 : ℝ) * 3.14159265358979323847 := by linarith [Real.pi_lt_d20]
      exact h3.trans (h2.trans (pow_le_pow_left₀ (by norm_num) h1 16))
    have := Real.log_le_log h2pi_pos hgoal
    rw [Real.log_exp] at this
    linarith

private theorem natDivLo_le (a b : ℕ) (hb : 0 < b) :
    (natDivLo a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold natDivLo
  rw [le_div_iff₀ (Nat.cast_pos.2 hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem le_natDivHi (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (natDivHi a b : ℝ) := by
  unfold natDivHi
  rw [div_le_iff₀ (Nat.cast_pos.2 hb)]
  have h : a ≤ (a + b - 1) / b * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have h3 : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
    omega
  exact_mod_cast h

private theorem fpMulLo_le (a b p : ℕ) :
    (fpMulLo a b p : ℝ) / (2 : ℝ) ^ p ≤
      ((a : ℝ) / (2 : ℝ) ^ p) * ((b : ℝ) / (2 : ℝ) ^ p) := by
  unfold fpMulLo
  have hp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h := natDivLo_le (a * b) (2 ^ p) (by positivity)
  unfold natDivLo at h
  push_cast at h
  calc ((a * b / 2 ^ p : ℕ) : ℝ) / (2 : ℝ) ^ p
      ≤ ((a : ℝ) * (b : ℝ) / (2 : ℝ) ^ p) / (2 : ℝ) ^ p := by gcongr
    _ = ((a : ℝ) / (2 : ℝ) ^ p) * ((b : ℝ) / (2 : ℝ) ^ p) := by ring

private theorem le_fpMulHi (a b p : ℕ) :
    ((a : ℝ) / (2 : ℝ) ^ p) * ((b : ℝ) / (2 : ℝ) ^ p) ≤
      (fpMulHi a b p : ℝ) / (2 : ℝ) ^ p := by
  unfold fpMulHi
  have hp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h := le_natDivHi (a * b) (2 ^ p) (by positivity)
  unfold natDivHi at h
  have heq : a * b + (2 ^ p - 1) = a * b + 2 ^ p - 1 := by
    have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  rw [← heq] at h
  push_cast at h
  calc ((a : ℝ) / (2 : ℝ) ^ p) * ((b : ℝ) / (2 : ℝ) ^ p)
      = ((a : ℝ) * (b : ℝ) / (2 : ℝ) ^ p) / (2 : ℝ) ^ p := by ring
    _ ≤ (((a * b + (2 ^ p - 1)) / 2 ^ p : ℕ) : ℝ) / (2 : ℝ) ^ p := by gcongr

private theorem mkDyadic_cast (n : ℤ) (p : ℕ) :
    ((mkDyadic n p : ℚ) : ℝ) = (n : ℝ) / (2 : ℝ) ^ p := by
  have h := RealFP.Transc.mkDyadic_eq n p
  exact_mod_cast h

theorem stirlingBounds_spec {y : ℚ} (hy : 0 < y) (p : ℕ) :
    ((stirlingBounds y p).1 : ℝ) ≤ stirlingS6 (y : ℝ) ∧
    stirlingS7 (y : ℝ) ≤ ((stirlingBounds y p).2 : ℝ) := by
  have hy_not_le : ¬ (y ≤ 0) := not_le.2 hy
  unfold stirlingBounds
  simp only [hy_not_le, ↓reduceIte]
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hynum_pos : 0 < y.num := Rat.num_pos.2 hy
  have hynum_nat_pos : 0 < y.num.toNat := by omega
  have hy_eq : (y : ℝ) = (y.num.toNat : ℝ) / (y.den : ℝ) := by
    have h1 : (y : ℚ) = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    have h2 : (y.num : ℝ) = (y.num.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hynum_pos.le).symm
    rw [← h2]; exact_mod_cast h1
  set scale := 2 ^ p
  set uLo := natDivLo (y.den * scale) y.num.toNat
  set uHi := natDivHi (y.den * scale) y.num.toNat
  have hp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hu_lo : (uLo : ℝ) / (2 : ℝ) ^ p ≤ 1 / (y : ℝ) := by
    have h := natDivLo_le (y.den * scale) y.num.toNat hynum_nat_pos
    rw [hy_eq]
    have hden : (0 : ℝ) < (y.den : ℝ) := Nat.cast_pos.2 y.den_pos
    have hnum : (0 : ℝ) < (y.num.toNat : ℝ) := Nat.cast_pos.2 hynum_nat_pos
    have h1 : (uLo : ℝ) ≤ (y.den : ℝ) * (2 : ℝ) ^ p / (y.num.toNat : ℝ) := by
      simpa [uLo, scale] using h
    rw [div_le_iff₀ hp]
    calc (uLo : ℝ) ≤ (y.den : ℝ) * (2 : ℝ) ^ p / (y.num.toNat : ℝ) := h1
      _ = 1 / ((y.num.toNat : ℝ) / (y.den : ℝ)) * (2 : ℝ) ^ p := by field_simp
  have hu_hi : 1 / (y : ℝ) ≤ (uHi : ℝ) / (2 : ℝ) ^ p := by
    have h := le_natDivHi (y.den * scale) y.num.toNat hynum_nat_pos
    rw [hy_eq]
    have hden : (0 : ℝ) < (y.den : ℝ) := Nat.cast_pos.2 y.den_pos
    have hnum : (0 : ℝ) < (y.num.toNat : ℝ) := Nat.cast_pos.2 hynum_nat_pos
    have h1 : (y.den : ℝ) * (2 : ℝ) ^ p / (y.num.toNat : ℝ) ≤ (uHi : ℝ) := by
      simpa [uHi, scale] using h
    rw [le_div_iff₀ hp]
    calc 1 / ((y.num.toNat : ℝ) / (y.den : ℝ)) * (2 : ℝ) ^ p
        = (y.den : ℝ) * (2 : ℝ) ^ p / (y.num.toNat : ℝ) := by field_simp
      _ ≤ (uHi : ℝ) := h1
  set u : ℝ := 1 / (y : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hmul_lo : ∀ {a b : ℕ} {x z : ℝ},
      (a : ℝ) / (2 : ℝ) ^ p ≤ x → (b : ℝ) / (2 : ℝ) ^ p ≤ z → 0 ≤ x → 0 ≤ z →
      (fpMulLo a b p : ℝ) / (2 : ℝ) ^ p ≤ x * z := fun {a b _ _} ha hb _ _ =>
    (fpMulLo_le a b p).trans (mul_le_mul ha hb (by positivity) (by positivity))
  have hmul_hi : ∀ {a b : ℕ} {x z : ℝ},
      x ≤ (a : ℝ) / (2 : ℝ) ^ p → z ≤ (b : ℝ) / (2 : ℝ) ^ p → 0 ≤ x → 0 ≤ z →
      x * z ≤ (fpMulHi a b p : ℝ) / (2 : ℝ) ^ p := fun {a b _ _} ha hb _ hz =>
    (mul_le_mul ha hb hz (by positivity)).trans (le_fpMulHi a b p)
  set u2Lo := fpMulLo uLo uLo p
  set u2Hi := fpMulHi uHi uHi p
  set u3Lo := fpMulLo u2Lo uLo p
  set u3Hi := fpMulHi u2Hi uHi p
  set u5Lo := fpMulLo u3Lo u2Lo p
  set u5Hi := fpMulHi u3Hi u2Hi p
  set u7Lo := fpMulLo u5Lo u2Lo p
  set u7Hi := fpMulHi u5Hi u2Hi p
  set u9Lo := fpMulLo u7Lo u2Lo p
  set u9Hi := fpMulHi u7Hi u2Hi p
  set u11Lo := fpMulLo u9Lo u2Lo p
  set u11Hi := fpMulHi u9Hi u2Hi p
  set u13Hi := fpMulHi u11Hi u2Hi p
  have hu2_lo : (u2Lo : ℝ) / (2 : ℝ) ^ p ≤ u ^ 2 := by
    simpa [pow_two] using hmul_lo hu_lo hu_lo hu0 hu0
  have hu2_hi : u ^ 2 ≤ (u2Hi : ℝ) / (2 : ℝ) ^ p := by
    simpa [pow_two] using hmul_hi hu_hi hu_hi hu0 hu0
  have hu3_lo : (u3Lo : ℝ) / (2 : ℝ) ^ p ≤ u ^ 3 := by
    have := hmul_lo hu2_lo hu_lo (by positivity) hu0; rwa [show u ^ 2 * u = u ^ 3 by ring] at this
  have hu3_hi : u ^ 3 ≤ (u3Hi : ℝ) / (2 : ℝ) ^ p := by
    have := hmul_hi hu2_hi hu_hi (by positivity) hu0; rwa [show u ^ 2 * u = u ^ 3 by ring] at this
  have hu5_lo : (u5Lo : ℝ) / (2 : ℝ) ^ p ≤ u ^ 5 := by
    have := hmul_lo hu3_lo hu2_lo (by positivity) (by positivity); rwa [show u ^ 3 * u ^ 2 = u ^ 5 by ring] at this
  have hu5_hi : u ^ 5 ≤ (u5Hi : ℝ) / (2 : ℝ) ^ p := by
    have := hmul_hi hu3_hi hu2_hi (by positivity) (by positivity); rwa [show u ^ 3 * u ^ 2 = u ^ 5 by ring] at this
  have hu7_lo : (u7Lo : ℝ) / (2 : ℝ) ^ p ≤ u ^ 7 := by
    have := hmul_lo hu5_lo hu2_lo (by positivity) (by positivity); rwa [show u ^ 5 * u ^ 2 = u ^ 7 by ring] at this
  have hu7_hi : u ^ 7 ≤ (u7Hi : ℝ) / (2 : ℝ) ^ p := by
    have := hmul_hi hu5_hi hu2_hi (by positivity) (by positivity); rwa [show u ^ 5 * u ^ 2 = u ^ 7 by ring] at this
  have hu9_lo : (u9Lo : ℝ) / (2 : ℝ) ^ p ≤ u ^ 9 := by
    have := hmul_lo hu7_lo hu2_lo (by positivity) (by positivity); rwa [show u ^ 7 * u ^ 2 = u ^ 9 by ring] at this
  have hu9_hi : u ^ 9 ≤ (u9Hi : ℝ) / (2 : ℝ) ^ p := by
    have := hmul_hi hu7_hi hu2_hi (by positivity) (by positivity); rwa [show u ^ 7 * u ^ 2 = u ^ 9 by ring] at this
  have hu11_lo : (u11Lo : ℝ) / (2 : ℝ) ^ p ≤ u ^ 11 := by
    have := hmul_lo hu9_lo hu2_lo (by positivity) (by positivity); rwa [show u ^ 9 * u ^ 2 = u ^ 11 by ring] at this
  have hu11_hi : u ^ 11 ≤ (u11Hi : ℝ) / (2 : ℝ) ^ p := by
    have := hmul_hi hu9_hi hu2_hi (by positivity) (by positivity); rwa [show u ^ 9 * u ^ 2 = u ^ 11 by ring] at this
  have hu13_hi : u ^ 13 ≤ (u13Hi : ℝ) / (2 : ℝ) ^ p := by
    have := hmul_hi hu11_hi hu2_hi (by positivity) (by positivity); rwa [show u ^ 11 * u ^ 2 = u ^ 13 by ring] at this
  have hdiv_lo : ∀ {a c : ℕ} {v : ℝ}, 0 < c → (a : ℝ) / (2 : ℝ) ^ p ≤ v →
      (natDivLo a c : ℝ) / (2 : ℝ) ^ p ≤ v / (c : ℝ) := fun {a c v} hc hv => by
    have h1 := natDivLo_le a c hc
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 hc
    calc (natDivLo a c : ℝ) / (2 : ℝ) ^ p
        ≤ ((a : ℝ) / (c : ℝ)) / (2 : ℝ) ^ p := by gcongr
      _ = ((a : ℝ) / (2 : ℝ) ^ p) / (c : ℝ) := by ring
      _ ≤ v / (c : ℝ) := by gcongr
  have hdiv_hi : ∀ {a c : ℕ} {v : ℝ}, 0 < c → v ≤ (a : ℝ) / (2 : ℝ) ^ p →
      v / (c : ℝ) ≤ (natDivHi a c : ℝ) / (2 : ℝ) ^ p := fun {a c v} hc hv => by
    have h1 := le_natDivHi a c hc
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 hc
    calc v / (c : ℝ)
        ≤ ((a : ℝ) / (2 : ℝ) ^ p) / (c : ℝ) := by gcongr
      _ = ((a : ℝ) / (c : ℝ)) / (2 : ℝ) ^ p := by ring
      _ ≤ (natDivHi a c : ℝ) / (2 : ℝ) ^ p := by gcongr
  have h691_lo : ((691 * u11Lo : ℕ) : ℝ) / (2 : ℝ) ^ p ≤ 691 * u ^ 11 := by
    push_cast; rw [mul_div_assoc]; gcongr
  have h691_hi : 691 * u ^ 11 ≤ ((691 * u11Hi : ℕ) : ℝ) / (2 : ℝ) ^ p := by
    push_cast; rw [mul_div_assoc]; gcongr
  have ht1_lo := hdiv_lo (c := 12) (by norm_num) hu_lo
  have ht1_hi := hdiv_hi (c := 12) (by norm_num) hu_hi
  have ht3_lo := hdiv_lo (c := 360) (by norm_num) hu3_lo
  have ht3_hi := hdiv_hi (c := 360) (by norm_num) hu3_hi
  have ht5_lo := hdiv_lo (c := 1260) (by norm_num) hu5_lo
  have ht5_hi := hdiv_hi (c := 1260) (by norm_num) hu5_hi
  have ht7_lo := hdiv_lo (c := 1680) (by norm_num) hu7_lo
  have ht7_hi := hdiv_hi (c := 1680) (by norm_num) hu7_hi
  have ht9_lo := hdiv_lo (c := 1188) (by norm_num) hu9_lo
  have ht9_hi := hdiv_hi (c := 1188) (by norm_num) hu9_hi
  have ht11_lo := hdiv_lo (c := 360360) (by norm_num) h691_lo
  have ht11_hi := hdiv_hi (c := 360360) (by norm_num) h691_hi
  have ht13_hi := hdiv_hi (c := 156) (by norm_num) hu13_hi
  have hS6 : stirlingS6 (y : ℝ) =
      u / 12 - u ^ 3 / 360 + u ^ 5 / 1260 - u ^ 7 / 1680 + u ^ 9 / 1188 -
        691 * u ^ 11 / 360360 := by
    simp only [stirlingS6, u]; field_simp [hyR.ne']
  have hS7 : stirlingS7 (y : ℝ) =
      u / 12 - u ^ 3 / 360 + u ^ 5 / 1260 - u ^ 7 / 1680 + u ^ 9 / 1188 -
        691 * u ^ 11 / 360360 + u ^ 13 / 156 := by
    simp only [stirlingS7, stirlingS6, u]; field_simp [hyR.ne']
  simp only [mkDyadic_cast]
  push_cast at ht1_lo ht1_hi ht3_lo ht3_hi ht5_lo ht5_hi ht7_lo ht7_hi ht9_lo ht9_hi ht11_lo ht11_hi ht13_hi ⊢
  constructor
  · rw [hS6]
    have : (((natDivLo uLo 12 : ℝ) - (natDivHi u3Hi 360 : ℝ) + (natDivLo u5Lo 1260 : ℝ) -
        (natDivHi u7Hi 1680 : ℝ) + (natDivLo u9Lo 1188 : ℝ) -
        (natDivHi (691 * u11Hi) 360360 : ℝ)) / (2 : ℝ) ^ p) =
      (natDivLo uLo 12 : ℝ) / (2 : ℝ) ^ p - (natDivHi u3Hi 360 : ℝ) / (2 : ℝ) ^ p +
      (natDivLo u5Lo 1260 : ℝ) / (2 : ℝ) ^ p - (natDivHi u7Hi 1680 : ℝ) / (2 : ℝ) ^ p +
      (natDivLo u9Lo 1188 : ℝ) / (2 : ℝ) ^ p - (natDivHi (691 * u11Hi) 360360 : ℝ) / (2 : ℝ) ^ p := by ring
    linarith
  · rw [hS7]
    have : (((natDivHi uHi 12 : ℝ) - (natDivLo u3Lo 360 : ℝ) + (natDivHi u5Hi 1260 : ℝ) -
        (natDivLo u7Lo 1680 : ℝ) + (natDivHi u9Hi 1188 : ℝ) -
        (natDivLo (691 * u11Lo) 360360 : ℝ) + (natDivHi u13Hi 156 : ℝ)) / (2 : ℝ) ^ p) =
      (natDivHi uHi 12 : ℝ) / (2 : ℝ) ^ p - (natDivLo u3Lo 360 : ℝ) / (2 : ℝ) ^ p +
      (natDivHi u5Hi 1260 : ℝ) / (2 : ℝ) ^ p - (natDivLo u7Lo 1680 : ℝ) / (2 : ℝ) ^ p +
      (natDivHi u9Hi 1188 : ℝ) / (2 : ℝ) ^ p - (natDivLo (691 * u11Lo) 360360 : ℝ) / (2 : ℝ) ^ p +
      (natDivHi u13Hi 156 : ℝ) / (2 : ℝ) ^ p := by ring
    linarith

/-! ### `expSplitBounds`, `lgammaStirlingBounds`, `lgammaPosBounds`, `gammaPosBounds`, `gammaNegBounds` -/

theorem expSplitBounds_spec (q : ℚ) (p : ℕ) :
    ((expSplitBounds q p).1 : ℝ) ≤ Real.exp (q : ℝ) ∧
    Real.exp (q : ℝ) ≤ ((expSplitBounds q p).2 : ℝ) := by
  unfold expSplitBounds
  set m0 : ℤ := q.floor
  set f : ℚ := q - (m0 : ℚ)
  set m1 : ℤ := (f * (2 ^ 20 : ℚ)).floor
  set q1 : ℚ := (m1 : ℚ) / (2 ^ 20 : ℚ)
  set r : ℚ := f - q1
  have hsum : (q : ℝ) = ((m0 : ℚ) : ℝ) + (q1 : ℝ) + (r : ℝ) := by
    have : q = (m0 : ℚ) + q1 + r := by simp only [r, f]; ring
    exact_mod_cast this
  have hexp : Real.exp (q : ℝ) = Real.exp ((m0 : ℚ) : ℝ) * Real.exp (q1 : ℝ) * Real.exp (r : ℝ) := by
    rw [hsum, Real.exp_add, Real.exp_add]
  have ha := RealFP.Transc.expBounds_spec (m0 : ℚ) p
  have hb := RealFP.Transc.expBounds_spec q1 p
  have hc := RealFP.Transc.expBounds_spec r p
  have hlo : ∀ {x : ℚ} {e : ℝ}, (x : ℝ) ≤ e → 0 < e →
      ((if x < 0 then (0 : ℚ) else x : ℚ) : ℝ) ≤ e ∧
      0 ≤ ((if x < 0 then (0 : ℚ) else x : ℚ) : ℝ) := fun {x _} hx he => by
    split_ifs with h
    · exact ⟨by simpa using he.le, by norm_num⟩
    · exact ⟨hx, by exact_mod_cast not_lt.1 h⟩
  have hhi : ∀ {x : ℚ} {e : ℝ}, e ≤ (x : ℝ) → 0 < e →
      e ≤ ((if x < 0 then (0 : ℚ) else x : ℚ) : ℝ) := fun {x _} hx he => by
    by_cases h : x < 0
    · exfalso
      have : (x : ℝ) < 0 := by exact_mod_cast h
      linarith
    · simp only [h, ↓reduceIte]; exact hx
  have haL := hlo ha.1 (Real.exp_pos _)
  have hbL := hlo hb.1 (Real.exp_pos _)
  have hcL := hlo hc.1 (Real.exp_pos _)
  have haH := hhi ha.2 (Real.exp_pos _)
  have hbH := hhi hb.2 (Real.exp_pos _)
  have hcH := hhi hc.2 (Real.exp_pos _)
  dsimp only
  rw [hexp]
  push_cast
  constructor
  · exact mul_le_mul (mul_le_mul haL.1 hbL.1 hbL.2 (Real.exp_pos _).le) hcL.1 hcL.2 (by positivity)
  · exact mul_le_mul (mul_le_mul haH hbH (Real.exp_pos _).le (le_trans (Real.exp_pos _).le haH))
      hcH (Real.exp_pos _).le (mul_nonneg (le_trans (Real.exp_pos _).le haH) (le_trans (Real.exp_pos _).le hbH))

theorem lgammaStirlingBounds_spec {y : ℚ} (hy : 1 ≤ y) (p : ℕ) :
    ((lgammaStirlingBounds y p).1 : ℝ) ≤ Real.log (Gamma (y : ℝ)) ∧
    Real.log (Gamma (y : ℝ)) ≤ ((lgammaStirlingBounds y p).2 : ℝ) := by
  unfold lgammaStirlingBounds
  have hy0 : (0 : ℚ) < y := by linarith
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy0
  have hym : (0 : ℝ) ≤ (y : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    linarith
  have hlog := RealFP.Transc.logBounds_spec hy0 p
  have hst := stirlingBounds_spec hy0 p
  have hpi := halfLogTwoPi_bounds
  have hremLo := stirlingS6_le_stirlingRem hyR
  have hremHi := stirlingRem_le_stirlingS7 hyR
  have hlg : Real.log (Gamma (y : ℝ)) =
      ((y : ℝ) - 1 / 2) * Real.log (y : ℝ) - (y : ℝ) + (1 / 2) * Real.log (2 * π) + stirlingRem (y : ℝ) := by
    unfold stirlingRem; ring
  dsimp only
  push_cast
  rw [hlg]
  constructor
  · have hmul : ((y : ℝ) - 1 / 2) * ((logBounds y p).1 : ℝ) ≤ ((y : ℝ) - 1 / 2) * Real.log (y : ℝ) :=
      mul_le_mul_of_nonneg_left hlog.1 hym
    linarith [hpi.1, hst.1, hremLo]
  · have hmul : ((y : ℝ) - 1 / 2) * Real.log (y : ℝ) ≤ ((y : ℝ) - 1 / 2) * ((logBounds y p).2 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog.2 hym
    linarith [hpi.2, hst.2, hremHi]

theorem risingProd_pos {q : ℚ} (hq : 0 < q) (k : ℕ) : 0 < risingProd q k := by
  induction k with
  | zero => simp [risingProd]
  | succ k ih =>
    simp only [risingProd]
    exact mul_pos ih (by positivity)

theorem risingProd_eq_Gamma_div {q : ℚ} (k : ℕ) (hneq : ∀ j < k, (q : ℝ) + (j : ℝ) ≠ 0) :
    Gamma ((q : ℝ) + (k : ℝ)) = (risingProd q k : ℝ) * Gamma (q : ℝ) := by
  induction k with
  | zero => simp [risingProd]
  | succ k ih =>
    have ih' := ih (fun j hj => hneq j (Nat.lt_succ_of_lt hj))
    have hk : (q : ℝ) + (k : ℝ) ≠ 0 := hneq k (Nat.lt_succ_self k)
    have hadd : (q : ℝ) + ((k + 1 : ℕ) : ℝ) = ((q : ℝ) + (k : ℝ)) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one hk, ih']
    simp only [risingProd]; push_cast; ring

theorem shiftCount_add_ge (q : ℚ) (ymin : ℕ) :
    (ymin : ℚ) ≤ q + (shiftCount q ymin : ℚ) := by
  unfold shiftCount
  split_ifs with h
  · have hfl : (q.floor : ℚ) ≤ q := Rat.floor_le q
    have hle : q.floor ≤ (ymin : ℤ) := by
      have : (q.floor : ℚ) < (ymin : ℚ) := hfl.trans_lt h
      exact_mod_cast this.le
    have htoNat : (((ymin : ℤ) - q.floor).toNat : ℤ) = (ymin : ℤ) - q.floor :=
      Int.toNat_of_nonneg (by omega)
    have hq : (((ymin : ℤ) - q.floor).toNat : ℚ) = (ymin : ℚ) - (q.floor : ℚ) := by
      exact_mod_cast htoNat
    rw [hq]; linarith
  · push Not at h; simpa using h

theorem lgammaPosBounds_spec {q : ℚ} (hq : 0 < q) (p : ℕ) :
    ((lgammaPosBounds q p).1 : ℝ) ≤ Real.log (Gamma (q : ℝ)) ∧
    Real.log (Gamma (q : ℝ)) ≤ ((lgammaPosBounds q p).2 : ℝ) := by
  unfold lgammaPosBounds
  set ymin := if p ≤ 64 then 16 else 16 + p / 2
  have hymin : 1 ≤ ymin := by simp only [ymin]; split_ifs <;> omega
  set k := shiftCount q ymin
  set y := q + (k : ℚ)
  have hy : (1 : ℚ) ≤ y := by
    have h1 := shiftCount_add_ge q ymin
    have h2 : (1 : ℚ) ≤ (ymin : ℚ) := by exact_mod_cast hymin
    exact h2.trans h1
  have hst := lgammaStirlingBounds_spec hy p
  by_cases hk : k = 0
  · simp only [show shiftCount q ymin = 0 from hk, ↓reduceIte]
    have hyq : y = q := by simp [y, hk]
    simpa [hyq] using hst
  · simp only [show shiftCount q ymin ≠ 0 from hk, ↓reduceIte]
    have hprod_pos : 0 < risingProd q k := risingProd_pos hq k
    have hlogp := RealFP.Transc.logBounds_spec hprod_pos p
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hgam := risingProd_eq_Gamma_div (q := q) k (fun j _ => by positivity)
    have hyR : (y : ℝ) = (q : ℝ) + (k : ℝ) := by simp [y]
    have hlog_eq : Real.log (Gamma (q : ℝ)) = Real.log (Gamma (y : ℝ)) - Real.log (risingProd q k : ℝ) := by
      rw [hyR, hgam, Real.log_mul (by exact_mod_cast hprod_pos.ne') (Gamma_pos_of_pos hqR).ne']
      ring
    push_cast
    rw [hlog_eq]
    exact ⟨by linarith [hst.1, hlogp.2], by linarith [hst.2, hlogp.1]⟩

theorem gammaPosBounds_spec {q : ℚ} (hq : 0 < q) (p : ℕ) :
    ((gammaPosBounds q p).1 : ℝ) ≤ Gamma (q : ℝ) ∧
    Gamma (q : ℝ) ≤ ((gammaPosBounds q p).2 : ℝ) := by
  unfold gammaPosBounds
  set ymin := if p ≤ 64 then 16 else 16 + p / 2
  have hymin : 1 ≤ ymin := by simp only [ymin]; split_ifs <;> omega
  set k := shiftCount q ymin
  set y := q + (k : ℚ)
  have hy : (1 : ℚ) ≤ y := by
    have h1 := shiftCount_add_ge q ymin
    have h2 : (1 : ℚ) ≤ (ymin : ℚ) := by exact_mod_cast hymin
    exact h2.trans h1
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show (0 : ℚ) < y by linarith)
  have hst := lgammaStirlingBounds_spec hy p
  have hexpLo := expSplitBounds_spec (lgammaStirlingBounds y p).1 (max p 96)
  have hexpHi := expSplitBounds_spec (lgammaStirlingBounds y p).2 (max p 96)
  have hgyLo : ((expSplitBounds (lgammaStirlingBounds y p).1 (max p 96)).1 : ℝ) ≤ Gamma (y : ℝ) := by
    calc ((expSplitBounds (lgammaStirlingBounds y p).1 (max p 96)).1 : ℝ)
        ≤ Real.exp ((lgammaStirlingBounds y p).1 : ℝ) := hexpLo.1
      _ ≤ Real.exp (Real.log (Gamma (y : ℝ))) := Real.exp_le_exp.2 hst.1
      _ = Gamma (y : ℝ) := Real.exp_log (Gamma_pos_of_pos hyR)
  have hgyHi : Gamma (y : ℝ) ≤ ((expSplitBounds (lgammaStirlingBounds y p).2 (max p 96)).2 : ℝ) := by
    calc Gamma (y : ℝ)
        = Real.exp (Real.log (Gamma (y : ℝ))) := (Real.exp_log (Gamma_pos_of_pos hyR)).symm
      _ ≤ Real.exp ((lgammaStirlingBounds y p).2 : ℝ) := Real.exp_le_exp.2 hst.2
      _ ≤ ((expSplitBounds (lgammaStirlingBounds y p).2 (max p 96)).2 : ℝ) := hexpHi.2
  by_cases hk : k = 0
  · simp only [show shiftCount q ymin = 0 from hk, ↓reduceIte]
    have hyq : y = q := by simp [y, hk]
    exact ⟨by simpa [hyq] using hgyLo, by simpa [hyq] using hgyHi⟩
  · simp only [show shiftCount q ymin ≠ 0 from hk, ↓reduceIte]
    have hprod_pos : 0 < risingProd q k := risingProd_pos hq k
    have hprodR : (0 : ℝ) < (risingProd q k : ℝ) := by exact_mod_cast hprod_pos
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hgam := risingProd_eq_Gamma_div (q := q) k (fun j _ => by positivity)
    have hyR_eq : (y : ℝ) = (q : ℝ) + (k : ℝ) := by simp [y]
    have hq_eq : Gamma (q : ℝ) = Gamma (y : ℝ) / (risingProd q k : ℝ) := by
      rw [hyR_eq, hgam, mul_div_cancel_left₀ _ hprodR.ne']
    push_cast
    rw [hq_eq]
    exact ⟨div_le_div_of_nonneg_right hgyLo hprodR.le, div_le_div_of_nonneg_right hgyHi hprodR.le⟩

private theorem risingProd_ne_zero_implies {q : ℚ} {k : ℕ} (h : risingProd q k ≠ 0) :
    ∀ j < k, (q : ℝ) + (j : ℝ) ≠ 0 := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [risingProd, mul_ne_zero_iff] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
    · exact ih h.1 j hlt
    · exact_mod_cast h.2

theorem gammaNegBounds_spec {q : ℚ} {p : ℕ} {lo hi : ℚ}
    (h : gammaNegBounds q p = some (lo, hi)) :
    (lo : ℝ) ≤ Gamma (q : ℝ) ∧ Gamma (q : ℝ) ≤ (hi : ℝ) := by
  unfold gammaNegBounds at h
  by_cases h0 : 0 ≤ q
  · simp [h0] at h
  · simp only [h0, ↓reduceIte] at h
    set m : ℕ := (-q).ceil.toNat
    set z : ℚ := q + m
    by_cases hz : z ≤ 0
    · simp [z, m, hz] at h
    · simp only [hz, ↓reduceIte] at h
      by_cases hprod : risingProd q m = 0
      · simp [m, hprod] at h
      · simp only [hprod, ↓reduceIte] at h
        have hz_pos : 0 < z := not_le.1 hz
        have hgz := gammaPosBounds_spec hz_pos p
        have hgam := risingProd_eq_Gamma_div (q := q) m (risingProd_ne_zero_implies hprod)
        have hzR : (z : ℝ) = (q : ℝ) + (m : ℝ) := by simp [z]
        by_cases hpos : 0 < risingProd q m
        · simp only [hpos, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hprodR : (0 : ℝ) < (risingProd q m : ℝ) := by exact_mod_cast hpos
          have hq_eq : Gamma (q : ℝ) = Gamma (z : ℝ) / (risingProd q m : ℝ) := by
            rw [hzR, hgam, mul_div_cancel_left₀ _ hprodR.ne']
          push_cast; rw [hq_eq]
          exact ⟨div_le_div_of_nonneg_right hgz.1 hprodR.le, div_le_div_of_nonneg_right hgz.2 hprodR.le⟩
        · simp only [hpos, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hprod_neg : (risingProd q m : ℝ) < 0 := by
            have : risingProd q m < 0 := lt_of_le_of_ne (not_lt.1 hpos) hprod
            exact_mod_cast this
          have hq_eq : Gamma (q : ℝ) = Gamma (z : ℝ) / (risingProd q m : ℝ) := by
            rw [hzR, hgam, mul_div_cancel_left₀ _ hprod_neg.ne]
          push_cast; rw [hq_eq]
          have hinv : (risingProd q m : ℝ)⁻¹ ≤ 0 := inv_nonpos.2 hprod_neg.le
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact ⟨mul_le_mul_of_nonpos_right hgz.2 hinv,
                 mul_le_mul_of_nonpos_right hgz.1 hinv⟩

/-! ### Binary64 point-bound soundness (`lgammaDownBits`, `lgammaUpBits`, `gammaDownBits`, `gammaUpBits`) -/

private theorem bitsToEVal_eq_of_bitsToRat? {b : UInt64} {q : ℚ} (h : bitsToRat? b = some q) :
    bitsToEVal b = some (.rat q) := by
  unfold bitsToRat? at h
  unfold bitsToEVal
  cases hu : unpackBits b with
  | notANumber => simp [hu, toRat?] at h
  | infinity s => simp [hu, toRat?] at h
  | zero s => simp [hu, toRat?] at h; subst h; rfl
  | finite s m e hm => simp [hu, toRat?] at h; subst h; rfl

set_option exponentiation.threshold 2048 in
private theorem maxFinite_le_Gamma_172 :
    loR (bitsToEVal maxFiniteBits) (Gamma (172 : ℝ)) := by
  have h172 : Gamma (172 : ℝ) = (Nat.factorial 171 : ℝ) := by
    have := Real.Gamma_nat_eq_factorial 171
    rw [show ((171 : ℕ) : ℝ) + 1 = (172 : ℝ) by norm_num] at this
    exact this
  rw [h172]
  have hbits : bitsToRat? maxFiniteBits = some (((2 ^ 53 - 1) * 2 ^ 971 : ℕ) : ℚ) := by
    decide +kernel
  have hle_nat : (2 ^ 53 - 1) * 2 ^ 971 ≤ Nat.factorial 171 := by decide +kernel
  have hleR : ((((2 ^ 53 - 1) * 2 ^ 971 : ℕ) : ℚ) : ℝ) ≤ (Nat.factorial 171 : ℝ) := by
    exact_mod_cast hle_nat
  rw [bitsToEVal_eq_of_bitsToRat? hbits]
  exact hleR

theorem lgammaDownBits_loR {b : UInt64} {q : ℚ}
    (hb : bitsToRat? b = some q) (hq : 0 < q) :
    loR (bitsToEVal (lgammaDownBits b)) (Real.log (Gamma (q : ℝ))) := by
  show loR (bitsToEVal (lgammaDownBitsSpec b)) (Real.log (Gamma (q : ℝ)))
  unfold lgammaDownBitsSpec
  have hne : (b == posInfBits) = false := by
    by_contra h
    have hb_eq : b = posInfBits := by simpa using h
    rw [hb_eq] at hb
    have : bitsToRat? posInfBits = none := by decide
    rw [this] at hb; cases hb
  rw [hne, hb]
  simp only [Bool.false_eq_true, ↓reduceIte, not_le.2 hq]
  exact RealFP.Transc.ofRatDown_loR (lgammaPosBounds_spec hq 64).1

theorem lgammaUpBits_hiR {b : UInt64} {q : ℚ}
    (hb : bitsToRat? b = some q) (hq : 0 < q) :
    hiR (bitsToEVal (lgammaUpBits b)) (Real.log (Gamma (q : ℝ))) := by
  show hiR (bitsToEVal (lgammaUpBitsSpec b)) (Real.log (Gamma (q : ℝ)))
  unfold lgammaUpBitsSpec
  have hne : (b == posInfBits) = false := by
    by_contra h
    have hb_eq : b = posInfBits := by simpa using h
    rw [hb_eq] at hb
    have : bitsToRat? posInfBits = none := by decide
    rw [this] at hb; cases hb
  rw [hne, hb]
  simp only [Bool.false_eq_true, ↓reduceIte, not_le.2 hq]
  exact RealFP.Transc.ofRatUp_hiR (lgammaPosBounds_spec hq 64).2

theorem gammaDownBits_loR_pos {b : UInt64} {q : ℚ}
    (hb : bitsToRat? b = some q) (hq : 0 < q) :
    loR (bitsToEVal (gammaDownBits b)) (Gamma (q : ℝ)) := by
  show loR (bitsToEVal (gammaDownBitsSpec b)) (Gamma (q : ℝ))
  unfold gammaDownBitsSpec
  have hne : (b == posInfBits) = false := by
    by_contra h
    have hb_eq : b = posInfBits := by simpa using h
    rw [hb_eq] at hb
    have : bitsToRat? posInfBits = none := by decide
    rw [this] at hb; cases hb
  rw [hne, hb]
  simp only [Bool.false_eq_true, ↓reduceIte, hq]
  split_ifs with h172
  · exact loR_mono maxFinite_le_Gamma_172 (Gamma_monoOn_Ici (by norm_num) (by exact_mod_cast h172))
  · exact RealFP.Transc.ofRatDown_loR (gammaPosBounds_spec hq 64).1

theorem gammaUpBits_hiR_pos {b : UInt64} {q : ℚ}
    (hb : bitsToRat? b = some q) (hq : 0 < q) :
    hiR (bitsToEVal (gammaUpBits b)) (Gamma (q : ℝ)) := by
  show hiR (bitsToEVal (gammaUpBitsSpec b)) (Gamma (q : ℝ))
  unfold gammaUpBitsSpec
  have hne : (b == posInfBits) = false := by
    by_contra h
    have hb_eq : b = posInfBits := by simpa using h
    rw [hb_eq] at hb
    have : bitsToRat? posInfBits = none := by decide
    rw [this] at hb; cases hb
  rw [hne, hb]
  simp only [Bool.false_eq_true, ↓reduceIte, hq]
  split_ifs with h172
  · exact RealFP.Transc.posInf_hiR
  · exact RealFP.Transc.ofRatUp_hiR (gammaPosBounds_spec hq 64).2

/-! ### Helper lemmas for `KI` membership and `maxUpBits` -/

private theorem mem_toI_of_loR_hiR {lo hi : UInt64} {y : ℝ}
    (hlo : loR (bitsToEVal lo) y) (hhi : hiR (bitsToEVal hi) y) :
    y ∈ (toI ⟨lo.toNat, hi.toNat⟩).toSet := by
  show loR (bitsToEVal (Float.ofBits (UInt64.ofNat lo.toNat)).toBits) y ∧
       hiR (bitsToEVal (Float.ofBits (UInt64.ofNat hi.toNat)).toBits) y
  rw [UInt64.ofNat_toNat, UInt64.ofNat_toNat]
  exact ⟨RealFP.Transc.loR_ofBits hlo, RealFP.Transc.hiR_ofBits hhi⟩

private theorem maxUpBits_hiR {b1 b2 : UInt64} {y1 y2 y : ℝ}
    (h1 : hiR (bitsToEVal b1) y1) (h2 : hiR (bitsToEVal b2) y2)
    (hy : y ≤ max y1 y2) : hiR (bitsToEVal (maxUpBits b1 b2)) y := by
  unfold maxUpBits
  split_ifs with hinf
  · exact RealFP.Transc.posInf_hiR
  · cases hb1 : bitsToRat? b1 with
    | none => exact RealFP.Transc.posInf_hiR
    | some q1 =>
      cases hb2 : bitsToRat? b2 with
      | none => exact RealFP.Transc.posInf_hiR
      | some q2 =>
        have he1 := bitsToEVal_eq_of_bitsToRat? hb1
        have he2 := bitsToEVal_eq_of_bitsToRat? hb2
        rw [he1] at h1; rw [he2] at h2
        simp only [hiR] at h1 h2
        dsimp only
        split_ifs with hle
        · rw [he2]; simp only [hiR]
          have hq : (q1 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast hle
          exact hy.trans (max_le (h1.trans hq) h2)
        · rw [he1]; simp only [hiR]
          have hq : (q2 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast (not_le.1 hle).le
          exact hy.trans (max_le h1 (h2.trans hq))

private theorem bounds_of_mem_toI {X : KI} (hW : WF X)
    (hloN : isNaN X.lo = false) (hhiN : isNaN X.hi = false) {qa qb : ℚ}
    (ha : bitsToRat? (UInt64.ofNat X.lo) = some qa)
    (hb : bitsToRat? (UInt64.ofNat X.hi) = some qb)
    {x : ℝ} (hx : x ∈ (toI X).toSet) :
    (qa : ℝ) ≤ x ∧ x ≤ (qb : ℝ) := by
  have h1 := hx.1
  have h2 := hx.2
  have hlo : (toF X.lo).toBits = UInt64.ofNat X.lo := toBits_toF_of_not_nan hW.1 hloN
  have hhi : (toF X.hi).toBits = UInt64.ofNat X.hi := toBits_toF_of_not_nan hW.2 hhiN
  simp only [toI] at h1 h2
  rw [hlo, bitsToEVal_eq_of_bitsToRat? ha] at h1
  rw [hhi, bitsToEVal_eq_of_bitsToRat? hb] at h2
  exact ⟨h1, h2⟩

/-! ### Soundness of `lgammaK` and `gammaK` -/

theorem lgammaK_sound (X : KI) (hW : WF X) (hloN : isNaN X.lo = false) (hhiN : isNaN X.hi = false) (x : ℝ) (hx : x ∈ (toI X).toSet) :
    lgamma x ∈ (toI (lgammaK X)).toSet := by
  unfold lgammaK lgamma
  dsimp only
  cases ha : bitsToRat? (UInt64.ofNat X.lo) with
  | none => simp only [toI_whole]; exact mem_toSet_whole _
  | some qa =>
    cases hb : bitsToRat? (UInt64.ofNat X.hi) with
    | none => simp only [toI_whole]; exact mem_toSet_whole _
    | some qb =>
      dsimp only
      obtain ⟨hax, hxb⟩ := bounds_of_mem_toI hW hloN hhiN ha hb hx
      split_ifs with hpos heq hge2 hle1
      · rw [toI_whole]; exact mem_toSet_whole _
      · have hqpos : 0 < qa := by
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_lt, not_le] at hpos
          exact hpos.1
        have hqeq : qa = qb := by simpa using heq
        have hxq : x = (qa : ℝ) := le_antisymm (by simpa [hqeq] using hxb) hax
        rw [hxq]
        exact mem_toI_of_loR_hiR (lgammaDownBits_loR ha hqpos) (lgammaUpBits_hiR ha hqpos)
      · have hqpos : 0 < qa := by linarith
        have hqbpos : 0 < qb := by
          have : (qa : ℝ) ≤ (qb : ℝ) := hax.trans hxb
          exact lt_of_lt_of_le hqpos (by exact_mod_cast this)
        have h2a : (2 : ℝ) ≤ (qa : ℝ) := by exact_mod_cast hge2
        have hlo := loR_mono (lgammaDownBits_loR ha hqpos) (log_Gamma_monoOn_Ici h2a hax)
        have hhi := hiR_mono (lgammaUpBits_hiR hb hqbpos)
          (log_Gamma_monoOn_Ici (h2a.trans hax) hxb)
        exact mem_toI_of_loR_hiR hlo hhi
      · have hqpos : 0 < qa := by
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_lt, not_le] at hpos
          exact hpos.1
        have hqbpos : 0 < qb := by
          have : (qa : ℝ) ≤ (qb : ℝ) := hax.trans hxb
          exact lt_of_lt_of_le hqpos (by exact_mod_cast this)
        have hb1 : (qb : ℝ) ≤ 1 := by exact_mod_cast hle1
        have haR : (0 : ℝ) < (qa : ℝ) := by exact_mod_cast hqpos
        have hlo := loR_mono (lgammaDownBits_loR hb hqbpos)
          (log_Gamma_antiOn_Ioc (haR.trans_le hax) hxb hb1)
        have hhi := hiR_mono (lgammaUpBits_hiR ha hqpos)
          (log_Gamma_antiOn_Ioc haR hax (hxb.trans hb1))
        exact mem_toI_of_loR_hiR hlo hhi
      · have hqpos : 0 < qa := by
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_lt, not_le] at hpos
          exact hpos.1
        have hqbpos : 0 < qb := by
          have : (qa : ℝ) ≤ (qb : ℝ) := hax.trans hxb
          exact lt_of_lt_of_le hqpos (by exact_mod_cast this)
        have haR : (0 : ℝ) < (qa : ℝ) := by exact_mod_cast hqpos
        cases ha0 : bitsToRat? (ofRatDown (qa - min ((qb - qa) / 4) (qa / 2))) with
        | none => rw [toI_whole]; exact mem_toSet_whole _
        | some qa0 =>
          cases hb0 : bitsToRat? (ofRatUp (qb + min ((qb - qa) / 4) (qa / 2))) with
          | none => rw [toI_whole]; exact mem_toSet_whole _
          | some qb0 =>
            cases hla : bitsToRat? (lgammaDownBits (UInt64.ofNat X.lo)) with
            | none => rw [toI_whole]; exact mem_toSet_whole _
            | some la =>
              cases hha0 : bitsToRat? (lgammaUpBits (ofRatDown (qa - min ((qb - qa) / 4) (qa / 2)))) with
              | none => rw [toI_whole]; exact mem_toSet_whole _
              | some ha0v =>
                cases hlb : bitsToRat? (lgammaDownBits (UInt64.ofNat X.hi)) with
                | none => rw [toI_whole]; exact mem_toSet_whole _
                | some lb =>
                  cases hhb0 : bitsToRat? (lgammaUpBits (ofRatUp (qb + min ((qb - qa) / 4) (qa / 2)))) with
                  | none => rw [toI_whole]; exact mem_toSet_whole _
                  | some hb0v =>
                    dsimp only
                    split_ifs with hord
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
                      obtain ⟨⟨hqa0_pos, hqa0_lt⟩, hqb_lt⟩ := hord
                      have hqa0R : (0 : ℝ) < (qa0 : ℝ) := by exact_mod_cast hqa0_pos
                      have hqa0aR : (qa0 : ℝ) < (qa : ℝ) := by exact_mod_cast hqa0_lt
                      have hqbb0R : (qb : ℝ) < (qb0 : ℝ) := by exact_mod_cast hqb_lt
                      have hqb0_pos : 0 < qb0 := hqbpos.trans hqb_lt
                      have h_la : (la : ℝ) ≤ Real.log (Gamma (qa : ℝ)) := by
                        have := lgammaDownBits_loR ha hqpos
                        rw [bitsToEVal_eq_of_bitsToRat? hla] at this; exact this
                      have h_ha0 : Real.log (Gamma (qa0 : ℝ)) ≤ (ha0v : ℝ) := by
                        have := lgammaUpBits_hiR ha0 hqa0_pos
                        rw [bitsToEVal_eq_of_bitsToRat? hha0] at this; exact this
                      have h_lb : (lb : ℝ) ≤ Real.log (Gamma (qb : ℝ)) := by
                        have := lgammaDownBits_loR hb hqbpos
                        rw [bitsToEVal_eq_of_bitsToRat? hlb] at this; exact this
                      have h_hb0 : Real.log (Gamma (qb0 : ℝ)) ≤ (hb0v : ℝ) := by
                        have := lgammaUpBits_hiR hb0 hqb0_pos
                        rw [bitsToEVal_eq_of_bitsToRat? hhb0] at this; exact this
                      have hsecL := log_Gamma_secant_lower_left hqa0R hqa0aR hax hxb
                      have hsecR := log_Gamma_secant_lower_right haR hax hxb hqbb0R
                      have hsL_le : (((la - ha0v) / (qa - qa0) : ℚ) : ℝ) ≤
                          (Real.log (Gamma (qa : ℝ)) - Real.log (Gamma (qa0 : ℝ))) / ((qa : ℝ) - (qa0 : ℝ)) := by
                        push_cast
                        exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hqa0aR).le
                      have hsR_le : (Real.log (Gamma (qb0 : ℝ)) - Real.log (Gamma (qb : ℝ))) / ((qb0 : ℝ) - (qb : ℝ)) ≤
                          (((hb0v - lb) / (qb0 - qb) : ℚ) : ℝ) := by
                        push_cast
                        exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hqbb0R).le
                      have hlo1 : (((la + min 0 ((la - ha0v) / (qa - qa0)) * (qb - qa) : ℚ) : ℝ)) ≤
                          Real.log (Gamma x) := by
                        push_cast
                        have hba : (0 : ℝ) ≤ (qb : ℝ) - (qa : ℝ) := by linarith
                        have hm : min (0 : ℝ) (((la : ℝ) - (ha0v : ℝ)) / ((qa : ℝ) - (qa0 : ℝ))) ≤
                            min 0 ((Real.log (Gamma (qa : ℝ)) - Real.log (Gamma (qa0 : ℝ))) / ((qa : ℝ) - (qa0 : ℝ))) :=
                          min_le_min_left 0 (by simpa using hsL_le)
                        have hmul := mul_le_mul_of_nonneg_right hm hba
                        linarith
                      have hlo2 : (((lb - max 0 ((hb0v - lb) / (qb0 - qb)) * (qb - qa) : ℚ) : ℝ)) ≤
                          Real.log (Gamma x) := by
                        push_cast
                        have hba : (0 : ℝ) ≤ (qb : ℝ) - (qa : ℝ) := by linarith
                        have hm : max (0 : ℝ) ((Real.log (Gamma (qb0 : ℝ)) - Real.log (Gamma (qb : ℝ))) / ((qb0 : ℝ) - (qb : ℝ))) ≤
                            max 0 (((hb0v : ℝ) - (lb : ℝ)) / ((qb0 : ℝ) - (qb : ℝ))) :=
                          max_le_max_left 0 (by simpa using hsR_le)
                        have hmul := mul_le_mul_of_nonneg_right hm hba
                        linarith
                      have hlo_all : ((max (la + min 0 ((la - ha0v) / (qa - qa0)) * (qb - qa))
                          (lb - max 0 ((hb0v - lb) / (qb0 - qb)) * (qb - qa)) : ℚ) : ℝ) ≤
                          Real.log (Gamma x) := by
                        rw [Rat.cast_max]; exact max_le hlo1 hlo2
                      have hhi_all : hiR (bitsToEVal (maxUpBits (lgammaUpBits (UInt64.ofNat X.lo)) (lgammaUpBits (UInt64.ofNat X.hi)))) (Real.log (Gamma x)) :=
                        maxUpBits_hiR (lgammaUpBits_hiR ha hqpos) (lgammaUpBits_hiR hb hqbpos)
                          (log_Gamma_le_max haR hax hxb)
                      exact mem_toI_of_loR_hiR (RealFP.Transc.ofRatDown_loR hlo_all) hhi_all
                    · rw [toI_whole]; exact mem_toSet_whole _

private theorem risingProdK_wf (X : KI) (hW : WF X) (m : ℕ) : WF (risingProdK X m) := by
  induction m with
  | zero => exact (ofRat_toI 1).2
  | succ m ih => exact mul_wf ih (add_wf hW (ofRat_toI m).2)

private theorem risingProdK_sound (X : KI) (hW : WF X) (m : ℕ) {x : ℝ} (hx : x ∈ (toI X).toSet) :
    (∏ j ∈ Finset.range m, (x + (j : ℝ))) ∈ (toI (risingProdK X m)).toSet := by
  induction m with
  | zero =>
    simp only [Finset.prod_range_zero, risingProdK]
    rw [(ofRat_toI 1).1]
    exact RealFP.mem_toSet_ofRat 1
  | succ m ih =>
    rw [Finset.prod_range_succ, risingProdK]
    have hWfP := risingProdK_wf X hW m
    have hWfM := (ofRat_toI m).2
    have hWfA := add_wf hW hWfM
    rw [mul_toI hWfP hWfA, add_toI hW hWfM, (ofRat_toI m).1]
    have hm : (m : ℝ) ∈ (Interval64.ofRat (m : ℚ)).toSet := by
      simpa using RealFP.mem_toSet_ofRat (m : ℚ)
    exact mem_toSet_mul ih (add_mem_toSet hx hm)

private theorem prod_eq_Gamma_div_real (x : ℝ) (m : ℕ) (hneq : ∀ j < m, x + (j : ℝ) ≠ 0) :
    Gamma (x + (m : ℝ)) = (∏ j ∈ Finset.range m, (x + (j : ℝ))) * Gamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have ih' := ih (fun j hj => hneq j (Nat.lt_succ_of_lt hj))
    have hm : x + (m : ℝ) ≠ 0 := hneq m (Nat.lt_succ_self m)
    have hadd : x + ((m + 1 : ℕ) : ℝ) = (x + (m : ℝ)) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one hm, ih']
    ring

theorem gammaK_sound (X : KI) (hW : WF X) (hloN : isNaN X.lo = false) (hhiN : isNaN X.hi = false) (x : ℝ) (hx : x ∈ (toI X).toSet) :
    Gamma x ∈ (toI (gammaK X)).toSet := by
  unfold gammaK
  dsimp only
  cases ha : bitsToRat? (UInt64.ofNat X.lo) with
  | none => simp only [toI_whole]; exact mem_toSet_whole _
  | some qa =>
    cases hb : bitsToRat? (UInt64.ofNat X.hi) with
    | none => simp only [toI_whole]; exact mem_toSet_whole _
    | some qb =>
      dsimp only
      obtain ⟨hax, hxb⟩ := bounds_of_mem_toI hW hloN hhiN ha hb hx
      by_cases hord : (!decide (qa ≤ qb)) = true
      · simp only [hord, ↓reduceIte, toI_whole]; exact mem_toSet_whole _
      simp only [hord, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < qa
      · simp only [hpos, ↓reduceIte]
        by_cases heq : (qa == qb) = true
        · simp only [heq, ↓reduceIte]
          have hqeq : qa = qb := by simpa using heq
          have hxq : x = (qa : ℝ) := le_antisymm (by simpa [hqeq] using hxb) hax
          rw [hxq]
          exact mem_toI_of_loR_hiR (gammaDownBits_loR_pos ha hpos) (gammaUpBits_hiR_pos ha hpos)
        simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hge2 : (2 : ℚ) ≤ qa
        · simp only [hge2, ↓reduceIte]
          have hqbpos : 0 < qb := lt_of_lt_of_le hpos (by exact_mod_cast (hax.trans hxb))
          have h2a : (2 : ℝ) ≤ (qa : ℝ) := by exact_mod_cast hge2
          have hlo := loR_mono (gammaDownBits_loR_pos ha hpos) (Gamma_monoOn_Ici h2a hax)
          have hhi := hiR_mono (gammaUpBits_hiR_pos hb hqbpos)
            (Gamma_monoOn_Ici (h2a.trans hax) hxb)
          exact mem_toI_of_loR_hiR hlo hhi
        simp only [hge2, ↓reduceIte]
        by_cases hle1 : qb ≤ (1 : ℚ)
        · simp only [hle1, ↓reduceIte]
          have hqbpos : 0 < qb := lt_of_lt_of_le hpos (by exact_mod_cast (hax.trans hxb))
          have hb1 : (qb : ℝ) ≤ 1 := by exact_mod_cast hle1
          have haR : (0 : ℝ) < (qa : ℝ) := by exact_mod_cast hpos
          have hlo := loR_mono (gammaDownBits_loR_pos hb hqbpos)
            (Gamma_antiOn_Ioc (haR.trans_le hax) hxb hb1)
          have hhi := hiR_mono (gammaUpBits_hiR_pos ha hpos)
            (Gamma_antiOn_Ioc haR hax (hxb.trans hb1))
          exact mem_toI_of_loR_hiR hlo hhi
        simp only [hle1, ↓reduceIte]
        have hxpos : 0 < x := lt_of_lt_of_le (by exact_mod_cast hpos) hax
        have hlg := lgammaK_sound X hW hloN hhiN x hx
        have hwf_lg : WF (lgammaK X) := by
          unfold lgammaK
          dsimp only
          cases bitsToRat? (UInt64.ofNat X.lo) <;> try exact wf_whole
          cases bitsToRat? (UInt64.ofNat X.hi) <;> try exact wf_whole
          dsimp only
          split_ifs
          · exact wf_whole
          · exact ⟨UInt64.toNat_lt_size _, UInt64.toNat_lt_size _⟩
          · exact ⟨UInt64.toNat_lt_size _, UInt64.toNat_lt_size _⟩
          · exact ⟨UInt64.toNat_lt_size _, UInt64.toNat_lt_size _⟩
          · cases bitsToRat? _ <;> try exact wf_whole
            cases bitsToRat? _ <;> try exact wf_whole
            cases bitsToRat? _ <;> try exact wf_whole
            cases bitsToRat? _ <;> try exact wf_whole
            cases bitsToRat? _ <;> try exact wf_whole
            cases bitsToRat? _ <;> try exact wf_whole
            dsimp only
            split_ifs
            · exact ⟨UInt64.toNat_lt_size _, UInt64.toNat_lt_size _⟩
            · exact wf_whole
        rw [(exp_toI hwf_lg).1, ← Real.exp_log (Gamma_pos_of_pos hxpos)]
        exact RealFP.Transc.exp_mem_toSet hlg
      simp only [hpos, ↓reduceIte]
      by_cases hneg : qb < 0
      · simp only [hneg, ↓reduceIte]
        by_cases hfl : (qa.floor == qb.floor && decide ((qa.floor : ℚ) < qa)) = true
        · simp only [hfl, ↓reduceIte]
          by_cases hm : ((-qa.floor).toNat == 0 || decide (170 < (-qa.floor).toNat)) = true
          · simp only [hm, ↓reduceIte, toI_whole]; exact mem_toSet_whole _
          simp only [hm, Bool.false_eq_true, ↓reduceIte]
          set m : ℕ := (-qa.floor).toNat
          cases hza : bitsToRat? (ofRatDown (qa + m)) with
          | none => simp only [toI_whole]; exact mem_toSet_whole _
          | some qza =>
            cases hzb : bitsToRat? (ofRatUp (qb + m)) with
            | none => simp only [toI_whole]; exact mem_toSet_whole _
            | some qzb =>
              dsimp only
              by_cases hzord : (decide (0 < qza) && decide (qzb ≤ 1)) = true
              · simp only [hzord, ↓reduceIte]
                by_cases hPnan : (isNaN (risingProdK X m).lo || isNaN (risingProdK X m).hi) = true
                · simp only [hPnan, ↓reduceIte, toI_whole]; exact mem_toSet_whole _
                simp only [hPnan, Bool.false_eq_true, ↓reduceIte]
                cases hPlo : bitsToRat? (UInt64.ofNat (risingProdK X m).lo) with
                | none => simp only [toI_whole]; exact mem_toSet_whole _
                | some plo =>
                  cases hPhi : bitsToRat? (UInt64.ofNat (risingProdK X m).hi) with
                  | none => simp only [toI_whole]; exact mem_toSet_whole _
                  | some phi =>
                    dsimp only
                    by_cases hPnz : (decide (0 < plo) || decide (phi < 0)) = true
                    · simp only [hPnz, ↓reduceIte]
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzord
                      obtain ⟨hqza_pos, hqzb_le1⟩ := hzord
                      have hza_le : (qza : ℝ) ≤ (qa : ℝ) + (m : ℝ) := by
                        have := RealFP.Transc.ofRatDown_loR (c := qa + (m : ℚ)) (y := (qa : ℝ) + (m : ℝ)) (by push_cast; rfl)
                        rw [bitsToEVal_eq_of_bitsToRat? hza] at this
                        exact this
                      have hzb_ge : (qb : ℝ) + (m : ℝ) ≤ (qzb : ℝ) := by
                        have := RealFP.Transc.ofRatUp_hiR (c := qb + (m : ℚ)) (y := (qb : ℝ) + (m : ℝ)) (by push_cast; rfl)
                        rw [bitsToEVal_eq_of_bitsToRat? hzb] at this
                        exact this
                      have hqzaR : (0 : ℝ) < (qza : ℝ) := by exact_mod_cast hqza_pos
                      have hqzbR : (qzb : ℝ) ≤ 1 := by exact_mod_cast hqzb_le1
                      have hqzb_pos : 0 < qzb := by
                        have : (qza : ℝ) ≤ (qzb : ℝ) := by linarith
                        exact_mod_cast hqzaR.trans_le this
                      have hx_lo : (qza : ℝ) ≤ x + (m : ℝ) := by linarith
                      have hx_hi : x + (m : ℝ) ≤ (qzb : ℝ) := by linarith
                      set G : KI := ⟨(gammaDownBits (ofRatUp (qb + m))).toNat, (gammaUpBits (ofRatDown (qa + m))).toNat⟩
                      have hGmem : Gamma (x + (m : ℝ)) ∈ (toI G).toSet := by
                        have hlo := loR_mono (gammaDownBits_loR_pos hzb hqzb_pos)
                          (Gamma_antiOn_Ioc (hqzaR.trans_le hx_lo) hx_hi hqzbR)
                        have hhi := hiR_mono (gammaUpBits_hiR_pos hza hqza_pos)
                          (Gamma_antiOn_Ioc hqzaR hx_lo (hx_hi.trans hqzbR))
                        exact mem_toI_of_loR_hiR hlo hhi
                      have hWfP := risingProdK_wf X hW m
                      have hPmem := risingProdK_sound X hW m hx
                      have hPnan' : isNaN (risingProdK X m).lo = false ∧ isNaN (risingProdK X m).hi = false := by
                        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hPnan
                        exact hPnan
                      obtain ⟨hPlo_le, hPhi_ge⟩ := bounds_of_mem_toI hWfP hPnan'.1 hPnan'.2 hPlo hPhi hPmem
                      have hP_ne : (∏ j ∈ Finset.range m, (x + (j : ℝ))) ≠ 0 := by
                        simp only [Bool.or_eq_true, decide_eq_true_eq] at hPnz
                        rcases hPnz with h1 | h2
                        · have : (0 : ℝ) < (plo : ℝ) := by exact_mod_cast h1
                          linarith
                        · have : (phi : ℝ) < 0 := by exact_mod_cast h2
                          linarith
                      have hfactors_ne : ∀ j < m, x + (j : ℝ) ≠ 0 := by
                        intro j hj heq0
                        apply hP_ne
                        exact Finset.prod_eq_zero (Finset.mem_range.2 hj) heq0
                      have hgam_eq : Gamma x = Gamma (x + (m : ℝ)) / (∏ j ∈ Finset.range m, (x + (j : ℝ))) := by
                        have h := prod_eq_Gamma_div_real x m hfactors_ne
                        rw [h, mul_div_cancel_left₀ _ hP_ne]
                      have hWfG : WF G := ⟨UInt64.toNat_lt_size _, UInt64.toNat_lt_size _⟩
                      rw [div_toI hWfG hWfP, hgam_eq]
                      exact mem_toSet_div hGmem hPmem hP_ne
                    · simp only [hPnz, Bool.false_eq_true, ↓reduceIte, toI_whole]; exact mem_toSet_whole _
              · simp only [hzord, Bool.false_eq_true, ↓reduceIte, toI_whole]; exact mem_toSet_whole _
        · simp only [hfl, Bool.false_eq_true, ↓reduceIte, toI_whole]; exact mem_toSet_whole _
      · simp only [hneg, ↓reduceIte, toI_whole]; exact mem_toSet_whole _

end GammaProof

/-! ### `@[realfp_fn]` registration for `RealFP.lgamma` and `Real.Gamma` -/

/-- Extension entry for `RealFP.lgamma` (`Real.log ∘ Real.Gamma`). -/
def lgammaExt : ExtFn := { name := "lgamma", evK := lgammaK }

/-- Extension entry for Mathlib's `Real.Gamma`. -/
def gammaExt : ExtFn := { name := "Gamma", evK := gammaK }

/-- Soundness of `lgammaExt` for `RealFP.lgamma`; registers `RealFP.lgamma` for all realfp tactics. -/
@[realfp_fn] theorem lgamma_sound : ExtSound lgamma (fun _ => False) lgammaExt where
  enc X hW hlo hhi _ x hx := GammaProof.lgammaK_sound X hW hlo hhi x hx
  dom _ _ _ _ h := by simp [lgammaExt] at h
  deriv_extFree := rfl
  deriv _ h := h.elim

/-- Soundness of `gammaExt` for `Real.Gamma`; registers `Real.Gamma` for all realfp tactics. -/
@[realfp_fn] theorem gamma_sound : ExtSound Real.Gamma (fun _ => False) gammaExt where
  enc X hW hlo hhi _ x hx := GammaProof.gammaK_sound X hW hlo hhi x hx
  dom _ _ _ _ h := by simp [gammaExt] at h
  deriv_extFree := rfl
  deriv _ h := h.elim

end RealFP
