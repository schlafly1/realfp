/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Soundness of `Interval64.Zeta.zetaK` against Mathlib's `riemannZeta`, and
`@[realfp_fn]` registration of `RealFP.zeta` (`fun s => (riemannZeta (s : ℂ)).re`).

All proofs are fully kernel-checked with only the standard three Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import RealFPMathlib.Registry
import RealFPMathlib.Transc
import RealFPMathlib.IntervalSound
import RealFPMathlib.Extensions.Gamma
import RealFPMathlib.Ext
import Interval64.Zeta

namespace RealFP

open Interval64 Interval64.Spec Interval64.Transc Interval64.Gamma Interval64.Zeta Interval64.KF Interval64Proofs.Value
open Real Filter Topology

/-- Real-valued Riemann zeta function `ζ(s) = Re(riemannZeta (s : ℂ))`. -/
noncomputable def zeta (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

namespace ZetaProof

/-! ### Series representation and antitonicity of `zeta` on `(1, ∞)` -/

theorem summable_rpow_neg_add_one {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.2 hs
  have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ s)⁻¹) :=
    (summable_nat_add_iff 1).2 h1
  refine h2.congr fun n => ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

theorem zeta_eq_tsum_rpow_neg {s : ℝ} (hs : 1 < s) :
    zeta s = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := by
  unfold zeta
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsC]
  have hterm : ∀ n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (s : ℂ) = (((n : ℝ) + 1) ^ (-s) : ℝ) := by
    intro n
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
        ← Complex.ofReal_add, Complex.ofReal_cpow hpos]
    push_cast
    rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

theorem ofReal_zeta {s : ℝ} (hs : 1 < s) : (zeta s : ℂ) = riemannZeta (s : ℂ) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  rw [zeta_eq_tsum_rpow_neg hs, zeta_eq_tsum_one_div_nat_add_one_cpow hsC, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_add, Complex.ofReal_cpow hpos]
  push_cast
  rfl

theorem zeta_antiOn {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : zeta b ≤ zeta a := by
  have hb : 1 < b := ha.trans_le hab
  rw [zeta_eq_tsum_rpow_neg ha, zeta_eq_tsum_rpow_neg hb]
  refine (summable_rpow_neg_add_one hb).tsum_le_tsum (fun n => ?_) (summable_rpow_neg_add_one ha)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)

/-! ### Derivatives of `f_r(x) = (-1)^r (s)_r x^(-s-r)` -/

private noncomputable def risingReal (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => risingReal s r * (s + (r : ℝ))

private lemma risingReal_pos {s : ℝ} (hs : 0 < s) : ∀ r : ℕ, 0 < risingReal s r
  | 0 => by simp [risingReal]
  | r + 1 => mul_pos (risingReal_pos hs r) (by positivity)

private noncomputable def fDeriv (s : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ r * risingReal s r * x ^ (-s - (r : ℝ))

private lemma hasDerivAt_fDeriv (s : ℝ) (r : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fDeriv s r) (fDeriv s (r + 1) x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ (-s - (r : ℝ)))
      ((-s - (r : ℝ)) * x ^ (-s - (r : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 := h1.const_mul ((-1 : ℝ) ^ r * risingReal s r)
  have hval : ((-1 : ℝ) ^ r * risingReal s r) * ((-s - (r : ℝ)) * x ^ (-s - (r : ℝ) - 1)) =
      fDeriv s (r + 1) x := by
    simp only [fDeriv, risingReal, pow_succ, Nat.cast_add, Nat.cast_one,
      show -s - ((r : ℝ) + 1) = -s - (r : ℝ) - 1 by ring]
    ring
  rw [← hval]
  exact h2

private lemma hasDerivAt_fDeriv_shift (s : ℝ) (r : ℕ) {a t : ℝ} (h : 0 < a + t) :
    HasDerivAt (fun u : ℝ => fDeriv s r (a + u)) (fDeriv s (r + 1) (a + t)) t := by
  have h1 : HasDerivAt (fun u : ℝ => a + u) 1 t := (hasDerivAt_id' t).const_add a
  have h2 := (hasDerivAt_fDeriv s r h).comp t h1
  simpa only [Function.comp_def, mul_one] using h2

private lemma continuousOn_fDeriv_shift (s : ℝ) (r : ℕ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => fDeriv s r (a + u)) (Set.uIcc 0 1) := by
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  exact (hasDerivAt_fDeriv_shift s r (by linarith [ht.1])).continuousAt.continuousWithinAt

private lemma fDeriv_even_pos {s : ℝ} (hs : 0 < s) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < fDeriv s (2 * k) x := by
  unfold fDeriv
  rw [pow_mul, neg_one_sq, one_pow, one_mul]
  exact mul_pos (risingReal_pos hs (2 * k)) (Real.rpow_pos_of_pos hx _)

private lemma tendsto_fDeriv_atTop {s : ℝ} (hs : 1 < s) (r : ℕ) :
    Tendsto (fun n : ℕ => fDeriv s r ((n : ℝ) + 1)) atTop (𝓝 0) := by
  unfold fDeriv
  have hexp : 0 < s + (r : ℝ) := by positivity
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(s + (r : ℝ)))) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x ^ (-(s + (r : ℝ)))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hexp
    exact ht.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 := h1.const_mul ((-1 : ℝ) ^ r * risingReal s r)
  simp only [mul_zero] at h2
  refine h2.congr fun n => ?_
  congr 2; ring

/-! ### Integral comparison for `ζ(s)` (proves `s ≥ 25` and `s ≥ 64` cases) -/

private lemma integral_rpow_neg_unit {s : ℝ} (hs : 1 < s) {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..1, (a + t) ^ (-s) = (a ^ (1 - s) - (a + 1) ^ (1 - s)) / (s - 1) := by
  have hne : (1 - s) ≠ 0 := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => (a + u) ^ (1 - s) / (1 - s)) ((a + t) ^ (-s)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hpos : 0 < a + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ => a + u) 1 t := (hasDerivAt_id' t).const_add a
    have h2 := (Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hpos.ne')).comp t h1
    have h3 := h2.div_const (1 - s)
    have hval : ((1 - s) * (a + t) ^ (1 - s - 1) * 1) / (1 - s) = (a + t) ^ (-s) := by
      rw [show (1 - s - 1 : ℝ) = -s by ring, mul_one, mul_div_cancel_left₀ _ hne]
    rw [← hval]
    exact h3
  have hint : IntervalIntegrable (fun u : ℝ => (a + u) ^ (-s)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact ((hasDerivAt_fDeriv_shift s 0 (by linarith [ht.1])).continuousAt.congr
      (Eventually.of_forall fun u => by simp [fDeriv, risingReal])).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [add_zero]
  have hsm : s - 1 = -(1 - s) := by ring
  rw [hsm, div_neg, sub_div, neg_sub]

theorem zeta_integral_bounds {s : ℝ} (hs : 1 < s) (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range (N - 1), ((k : ℝ) + 1) ^ (-s)) + (N : ℝ) ^ (1 - s) / (s - 1) ≤ zeta s ∧
    zeta s ≤ (∑ k ∈ Finset.range (N - 1), ((k : ℝ) + 1) ^ (-s)) + (N : ℝ) ^ (-s) +
      (N : ℝ) ^ (1 - s) / (s - 1) := by
  have hsum := summable_rpow_neg_add_one hs
  have hsplit := hsum.sum_add_tsum_nat_add (N - 1)
  rw [← zeta_eq_tsum_rpow_neg hs] at hsplit
  -- For each m ≥ 0, let a = N + m ≥ 1. Then (a+1)^(-s) ≤ ∫_0^1 (a+t)^(-s) dt ≤ a^(-s).
  have hstep : ∀ m : ℕ,
      (((N + m + 1 : ℕ) : ℝ) ^ (-s)) ≤
        (((N + m : ℕ) : ℝ) ^ (1 - s) - ((N + m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ∧
      (((N + m : ℕ) : ℝ) ^ (1 - s) - ((N + m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ≤
        (((N + m : ℕ) : ℝ) ^ (-s)) := by
    intro m
    have ha : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + m)
    have hint_eq := integral_rpow_neg_unit hs ha
    have hcast : ((N + m : ℕ) : ℝ) + 1 = ((N + m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hint_eq
    rw [← hint_eq]
    have hcont : ContinuousOn (fun u : ℝ => (((N + m : ℕ) : ℝ) + u) ^ (-s)) (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ((hasDerivAt_fDeriv_shift s 0 (a := ((N + m : ℕ) : ℝ)) (by linarith [ha, ht.1])).continuousAt.congr
        (Eventually.of_forall fun u => by simp [fDeriv, risingReal])).continuousWithinAt
    have hlo : ∫ t in (0 : ℝ)..1, (((N + m + 1 : ℕ) : ℝ) ^ (-s)) ≤
        ∫ t in (0 : ℝ)..1, (((N + m : ℕ) : ℝ) + t) ^ (-s) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const hcont.intervalIntegrable fun t ht => ?_
      have hle : ((N + m : ℕ) : ℝ) + t ≤ ((N + m + 1 : ℕ) : ℝ) := by
        have hc : ((N + m + 1 : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
        linarith [ht.2]
      have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + t := by linarith [ha, ht.1]
      exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith : -s ≤ 0)
    have hhi : ∫ t in (0 : ℝ)..1, (((N + m : ℕ) : ℝ) + t) ^ (-s) ≤
        ∫ t in (0 : ℝ)..1, (((N + m : ℕ) : ℝ) ^ (-s)) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        hcont.intervalIntegrable intervalIntegrable_const fun t ht => ?_
      exact Real.rpow_le_rpow_of_nonpos ha (by linarith [ht.1]) (by linarith : -s ≤ 0)
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hlo hhi
    exact ⟨hlo, hhi⟩
  -- Telescope over m = 0..M-1 and take M → ∞
  have htele : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, (((N + m + 1 : ℕ) : ℝ) ^ (-s))) ≤
        ((N : ℝ) ^ (1 - s) - ((N + M : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ∧
      ((N : ℝ) ^ (1 - s) - ((N + M : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ≤
        (∑ m ∈ Finset.range M, (((N + m : ℕ) : ℝ) ^ (-s))) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsM := hstep M
      have hcast : ((N + (M + 1) : ℕ) : ℝ) = ((N + M + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have hdiv : ((N : ℝ) ^ (1 - s) - ((N + M + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) =
          ((N : ℝ) ^ (1 - s) - ((N + M : ℕ) : ℝ) ^ (1 - s)) / (s - 1) +
          (((N + M : ℕ) : ℝ) ^ (1 - s) - ((N + M + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by ring
      rw [hdiv]
      constructor <;> linarith [ih.1, ih.2, hsM.1, hsM.2]
  have htend_tail : Tendsto (fun M : ℕ => ((N : ℝ) ^ (1 - s) - ((N + M : ℕ) : ℝ) ^ (1 - s)) / (s - 1))
      atTop (𝓝 ((N : ℝ) ^ (1 - s) / (s - 1))) := by
    have h0 : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ) ^ (1 - s)) atTop (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ => x ^ (-(s - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have hcast : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ)) atTop atTop := by
        simpa [Nat.cast_add] using tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
      refine (ht.comp hcast).congr fun M => ?_
      simp [Function.comp_apply, show -(s - 1) = 1 - s by ring]
    simpa using ((tendsto_const_nhds.sub h0).div_const (s - 1))
  have hN_cast : ∀ m : ℕ, ((m + (N - 1) : ℕ) : ℝ) + 1 = ((N + m : ℕ) : ℝ) := by
    intro m
    have : m + (N - 1) + 1 = N + m := by omega
    exact_mod_cast this
  have hsum_shift : Summable (fun m : ℕ => ((N + m : ℕ) : ℝ) ^ (-s)) :=
    ((summable_nat_add_iff (N - 1)).2 hsum).congr fun m => by rw [hN_cast m]
  have hsum_shift1 : Summable (fun m : ℕ => ((N + m + 1 : ℕ) : ℝ) ^ (-s)) :=
    ((summable_nat_add_iff 1).2 hsum_shift).congr fun m => by congr 1
  have htsum_eq : ∑' m : ℕ, (((m + (N - 1) : ℕ) : ℝ) + 1) ^ (-s) =
      ∑' m : ℕ, ((N + m : ℕ) : ℝ) ^ (-s) :=
    tsum_congr fun m => by rw [hN_cast m]
  have htsum_shift1 : ∑' m : ℕ, ((N + m : ℕ) : ℝ) ^ (-s) =
      (N : ℝ) ^ (-s) + ∑' m : ℕ, ((N + m + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [hsum_shift.tsum_eq_zero_add]
    simp only [add_zero]
    congr 1
  have hlo_tail : (N : ℝ) ^ (1 - s) / (s - 1) ≤ ∑' m : ℕ, ((N + m : ℕ) : ℝ) ^ (-s) :=
    le_of_tendsto_of_tendsto htend_tail hsum_shift.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun M => (htele M).2)
  have hhi_tail : ∑' m : ℕ, ((N + m + 1 : ℕ) : ℝ) ^ (-s) ≤ (N : ℝ) ^ (1 - s) / (s - 1) :=
    le_of_tendsto_of_tendsto hsum_shift1.hasSum.tendsto_sum_nat htend_tail
      (Eventually.of_forall fun M => (htele M).1)
  rw [← hsplit, htsum_eq]
  constructor
  · linarith
  · linarith [htsum_shift1]

/-! ### Explicit scaled Bernoulli polynomials `P_r(t) = B_r(t) / r!` for Euler–Maclaurin -/

private noncomputable def P1 (t : ℝ) : ℝ := t - 1 / 2
private noncomputable def P2 (t : ℝ) : ℝ := (1 / 2) * t ^ 2 - (1 / 2) * t + 1 / 12
private noncomputable def P3 (t : ℝ) : ℝ := (1 / 6) * t ^ 3 - (1 / 4) * t ^ 2 + (1 / 12) * t
private noncomputable def P4 (t : ℝ) : ℝ := (1 / 24) * t ^ 4 - (1 / 12) * t ^ 3 + (1 / 24) * t ^ 2 - 1 / 720
private noncomputable def P5 (t : ℝ) : ℝ := (1 / 120) * t ^ 5 - (1 / 48) * t ^ 4 + (1 / 72) * t ^ 3 - (1 / 720) * t
private noncomputable def P6 (t : ℝ) : ℝ :=
  (1 / 720) * t ^ 6 - (1 / 240) * t ^ 5 + (1 / 288) * t ^ 4 - (1 / 1440) * t ^ 2 + 1 / 30240
private noncomputable def P7 (t : ℝ) : ℝ :=
  (1 / 5040) * t ^ 7 - (1 / 1440) * t ^ 6 + (1 / 1440) * t ^ 5 - (1 / 4320) * t ^ 3 + (1 / 30240) * t
private noncomputable def P8 (t : ℝ) : ℝ :=
  (1 / 40320) * t ^ 8 - (1 / 10080) * t ^ 7 + (1 / 8640) * t ^ 6 -
  (1 / 17280) * t ^ 4 + (1 / 60480) * t ^ 2 - 1 / 1209600
private noncomputable def P9 (t : ℝ) : ℝ :=
  (1 / 362880) * t ^ 9 - (1 / 80640) * t ^ 8 + (1 / 60480) * t ^ 7 -
  (1 / 86400) * t ^ 5 + (1 / 181440) * t ^ 3 - (1 / 1209600) * t
private noncomputable def P10 (t : ℝ) : ℝ :=
  (1 / 3628800) * t ^ 10 - (1 / 725760) * t ^ 9 + (1 / 483840) * t ^ 8 -
  (1 / 518400) * t ^ 6 + (1 / 725760) * t ^ 4 - (1 / 2419200) * t ^ 2 + 1 / 47900160
private noncomputable def P11 (t : ℝ) : ℝ :=
  (1 / 39916800) * t ^ 11 - (1 / 7257600) * t ^ 10 + (1 / 4354560) * t ^ 9 -
  (1 / 3628800) * t ^ 7 + (1 / 3628800) * t ^ 5 - (1 / 7257600) * t ^ 3 + (1 / 47900160) * t
private noncomputable def P12 (t : ℝ) : ℝ :=
  (1 / 479001600) * t ^ 12 - (1 / 79833600) * t ^ 11 + (1 / 43545600) * t ^ 10 -
  (1 / 29030400) * t ^ 8 + (1 / 21772800) * t ^ 6 - (1 / 29030400) * t ^ 4 +
  (1 / 95800320) * t ^ 2 - 691 / 1307674368000

private lemma hasDerivAt_P1 (t : ℝ) : HasDerivAt P1 1 t := by
  unfold P1; simpa using (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)

private lemma hasDerivAt_P2 (t : ℝ) : HasDerivAt P2 (P1 t) t := by
  unfold P2 P1
  have h := (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).sub
    ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ))).add_const (1 / 12 : ℝ)
  convert h using 1; ring

private lemma hasDerivAt_P3 (t : ℝ) : HasDerivAt P3 (P2 t) t := by
  unfold P3 P2
  have h := (((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ)).sub
    ((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ))).add
    ((hasDerivAt_id' t).const_mul (1 / 12 : ℝ))
  convert h using 1; ring

private lemma hasDerivAt_P4 (t : ℝ) : HasDerivAt P4 (P3 t) t := by
  unfold P4 P3
  have h := ((((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ)).sub
    ((hasDerivAt_pow 3 t).const_mul (1 / 12 : ℝ))).add
    ((hasDerivAt_pow 2 t).const_mul (1 / 24 : ℝ))).sub_const (1 / 720 : ℝ)
  convert h using 1; ring

private lemma hasDerivAt_P5 (t : ℝ) : HasDerivAt P5 (P4 t) t := by
  unfold P5 P4
  have h := ((((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ)).sub
    ((hasDerivAt_pow 4 t).const_mul (1 / 48 : ℝ))).add
    ((hasDerivAt_pow 3 t).const_mul (1 / 72 : ℝ))).sub
    ((hasDerivAt_id' t).const_mul (1 / 720 : ℝ))
  convert h using 1; ring

private lemma hasDerivAt_P6 (t : ℝ) : HasDerivAt P6 (P5 t) t := by
  unfold P6 P5
  have h := (((((hasDerivAt_pow 6 t).const_mul (1 / 720 : ℝ)).sub
    ((hasDerivAt_pow 5 t).const_mul (1 / 240 : ℝ))).add
    ((hasDerivAt_pow 4 t).const_mul (1 / 288 : ℝ))).sub
    ((hasDerivAt_pow 2 t).const_mul (1 / 1440 : ℝ))).add_const (1 / 30240 : ℝ)
  convert h using 1; ring

private lemma hasDerivAt_P7 (t : ℝ) : HasDerivAt P7 (P6 t) t := by
  unfold P7 P6
  have h := (((((hasDerivAt_pow 7 t).const_mul (1 / 5040 : ℝ)).sub
    ((hasDerivAt_pow 6 t).const_mul (1 / 1440 : ℝ))).add
    ((hasDerivAt_pow 5 t).const_mul (1 / 1440 : ℝ))).sub
    ((hasDerivAt_pow 3 t).const_mul (1 / 4320 : ℝ))).add
    ((hasDerivAt_id' t).const_mul (1 / 30240 : ℝ))
  convert h using 1; ring

private lemma hasDerivAt_P8 (t : ℝ) : HasDerivAt P8 (P7 t) t := by
  unfold P8 P7
  have h := ((((((hasDerivAt_pow 8 t).const_mul (1 / 40320 : ℝ)).sub
    ((hasDerivAt_pow 7 t).const_mul (1 / 10080 : ℝ))).add
    ((hasDerivAt_pow 6 t).const_mul (1 / 8640 : ℝ))).sub
    ((hasDerivAt_pow 4 t).const_mul (1 / 17280 : ℝ))).add
    ((hasDerivAt_pow 2 t).const_mul (1 / 60480 : ℝ))).sub_const (1 / 1209600 : ℝ)
  convert h using 1; ring

private lemma hasDerivAt_P9 (t : ℝ) : HasDerivAt P9 (P8 t) t := by
  unfold P9 P8
  have h := ((((((hasDerivAt_pow 9 t).const_mul (1 / 362880 : ℝ)).sub
    ((hasDerivAt_pow 8 t).const_mul (1 / 80640 : ℝ))).add
    ((hasDerivAt_pow 7 t).const_mul (1 / 60480 : ℝ))).sub
    ((hasDerivAt_pow 5 t).const_mul (1 / 86400 : ℝ))).add
    ((hasDerivAt_pow 3 t).const_mul (1 / 181440 : ℝ))).sub
    ((hasDerivAt_id' t).const_mul (1 / 1209600 : ℝ))
  convert h using 1; ring

private lemma hasDerivAt_P10 (t : ℝ) : HasDerivAt P10 (P9 t) t := by
  unfold P10 P9
  have h := (((((((hasDerivAt_pow 10 t).const_mul (1 / 3628800 : ℝ)).sub
    ((hasDerivAt_pow 9 t).const_mul (1 / 725760 : ℝ))).add
    ((hasDerivAt_pow 8 t).const_mul (1 / 483840 : ℝ))).sub
    ((hasDerivAt_pow 6 t).const_mul (1 / 518400 : ℝ))).add
    ((hasDerivAt_pow 4 t).const_mul (1 / 725760 : ℝ))).sub
    ((hasDerivAt_pow 2 t).const_mul (1 / 2419200 : ℝ))).add_const (1 / 47900160 : ℝ)
  convert h using 1; ring

private lemma hasDerivAt_P11 (t : ℝ) : HasDerivAt P11 (P10 t) t := by
  unfold P11 P10
  have h := (((((((hasDerivAt_pow 11 t).const_mul (1 / 39916800 : ℝ)).sub
    ((hasDerivAt_pow 10 t).const_mul (1 / 7257600 : ℝ))).add
    ((hasDerivAt_pow 9 t).const_mul (1 / 4354560 : ℝ))).sub
    ((hasDerivAt_pow 7 t).const_mul (1 / 3628800 : ℝ))).add
    ((hasDerivAt_pow 5 t).const_mul (1 / 3628800 : ℝ))).sub
    ((hasDerivAt_pow 3 t).const_mul (1 / 7257600 : ℝ))).add
    ((hasDerivAt_id' t).const_mul (1 / 47900160 : ℝ))
  convert h using 1; ring

private lemma hasDerivAt_P12 (t : ℝ) : HasDerivAt P12 (P11 t) t := by
  unfold P12 P11
  have h := ((((((((hasDerivAt_pow 12 t).const_mul (1 / 479001600 : ℝ)).sub
    ((hasDerivAt_pow 11 t).const_mul (1 / 79833600 : ℝ))).add
    ((hasDerivAt_pow 10 t).const_mul (1 / 43545600 : ℝ))).sub
    ((hasDerivAt_pow 8 t).const_mul (1 / 29030400 : ℝ))).add
    ((hasDerivAt_pow 6 t).const_mul (1 / 21772800 : ℝ))).sub
    ((hasDerivAt_pow 4 t).const_mul (1 / 29030400 : ℝ))).add
    ((hasDerivAt_pow 2 t).const_mul (1 / 95800320 : ℝ))).sub_const (691 / 1307674368000 : ℝ)
  convert h using 1; ring

private lemma P10_sub_nonpos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    P10 t - 1 / 47900160 ≤ 0 := by
  have hu : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.2 ht1)
  have heq : P10 t - 1 / 47900160 =
      -(1 / 3628800 : ℝ) *
        ((3 / 2 : ℝ) * (t * (1 - t)) ^ 2 + 3 * (t * (1 - t)) ^ 3 +
          (5 / 2 : ℝ) * (t * (1 - t)) ^ 4 + (t * (1 - t)) ^ 5) := by
    unfold P10; ring
  rw [heq]
  have hpos : 0 ≤ (1 / 3628800 : ℝ) *
      ((3 / 2 : ℝ) * (t * (1 - t)) ^ 2 + 3 * (t * (1 - t)) ^ 3 +
        (5 / 2 : ℝ) * (t * (1 - t)) ^ 4 + (t * (1 - t)) ^ 5) := by positivity
  linarith

private lemma P12_sub_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ P12 t + 691 / 1307674368000 := by
  have hu : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.2 ht1)
  have heq : P12 t + 691 / 1307674368000 =
      (1 / 479001600 : ℝ) *
        (5 * (t * (1 - t)) ^ 2 + 10 * (t * (1 - t)) ^ 3 +
          (17 / 2 : ℝ) * (t * (1 - t)) ^ 4 + 4 * (t * (1 - t)) ^ 5 + (t * (1 - t)) ^ 6) := by
    unfold P12; ring
  rw [heq]
  positivity

private lemma ibp_unit {P Q f f' : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (Q t) t)
    (hQc : Continuous Q)
    (hf : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf'c : ContinuousOn f' (Set.uIcc 0 1)) :
    ∫ t in (0 : ℝ)..1, Q t * f t =
      P 1 * f 1 - P 0 * f 0 - ∫ t in (0 : ℝ)..1, P t * f' t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := P) (v := f) (u' := Q) (v' := f') (a := 0) (b := 1)
    (fun t _ => hP t) hf hQc.continuousOn.intervalIntegrable hf'c.intervalIntegrable
  -- h : ∫ P * f' = P 1 * f 1 - P 0 * f 0 - ∫ Q * f
  linarith

private lemma em_unit_bounds {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    let d := fun r => fDeriv s r (a + 1) - fDeriv s r a
    (1 / 12 : ℝ) * d 1 - (1 / 720 : ℝ) * d 3 + (1 / 30240 : ℝ) * d 5 -
      (1 / 1209600 : ℝ) * d 7 ≤
      (fDeriv s 0 a + fDeriv s 0 (a + 1)) / 2 - ∫ t in (0 : ℝ)..1, fDeriv s 0 (a + t) ∧
    (fDeriv s 0 a + fDeriv s 0 (a + 1)) / 2 - ∫ t in (0 : ℝ)..1, fDeriv s 0 (a + t) ≤
      (1 / 12 : ℝ) * d 1 - (1 / 720 : ℝ) * d 3 + (1 / 30240 : ℝ) * d 5 -
      (1 / 1209600 : ℝ) * d 7 + (1 / 47900160 : ℝ) * d 9 := by
  intro d
  have hf : ∀ r, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => fDeriv s r (a + u)) (fDeriv s (r + 1) (a + t)) t := by
    intro r t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact hasDerivAt_fDeriv_shift s r (by linarith [ht.1])
  have hfc : ∀ r, ContinuousOn (fun u => fDeriv s r (a + u)) (Set.uIcc 0 1) :=
    fun r => continuousOn_fDeriv_shift s r ha
  have h0 := ibp_unit hasDerivAt_P1 continuous_const (hf 0) (hfc 1)
  have h1 := ibp_unit hasDerivAt_P2 (by unfold P1; fun_prop) (hf 1) (hfc 2)
  have h2 := ibp_unit hasDerivAt_P3 (by unfold P2; fun_prop) (hf 2) (hfc 3)
  have h3 := ibp_unit hasDerivAt_P4 (by unfold P3; fun_prop) (hf 3) (hfc 4)
  have h4 := ibp_unit hasDerivAt_P5 (by unfold P4; fun_prop) (hf 4) (hfc 5)
  have h5 := ibp_unit hasDerivAt_P6 (by unfold P5; fun_prop) (hf 5) (hfc 6)
  have h6 := ibp_unit hasDerivAt_P7 (by unfold P6; fun_prop) (hf 6) (hfc 7)
  have h7 := ibp_unit hasDerivAt_P8 (by unfold P7; fun_prop) (hf 7) (hfc 8)
  have h8 := ibp_unit hasDerivAt_P9 (by unfold P8; fun_prop) (hf 8) (hfc 9)
  have h9 := ibp_unit hasDerivAt_P10 (by unfold P9; fun_prop) (hf 9) (hfc 10)
  have h10 := ibp_unit hasDerivAt_P11 (by unfold P10; fun_prop) (hf 10) (hfc 11)
  have h11 := ibp_unit hasDerivAt_P12 (by unfold P11; fun_prop) (hf 11) (hfc 12)
  -- Evaluate boundary values of P1..P12 at 0 and 1
  have hb : P1 0 = -1/2 ∧ P1 1 = 1/2 ∧ P2 0 = 1/12 ∧ P2 1 = 1/12 ∧
      P3 0 = 0 ∧ P3 1 = 0 ∧ P4 0 = -1/720 ∧ P4 1 = -1/720 ∧
      P5 0 = 0 ∧ P5 1 = 0 ∧ P6 0 = 1/30240 ∧ P6 1 = 1/30240 ∧
      P7 0 = 0 ∧ P7 1 = 0 ∧ P8 0 = -1/1209600 ∧ P8 1 = -1/1209600 ∧
      P9 0 = 0 ∧ P9 1 = 0 ∧ P10 0 = 1/47900160 ∧ P10 1 = 1/47900160 ∧
      P11 0 = 0 ∧ P11 1 = 0 ∧
      P12 0 = -691/1307674368000 ∧ P12 1 = -691/1307674368000 := by
    unfold P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12; norm_num
  -- Fundamental theorem for ∫ fDeriv 10 and ∫ fDeriv 12
  have hftc10 : ∫ t in (0 : ℝ)..1, fDeriv s 10 (a + t) = d 9 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (hf 9) (hfc 10).intervalIntegrable
    simpa [d, add_zero] using this
  have hftc12 : ∫ t in (0 : ℝ)..1, fDeriv s 12 (a + t) = d 11 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (hf 11) (hfc 12).intervalIntegrable
    simpa [d, add_zero] using this
  -- Signs of the two remainder integrals
  have hrem10 : ∫ t in (0 : ℝ)..1, (P10 t - 1 / 47900160) * fDeriv s 10 (a + t) ≤ 0 := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, -((P10 t - 1 / 47900160) * fDeriv s 10 (a + t)) := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
      have hpos : 0 < a + t := by linarith [ha, ht.1]
      have h1 := mul_nonpos_of_nonpos_of_nonneg (P10_sub_nonpos ht.1 ht.2)
        (fDeriv_even_pos hs 5 hpos).le
      linarith
    rw [intervalIntegral.integral_neg] at hnn
    linarith
  have hrem12 : 0 ≤ ∫ t in (0 : ℝ)..1, (P12 t + 691 / 1307674368000) * fDeriv s 12 (a + t) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
    exact mul_nonneg (P12_sub_nonneg ht.1 ht.2)
      (fDeriv_even_pos hs 6 (by linarith [ht.1])).le
  -- Split ∫ (P10 - c) * f10 and ∫ (P12 + c) * f12
  have hsplit10 : ∫ t in (0 : ℝ)..1, (P10 t - 1 / 47900160) * fDeriv s 10 (a + t) =
      (∫ t in (0 : ℝ)..1, P10 t * fDeriv s 10 (a + t)) - (1 / 47900160 : ℝ) * d 9 := by
    have hI1 : IntervalIntegrable (fun t => P10 t * fDeriv s 10 (a + t)) MeasureTheory.volume 0 1 :=
      ((by unfold P10; fun_prop : Continuous P10).continuousOn.mul (hfc 10)).intervalIntegrable
    have hI2 : IntervalIntegrable (fun t => (1 / 47900160 : ℝ) * fDeriv s 10 (a + t)) MeasureTheory.volume 0 1 :=
      (hfc 10).intervalIntegrable.const_mul _
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_const_mul, hftc10]
  have hsplit12 : ∫ t in (0 : ℝ)..1, (P12 t + 691 / 1307674368000) * fDeriv s 12 (a + t) =
      (∫ t in (0 : ℝ)..1, P12 t * fDeriv s 12 (a + t)) + (691 / 1307674368000 : ℝ) * d 11 := by
    have hI1 : IntervalIntegrable (fun t => P12 t * fDeriv s 12 (a + t)) MeasureTheory.volume 0 1 :=
      ((by unfold P12; fun_prop : Continuous P12).continuousOn.mul (hfc 12)).intervalIntegrable
    have hI2 : IntervalIntegrable (fun t => (691 / 1307674368000 : ℝ) * fDeriv s 12 (a + t)) MeasureTheory.volume 0 1 :=
      (hfc 12).intervalIntegrable.const_mul _
    simp_rw [add_mul]
    rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul, hftc12]
  simp only [one_mul, add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [hb] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  dsimp only [d] at hsplit10 hsplit12 ⊢
  constructor <;> linarith

/-- Euler–Maclaurin sandwich `EM_4(s, N) ≤ ζ(s) ≤ EM_5(s, N)` for all `s > 1` and `N ≥ 1`. -/
theorem zeta_em_bounds {s : ℝ} (hs : 1 < s) (N : ℕ) (hN : 1 ≤ N) :
    let base := (∑ k ∈ Finset.range (N - 1), ((k : ℝ) + 1) ^ (-s)) +
      (N : ℝ) ^ (1 - s) / (s - 1) + (N : ℝ) ^ (-s) / 2
    let c4 := -(1 / 12 : ℝ) * fDeriv s 1 (N : ℝ) + (1 / 720 : ℝ) * fDeriv s 3 (N : ℝ) -
      (1 / 30240 : ℝ) * fDeriv s 5 (N : ℝ) + (1 / 1209600 : ℝ) * fDeriv s 7 (N : ℝ)
    let c5 := c4 - (1 / 47900160 : ℝ) * fDeriv s 9 (N : ℝ)
    base + c4 ≤ zeta s ∧ zeta s ≤ base + c5 := by
  intro base c4 c5
  have hs0 : 0 < s := by linarith
  have hsum := summable_rpow_neg_add_one hs
  have hsplit := hsum.sum_add_tsum_nat_add (N - 1)
  rw [← zeta_eq_tsum_rpow_neg hs] at hsplit
  -- For each m ≥ 0, apply em_unit_bounds at a = N + m
  have hstep : ∀ m : ℕ,
      let a : ℝ := ((N + m : ℕ) : ℝ)
      let a1 : ℝ := ((N + m + 1 : ℕ) : ℝ)
      let d := fun r => fDeriv s r a1 - fDeriv s r a
      (1 / 12 : ℝ) * d 1 - (1 / 720 : ℝ) * d 3 + (1 / 30240 : ℝ) * d 5 -
        (1 / 1209600 : ℝ) * d 7 ≤
        (a ^ (-s) + a1 ^ (-s)) / 2 - (a ^ (1 - s) - a1 ^ (1 - s)) / (s - 1) ∧
      (a ^ (-s) + a1 ^ (-s)) / 2 - (a ^ (1 - s) - a1 ^ (1 - s)) / (s - 1) ≤
        (1 / 12 : ℝ) * d 1 - (1 / 720 : ℝ) * d 3 + (1 / 30240 : ℝ) * d 5 -
        (1 / 1209600 : ℝ) * d 7 + (1 / 47900160 : ℝ) * d 9 := by
    intro m
    have ha : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + m)
    have h := em_unit_bounds hs0 ha
    have hcast : ((N + m : ℕ) : ℝ) + 1 = ((N + m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hf0 : ∀ x : ℝ, fDeriv s 0 x = x ^ (-s) := fun x => by simp [fDeriv, risingReal]
    have hint := integral_rpow_neg_unit hs ha
    simp_rw [hf0] at h
    rw [hcast] at h hint
    rw [hint] at h
    exact h
  -- Telescope over m = 0..M-1
  have htele : ∀ M : ℕ,
      let aM : ℝ := ((N + M : ℕ) : ℝ)
      let dM := fun r => fDeriv s r aM - fDeriv s r (N : ℝ)
      (1 / 12 : ℝ) * dM 1 - (1 / 720 : ℝ) * dM 3 + (1 / 30240 : ℝ) * dM 5 -
        (1 / 1209600 : ℝ) * dM 7 ≤
        (∑ m ∈ Finset.range M, ((N + m : ℕ) : ℝ) ^ (-s)) - (N : ℝ) ^ (-s) / 2 + aM ^ (-s) / 2 -
          ((N : ℝ) ^ (1 - s) - aM ^ (1 - s)) / (s - 1) ∧
      (∑ m ∈ Finset.range M, ((N + m : ℕ) : ℝ) ^ (-s)) - (N : ℝ) ^ (-s) / 2 + aM ^ (-s) / 2 -
          ((N : ℝ) ^ (1 - s) - aM ^ (1 - s)) / (s - 1) ≤
        (1 / 12 : ℝ) * dM 1 - (1 / 720 : ℝ) * dM 3 + (1 / 30240 : ℝ) * dM 5 -
        (1 / 1209600 : ℝ) * dM 7 + (1 / 47900160 : ℝ) * dM 9 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hsM := hstep M
      have hcast : ((N + (M + 1) : ℕ) : ℝ) = ((N + M + 1 : ℕ) : ℝ) := by push_cast; ring
      dsimp only at ih hsM ⊢
      rw [hcast]
      have hdiv : ((N : ℝ) ^ (1 - s) - ((N + M + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) =
          ((N : ℝ) ^ (1 - s) - ((N + M : ℕ) : ℝ) ^ (1 - s)) / (s - 1) +
          (((N + M : ℕ) : ℝ) ^ (1 - s) - ((N + M + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by ring
      rw [hdiv]
      constructor <;> linarith [ih.1, ih.2, hsM.1, hsM.2]
  -- Take M → ∞
  have hN_cast : ∀ m : ℕ, ((m + (N - 1) : ℕ) : ℝ) + 1 = ((N + m : ℕ) : ℝ) := by
    intro m
    have : m + (N - 1) + 1 = N + m := by omega
    exact_mod_cast this
  have hsum_shift : Summable (fun m : ℕ => ((N + m : ℕ) : ℝ) ^ (-s)) :=
    ((summable_nat_add_iff (N - 1)).2 hsum).congr fun m => by rw [hN_cast m]
  have htsum_eq : ∑' m : ℕ, (((m + (N - 1) : ℕ) : ℝ) + 1) ^ (-s) =
      ∑' m : ℕ, ((N + m : ℕ) : ℝ) ^ (-s) :=
    tsum_congr fun m => by rw [hN_cast m]
  have htend_fD : ∀ r : ℕ, Tendsto (fun M : ℕ => fDeriv s r ((N + M : ℕ) : ℝ)) atTop (𝓝 0) := by
    intro r
    have h0 := (tendsto_fDeriv_atTop hs r).comp (tendsto_add_atTop_nat (N - 1))
    refine h0.congr fun M => ?_
    simp only [Function.comp_apply, hN_cast M]
  have htend_rpow1 : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ) ^ (1 - s)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x ^ (-(s - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have hcast : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_add] using tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
    refine (ht.comp hcast).congr fun M => ?_
    simp [Function.comp_apply, show -(s - 1) = 1 - s by ring]
  have htend_rpows : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa [fDeriv, risingReal] using htend_fD 0
  have htend_mid : Tendsto
      (fun M : ℕ => (∑ m ∈ Finset.range M, ((N + m : ℕ) : ℝ) ^ (-s)) -
        (N : ℝ) ^ (-s) / 2 + ((N + M : ℕ) : ℝ) ^ (-s) / 2 -
        ((N : ℝ) ^ (1 - s) - ((N + M : ℕ) : ℝ) ^ (1 - s)) / (s - 1))
      atTop (𝓝 ((∑' m : ℕ, ((N + m : ℕ) : ℝ) ^ (-s)) -
        (N : ℝ) ^ (-s) / 2 - (N : ℝ) ^ (1 - s) / (s - 1))) := by
    have h1 := ((hsum_shift.hasSum.tendsto_sum_nat.sub
      (tendsto_const_nhds (x := (N : ℝ) ^ (-s) / 2))).add
      (htend_rpows.div_const 2)).sub
      (((tendsto_const_nhds (x := (N : ℝ) ^ (1 - s))).sub htend_rpow1).div_const (s - 1))
    simpa using h1
  have htend_d : ∀ r : ℕ, Tendsto
      (fun M : ℕ => fDeriv s r ((N + M : ℕ) : ℝ) - fDeriv s r (N : ℝ))
      atTop (𝓝 (0 - fDeriv s r (N : ℝ))) :=
    fun r => (htend_fD r).sub tendsto_const_nhds
  have htend_lo : Tendsto
      (fun M : ℕ =>
        (1 / 12 : ℝ) * (fDeriv s 1 ((N + M : ℕ) : ℝ) - fDeriv s 1 (N : ℝ)) -
        (1 / 720 : ℝ) * (fDeriv s 3 ((N + M : ℕ) : ℝ) - fDeriv s 3 (N : ℝ)) +
        (1 / 30240 : ℝ) * (fDeriv s 5 ((N + M : ℕ) : ℝ) - fDeriv s 5 (N : ℝ)) -
        (1 / 1209600 : ℝ) * (fDeriv s 7 ((N + M : ℕ) : ℝ) - fDeriv s 7 (N : ℝ)))
      atTop (𝓝 c4) := by
    have h1 := ((((htend_d 1).const_mul (1 / 12 : ℝ)).sub
      ((htend_d 3).const_mul (1 / 720 : ℝ))).add
      ((htend_d 5).const_mul (1 / 30240 : ℝ))).sub
      ((htend_d 7).const_mul (1 / 1209600 : ℝ))
    convert h1 using 1
    congr 1; dsimp only [c4]; ring
  have htend_hi : Tendsto
      (fun M : ℕ =>
        (1 / 12 : ℝ) * (fDeriv s 1 ((N + M : ℕ) : ℝ) - fDeriv s 1 (N : ℝ)) -
        (1 / 720 : ℝ) * (fDeriv s 3 ((N + M : ℕ) : ℝ) - fDeriv s 3 (N : ℝ)) +
        (1 / 30240 : ℝ) * (fDeriv s 5 ((N + M : ℕ) : ℝ) - fDeriv s 5 (N : ℝ)) -
        (1 / 1209600 : ℝ) * (fDeriv s 7 ((N + M : ℕ) : ℝ) - fDeriv s 7 (N : ℝ)) +
        (1 / 47900160 : ℝ) * (fDeriv s 9 ((N + M : ℕ) : ℝ) - fDeriv s 9 (N : ℝ)))
      atTop (𝓝 c5) := by
    have h1 := htend_lo.add ((htend_d 9).const_mul (1 / 47900160 : ℝ))
    convert h1 using 1
    congr 1; dsimp only [c5]; ring
  have hlo := le_of_tendsto_of_tendsto htend_lo htend_mid (Eventually.of_forall fun M => (htele M).1)
  have hhi := le_of_tendsto_of_tendsto htend_mid htend_hi (Eventually.of_forall fun M => (htele M).2)
  rw [← hsplit, htsum_eq]
  dsimp only [base]
  constructor <;> linarith

/-! ### Rational spec soundness for `rpowNegBounds`, `partialSumBounds`, `emCorrection`, `zetaPosBounds` -/

theorem rpowNegBounds_spec {n : ℕ} (hn : 1 ≤ n) {q : ℚ} (hq : 0 < q) (p : ℕ) :
    0 ≤ ((rpowNegBounds n q p).1 : ℝ) ∧
    ((rpowNegBounds n q p).1 : ℝ) ≤ (n : ℝ) ^ (-(q : ℝ)) ∧
    (n : ℝ) ^ (-(q : ℝ)) ≤ ((rpowNegBounds n q p).2 : ℝ) := by
  unfold rpowNegBounds
  by_cases h1 : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1
    simp
  · simp only [h1, ↓reduceIte]
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hlog := RealFP.Transc.logBounds_spec (by exact_mod_cast hn_pos : (0 : ℚ) < (n : ℚ)) p
    have hlog_eq : Real.log ((n : ℚ) : ℝ) = Real.log (n : ℝ) := by push_cast; rfl
    rw [hlog_eq] at hlog
    have hrpow : (n : ℝ) ^ (-(q : ℝ)) = Real.exp (-(q : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; ring_nf
    have harg_lo : ((-q * (logBounds (n : ℚ) p).2 : ℚ) : ℝ) ≤ -(q : ℝ) * Real.log (n : ℝ) := by
      push_cast; nlinarith [hlog.2]
    have harg_hi : -(q : ℝ) * Real.log (n : ℝ) ≤ ((-q * (logBounds (n : ℚ) p).1 : ℚ) : ℝ) := by
      push_cast; nlinarith [hlog.1]
    have heLo := GammaProof.expSplitBounds_spec (-q * (logBounds (n : ℚ) p).2) (max p 96)
    have heHi := GammaProof.expSplitBounds_spec (-q * (logBounds (n : ℚ) p).1) (max p 96)
    have hexp_pos : 0 ≤ (n : ℝ) ^ (-(q : ℝ)) := Real.rpow_nonneg hn_pos.le _
    have hle1 : ((expSplitBounds (-q * (logBounds (n : ℚ) p).2) (max p 96)).1 : ℝ) ≤ (n : ℝ) ^ (-(q : ℝ)) := by
      rw [hrpow]; exact heLo.1.trans (Real.exp_le_exp.2 harg_lo)
    have hle2 : (n : ℝ) ^ (-(q : ℝ)) ≤ ((expSplitBounds (-q * (logBounds (n : ℚ) p).1) (max p 96)).2 : ℝ) := by
      rw [hrpow]; exact (Real.exp_le_exp.2 harg_hi).trans heHi.2
    refine ⟨?_, ?_, ?_⟩
    · split_ifs with h <;> [simp; exact_mod_cast (not_lt.1 h)]
    · split_ifs with h <;> [simpa using hexp_pos; exact hle1]
    · split_ifs with h
      · exfalso
        have hlt : ((expSplitBounds (-q * (logBounds (n : ℚ) p).1) (max p 96)).2 : ℝ) < 0 := by
          exact_mod_cast h
        linarith
      · exact hle2

theorem partialSumBounds_spec {q : ℚ} (hq : 0 < q) (p : ℕ) : ∀ m : ℕ,
    ((partialSumBounds q p m).1 : ℝ) ≤ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-(q : ℝ)) ∧
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-(q : ℝ)) ≤ ((partialSumBounds q p m).2 : ℝ)
  | 0 => by simp [partialSumBounds]
  | 1 => by simp [partialSumBounds]
  | k + 2 => by
    have ih := partialSumBounds_spec hq p (k + 1)
    have ht := rpowNegBounds_spec (n := k + 2) (by omega) hq p
    have hdef : partialSumBounds q p (k + 2) =
        ((partialSumBounds q p (k + 1)).1 + (rpowNegBounds (k + 2) q p).1,
         (partialSumBounds q p (k + 1)).2 + (rpowNegBounds (k + 2) q p).2) := rfl
    rw [hdef, Finset.sum_range_succ]
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    dsimp only
    rw [hcast, Rat.cast_add, Rat.cast_add]
    exact ⟨add_le_add ih.1 ht.2.1, add_le_add ih.2 ht.2.2⟩

private lemma emCorrection_eq {q : ℚ} (N : ℕ) (hN : 1 ≤ N) :
    let nr : ℝ := (N : ℝ)
    nr ^ (-(q : ℝ)) * ((emCorrection q N).1 : ℝ) =
      -(1 / 12 : ℝ) * fDeriv (q : ℝ) 1 nr + (1 / 720 : ℝ) * fDeriv (q : ℝ) 3 nr -
      (1 / 30240 : ℝ) * fDeriv (q : ℝ) 5 nr + (1 / 1209600 : ℝ) * fDeriv (q : ℝ) 7 nr ∧
    nr ^ (-(q : ℝ)) * ((emCorrection q N).2 : ℝ) =
      -(1 / 12 : ℝ) * fDeriv (q : ℝ) 1 nr + (1 / 720 : ℝ) * fDeriv (q : ℝ) 3 nr -
      (1 / 30240 : ℝ) * fDeriv (q : ℝ) 5 nr + (1 / 1209600 : ℝ) * fDeriv (q : ℝ) 7 nr -
      (1 / 47900160 : ℝ) * fDeriv (q : ℝ) 9 nr := by
  intro nr
  have hnr : (0 : ℝ) < nr := Nat.cast_pos.2 (by omega)
  have hrpow : ∀ k : ℕ, nr ^ (-(q : ℝ) - (k : ℝ)) = nr ^ (-(q : ℝ)) * (nr ^ k)⁻¹ := by
    intro k
    rw [sub_eq_add_neg, Real.rpow_add hnr]
    congr 1
    rw [Real.rpow_neg hnr.le, Real.rpow_natCast]
  have h1 := hrpow 1; have h3 := hrpow 3; have h5 := hrpow 5; have h7 := hrpow 7; have h9 := hrpow 9
  simp only [Nat.cast_ofNat, Nat.cast_one] at h1 h3 h5 h7 h9
  simp only [emCorrection, fDeriv, risingReal, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [h1, h3, h5, h7, h9]
  dsimp only [nr]
  push_cast
  have hne : (N : ℝ) ≠ 0 := hnr.ne'
  constructor <;> (field_simp [hne]; ring_nf)

theorem zetaPosBounds_spec {q : ℚ} (hq : 1 < q) (p : ℕ) :
    ((zetaPosBounds q p).1 : ℝ) ≤ zeta (q : ℝ) ∧
    zeta (q : ℝ) ≤ ((zetaPosBounds q p).2 : ℝ) := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℚ) < q := by linarith
  have hsm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  unfold zetaPosBounds
  simp only [not_le.2 hq, ↓reduceIte]
  by_cases h64 : (64 : ℚ) ≤ q
  · simp only [h64, ↓reduceIte]
    have hq64 : (64 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h64
    have hib := zeta_integral_bounds hqR 2 (by omega)
    simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
      Real.one_rpow, Nat.cast_ofNat] at hib
    have h2_pos : (0 : ℝ) < 2 := by norm_num
    have htail_pos : 0 ≤ (2 : ℝ) ^ (1 - (q : ℝ)) / ((q : ℝ) - 1) := by
      exact div_nonneg (Real.rpow_nonneg h2_pos.le _) hsm1.le
    have h2_64 : (2 : ℝ) ^ (-(q : ℝ)) ≤ (2 : ℝ) ^ (-(64 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2_63 : (2 : ℝ) ^ (1 - (q : ℝ)) ≤ (2 : ℝ) ^ (-(63 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hq_sub : (63 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    have hdiv : (2 : ℝ) ^ (1 - (q : ℝ)) / ((q : ℝ) - 1) ≤ (2 : ℝ) ^ (-(63 : ℝ)) / 63 := by
      refine div_le_div₀ (by positivity) h2_63 (by norm_num) hq_sub
    have hdyad : ((1 + mkDyadic 1 60 : ℚ) : ℝ) = 1 + (1 : ℝ) / (2 : ℝ) ^ 60 := by
      have hm : mkDyadic 1 60 = (1 : ℚ) / 2 ^ 60 := by decide +kernel
      rw [hm]; push_cast; rfl
    have hnum : (2 : ℝ) ^ (-(64 : ℝ)) + (2 : ℝ) ^ (-(63 : ℝ)) / 63 ≤ (1 : ℝ) / (2 : ℝ) ^ 60 := by
      norm_num
    constructor
    · push_cast; linarith [hib.1]
    · rw [hdyad]
      have h1 : zeta (q : ℝ) ≤ 1 + (2 : ℝ) ^ (-(64 : ℝ)) + (2 : ℝ) ^ (-(63 : ℝ)) / 63 :=
        hib.2.trans (add_le_add (add_le_add le_rfl h2_64) hdiv)
      linarith [h1, hnum]
  · simp only [h64, ↓reduceIte]
    by_cases h25 : (25 : ℚ) ≤ q
    · simp only [h25, ↓reduceIte]
      have hib := zeta_integral_bounds hqR 8 (by omega)
      have hs := partialSumBounds_spec hq0 p 7
      have hv := rpowNegBounds_spec (n := 8) (by omega) hq0 p
      norm_num only [Nat.cast_ofNat] at hib hv
      have h8rpow : (8 : ℝ) ^ (1 - (q : ℝ)) = 8 * (8 : ℝ) ^ (-(q : ℝ)) := by
        rw [show (1 : ℝ) - (q : ℝ) = 1 + (-(q : ℝ)) by ring, Real.rpow_add (by norm_num),
            Real.rpow_one]
      rw [h8rpow] at hib
      have htail_lo : (8 * ((rpowNegBounds 8 q p).1 : ℝ)) / ((q : ℝ) - 1) ≤
          (8 * (8 : ℝ) ^ (-(q : ℝ))) / ((q : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith [hv.2.1]) hsm1.le
      have htail_hi : (8 * (8 : ℝ) ^ (-(q : ℝ))) / ((q : ℝ) - 1) ≤
          (8 * ((rpowNegBounds 8 q p).2 : ℝ)) / ((q : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith [hv.2.2]) hsm1.le
      push_cast
      constructor <;> linarith [hib.1, hib.2, hs.1, hs.2, hv.2.2, htail_lo, htail_hi]
    · simp only [h25, ↓reduceIte]
      have hem := zeta_em_bounds hqR 24 (by omega)
      have hs := partialSumBounds_spec hq0 p 23
      have hv := rpowNegBounds_spec (n := 24) (by omega) hq0 p
      have hcor := emCorrection_eq (q := q) 24 (by omega)
      dsimp only at hem hcor
      norm_num only [Nat.cast_ofNat] at hem hcor hv
      have h24rpow : (24 : ℝ) ^ (1 - (q : ℝ)) = 24 * (24 : ℝ) ^ (-(q : ℝ)) := by
        rw [show (1 : ℝ) - (q : ℝ) = 1 + (-(q : ℝ)) by ring, Real.rpow_add (by norm_num),
            Real.rpow_one]
      rw [h24rpow, ← hcor.2, ← hcor.1] at hem
      have htail_lo : (24 * ((rpowNegBounds 24 q p).1 : ℝ)) / ((q : ℝ) - 1) ≤
          (24 * (24 : ℝ) ^ (-(q : ℝ))) / ((q : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith [hv.2.1]) hsm1.le
      have htail_hi : (24 * (24 : ℝ) ^ (-(q : ℝ))) / ((q : ℝ) - 1) ≤
          (24 * ((rpowNegBounds 24 q p).2 : ℝ)) / ((q : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith [hv.2.2]) hsm1.le
      have hem_lo : ((if 0 ≤ (emCorrection q 24).1 then (rpowNegBounds 24 q p).1 * (emCorrection q 24).1
          else (rpowNegBounds 24 q p).2 * (emCorrection q 24).1 : ℚ) : ℝ) ≤
          (24 : ℝ) ^ (-(q : ℝ)) * ((emCorrection q 24).1 : ℝ) := by
        split_ifs with h
        · push_cast; exact mul_le_mul_of_nonneg_right hv.2.1 (by exact_mod_cast h)
        · push_cast; exact mul_le_mul_of_nonpos_right hv.2.2 (by exact_mod_cast (not_le.1 h).le)
      have hem_hi : (24 : ℝ) ^ (-(q : ℝ)) * ((emCorrection q 24).2 : ℝ) ≤
          ((if 0 ≤ (emCorrection q 24).2 then (rpowNegBounds 24 q p).2 * (emCorrection q 24).2
          else (rpowNegBounds 24 q p).1 * (emCorrection q 24).2 : ℚ) : ℝ) := by
        split_ifs with h
        · push_cast; exact mul_le_mul_of_nonneg_right hv.2.2 (by exact_mod_cast h)
        · push_cast; exact mul_le_mul_of_nonpos_right hv.2.1 (by exact_mod_cast (not_le.1 h).le)
      push_cast
      constructor <;> linarith [hem.1, hem.2, hs.1, hs.2, hv.2.1, hv.2.2, htail_lo, htail_hi, hem_lo, hem_hi]

/-! ### Binary64 point-bound soundness and `zetaK_sound` -/

private theorem bitsToEVal_eq_of_bitsToRat? {b : UInt64} {q : ℚ} (h : bitsToRat? b = some q) :
    bitsToEVal b = some (.rat q) := by
  unfold bitsToRat? at h
  unfold bitsToEVal
  cases hu : unpackBits b with
  | notANumber => simp [hu, toRat?] at h
  | infinity s => simp [hu, toRat?] at h
  | zero s => simp [hu, toRat?] at h; subst h; rfl
  | finite s m e hm => simp [hu, toRat?] at h; subst h; rfl

theorem zetaDownBits_loR {b : UInt64} {q : ℚ}
    (hb : bitsToRat? b = some q) (hq : 1 < q) :
    loR (bitsToEVal (zetaDownBits b)) (zeta (q : ℝ)) := by
  show loR (bitsToEVal (zetaDownBitsSpec b)) (zeta (q : ℝ))
  unfold zetaDownBitsSpec
  rw [hb]
  simp only [not_le.2 hq, ↓reduceIte]
  have hspec := (zetaPosBounds_spec hq 64).1
  have hlo := RealFP.Transc.ofRatDown_loR hspec
  by_cases hinf : (ofRatDown (zetaPosBounds q 64).1 == posInfBits) = true
  · simp only [hinf, ↓reduceIte]
    have heq : ofRatDown (zetaPosBounds q 64).1 = posInfBits := by simpa using hinf
    rw [heq] at hlo
    have hpos : bitsToEVal posInfBits = some .posInf := by decide
    rw [hpos] at hlo
    exact False.elim hlo
  · simp only [hinf, Bool.false_eq_true, ↓reduceIte]
    exact hlo

theorem zetaUpBits_hiR {b : UInt64} {q : ℚ}
    (hb : bitsToRat? b = some q) (hq : 1 < q) :
    hiR (bitsToEVal (zetaUpBits b)) (zeta (q : ℝ)) := by
  show hiR (bitsToEVal (zetaUpBitsSpec b)) (zeta (q : ℝ))
  unfold zetaUpBitsSpec
  rw [hb]
  simp only [not_le.2 hq, ↓reduceIte]
  exact RealFP.Transc.ofRatUp_hiR (zetaPosBounds_spec hq 64).2

private theorem mem_toI_of_loR_hiR {lo hi : UInt64} {y : ℝ}
    (hlo : loR (bitsToEVal lo) y) (hhi : hiR (bitsToEVal hi) y) :
    y ∈ (toI ⟨lo.toNat, hi.toNat⟩).toSet := by
  show loR (bitsToEVal (Float.ofBits (UInt64.ofNat lo.toNat)).toBits) y ∧
       hiR (bitsToEVal (Float.ofBits (UInt64.ofNat hi.toNat)).toBits) y
  rw [UInt64.ofNat_toNat, UInt64.ofNat_toNat]
  exact ⟨RealFP.Transc.loR_ofBits hlo, RealFP.Transc.hiR_ofBits hhi⟩

theorem zetaK_sound (X : KI) (hW : WF X) (hloN : isNaN X.lo = false) (hhiN : isNaN X.hi = false)
    (x : ℝ) (hx : x ∈ (toI X).toSet) :
    zeta x ∈ (toI (zetaK X)).toSet := by
  unfold zetaK
  dsimp only
  cases ha : bitsToRat? (UInt64.ofNat X.lo) with
  | none => simp only [toI_whole]; exact mem_toSet_whole _
  | some qa =>
    cases hb : bitsToRat? (UInt64.ofNat X.hi) with
    | none => simp only [toI_whole]; exact mem_toSet_whole _
    | some qb =>
      dsimp only
      by_cases hdom : (decide (1 < qa) && decide (qa ≤ qb)) = true
      · simp only [hdom, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
        obtain ⟨hqa1, hqab⟩ := hdom
        have hqb1 : 1 < qb := lt_of_lt_of_le hqa1 hqab
        have hlo_eq : bitsToEVal (UInt64.ofNat X.lo) = some (.rat qa) := bitsToEVal_eq_of_bitsToRat? ha
        have hhi_eq : bitsToEVal (UInt64.ofNat X.hi) = some (.rat qb) := bitsToEVal_eq_of_bitsToRat? hb
        have hxb : (qa : ℝ) ≤ x ∧ x ≤ (qb : ℝ) := by
          have h1 : loR (bitsToEVal (toF X.lo).toBits) x := hx.1
          have h2 : hiR (bitsToEVal (toF X.hi).toBits) x := hx.2
          have hlo : (toF X.lo).toBits = UInt64.ofNat X.lo := toBits_toF_of_not_nan hW.1 hloN
          have hhi : (toF X.hi).toBits = UInt64.ofNat X.hi := toBits_toF_of_not_nan hW.2 hhiN
          rw [hlo, hlo_eq] at h1
          rw [hhi, hhi_eq] at h2
          exact ⟨h1, h2⟩
        have hqaR : (1 : ℝ) < (qa : ℝ) := by exact_mod_cast hqa1
        by_cases heq : (qa == qb) = true
        · simp only [heq, ↓reduceIte]
          have hqeq : qa = qb := by simpa using heq
          have hx_eq : x = (qa : ℝ) := by subst hqeq; linarith
          rw [hx_eq]
          exact mem_toI_of_loR_hiR (zetaDownBits_loR ha hqa1) (zetaUpBits_hiR ha hqa1)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          have hlo := loR_mono (zetaDownBits_loR hb hqb1)
            (zeta_antiOn (hqaR.trans_le hxb.1) hxb.2)
          have hhi := hiR_mono (zetaUpBits_hiR ha hqa1)
            (zeta_antiOn hqaR hxb.1)
          exact mem_toI_of_loR_hiR hlo hhi
      · simp only [hdom, Bool.not_false, ↓reduceIte, toI_whole]; exact mem_toSet_whole _

end ZetaProof

/-! ### `@[realfp_fn]` registration for `RealFP.zeta` -/

/-- Extension entry for `RealFP.zeta` (`fun s => (riemannZeta (s : ℂ)).re`). -/
def zetaExt : ExtFn := { name := "zeta", evK := zetaK }

/-- Soundness of `zetaExt` for `RealFP.zeta`; registers `RealFP.zeta` for all realfp tactics. -/
@[realfp_fn] theorem zeta_sound : ExtSound zeta (fun _ => False) zetaExt where
  enc X hW hlo hhi _ x hx := ZetaProof.zetaK_sound X hW hlo hhi x hx
  dom _ _ _ _ h := by simp [zetaExt] at h
  deriv_extFree := rfl
  deriv _ h := h.elim

end RealFP

