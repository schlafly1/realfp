/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel-checked winding numbers and certified polynomial zero counting over `ℂ`.

Method (standard axioms only):
1. A continuous non-vanishing loop `g : ℝ → ℂ` on `[0, 1]` has winding number `w : ℤ`
   (`HasWind g w`) witnessed by a continuous argument lift `θ : ℝ → ℝ` with
   `g t = ‖g t‖ * exp (θ t * I)` and `θ 1 - θ 0 = 2π w`.
2. `HasWind` is unique, multiplicative (`HasWind (g₁ * g₂) (w₁ + w₂)`), vanishes for loops in
   the open right half-plane (`Re > 0`), and satisfies Rouché's theorem (`‖f - g‖ < ‖g‖`).
3. An adaptive binary split tree `WindTree` certifies `HasWind g w` in the kernel by checking
   that the `KCBox` enclosure of `g` on each subinterval lies in one of the four open
   half-planes `Re > 0, Im > 0, Re < 0, Im < 0` (no `atan2` or trig needed in the checker).
4. For any nonzero polynomial `p : Polynomial ℂ`, Mathlib's Fundamental Theorem of Algebra
   (`IsAlgClosed.splits`, `Polynomial.Splits.eval_eq_prod_roots`) factors `p` over its roots
   with multiplicity. Applying `HasWind` to a rational circle parameterization `circleLoop c R`
   or rectangle boundary `rectLoop x₀ x₁ y₀ y₁` certifies that `p` has no roots on the boundary
   and counts `p.roots` inside the open disk or open rectangle with multiplicity.
-/
import RealFPMathlib.Complex
import RealFPMathlib.Predicates
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

open Complex Real Set Polynomial
open Interval64 Interval64.KF

namespace RealFP.ComplexZeroCount

/-! ### Part 1: Continuous argument lifts and `HasWind` -/

/-- `HasWind g w` states that `g : ℝ → ℂ` is a continuous non-vanishing loop on `[0, 1]`
with winding number `w : ℤ`, witnessed by a continuous argument lift `θ : ℝ → ℝ`. -/
def HasWind (g : ℝ → ℂ) (w : ℤ) : Prop :=
  ContinuousOn g (Icc 0 1) ∧ g 0 = g 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0) ∧
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, g t = ‖g t‖ * Complex.exp (θ t * Complex.I)) ∧
    θ 1 - θ 0 = 2 * Real.pi * w

/-- A continuous real function on `[0, 1]` taking only integer values is constant. -/
private theorem const_of_continuousOn_int {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 1)) (hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, f t = k) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = f 0 := by
  intro t ht
  obtain ⟨k0, hk0⟩ := hint 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨kt, hkt⟩ := hint t ht
  by_contra hne
  have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have hcont' : ContinuousOn f (Icc 0 t) := hcont.mono hsub
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hkle : kt + 1 ≤ k0 := by
      have : (kt : ℝ) < (k0 : ℝ) := by linarith
      exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast this)
    have hv : f 0 - 1 / 2 ∈ Icc (f t) (f 0) := by
      refine ⟨?_, by linarith⟩
      have : (kt : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast hkle
      linarith
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht.1 hcont' hv
    obtain ⟨ks, hks⟩ := hint s (hsub hs)
    have h2 : (2 * ks : ℤ) = 2 * k0 - 1 := by
      have : ((2 * ks : ℤ) : ℝ) = ((2 * k0 - 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have hkle : k0 + 1 ≤ kt := by
      have : (k0 : ℝ) < (kt : ℝ) := by linarith
      exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast this)
    have hv : f 0 + 1 / 2 ∈ Icc (f 0) (f t) := by
      refine ⟨by linarith, ?_⟩
      have : (k0 : ℝ) + 1 ≤ (kt : ℝ) := by exact_mod_cast hkle
      linarith
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.1 hcont' hv
    obtain ⟨ks, hks⟩ := hint s (hsub hs)
    have h2 : (2 * ks : ℤ) = 2 * k0 + 1 := by
      have : ((2 * ks : ℤ) : ℝ) = ((2 * k0 + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

theorem HasWind.unique {g : ℝ → ℂ} {w₁ w₂ : ℤ}
    (h₁ : HasWind g w₁) (h₂ : HasWind g w₂) : w₁ = w₂ := by
  obtain ⟨_, _, hne, θ₁, hc₁, he₁, hd₁⟩ := h₁
  obtain ⟨_, _, _, θ₂, hc₂, he₂, hd₂⟩ := h₂
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let f : ℝ → ℝ := fun t => (θ₁ t - θ₂ t) / (2 * Real.pi)
  have hf_cont : ContinuousOn f (Icc 0 1) := (hc₁.sub hc₂).div_const _
  have hf_int : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, f t = k := by
    intro t ht
    have hnorm : (‖g t‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hne t ht)).ne'
    have hexp : Complex.exp (θ₁ t * Complex.I) = Complex.exp (θ₂ t * Complex.I) :=
      mul_left_cancel₀ hnorm (by rw [← he₁ t ht, ← he₂ t ht])
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    refine ⟨k, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hsub : ((θ₁ t - θ₂ t : ℝ) : ℂ) = ((2 * Real.pi * k : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      push_cast
      linear_combination hk
    have hreal : θ₁ t - θ₂ t = 2 * Real.pi * k := by exact_mod_cast hsub
    simp only [f, hreal, mul_div_cancel_left₀ _ hpi]
  have h10 : f 1 = f 0 := const_of_continuousOn_int hf_cont hf_int 1 ⟨zero_le_one, le_rfl⟩
  have hdiff : θ₁ 1 - θ₂ 1 = θ₁ 0 - θ₂ 0 := by
    have := congrArg (· * (2 * Real.pi)) h10
    simpa only [f, div_mul_cancel₀ _ hpi] using this
  have hreal : (2 * Real.pi : ℝ) * (w₁ : ℝ) = (2 * Real.pi : ℝ) * (w₂ : ℝ) := by linarith
  have hw : (w₁ : ℝ) = (w₂ : ℝ) := mul_left_cancel₀ hpi hreal
  exact_mod_cast hw

theorem HasWind.const {c : ℂ} (hc : c ≠ 0) : HasWind (fun _ => c) 0 := by
  refine ⟨continuousOn_const, rfl, fun _ _ => hc, fun _ => Complex.arg c,
    continuousOn_const, fun _ _ => (Complex.norm_mul_exp_arg_mul_I c).symm, by simp⟩

theorem HasWind.mul {g₁ g₂ : ℝ → ℂ} {w₁ w₂ : ℤ}
    (h₁ : HasWind g₁ w₁) (h₂ : HasWind g₂ w₂) :
    HasWind (fun t => g₁ t * g₂ t) (w₁ + w₂) := by
  obtain ⟨hc₁, h01₁, hne₁, θ₁, hθc₁, hθe₁, hθd₁⟩ := h₁
  obtain ⟨hc₂, h01₂, hne₂, θ₂, hθc₂, hθe₂, hθd₂⟩ := h₂
  refine ⟨hc₁.mul hc₂, by simp [h01₁, h01₂], fun t ht => mul_ne_zero (hne₁ t ht) (hne₂ t ht),
    fun t => θ₁ t + θ₂ t, hθc₁.add hθc₂, ?_, ?_⟩
  · intro t ht
    rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
    calc g₁ t * g₂ t
        = (‖g₁ t‖ * Complex.exp (θ₁ t * Complex.I)) *
          (‖g₂ t‖ * Complex.exp (θ₂ t * Complex.I)) := by rw [← hθe₁ t ht, ← hθe₂ t ht]
      _ = ‖g₁ t‖ * ‖g₂ t‖ * (Complex.exp (θ₁ t * Complex.I) * Complex.exp (θ₂ t * Complex.I)) := by ring
  · push_cast; linarith

theorem HasWind.congr {g₁ g₂ : ℝ → ℂ} {w : ℤ} (h : HasWind g₁ w)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, g₁ t = g₂ t) : HasWind g₂ w := by
  obtain ⟨hc, h01, hne, θ, hθc, hθe, hθd⟩ := h
  refine ⟨hc.congr (fun t ht => (heq t ht).symm),
    by rw [← heq 0 ⟨le_rfl, zero_le_one⟩, ← heq 1 ⟨zero_le_one, le_rfl⟩, h01],
    fun t ht => by rw [← heq t ht]; exact hne t ht,
    θ, hθc, fun t ht => by rw [← heq t ht]; exact hθe t ht, hθd⟩

theorem HasWind.of_re_pos {g : ℝ → ℂ}
    (hc : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (g t).re) : HasWind g 0 := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht h => by
    have := hpos t ht; simp [h] at this
  refine ⟨hc, h01, hne, fun t => Complex.arg (g t), ?_,
    fun t _ => (Complex.norm_mul_exp_arg_mul_I (g t)).symm, by simp [h01]⟩
  intro t ht
  have hslit : g t ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (hpos t ht))
  exact (Complex.continuousAt_arg hslit).comp_continuousWithinAt (hc t ht)

/-- Rouché's theorem for continuous loops: if `‖f t - g t‖ < ‖g t‖` on `[0, 1]`,
then `f` and `g` have the same winding number. -/
theorem HasWind.rouche {f g : ℝ → ℂ} {w : ℤ}
    (hg : HasWind g w) (hf_cont : ContinuousOn f (Icc 0 1)) (hf01 : f 0 = f 1)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - g t‖ < ‖g t‖) : HasWind f w := by
  have hgc := hg.1
  have hg01 := hg.2.1
  have hgne := hg.2.2.1
  have hq : HasWind (fun t => f t / g t) 0 := by
    refine HasWind.of_re_pos (hf_cont.div hgc hgne) (by simp [hf01, hg01]) ?_
    intro t ht
    have hgn : 0 < ‖g t‖ := norm_pos_iff.2 (hgne t ht)
    have hdiv : f t / g t = 1 + (f t - g t) / g t := by
      field_simp [hgne t ht]; ring
    rw [hdiv, Complex.add_re, Complex.one_re]
    have hlt : ‖(f t - g t) / g t‖ < 1 := by
      rw [norm_div, div_lt_one hgn]; exact hdom t ht
    have hge : -‖(f t - g t) / g t‖ ≤ ((f t - g t) / g t).re :=
      neg_le_of_abs_le (Complex.abs_re_le_norm _)
    linarith
  have hmul := hg.mul hq
  rw [add_zero] at hmul
  exact hmul.congr fun t ht => mul_div_cancel₀ (f t) (hgne t ht)

/-! ### Part 2: Four open half-planes and `WindTree` certificate -/

/-- Open half-plane predicate for `c : Fin 4`:
`0: Re > 0`, `1: Im > 0`, `2: Re < 0`, `3: Im < 0`. -/
def inHP : Fin 4 → ℂ → Prop
  | ⟨0, _⟩, z => 0 < z.re
  | ⟨1, _⟩, z => 0 < z.im
  | ⟨2, _⟩, z => z.re < 0
  | ⟨3, _⟩, z => z.im < 0

/-- `k mod 4` as `Fin 4`. -/
def mod4 (k : ℤ) : Fin 4 :=
  ⟨(k % 4).toNat, by omega⟩

/-- Unit complex number rotating half-plane `c` into the open right half-plane `Re > 0`. -/
def rotHP : Fin 4 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -Complex.I
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => Complex.I

private theorem mod4_add_one (k : ℤ) :
    (mod4 (k + 1)).val = ((mod4 k).val + 1) % 4 := by
  simp only [mod4]; omega

private theorem mod4_add_four_mul (k w : ℤ) : mod4 (k + 4 * w) = mod4 k := by
  apply Fin.ext; simp only [mod4]; omega

private theorem rotHP_re_pos {c : Fin 4} {z : ℂ} (h : inHP c z) :
    0 < (rotHP c * z).re := by
  fin_cases c <;> simp [inHP, rotHP] at h ⊢ <;> linarith

private theorem rotHP_norm (c : Fin 4) : ‖rotHP c‖ = 1 := by
  fin_cases c <;> simp [rotHP]

private theorem rotHP_mul_exp (k : ℤ) :
    rotHP (mod4 k) * Complex.exp ((k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
  have hk : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
  have hexp4 : Complex.exp ((4 : ℂ) * ((k / 4 : ℤ) : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I) = 1 := by
    have h : (4 : ℂ) * ((k / 4 : ℤ) : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I =
        ((k / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hsplit : Complex.exp ((k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((k % 4 : ℤ) : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I) := by
    conv_lhs => rw [hk]
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, hexp4, one_mul]
  rw [hsplit]
  have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · have hm0 : mod4 k = ⟨0, by omega⟩ := by apply Fin.ext; simp [mod4, h]
    rw [hm0, h]; simp [rotHP]
  · have hm1 : mod4 k = ⟨1, by omega⟩ := by apply Fin.ext; simp [mod4, h]
    rw [hm1, h]; simp [rotHP, Complex.exp_pi_div_two_mul_I]
  · have hm2 : mod4 k = ⟨2, by omega⟩ := by apply Fin.ext; simp [mod4, h]
    rw [hm2, h]
    have h2 : ((2 : ℤ) : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I = (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2, Complex.exp_pi_mul_I]; simp [rotHP]
  · have hm3 : mod4 k = ⟨3, by omega⟩ := by apply Fin.ext; simp [mod4, h]
    rw [hm3, h]
    have h3 : ((3 : ℤ) : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I =
        (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by
      push_cast; ring
    rw [h3, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    simp [rotHP]

/-- Continuous argument branch on half-plane `mod4 k`, taking values in
`((k - 1) * π / 2, (k + 1) * π / 2)`. -/
noncomputable def hpAngle (k : ℤ) (z : ℂ) : ℝ :=
  k * (Real.pi / 2) + Complex.arg (rotHP (mod4 k) * z)

private theorem hpAngle_mem_Ioo {k : ℤ} {z : ℂ} (h : inHP (mod4 k) z) :
    ((k : ℝ) - 1) * (Real.pi / 2) < hpAngle k z ∧
    hpAngle k z < ((k : ℝ) + 1) * (Real.pi / 2) := by
  have hre : 0 < (rotHP (mod4 k) * z).re := rotHP_re_pos h
  have harg := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  rw [abs_lt] at harg
  unfold hpAngle
  constructor <;> linarith

private theorem hpAngle_exp {k : ℤ} {z : ℂ} (_h : inHP (mod4 k) z) :
    z = ‖z‖ * Complex.exp (hpAngle k z * Complex.I) := by
  have hrot_norm : ‖rotHP (mod4 k)‖ = 1 := rotHP_norm (mod4 k)
  have hmul_eq : rotHP (mod4 k) * z =
      ‖z‖ * Complex.exp (Complex.arg (rotHP (mod4 k) * z) * Complex.I) := by
    have := (Complex.norm_mul_exp_arg_mul_I (rotHP (mod4 k) * z)).symm
    rwa [norm_mul, hrot_norm, one_mul] at this
  have hinv := rotHP_mul_exp k
  have hrot_ne : rotHP (mod4 k) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
  apply mul_left_cancel₀ hrot_ne
  rw [hmul_eq]
  unfold hpAngle
  have harg_split : ((k * (Real.pi / 2) + Complex.arg (rotHP (mod4 k) * z) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
        (Complex.arg (rotHP (mod4 k) * z) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg_split, Complex.exp_add]
  calc (‖z‖ : ℂ) * Complex.exp (Complex.arg (rotHP (mod4 k) * z) * Complex.I)
      = (rotHP (mod4 k) * Complex.exp ((k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) *
        ((‖z‖ : ℂ) * Complex.exp (Complex.arg (rotHP (mod4 k) * z) * Complex.I)) := by
          rw [hinv, one_mul]
    _ = rotHP (mod4 k) * ((‖z‖ : ℂ) *
          (Complex.exp ((k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
           Complex.exp (Complex.arg (rotHP (mod4 k) * z) * Complex.I))) := by ring

private theorem hpAngle_continuousAt {k : ℤ} {z : ℂ} (h : inHP (mod4 k) z) :
    ContinuousAt (hpAngle k) z := by
  have hslit : rotHP (mod4 k) * z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (rotHP_re_pos h))
  exact continuousAt_const.add
    ((Complex.continuousAt_arg hslit).comp (continuousAt_const.mul continuousAt_id))

/-- If `z` lies in two adjacent (or equal) half-planes `k₁, k₂` (`|k₂ - k₁| ≤ 1`),
their `hpAngle` branches agree at `z`. -/
private theorem hpAngle_eq_of_step {k₁ k₂ : ℤ} {z : ℂ}
    (h₁ : inHP (mod4 k₁) z) (h₂ : inHP (mod4 k₂) z) (hstep : |k₂ - k₁| ≤ 1) :
    hpAngle k₁ z = hpAngle k₂ z := by
  have hz0 : z ≠ 0 := by
    intro h0; have := rotHP_re_pos h₁; simp [h0] at this
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hz0).ne'
  have hexp : Complex.exp (hpAngle k₁ z * Complex.I) = Complex.exp (hpAngle k₂ z * Complex.I) :=
    mul_left_cancel₀ hnorm (by rw [← hpAngle_exp h₁, ← hpAngle_exp h₂])
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hdiff : hpAngle k₁ z - hpAngle k₂ z = 2 * Real.pi * m := by
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hc : ((hpAngle k₁ z - hpAngle k₂ z : ℝ) : ℂ) = ((2 * Real.pi * m : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI; push_cast; linear_combination hm
    exact_mod_cast hc
  have hb₁ := hpAngle_mem_Ioo h₁
  have hb₂ := hpAngle_mem_Ioo h₂
  have hk_le : |(k₂ : ℝ) - (k₁ : ℝ)| ≤ 1 := by exact_mod_cast hstep
  rw [abs_le] at hk_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_lt : |hpAngle k₁ z - hpAngle k₂ z| < 2 * Real.pi := by
    rw [abs_lt]; constructor <;> nlinarith
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs_lt
  have hm_lt : |(m : ℝ)| < 1 := by nlinarith
  rw [abs_lt] at hm_lt
  have hm_gt : (-1 : ℤ) < m := by exact_mod_cast hm_lt.1
  have hm_lt' : m < (1 : ℤ) := by exact_mod_cast hm_lt.2
  have hm0 : m = 0 := by omega
  rw [hm0] at hdiff; simp at hdiff; linarith

private theorem hpAngle_add_four_mul (k w : ℤ) (z : ℂ) :
    hpAngle (k + 4 * w) z = hpAngle k z + 2 * Real.pi * w := by
  unfold hpAngle
  rw [mod4_add_four_mul]
  push_cast; ring

/-- Step in `{-1, 0, 1}` from half-plane `c₁` to `c₂`, or `none` if opposite. -/
def hpStep (c₁ c₂ : Fin 4) : Option ℤ :=
  if c₁.val == c₂.val then some 0
  else if (c₁.val + 1) % 4 == c₂.val then some 1
  else if (c₁.val + 3) % 4 == c₂.val then some (-1)
  else none

private theorem hpStep_spec {c₁ c₂ : Fin 4} {d : ℤ} (h : hpStep c₁ c₂ = some d) :
    |d| ≤ 1 ∧ ∀ k : ℤ, mod4 k = c₁ → mod4 (k + d) = c₂ := by
  unfold hpStep at h
  split_ifs at h with h1 h2 h3
  · cases h
    refine ⟨by norm_num, fun k hk => ?_⟩
    simp only [add_zero, hk]; exact Fin.ext (beq_iff_eq.1 h1)
  · cases h
    refine ⟨by norm_num, fun k hk => ?_⟩
    apply Fin.ext
    have h1' : (mod4 k).val = c₁.val := congrArg Fin.val hk
    rw [mod4_add_one, h1']
    exact beq_iff_eq.1 h2
  · cases h
    refine ⟨by norm_num, fun k hk => ?_⟩
    apply Fin.ext
    have h1' : (mod4 k).val = c₁.val := congrArg Fin.val hk
    have h2' : (c₁.val + 3) % 4 = c₂.val := beq_iff_eq.1 h3
    simp only [mod4] at h1' ⊢
    omega

/-- Check that a `KCBox` lies strictly inside open half-plane `c`. -/
def boxInHP (b : KCBox) : Fin 4 → Bool
  | ⟨0, _⟩ => kiIsPos b.re
  | ⟨1, _⟩ => kiIsPos b.im
  | ⟨2, _⟩ => kiIsNeg b.re
  | ⟨3, _⟩ => kiIsNeg b.im

theorem boxInHP_sound {b : KCBox} (hb : b.WF) {c : Fin 4} (h : boxInHP b c = true)
    {z : ℂ} (hz : z ∈ b.toCBox) : inHP c z := by
  fin_cases c
  · exact pos_of_kiIsPos hb.1 hz.1 h
  · exact pos_of_kiIsPos hb.2 hz.2 h
  · exact neg_of_kiIsNeg hb.1 hz.1 h
  · exact neg_of_kiIsNeg hb.2 hz.2 h

/-- Adaptive binary split tree certificate for winding-number verification on `[0, 1]`. -/
inductive WindTree where
  | leaf (hp : Fin 4)
  | split (l r : WindTree)
  deriving Repr, DecidableEq

/-- Kernel checker for `WindTree` on `[a, b]`. Returns `some (firstHP, lastHP, delta)`. -/
def WindTree.check (evalQ : ℚ → ℚ → KCBox) : WindTree → ℚ → ℚ → Option (Fin 4 × Fin 4 × ℤ)
  | .leaf hp, a, b =>
    if boxInHP (evalQ a b) hp then some (hp, hp, 0) else none
  | .split l r, a, b =>
    let m := (a + b) / 2
    match l.check evalQ a m, r.check evalQ m b with
    | some (f₁, l₁, d₁), some (f₂, l₂, d₂) =>
      match hpStep l₁ f₂ with
      | some step => some (f₁, l₂, d₁ + step + d₂)
      | none => none
    | _, _ => none

/-- Top-level kernel checker for a closed loop on `[0, 1]` with winding number `w`. -/
def WindTree.checkLoop (evalQ : ℚ → ℚ → KCBox) (t : WindTree) (w : ℤ) : Bool :=
  match t.check evalQ 0 1 with
  | some (f, l, d) =>
    match hpStep l f with
    | some closeStep => decide (d + closeStep = 4 * w)
    | none => false
  | none => false

private theorem WindTree.check_sound {g : ℝ → ℂ} {evalQ : ℚ → ℚ → KCBox}
    (heval : ∀ a b : ℚ, a ≤ b → (evalQ a b).WF ∧
      ∀ s ∈ Icc (a : ℝ) (b : ℝ), g s ∈ (evalQ a b).toCBox) :
    ∀ (t : WindTree) (a b : ℚ) (_hab : a ≤ b) (f l : Fin 4) (d : ℤ),
      t.check evalQ a b = some (f, l, d) →
      ContinuousOn g (Icc (a : ℝ) (b : ℝ)) →
      ∀ k : ℤ, mod4 k = f →
        mod4 (k + d) = l ∧
        (∀ s ∈ Icc (a : ℝ) (b : ℝ), g s ≠ 0) ∧
        inHP f (g a) ∧ inHP l (g b) ∧
        ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc (a : ℝ) (b : ℝ)) ∧
          (∀ s ∈ Icc (a : ℝ) (b : ℝ), g s = ‖g s‖ * Complex.exp (θ s * Complex.I)) ∧
          θ a = hpAngle k (g a) ∧ θ b = hpAngle (k + d) (g b)
  | .leaf hp, a, b, hab, f, l, d, hchk, hcont, k, hk => by
    simp only [WindTree.check] at hchk
    split_ifs at hchk with hbox
    cases hchk
    obtain ⟨hwf, hmem⟩ := heval a b hab
    have ha_le_b : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hIn : ∀ s ∈ Icc (a : ℝ) (b : ℝ), inHP (mod4 k) (g s) := fun s hs => by
      rw [hk]; exact boxInHP_sound hwf hbox (hmem s hs)
    have hne : ∀ s ∈ Icc (a : ℝ) (b : ℝ), g s ≠ 0 := fun s hs h0 => by
      have := rotHP_re_pos (hIn s hs); simp [h0] at this
    refine ⟨by simpa using hk, hne, hk ▸ hIn a ⟨le_rfl, ha_le_b⟩, hk ▸ hIn b ⟨ha_le_b, le_rfl⟩,
      fun s => hpAngle k (g s), ?_, fun s hs => hpAngle_exp (hIn s hs), rfl, by simp⟩
    intro s hs
    exact (hpAngle_continuousAt (hIn s hs)).comp_continuousWithinAt (hcont s hs)
  | .split tl tr, a, b, hab, f, l, d, hchk, hcont, k, hk => by
    simp only [WindTree.check] at hchk
    let m : ℚ := (a + b) / 2
    have ham : a ≤ m := by dsimp only [m]; linarith
    have hmb : m ≤ b := by dsimp only [m]; linarith
    have hamR : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham
    have hmbR : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hmb
    change (match tl.check evalQ a m, tr.check evalQ m b with
      | some (f₁, l₁, d₁), some (f₂, l₂, d₂) =>
        match hpStep l₁ f₂ with
        | some step => some (f₁, l₂, d₁ + step + d₂)
        | none => none
      | _, _ => none) = some (f, l, d) at hchk
    cases hl : tl.check evalQ a m with
    | none => simp [hl] at hchk
    | some p₁ =>
      rcases p₁ with ⟨f₁, l₁, d₁⟩
      cases hr : tr.check evalQ m b with
      | none => simp [hl, hr] at hchk
      | some p₂ =>
        rcases p₂ with ⟨f₂, l₂, d₂⟩
        simp only [hl, hr] at hchk
        cases hs : hpStep l₁ f₂ with
        | none => simp [hs] at hchk
        | some step =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at hchk
          obtain ⟨rfl, rfl, rfl⟩ := hchk
          obtain ⟨hstep_abs, hstep_mod⟩ := hpStep_spec hs
          have hsubL : Icc (a : ℝ) (m : ℝ) ⊆ Icc (a : ℝ) (b : ℝ) := Icc_subset_Icc_right hmbR
          have hsubR : Icc (m : ℝ) (b : ℝ) ⊆ Icc (a : ℝ) (b : ℝ) := Icc_subset_Icc_left hamR
          obtain ⟨hm1, hne1, hfa, hlm, θ₁, hθ₁c, hθ₁e, hθ₁a, hθ₁m⟩ :=
            WindTree.check_sound heval tl a m ham f₁ l₁ d₁ hl (hcont.mono hsubL) k hk
          have hk2 : mod4 (k + d₁ + step) = f₂ := hstep_mod (k + d₁) hm1
          obtain ⟨hm2, hne2, hfm, hlb, θ₂, hθ₂c, hθ₂e, hθ₂m, hθ₂b⟩ :=
            WindTree.check_sound heval tr m b hmb f₂ l₂ d₂ hr (hcont.mono hsubR) (k + d₁ + step) hk2
          have hglue : θ₁ m = θ₂ m := by
            rw [hθ₁m, hθ₂m]
            exact hpAngle_eq_of_step (hm1 ▸ hlm) (hk2 ▸ hfm)
              (by simpa [add_sub_cancel_left] using hstep_abs)
          let θ : ℝ → ℝ := fun s => if s ≤ (m : ℝ) then θ₁ s else θ₂ s
          have hθ_eq_L : ∀ s ∈ Icc (a : ℝ) (m : ℝ), θ s = θ₁ s := fun s hs => by
            simp only [θ, hs.2, ↓reduceIte]
          have hθ_eq_R : ∀ s ∈ Icc (m : ℝ) (b : ℝ), θ s = θ₂ s := fun s hs => by
            by_cases hsm : s ≤ (m : ℝ)
            · have hseq : s = (m : ℝ) := le_antisymm hsm hs.1
              simp only [θ, hsm, ↓reduceIte]
              rw [hseq, hglue]
            · simp only [θ, hsm, ↓reduceIte]
          have hθ_cont : ContinuousOn θ (Icc (a : ℝ) (b : ℝ)) := by
            have hU : Icc (a : ℝ) (b : ℝ) = Icc (a : ℝ) (m : ℝ) ∪ Icc (m : ℝ) (b : ℝ) :=
              (Icc_union_Icc_eq_Icc hamR hmbR).symm
            rw [hU]
            exact (hθ₁c.congr fun s hs => hθ_eq_L s hs).union_of_isClosed
              (hθ₂c.congr fun s hs => hθ_eq_R s hs) isClosed_Icc isClosed_Icc
          have hkd : k + (d₁ + step + d₂) = k + d₁ + step + d₂ := by ring
          refine ⟨hkd ▸ hm2, ?_, hfa, hlb, θ, hθ_cont, ?_, ?_, ?_⟩
          · intro s hs
            rcases le_or_gt s (m : ℝ) with hsm | hms
            · exact hne1 s ⟨hs.1, hsm⟩
            · exact hne2 s ⟨hms.le, hs.2⟩
          · intro s hs
            rcases le_or_gt s (m : ℝ) with hsm | hms
            · rw [hθ_eq_L s ⟨hs.1, hsm⟩]; exact hθ₁e s ⟨hs.1, hsm⟩
            · rw [hθ_eq_R s ⟨hms.le, hs.2⟩]; exact hθ₂e s ⟨hms.le, hs.2⟩
          · rw [hθ_eq_L a ⟨le_rfl, hamR⟩, hθ₁a]
          · rw [hθ_eq_R b ⟨hmbR, le_rfl⟩, hθ₂b, hkd]

/-- Soundness of `WindTree.checkLoop`: certifies `HasWind g w`. -/
theorem WindTree.checkLoop_sound {g : ℝ → ℂ} {evalQ : ℚ → ℚ → KCBox} {t : WindTree} {w : ℤ}
    (hcont : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1)
    (heval : ∀ a b : ℚ, a ≤ b → (evalQ a b).WF ∧
      ∀ s ∈ Icc (a : ℝ) (b : ℝ), g s ∈ (evalQ a b).toCBox)
    (hchk : t.checkLoop evalQ w = true) : HasWind g w := by
  unfold WindTree.checkLoop at hchk
  cases hc : t.check evalQ 0 1 with
  | none => simp [hc] at hchk
  | some p =>
    rcases p with ⟨f, l, d⟩
    simp only [hc] at hchk
    cases hs : hpStep l f with
    | none => simp [hs] at hchk
    | some closeStep =>
      simp only [hs, decide_eq_true_eq] at hchk
      obtain ⟨hstep_abs, hstep_mod⟩ := hpStep_spec hs
      have hk0 : mod4 (f.val : ℤ) = f := by
        apply Fin.ext; simp only [mod4]; omega
      obtain ⟨hml, hne, hf0, hl1, θ, hθc, hθe, hθ0, hθ1⟩ :=
        WindTree.check_sound heval t 0 1 (by norm_num) f l d hc
          (by simpa using hcont) (f.val : ℤ) hk0
      have hclose_mod : mod4 ((f.val : ℤ) + d + closeStep) = f := hstep_mod _ hml
      have hθ1_eq : θ 1 = hpAngle ((f.val : ℤ) + d + closeStep) (g 1) := by
        have h1 : θ 1 = hpAngle ((f.val : ℤ) + d) (g 1) := by simpa using hθ1
        have hl1' : inHP (mod4 ((f.val : ℤ) + d)) (g 1) := by rw [hml]; simpa using hl1
        have hf0' : inHP (mod4 ((f.val : ℤ) + d + closeStep)) (g 1) := by
          rw [hclose_mod, ← h01]; simpa using hf0
        rw [h1]
        exact hpAngle_eq_of_step hl1' hf0' (by simpa [add_sub_cancel_left] using hstep_abs)
      have hdiff : θ 1 - θ 0 = 2 * Real.pi * w := by
        have h0 : θ 0 = hpAngle (f.val : ℤ) (g 0) := by simpa using hθ0
        rw [hθ1_eq, ← h01, h0, show (f.val : ℤ) + d + closeStep = (f.val : ℤ) + 4 * w by omega,
          hpAngle_add_four_mul]
        ring
      exact ⟨hcont, h01, by simpa using hne, θ, by simpa using hθc, by simpa using hθe, hdiff⟩

/-! ### Part 3: Rational circle contour and rectangle contour -/

/-- Stereographic unit-circle map on `t ∈ [-1, 1]`: goes from `-I` (at `t = -1`)
through `1` (at `t = 0`) to `+I` (at `t = 1`). -/
noncomputable def stereoArc (t : ℝ) : ℂ :=
  ((1 - t ^ 2) / (1 + t ^ 2) : ℝ) + ((2 * t) / (1 + t ^ 2) : ℝ) * Complex.I

private theorem stereoArc_norm (t : ℝ) : ‖stereoArc t‖ = 1 := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [stereoArc, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, mul_one, zero_add]
  have h1 : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
    field_simp [hd.ne']; ring
  rw [h1, Real.sqrt_one]

/-- Rational counterclockwise circle loop `C(c, R)` on `[0, 1]` (zero trig functions):
`[0, 1/2]` traces the right semicircle `-iR → R → +iR`;
`[1/2, 1]` traces the left semicircle `+iR → -R → -iR`. -/
noncomputable def circleLoop (c : ℂ) (R : ℝ) (s : ℝ) : ℂ :=
  c + (R : ℂ) * (if s ≤ (1 / 2 : ℝ) then stereoArc (4 * s - 1) else -stereoArc (4 * s - 3))

theorem circleLoop_zero_eq_one (c : ℂ) (R : ℝ) : circleLoop c R 0 = circleLoop c R 1 := by
  simp only [circleLoop, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
    show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, stereoArc]
  congr 1; congr 1
  apply Complex.ext <;> norm_num

theorem circleLoop_continuousOn (c : ℂ) (R : ℝ) : ContinuousOn (circleLoop c R) (Icc 0 1) := by
  have hstereo : Continuous stereoArc := by
    unfold stereoArc
    have hden : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
    fun_prop (disch := assumption)
  have hglue : stereoArc (4 * (1 / 2 : ℝ) - 1) = -stereoArc (4 * (1 / 2 : ℝ) - 3) := by
    simp only [stereoArc]; apply Complex.ext <;> norm_num
  have hhalf : ContinuousOn (fun s : ℝ =>
      if s ≤ (1 / 2 : ℝ) then stereoArc (4 * s - 1) else -stereoArc (4 * s - 3)) (Icc 0 1) := by
    rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hstereo.comp (by fun_prop : Continuous fun s : ℝ => 4 * s - 1)).continuousOn.congr
        fun s hs => by simp only [hs.2, ↓reduceIte]; rfl
    · exact (hstereo.comp (by fun_prop : Continuous fun s : ℝ => 4 * s - 3)).neg.continuousOn.congr
        fun s hs => by
          by_cases hsm : s ≤ (1 / 2 : ℝ)
          · have hseq : s = 1 / 2 := le_antisymm hsm hs.1
            simp only [hsm, ↓reduceIte]; rw [hseq, hglue]; rfl
          · simp only [hsm, ↓reduceIte]; rfl
  exact continuousOn_const.add (continuousOn_const.mul hhalf)

theorem norm_circleLoop_sub (c : ℂ) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    ‖circleLoop c R s - c‖ = R := by
  simp only [circleLoop, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  split_ifs
  · rw [stereoArc_norm, mul_one]
  · rw [norm_neg, stereoArc_norm, mul_one]

/-- The unit circle loop `circleLoop 0 1` has winding number `+1`. -/
theorem hasWind_circleLoop_unit : HasWind (circleLoop 0 1) 1 := by
  let θ : ℝ → ℝ := fun s =>
    if s ≤ (1 / 2 : ℝ) then 2 * Real.arctan (4 * s - 1)
    else Real.pi + 2 * Real.arctan (4 * s - 3)
  have htrig : ∀ t : ℝ, stereoArc t = Complex.exp ((2 * Real.arctan t : ℝ) * Complex.I) := by
    intro t
    rw [Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, stereoArc]
    have hcos : Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
      rw [Real.cos_two_mul, Real.cos_sq_arctan]
      have hd : 0 < 1 + t ^ 2 := by positivity
      field_simp [hd.ne']; ring
    have hsin : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
      rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hd : 0 < 1 + t ^ 2 := by positivity
      have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hd.le
      field_simp [Real.sqrt_ne_zero'.2 hd]
      rw [hsq]
    rw [hcos, hsin]
  have hglue : 2 * Real.arctan (4 * (1 / 2 : ℝ) - 1) =
      Real.pi + 2 * Real.arctan (4 * (1 / 2 : ℝ) - 3) := by
    norm_num [Real.arctan_one, Real.arctan_neg]; ring
  have hθ_cont : ContinuousOn θ (Icc 0 1) := by
    rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (by fun_prop : Continuous fun s : ℝ => 2 * Real.arctan (4 * s - 1)).continuousOn.congr
        fun s hs => by simp only [θ, hs.2, ↓reduceIte]
    · exact (by fun_prop : Continuous fun s : ℝ => Real.pi + 2 * Real.arctan (4 * s - 3)).continuousOn.congr
        fun s hs => by
          by_cases hsm : s ≤ (1 / 2 : ℝ)
          · have hseq : s = 1 / 2 := le_antisymm hsm hs.1
            simp only [θ, hsm, ↓reduceIte]; rw [hseq, hglue]
          · simp only [θ, hsm, ↓reduceIte]
  refine ⟨circleLoop_continuousOn 0 1, circleLoop_zero_eq_one 0 1,
    fun s _ => by
      have h := norm_circleLoop_sub 0 zero_lt_one s
      simp only [sub_zero] at h
      intro h0; simp [h0] at h,
    θ, hθ_cont, ?_, ?_⟩
  · intro s _
    have hn : ‖circleLoop 0 1 s‖ = 1 := by
      have h := norm_circleLoop_sub 0 zero_lt_one s; simpa using h
    rw [hn, Complex.ofReal_one, one_mul]
    simp only [circleLoop, zero_add, Complex.ofReal_one, one_mul, θ]
    split_ifs
    · exact htrig (4 * s - 1)
    · rw [htrig (4 * s - 3), Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I, neg_one_mul]
  · simp only [θ, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
      show ¬((1 : ℝ) ≤ 1 / 2) by norm_num]
    norm_num [Real.arctan_one, Real.arctan_neg]; ring

theorem hasWind_circleLoop_sub_of_lt {c r : ℂ} {R : ℝ} (hR : 0 < R) (hr : ‖r - c‖ < R) :
    HasWind (fun s => circleLoop c R s - r) 1 := by
  have h1 : HasWind (fun s => (R : ℂ) * circleLoop 0 1 s) 1 := by
    have h := (HasWind.const (by exact_mod_cast hR.ne' : (R : ℂ) ≠ 0)).mul hasWind_circleLoop_unit
    simpa using h
  have h1' : HasWind (fun s => circleLoop c R s - c) 1 :=
    h1.congr fun s _ => by simp [circleLoop]
  refine h1'.rouche ((circleLoop_continuousOn c R).sub continuousOn_const)
    (by simp [circleLoop_zero_eq_one]) ?_
  intro s _
  have hsub : (circleLoop c R s - r) - (circleLoop c R s - c) = -(r - c) := by ring
  rw [hsub, norm_neg, norm_circleLoop_sub c hR s]
  exact hr

theorem hasWind_circleLoop_sub_of_gt {c r : ℂ} {R : ℝ} (hR : 0 < R) (hr : R < ‖r - c‖) :
    HasWind (fun s => circleLoop c R s - r) 0 := by
  have hne : c - r ≠ 0 := by
    intro h0; have : r - c = 0 := by linear_combination -h0
    rw [this, norm_zero] at hr; linarith
  refine (HasWind.const hne).rouche ((circleLoop_continuousOn c R).sub continuousOn_const)
    (by simp [circleLoop_zero_eq_one]) ?_
  intro s _
  have hsub : (circleLoop c R s - r) - (c - r) = circleLoop c R s - c := by ring
  rw [hsub, norm_circleLoop_sub c hR s, norm_sub_rev]
  exact hr

/-- Counterclockwise boundary loop of the rectangle `[x₀, x₁] × [y₀, y₁]` on `[0, 1]`:
`[0, 1/4]` bottom, `[1/4, 1/2]` right, `[1/2, 3/4]` top, `[3/4, 1]` left. -/
noncomputable def rectLoop (x₀ x₁ y₀ y₁ : ℝ) (s : ℝ) : ℂ :=
  if s ≤ (1 / 4 : ℝ) then
    ((x₀ + 4 * s * (x₁ - x₀) : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
  else if s ≤ (1 / 2 : ℝ) then
    (x₁ : ℂ) + ((y₀ + (4 * s - 1) * (y₁ - y₀) : ℝ) : ℂ) * Complex.I
  else if s ≤ (3 / 4 : ℝ) then
    ((x₁ - (4 * s - 2) * (x₁ - x₀) : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I
  else
    (x₀ : ℂ) + ((y₁ - (4 * s - 3) * (y₁ - y₀) : ℝ) : ℂ) * Complex.I

theorem rectLoop_zero_eq_one (x₀ x₁ y₀ y₁ : ℝ) :
    rectLoop x₀ x₁ y₀ y₁ 0 = rectLoop x₀ x₁ y₀ y₁ 1 := by
  simp only [rectLoop, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte,
    show ¬((1 : ℝ) ≤ 1 / 4) by norm_num, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num,
    show ¬((1 : ℝ) ≤ 3 / 4) by norm_num]
  apply Complex.ext <;> simp
  ring

theorem rectLoop_continuousOn (x₀ x₁ y₀ y₁ : ℝ) :
    ContinuousOn (rectLoop x₀ x₁ y₀ y₁) (Icc 0 1) := by
  have h1 : Icc (0 : ℝ) 1 = (Icc 0 (1 / 4) ∪ Icc (1 / 4) (1 / 2)) ∪
      (Icc (1 / 2) (3 / 4) ∪ Icc (3 / 4) 1) := by
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [h1]
  refine ContinuousOn.union_of_isClosed
    (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc)
    (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc)
    (isClosed_Icc.union isClosed_Icc) (isClosed_Icc.union isClosed_Icc)
  · exact (by fun_prop : Continuous fun s : ℝ =>
        ((x₀ + 4 * s * (x₁ - x₀) : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I).continuousOn.congr
      fun s hs => by simp only [rectLoop, hs.2, ↓reduceIte]
  · exact (by fun_prop : Continuous fun s : ℝ =>
        (x₁ : ℂ) + ((y₀ + (4 * s - 1) * (y₁ - y₀) : ℝ) : ℂ) * Complex.I).continuousOn.congr
      fun s hs => by
        simp only [rectLoop]
        by_cases h14 : s ≤ (1 / 4 : ℝ)
        · have hseq : s = 1 / 4 := le_antisymm h14 hs.1
          simp only [h14, ↓reduceIte]; rw [hseq]; apply Complex.ext <;> simp
        · simp only [h14, hs.2, ↓reduceIte]
  · exact (by fun_prop : Continuous fun s : ℝ =>
        ((x₁ - (4 * s - 2) * (x₁ - x₀) : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I).continuousOn.congr
      fun s hs => by
        simp only [rectLoop]
        have h14 : ¬(s ≤ (1 / 4 : ℝ)) := by linarith [hs.1]
        by_cases h12 : s ≤ (1 / 2 : ℝ)
        · have hseq : s = 1 / 2 := le_antisymm h12 hs.1
          simp only [h14, h12, ↓reduceIte]; rw [hseq]; apply Complex.ext <;> simp <;> ring
        · simp only [h14, h12, hs.2, ↓reduceIte]
  · exact (by fun_prop : Continuous fun s : ℝ =>
        (x₀ : ℂ) + ((y₁ - (4 * s - 3) * (y₁ - y₀) : ℝ) : ℂ) * Complex.I).continuousOn.congr
      fun s hs => by
        simp only [rectLoop]
        have h14 : ¬(s ≤ (1 / 4 : ℝ)) := by linarith [hs.1]
        have h12 : ¬(s ≤ (1 / 2 : ℝ)) := by linarith [hs.1]
        by_cases h34 : s ≤ (3 / 4 : ℝ)
        · have hseq : s = 3 / 4 := le_antisymm h34 hs.1
          simp only [h14, h12, h34, ↓reduceIte]; rw [hseq]; apply Complex.ext <;> simp <;> ring
        · simp only [h14, h12, h34, ↓reduceIte]

private theorem rectLoop_re_mem {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    x₀ ≤ (rectLoop x₀ x₁ y₀ y₁ s).re ∧ (rectLoop x₀ x₁ y₀ y₁ s).re ≤ x₁ := by
  simp only [rectLoop]
  split_ifs with h1 h2 h3
  · simp; constructor <;> nlinarith [hs.1]
  · simp [hx]
  · simp; constructor <;> nlinarith [hs.2]
  · simp [hx]

private theorem rectLoop_im_mem {x₀ x₁ y₀ y₁ : ℝ} (hy : y₀ ≤ y₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    y₀ ≤ (rectLoop x₀ x₁ y₀ y₁ s).im ∧ (rectLoop x₀ x₁ y₀ y₁ s).im ≤ y₁ := by
  simp only [rectLoop]
  split_ifs with h1 h2 h3
  · simp [hy]
  · simp; constructor <;> nlinarith [hs.1]
  · simp [hy]
  · simp; constructor <;> nlinarith [hs.2]

/-- If `r` lies in the open rectangle `(x₀, x₁) × (y₀, y₁)`, `rectLoop - r` has winding number `1`. -/
theorem hasWind_rectLoop_sub_of_mem {x₀ x₁ y₀ y₁ : ℝ} {r : ℂ}
    (hx0 : x₀ < r.re) (hx1 : r.re < x₁) (hy0 : y₀ < r.im) (hy1 : r.im < y₁) :
    HasWind (fun s => rectLoop x₀ x₁ y₀ y₁ s - r) 1 := by
  let g : ℝ → ℂ := fun s => rectLoop x₀ x₁ y₀ y₁ s - r
  have hg_cont : ContinuousOn g (Icc 0 1) := (rectLoop_continuousOn x₀ x₁ y₀ y₁).sub continuousOn_const
  have hg01 : g 0 = g 1 := by simp [g, rectLoop_zero_eq_one]
  have hm3 : mod4 3 = 3 := by decide
  have hm4 : mod4 4 = 0 := by decide
  have hm5 : mod4 5 = 1 := by decide
  have hm6 : mod4 6 = 2 := by decide
  have hHP0 : ∀ s ∈ Icc (0 : ℝ) (1 / 4), inHP (mod4 3) (g s) := fun s hs => by
    rw [hm3]; dsimp only [g, rectLoop, inHP]; simp only [hs.2, ↓reduceIte]; simp; linarith
  have hHP1 : ∀ s ∈ Icc (1 / 4 : ℝ) (1 / 2), inHP (mod4 4) (g s) := fun s hs => by
    rw [hm4]; dsimp only [g, rectLoop, inHP]
    by_cases h14 : s ≤ (1 / 4 : ℝ)
    · have hseq : s = 1 / 4 := le_antisymm h14 hs.1
      simp only [h14, ↓reduceIte]; rw [hseq]; simp; linarith
    · simp only [h14, hs.2, ↓reduceIte]; simp; linarith
  have hHP2 : ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 4), inHP (mod4 5) (g s) := fun s hs => by
    rw [hm5]; dsimp only [g, rectLoop, inHP]
    have h14 : ¬(s ≤ (1 / 4 : ℝ)) := by linarith [hs.1]
    by_cases h12 : s ≤ (1 / 2 : ℝ)
    · have hseq : s = 1 / 2 := le_antisymm h12 hs.1
      simp only [h14, h12, ↓reduceIte]; rw [hseq]; simp; linarith
    · simp only [h14, h12, hs.2, ↓reduceIte]; simp; linarith
  have hHP3 : ∀ s ∈ Icc (3 / 4 : ℝ) 1, inHP (mod4 6) (g s) := fun s hs => by
    rw [hm6]; dsimp only [g, rectLoop, inHP]
    have h14 : ¬(s ≤ (1 / 4 : ℝ)) := by linarith [hs.1]
    have h12 : ¬(s ≤ (1 / 2 : ℝ)) := by linarith [hs.1]
    by_cases h34 : s ≤ (3 / 4 : ℝ)
    · have hseq : s = 3 / 4 := le_antisymm h34 hs.1
      simp only [h14, h12, h34, ↓reduceIte]; rw [hseq]; simp; linarith
    · simp only [h14, h12, h34, ↓reduceIte]; simp; linarith
  have hg14 : hpAngle 3 (g (1 / 4)) = hpAngle 4 (g (1 / 4)) :=
    hpAngle_eq_of_step (hHP0 _ ⟨by norm_num, le_rfl⟩) (hHP1 _ ⟨le_rfl, by norm_num⟩) (by norm_num)
  have hg12 : hpAngle 4 (g (1 / 2)) = hpAngle 5 (g (1 / 2)) :=
    hpAngle_eq_of_step (hHP1 _ ⟨by norm_num, le_rfl⟩) (hHP2 _ ⟨le_rfl, by norm_num⟩) (by norm_num)
  have hg34 : hpAngle 5 (g (3 / 4)) = hpAngle 6 (g (3 / 4)) :=
    hpAngle_eq_of_step (hHP2 _ ⟨by norm_num, le_rfl⟩) (hHP3 _ ⟨le_rfl, by norm_num⟩) (by norm_num)
  let θ : ℝ → ℝ := fun s =>
    if s ≤ (1 / 4 : ℝ) then hpAngle 3 (g s)
    else if s ≤ (1 / 2 : ℝ) then hpAngle 4 (g s)
    else if s ≤ (3 / 4 : ℝ) then hpAngle 5 (g s)
    else hpAngle 6 (g s)
  have hθ_cont : ContinuousOn θ (Icc 0 1) := by
    have hU : Icc (0 : ℝ) 1 = (Icc 0 (1 / 4) ∪ Icc (1 / 4) (1 / 2)) ∪
        (Icc (1 / 2) (3 / 4) ∪ Icc (3 / 4) 1) := by
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
          Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
          Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hU]
    refine ContinuousOn.union_of_isClosed
      (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc)
      (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc)
      (isClosed_Icc.union isClosed_Icc) (isClosed_Icc.union isClosed_Icc)
    · exact ContinuousOn.congr
        (show ContinuousOn (fun s => hpAngle 3 (g s)) (Icc 0 (1 / 4)) from
          fun s hs => (hpAngle_continuousAt (hHP0 s hs)).comp_continuousWithinAt
            (hg_cont.mono (Icc_subset_Icc_right (by norm_num)) s hs))
        fun s hs => by dsimp only [θ]; simp only [↓reduceIte, hs.2]
    · exact ContinuousOn.congr
        (show ContinuousOn (fun s => hpAngle 4 (g s)) (Icc (1 / 4) (1 / 2)) from
          fun s hs => (hpAngle_continuousAt (hHP1 s hs)).comp_continuousWithinAt
            (hg_cont.mono (Icc_subset_Icc (by norm_num) (by norm_num)) s hs))
        fun s hs => by
          dsimp only [θ]
          by_cases h14 : s ≤ (1 / 4 : ℝ)
          · have hseq : s = 1 / 4 := le_antisymm h14 hs.1
            simp only [h14, ↓reduceIte]; rw [hseq, hg14]
          · simp only [h14, hs.2, ↓reduceIte]
    · exact ContinuousOn.congr
        (show ContinuousOn (fun s => hpAngle 5 (g s)) (Icc (1 / 2) (3 / 4)) from
          fun s hs => (hpAngle_continuousAt (hHP2 s hs)).comp_continuousWithinAt
            (hg_cont.mono (Icc_subset_Icc (by norm_num) (by norm_num)) s hs))
        fun s hs => by
          dsimp only [θ]
          have h14 : ¬(s ≤ (1 / 4 : ℝ)) := by linarith [hs.1]
          by_cases h12 : s ≤ (1 / 2 : ℝ)
          · have hseq : s = 1 / 2 := le_antisymm h12 hs.1
            simp only [h14, h12, ↓reduceIte]; rw [hseq, hg12]
          · simp only [h14, h12, hs.2, ↓reduceIte]
    · exact ContinuousOn.congr
        (show ContinuousOn (fun s => hpAngle 6 (g s)) (Icc (3 / 4) 1) from
          fun s hs => (hpAngle_continuousAt (hHP3 s hs)).comp_continuousWithinAt
            (hg_cont.mono (Icc_subset_Icc_left (by norm_num)) s hs))
        fun s hs => by
          dsimp only [θ]
          have h14 : ¬(s ≤ (1 / 4 : ℝ)) := by linarith [hs.1]
          have h12 : ¬(s ≤ (1 / 2 : ℝ)) := by linarith [hs.1]
          by_cases h34 : s ≤ (3 / 4 : ℝ)
          · have hseq : s = 3 / 4 := le_antisymm h34 hs.1
            simp only [h14, h12, h34, ↓reduceIte]; rw [hseq, hg34]
          · simp only [h14, h12, h34, ↓reduceIte]
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0 := by
    intro s hs h0
    by_cases h14 : s ≤ 1 / 4
    · have := rotHP_re_pos (hHP0 s ⟨hs.1, h14⟩); simp [h0] at this
    · by_cases h12 : s ≤ 1 / 2
      · have := rotHP_re_pos (hHP1 s ⟨by linarith, h12⟩); simp [h0] at this
      · by_cases h34 : s ≤ 3 / 4
        · have := rotHP_re_pos (hHP2 s ⟨by linarith, h34⟩); simp [h0] at this
        · have := rotHP_re_pos (hHP3 s ⟨by linarith, hs.2⟩); simp [h0] at this
  refine ⟨hg_cont, hg01, hne, θ, hθ_cont, ?_, ?_⟩
  · intro s hs
    simp only [θ]
    split_ifs with h14 h12 h34
    · exact hpAngle_exp (hHP0 s ⟨hs.1, h14⟩)
    · exact hpAngle_exp (hHP1 s ⟨by linarith, h12⟩)
    · exact hpAngle_exp (hHP2 s ⟨by linarith, h34⟩)
    · exact hpAngle_exp (hHP3 s ⟨by linarith, hs.2⟩)
  · simp only [θ, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte,
      show ¬((1 : ℝ) ≤ 1 / 4) by norm_num, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num,
      show ¬((1 : ℝ) ≤ 3 / 4) by norm_num]
    have h67 : hpAngle 6 (g 1) = hpAngle 7 (g 1) :=
      hpAngle_eq_of_step (hHP3 1 ⟨by norm_num, le_rfl⟩)
        (by rw [← hg01]; exact hHP0 0 ⟨le_rfl, by norm_num⟩) (by norm_num)
    rw [h67, ← hg01, show (7 : ℤ) = 3 + 4 * 1 by norm_num, hpAngle_add_four_mul]
    simp

/-- If `r` lies strictly outside the closed rectangle `[x₀, x₁] × [y₀, y₁]`,
`rectLoop - r` stays in a single open half-plane and has winding number `0`. -/
theorem hasWind_rectLoop_sub_of_out {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) {r : ℂ}
    (hout : r.re < x₀ ∨ x₁ < r.re ∨ r.im < y₀ ∨ y₁ < r.im) :
    HasWind (fun s => rectLoop x₀ x₁ y₀ y₁ s - r) 0 := by
  let g : ℝ → ℂ := fun s => rectLoop x₀ x₁ y₀ y₁ s - r
  have hgc : ContinuousOn g (Icc 0 1) := (rectLoop_continuousOn x₀ x₁ y₀ y₁).sub continuousOn_const
  have hg01 : g 0 = g 1 := by simp [g, rectLoop_zero_eq_one]
  have of_rot : ∀ u : ℂ, u ≠ 0 → (∀ s ∈ Icc (0 : ℝ) 1, 0 < (u * g s).re) → HasWind g 0 := by
    intro u hu hpos
    have h1 := HasWind.of_re_pos (continuousOn_const.mul hgc) (by simp [hg01]) hpos
    have h2 := (HasWind.const (inv_ne_zero hu)).mul h1
    simpa [inv_mul_cancel_left₀ hu] using h2
  rcases hout with h | h | h | h
  · exact of_rot 1 one_ne_zero fun s hs => by
      simp [g]; linarith [(rectLoop_re_mem (y₀ := y₀) (y₁ := y₁) hx hs).1]
  · exact of_rot (-1) (by norm_num) fun s hs => by
      simp [g]; linarith [(rectLoop_re_mem (y₀ := y₀) (y₁ := y₁) hx hs).2]
  · exact of_rot (-Complex.I) (by simp) fun s hs => by
      simp [g]; linarith [(rectLoop_im_mem (x₀ := x₀) (x₁ := x₁) hy hs).1]
  · exact of_rot Complex.I Complex.I_ne_zero fun s hs => by
      simp [g]; linarith [(rectLoop_im_mem (x₀ := x₀) (x₁ := x₁) hy hs).2]

/-! ### Part 4: Polynomial zero counting via Fundamental Theorem of Algebra -/

private theorem hasWind_multiset_prod {γ : ℝ → ℂ} (S : Multiset ℂ) (w : ℂ → ℤ)
    (hw : ∀ r ∈ S, HasWind (fun s => γ s - r) (w r)) :
    HasWind (fun s => (S.map (fun r => γ s - r)).prod) ((S.map w).sum) := by
  induction S using Multiset.induction_on with
  | empty =>
    simpa using HasWind.const one_ne_zero
  | cons a s ih =>
    have ha := hw a (Multiset.mem_cons_self a s)
    have hs := ih (fun r hr => hw r (Multiset.mem_cons_of_mem hr))
    simpa [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] using ha.mul hs

/-- **Certified polynomial zero counting on a disk:**
If `p : Polynomial ℂ` is nonzero and `HasWind (fun s => p.eval (circleLoop c R s)) w`,
then `p` has no roots on the circle `‖z - c‖ = R`, and the number of roots of `p`
(counted with multiplicity) in the open disk `‖z - c‖ < R` equals `w`. -/
theorem poly_roots_in_disk {p : Polynomial ℂ} (hp : p ≠ 0) {c : ℂ} {R : ℝ} (hR : 0 < R)
    {w : ℤ} (hwind : HasWind (fun s => p.eval (circleLoop c R s)) w) :
    (∀ z : ℂ, ‖z - c‖ = R → p.eval z ≠ 0) ∧
    ((p.roots.filter (fun r => ‖r - c‖ < R)).card : ℤ) = w := by
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hfact : ∀ z : ℂ, p.eval z =
      p.leadingCoeff * (p.roots.map (fun r => z - r)).prod := fun z =>
    hsplits.eval_eq_prod_roots z
  have hsurj : ∀ z : ℂ, ‖z - c‖ = R → ∃ s ∈ Icc (0 : ℝ) 1, circleLoop c R s = z := by
    intro z hz
    let u : ℂ := (z - c) / (R : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, hz, Complex.norm_real, Real.norm_of_nonneg hR.le, hR.ne']
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq u
      rw [hu_norm, one_pow, Complex.normSq_apply] at h; linarith
    by_cases hre : 0 ≤ u.re
    · have hden : 0 < 1 + u.re := by linarith
      let t : ℝ := u.im / (1 + u.re)
      have ht_abs : |t| ≤ 1 := by
        rw [abs_le]
        constructor
        · rw [le_div_iff₀ hden]; nlinarith
        · rw [div_le_iff₀ hden]; nlinarith
      rw [abs_le] at ht_abs
      refine ⟨(t + 1) / 4, ⟨by linarith, by linarith⟩, ?_⟩
      have hs : (t + 1) / 4 ≤ (1 / 2 : ℝ) := by linarith
      simp only [circleLoop, hs, ↓reduceIte, show 4 * ((t + 1) / 4) - 1 = t by ring]
      have hst : stereoArc t = u := by
        simp only [stereoArc, t]
        have h1t : 1 + (u.im / (1 + u.re)) ^ 2 = 2 / (1 + u.re) := by
          field_simp [hden.ne']; nlinarith
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero]
          rw [h1t]; field_simp [hden.ne']; nlinarith
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add]
          rw [h1t]; field_simp [hden.ne']; ring
      rw [hst]; simp [u, mul_div_cancel₀ _ (by exact_mod_cast hR.ne' : (R : ℂ) ≠ 0)]
    · push Not at hre
      have hden : 0 < 1 - u.re := by linarith
      let t : ℝ := -u.im / (1 - u.re)
      have ht_abs : |t| ≤ 1 := by
        rw [abs_le]
        constructor
        · rw [le_div_iff₀ hden]; nlinarith
        · rw [div_le_iff₀ hden]; nlinarith
      rw [abs_le] at ht_abs
      refine ⟨(t + 3) / 4, ⟨by linarith, by linarith⟩, ?_⟩
      have hst : -stereoArc t = u := by
        simp only [stereoArc, t]
        have h1t : 1 + (-u.im / (1 - u.re)) ^ 2 = 2 / (1 - u.re) := by
          field_simp [hden.ne']; nlinarith
        apply Complex.ext
        · simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero]
          rw [h1t]; field_simp [hden.ne']; nlinarith
        · simp only [Complex.neg_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add]
          rw [h1t]; field_simp [hden.ne']; ring
      have hnot : ¬((t + 3) / 4 ≤ (1 / 2 : ℝ)) := by
        have ht_gt : -1 < t := by rw [lt_div_iff₀ hden]; nlinarith
        linarith
      simp only [circleLoop, hnot, ↓reduceIte, show 4 * ((t + 3) / 4) - 3 = t by ring, hst]
      simp [u, mul_div_cancel₀ _ (by exact_mod_cast hR.ne' : (R : ℂ) ≠ 0)]
  have hno_bd : ∀ z : ℂ, ‖z - c‖ = R → p.eval z ≠ 0 := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := hsurj z hz
    exact hwind.2.2.1 s hs
  refine ⟨hno_bd, ?_⟩
  let ind : ℂ → ℤ := fun r => if ‖r - c‖ < R then 1 else 0
  have hroots_wind : ∀ r ∈ p.roots, HasWind (fun s => circleLoop c R s - r) (ind r) := by
    intro r hr
    have hr_eval : p.eval r = 0 := (Polynomial.mem_roots hp).1 hr
    have hr_ne : ‖r - c‖ ≠ R := fun heq => hno_bd r heq hr_eval
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · simp only [ind, hlt, ↓reduceIte]; exact hasWind_circleLoop_sub_of_lt hR hlt
    · simp only [ind, not_lt.2 hgt.le, ↓reduceIte]; exact hasWind_circleLoop_sub_of_gt hR hgt
  have hprod := (HasWind.const (Polynomial.leadingCoeff_ne_zero.2 hp)).mul
    (hasWind_multiset_prod p.roots ind hroots_wind)
  rw [zero_add] at hprod
  have hprod' : HasWind (fun s => p.eval (circleLoop c R s)) ((p.roots.map ind).sum) :=
    hprod.congr fun s _ => (hfact (circleLoop c R s)).symm
  have hsum_eq : (p.roots.map ind).sum = ((p.roots.filter (fun r => ‖r - c‖ < R)).card : ℤ) := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
      split_ifs with h
      · rw [Multiset.card_add, Multiset.card_singleton]; simp only [ind, h, ↓reduceIte, ih, Nat.cast_add, Nat.cast_one]
      · simp only [ind, h, ↓reduceIte, ih, zero_add]
  rw [← hsum_eq]
  exact hprod'.unique hwind

/-- **Certified polynomial zero counting on a rectangle:**
If `p : Polynomial ℂ` is nonzero, `x₀ < x₁`, `y₀ < y₁`, and
`HasWind (fun s => p.eval (rectLoop x₀ x₁ y₀ y₁ s)) w`, then `p` has no roots on the
boundary of `[x₀, x₁] × [y₀, y₁]`, and the number of roots of `p` (counted with multiplicity)
in the open rectangle `(x₀, x₁) × (y₀, y₁)` equals `w`. -/
theorem poly_roots_in_rect {p : Polynomial ℂ} (hp : p ≠ 0)
    {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    {w : ℤ} (hwind : HasWind (fun s => p.eval (rectLoop x₀ x₁ y₀ y₁ s)) w) :
    ((p.roots.filter (fun r => x₀ < r.re ∧ r.re < x₁ ∧ y₀ < r.im ∧ r.im < y₁)).card : ℤ) = w := by
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hfact : ∀ z : ℂ, p.eval z =
      p.leadingCoeff * (p.roots.map (fun r => z - r)).prod := fun z =>
    hsplits.eval_eq_prod_roots z
  have hbd_ne : ∀ r : ℂ, x₀ ≤ r.re → r.re ≤ x₁ → y₀ ≤ r.im → r.im ≤ y₁ →
      (r.re = x₀ ∨ r.re = x₁ ∨ r.im = y₀ ∨ r.im = y₁) → p.eval r ≠ 0 := by
    intro r hr1 hr2 hi1 hi2 hbd
    have hex : ∃ s ∈ Icc (0 : ℝ) 1, rectLoop x₀ x₁ y₀ y₁ s = r := by
      rcases hbd with h | h | h | h
      · refine ⟨(3 + (y₁ - r.im) / (y₁ - y₀)) / 4, ?_, ?_⟩
        · have h0 : 0 ≤ (y₁ - r.im) / (y₁ - y₀) := div_nonneg (by linarith) (by linarith)
          have h1 : (y₁ - r.im) / (y₁ - y₀) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          exact ⟨by linarith, by linarith⟩
        · by_cases htop : r.im = y₁
          · simp only [htop, sub_self, zero_div, add_zero, rectLoop,
              show ¬((3 / 4 : ℝ) ≤ 1 / 4) by norm_num, show ¬((3 / 4 : ℝ) ≤ 1 / 2) by norm_num,
              show (3 / 4 : ℝ) ≤ 3 / 4 by norm_num, ↓reduceIte]
            apply Complex.ext
            · simp [h]; ring
            · simp [htop]
          · have hlt : r.im < y₁ := lt_of_le_of_ne hi2 htop
            have hpos : 0 < (y₁ - r.im) / (y₁ - y₀) := div_pos (by linarith) (by linarith)
            unfold rectLoop
            simp only [show ¬((3 + (y₁ - r.im) / (y₁ - y₀)) / 4 ≤ 1 / 4) by linarith,
              show ¬((3 + (y₁ - r.im) / (y₁ - y₀)) / 4 ≤ 1 / 2) by linarith,
              show ¬((3 + (y₁ - r.im) / (y₁ - y₀)) / 4 ≤ 3 / 4) by linarith, ↓reduceIte]
            apply Complex.ext
            · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, h]
            · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
                Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add]
              field_simp [(by linarith : y₁ - y₀ ≠ 0)]; ring
      · refine ⟨(1 + (r.im - y₀) / (y₁ - y₀)) / 4, ?_, ?_⟩
        · have h0 : 0 ≤ (r.im - y₀) / (y₁ - y₀) := div_nonneg (by linarith) (by linarith)
          have h1 : (r.im - y₀) / (y₁ - y₀) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          exact ⟨by linarith, by linarith⟩
        · by_cases hbot : r.im = y₀
          · simp only [hbot, sub_self, zero_div, add_zero, rectLoop,
              show (1 / 4 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]
            apply Complex.ext
            · simp [h]
            · simp [hbot]
          · have hgt : y₀ < r.im := lt_of_le_of_ne hi1 (Ne.symm hbot)
            have hpos : 0 < (r.im - y₀) / (y₁ - y₀) := div_pos (by linarith) (by linarith)
            have h1 : (r.im - y₀) / (y₁ - y₀) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
            unfold rectLoop
            simp only [show ¬((1 + (r.im - y₀) / (y₁ - y₀)) / 4 ≤ 1 / 4) by linarith,
              show (1 + (r.im - y₀) / (y₁ - y₀)) / 4 ≤ 1 / 2 by linarith, ↓reduceIte]
            apply Complex.ext
            · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, h]
            · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
                Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add]
              field_simp [(by linarith : y₁ - y₀ ≠ 0)]; ring
      · refine ⟨((r.re - x₀) / (x₁ - x₀)) / 4, ?_, ?_⟩
        · have h0 : 0 ≤ (r.re - x₀) / (x₁ - x₀) := div_nonneg (by linarith) (by linarith)
          have h1 : (r.re - x₀) / (x₁ - x₀) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          exact ⟨by linarith, by linarith⟩
        · have h1 : (r.re - x₀) / (x₁ - x₀) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          unfold rectLoop
          simp only [show ((r.re - x₀) / (x₁ - x₀)) / 4 ≤ 1 / 4 by linarith, ↓reduceIte]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
            field_simp [(by linarith : x₁ - x₀ ≠ 0)]; ring
          · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
              Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, h]
      · refine ⟨(2 + (x₁ - r.re) / (x₁ - x₀)) / 4, ?_, ?_⟩
        · have h0 : 0 ≤ (x₁ - r.re) / (x₁ - x₀) := div_nonneg (by linarith) (by linarith)
          have h1 : (x₁ - r.re) / (x₁ - x₀) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          exact ⟨by linarith, by linarith⟩
        · by_cases hrt : r.re = x₁
          · simp only [hrt, sub_self, zero_div, add_zero, rectLoop,
              show ¬((2 / 4 : ℝ) ≤ 1 / 4) by norm_num,
              show (2 / 4 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
            apply Complex.ext
            · simp [hrt]
            · simp [h]; ring
          · have hlt : r.re < x₁ := lt_of_le_of_ne hr2 hrt
            have hpos : 0 < (x₁ - r.re) / (x₁ - x₀) := div_pos (by linarith) (by linarith)
            have h1 : (x₁ - r.re) / (x₁ - x₀) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
            unfold rectLoop
            simp only [show ¬((2 + (x₁ - r.re) / (x₁ - x₀)) / 4 ≤ 1 / 4) by linarith,
              show ¬((2 + (x₁ - r.re) / (x₁ - x₀)) / 4 ≤ 1 / 2) by linarith,
              show (2 + (x₁ - r.re) / (x₁ - x₀)) / 4 ≤ 3 / 4 by linarith, ↓reduceIte]
            apply Complex.ext
            · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
              field_simp [(by linarith : x₁ - x₀ ≠ 0)]; ring
            · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
                Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, h]
    obtain ⟨s, hs, rfl⟩ := hex
    exact hwind.2.2.1 s hs
  let ind : ℂ → ℤ := fun r => if x₀ < r.re ∧ r.re < x₁ ∧ y₀ < r.im ∧ r.im < y₁ then 1 else 0
  have hroots_wind : ∀ r ∈ p.roots, HasWind (fun s => rectLoop x₀ x₁ y₀ y₁ s - r) (ind r) := by
    intro r hr
    have hr_eval : p.eval r = 0 := (Polynomial.mem_roots hp).1 hr
    by_cases hin : x₀ < r.re ∧ r.re < x₁ ∧ y₀ < r.im ∧ r.im < y₁
    · simp only [ind, hin]
      exact hasWind_rectLoop_sub_of_mem hin.1 hin.2.1 hin.2.2.1 hin.2.2.2
    · simp only [ind, hin, ↓reduceIte]
      have hout : r.re < x₀ ∨ x₁ < r.re ∨ r.im < y₀ ∨ y₁ < r.im := by
        by_contra hnot
        push Not at hnot
        obtain ⟨h1, h2, h3, h4⟩ := hnot
        have hbd : r.re = x₀ ∨ r.re = x₁ ∨ r.im = y₀ ∨ r.im = y₁ := by
          by_contra hstrict; push Not at hstrict
          exact hin ⟨lt_of_le_of_ne h1 (Ne.symm hstrict.1), lt_of_le_of_ne h2 hstrict.2.1,
            lt_of_le_of_ne h3 (Ne.symm hstrict.2.2.1), lt_of_le_of_ne h4 hstrict.2.2.2⟩
        exact hbd_ne r h1 h2 h3 h4 hbd hr_eval
      exact hasWind_rectLoop_sub_of_out hx.le hy.le hout
  have hprod := (HasWind.const (Polynomial.leadingCoeff_ne_zero.2 hp)).mul
    (hasWind_multiset_prod p.roots ind hroots_wind)
  rw [zero_add] at hprod
  have hprod' : HasWind (fun s => p.eval (rectLoop x₀ x₁ y₀ y₁ s)) ((p.roots.map ind).sum) :=
    hprod.congr fun s _ => (hfact (rectLoop x₀ x₁ y₀ y₁ s)).symm
  have hsum_eq : (p.roots.map ind).sum =
      ((p.roots.filter (fun r => x₀ < r.re ∧ r.re < x₁ ∧ y₀ < r.im ∧ r.im < y₁)).card : ℤ) := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
      split_ifs with h
      · rw [Multiset.card_add, Multiset.card_singleton]; simp only [ind, h, and_self, ↓reduceIte, ih, Nat.cast_add, Nat.cast_one]
      · simp only [ind, h, ↓reduceIte, ih, zero_add]
  rw [← hsum_eq]
  exact hprod'.unique hwind

/-! ### Part 5: Kernel-reducible evaluators for polynomials on circles and rectangles -/

/-- Build a `Polynomial ℂ` from complex-rational coefficients `[(a₀, b₀), (a₁, b₁), ...]`
representing `∑ (aₖ + bₖ * I) * X ^ k` via Horner's form. -/
noncomputable def polyOfCoeffs : List (ℚ × ℚ) → Polynomial ℂ
  | [] => 0
  | (a, b) :: rest => Polynomial.C ((a : ℂ) + (b : ℂ) * Complex.I) + Polynomial.X * polyOfCoeffs rest

/-- Kernel `KCBox` Horner evaluation of `polyOfCoeffs cs`. -/
def evalPolyK : List (ℚ × ℚ) → KCBox → KCBox
  | [], _ => KCBox.zero
  | (a, b) :: rest, z =>
    KCBox.ofReIm (KI.ofRat a) (KI.ofRat b) + z * evalPolyK rest z

theorem evalPolyK_sound (cs : List (ℚ × ℚ)) {B : KCBox} (hB : B.WF) :
    (evalPolyK cs B).WF ∧
    ∀ z : ℂ, z ∈ B.toCBox → (polyOfCoeffs cs).eval z ∈ (evalPolyK cs B).toCBox := by
  induction cs with
  | nil =>
    exact ⟨KCBox.zero_toCBox.2, fun _ _ => by
      simp only [polyOfCoeffs, evalPolyK, Polynomial.eval_zero, KCBox.zero_toCBox.1]
      exact CBox.zero_mem⟩
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨hWrest, hMrest⟩ := ih
    have hC := KCBox.ofReIm_toCBox (ofRat_toI a).2 (ofRat_toI b).2
    have hMul := KCBox.mul_toCBox hB hWrest
    have hAdd := KCBox.add_toCBox hC.2 hMul.2
    refine ⟨hAdd.2, fun z hz => ?_⟩
    simp only [polyOfCoeffs, evalPolyK, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    rw [hAdd.1, hC.1, hMul.1]
    refine CBox.add_mem ?_ (CBox.mul_mem hz (hMrest z hz))
    refine CBox.mem_ofReIm ?_ ?_
    · simp [(ofRat_toI a).1]; exact ratCoe_mem a
    · simp [(ofRat_toI b).1]; exact ratCoe_mem b

/-- Kernel `KCBox` enclosure of `stereoArc t` for `t ∈ T`. -/
def stereoArcK (T : KI) : KCBox :=
  let t2 := KI.square T
  let one := KI.ofRat 1
  let den := KI.add one t2
  let re := KI.div (KI.sub one t2) den
  let im := KI.div (KI.mul (KI.ofRat 2) T) den
  KCBox.ofReIm re im

private theorem stereoArcK_sound {T : KI} (hT : Interval64.KF.WF T) :
    (stereoArcK T).WF ∧ ∀ t : ℝ, t ∈ toI T → stereoArc t ∈ (stereoArcK T).toCBox := by
  have h1 := ofRat_toI 1
  have h2 := ofRat_toI 2
  have ht2_eq := square_toI hT
  have ht2_w := square_wf hT
  have hden_eq := add_toI h1.2 ht2_w
  have hden_w := add_wf h1.2 ht2_w
  have hsub_eq := sub_toI h1.2 ht2_w
  have hsub_w := sub_wf h1.2 ht2_w
  have hre_eq := div_toI hsub_w hden_w
  have hre_w := div_wf hsub_w hden_w
  have hmul_eq := mul_toI h2.2 hT
  have hmul_w := mul_wf h2.2 hT
  have him_eq := div_toI hmul_w hden_w
  have him_w := div_wf hmul_w hden_w
  have hbox := KCBox.ofReIm_toCBox hre_w him_w
  refine ⟨hbox.2, fun t ht => ?_⟩
  dsimp only [stereoArcK]
  rw [hbox.1]
  refine CBox.mem_ofReIm ?_ ?_
  · simp only [stereoArc, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hre_eq, hsub_eq, hden_eq,
      h1.1, ht2_eq]
    have hd_ne : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    exact Iv.mem_div (Iv.sub_mem (by simpa using ratCoe_mem 1) (mem_square ht))
      (Iv.add_mem (by simpa using ratCoe_mem 1) (mem_square ht)) hd_ne
  · simp only [stereoArc, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, him_eq, hmul_eq,
      hden_eq, h1.1, h2.1, ht2_eq]
    have hd_ne : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    exact Iv.mem_div (Iv.mem_mul (by simpa using ratCoe_mem 2) ht)
      (Iv.add_mem (by simpa using ratCoe_mem 1) (mem_square ht)) hd_ne

/-- Kernel `KCBox` enclosure of `circleLoop (cr + ci * I) R` on `[a, b] ⊆ [0, 1]`. -/
def circleSegK (cr ci R : ℚ) (a b : ℚ) : KCBox :=
  let cBox := KCBox.ofReIm (KI.ofRat cr) (KI.ofRat ci)
  let rBox := KCBox.ofReal (KI.ofRat R)
  if b ≤ (1 / 2 : ℚ) then
    cBox + rBox * stereoArcK (KI.ofRatInterval (4 * a - 1) (4 * b - 1))
  else if (1 / 2 : ℚ) ≤ a then
    cBox + rBox * (-(stereoArcK (KI.ofRatInterval (4 * a - 3) (4 * b - 3))))
  else KCBox.whole

theorem circleSegK_sound (cr ci R a b : ℚ) (_hab : a ≤ b) :
    (circleSegK cr ci R a b).WF ∧
    ∀ s ∈ Icc (a : ℝ) (b : ℝ),
      circleLoop ((cr : ℂ) + (ci : ℂ) * Complex.I) (R : ℝ) s ∈ (circleSegK cr ci R a b).toCBox := by
  have hc := KCBox.ofReIm_toCBox (ofRat_toI cr).2 (ofRat_toI ci).2
  have hr := KCBox.ofReal_toCBox (ofRat_toI R).2
  have hc_mem : (cr : ℂ) + (ci : ℂ) * Complex.I ∈ (KCBox.ofReIm (KI.ofRat cr) (KI.ofRat ci)).toCBox := by
    rw [hc.1]; refine CBox.mem_ofReIm ?_ ?_
    · simp [(ofRat_toI cr).1]; exact ratCoe_mem cr
    · simp [(ofRat_toI ci).1]; exact ratCoe_mem ci
  have hr_mem : ((R : ℝ) : ℂ) ∈ (KCBox.ofReal (KI.ofRat R)).toCBox := by
    rw [hr.1]; exact CBox.mem_ofReal (by rw [(ofRat_toI R).1]; exact ratCoe_mem R)
  unfold circleSegK
  dsimp only
  split_ifs with h1 h2
  · have hT := ofRatInterval_toI (4 * a - 1) (4 * b - 1)
    obtain ⟨hSw, hSm⟩ := stereoArcK_sound hT.2
    have hMul := KCBox.mul_toCBox hr.2 hSw
    have hAdd := KCBox.add_toCBox hc.2 hMul.2
    refine ⟨hAdd.2, fun s hs => ?_⟩
    have hbR : (b : ℝ) ≤ (1 / 2 : ℝ) := by
      have : (b : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
      simpa using this
    have hs12 : s ≤ (1 / 2 : ℝ) := hs.2.trans hbR
    simp only [circleLoop, hs12, ↓reduceIte]
    rw [hAdd.1, hMul.1]
    refine CBox.add_mem hc_mem (CBox.mul_mem hr_mem (hSm (4 * s - 1) ?_))
    rw [hT.1]
    refine mem_toSet_ofRatInterval ?_ ?_ <;> push_cast <;> linarith [hs.1, hs.2]
  · have hT := ofRatInterval_toI (4 * a - 3) (4 * b - 3)
    obtain ⟨hSw, hSm⟩ := stereoArcK_sound hT.2
    have hNeg := KCBox.neg_toCBox hSw
    have hMul := KCBox.mul_toCBox hr.2 hNeg.2
    have hAdd := KCBox.add_toCBox hc.2 hMul.2
    refine ⟨hAdd.2, fun s hs => ?_⟩
    have haR : (1 / 2 : ℝ) ≤ (a : ℝ) := by
      have : ((1 / 2 : ℚ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h2
      simpa using this
    have hs_ge : (1 / 2 : ℝ) ≤ s := haR.trans hs.1
    have hstep : (if s ≤ (1 / 2 : ℝ) then stereoArc (4 * s - 1) else -stereoArc (4 * s - 3)) =
        -stereoArc (4 * s - 3) := by
      by_cases hsm : s ≤ (1 / 2 : ℝ)
      · have hseq : s = 1 / 2 := le_antisymm hsm hs_ge
        simp only [hsm, ↓reduceIte]; rw [hseq]; dsimp only [stereoArc]; apply Complex.ext <;> norm_num
      · simp only [hsm, ↓reduceIte]
    simp only [circleLoop, hstep]
    rw [hAdd.1, hMul.1, hNeg.1]
    refine CBox.add_mem hc_mem (CBox.mul_mem hr_mem (CBox.neg_mem (hSm (4 * s - 3) ?_)))
    rw [hT.1]
    refine mem_toSet_ofRatInterval ?_ ?_ <;> push_cast <;> linarith [hs.1, hs.2]
  · exact ⟨KCBox.whole_toCBox.2, fun _ _ => by rw [KCBox.whole_toCBox.1]; exact CBox.mem_whole _⟩

/-- Kernel `KCBox` enclosure of `rectLoop x₀ x₁ y₀ y₁` on `[a, b] ⊆ [0, 1]`. -/
def rectSegK (x₀ x₁ y₀ y₁ a b : ℚ) : KCBox :=
  if b ≤ (1 / 4 : ℚ) then
    KCBox.ofRatRect (x₀ + 4 * a * (x₁ - x₀)) (x₀ + 4 * b * (x₁ - x₀)) y₀ y₀
  else if (1 / 4 : ℚ) ≤ a && b ≤ (1 / 2 : ℚ) then
    KCBox.ofRatRect x₁ x₁ (y₀ + (4 * a - 1) * (y₁ - y₀)) (y₀ + (4 * b - 1) * (y₁ - y₀))
  else if (1 / 2 : ℚ) ≤ a && b ≤ (3 / 4 : ℚ) then
    KCBox.ofRatRect (x₁ - (4 * b - 2) * (x₁ - x₀)) (x₁ - (4 * a - 2) * (x₁ - x₀)) y₁ y₁
  else if (3 / 4 : ℚ) ≤ a then
    KCBox.ofRatRect x₀ x₀ (y₁ - (4 * b - 3) * (y₁ - y₀)) (y₁ - (4 * a - 3) * (y₁ - y₀))
  else KCBox.whole

theorem rectSegK_sound {x₀ x₁ y₀ y₁ : ℚ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (a b : ℚ) (_hab : a ≤ b) :
    (rectSegK x₀ x₁ y₀ y₁ a b).WF ∧
    ∀ s ∈ Icc (a : ℝ) (b : ℝ),
      rectLoop (x₀ : ℝ) (x₁ : ℝ) (y₀ : ℝ) (y₁ : ℝ) s ∈ (rectSegK x₀ x₁ y₀ y₁ a b).toCBox := by
  have hxR : (x₀ : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx
  have hyR : (y₀ : ℝ) ≤ (y₁ : ℝ) := by exact_mod_cast hy
  unfold rectSegK
  split_ifs with h1 h2 h3 h4
  · have hB := KCBox.ofRatRect_toCBox (x₀ + 4 * a * (x₁ - x₀)) (x₀ + 4 * b * (x₁ - x₀)) y₀ y₀
    refine ⟨hB.2, fun s hs => ?_⟩
    rw [hB.1]
    have hbR : (b : ℝ) ≤ (1 / 4 : ℝ) := by
      have : (b : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast h1
      simpa using this
    have hs14 : s ≤ (1 / 4 : ℝ) := hs.2.trans hbR
    simp only [rectLoop, hs14, ↓reduceIte]
    refine CBox.mem_ofRatRect ?_ ?_ ?_ ?_ <;> simp <;> nlinarith [hs.1, hs.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hB := KCBox.ofRatRect_toCBox x₁ x₁ (y₀ + (4 * a - 1) * (y₁ - y₀)) (y₀ + (4 * b - 1) * (y₁ - y₀))
    refine ⟨hB.2, fun s hs => ?_⟩
    rw [hB.1]
    have haR : (1 / 4 : ℝ) ≤ s := le_trans (by
      have : ((1 / 4 : ℚ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h2.1
      simpa using this) hs.1
    have hbR : s ≤ (1 / 2 : ℝ) := hs.2.trans (by
      have : (b : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h2.2
      simpa using this)
    have hval : rectLoop x₀ x₁ y₀ y₁ s =
        (x₁ : ℂ) + ((y₀ + (4 * s - 1) * (y₁ - y₀) : ℝ) : ℂ) * Complex.I := by
      simp only [rectLoop]
      by_cases h14 : s ≤ (1 / 4 : ℝ)
      · have hseq : s = 1 / 4 := le_antisymm h14 haR
        simp only [h14, ↓reduceIte]; rw [hseq]; apply Complex.ext <;> simp
      · simp only [h14, hbR, ↓reduceIte]; push_cast; rfl
    rw [hval]
    refine CBox.mem_ofRatRect ?_ ?_ ?_ ?_ <;> simp <;> nlinarith [hs.1, hs.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    have hB := KCBox.ofRatRect_toCBox (x₁ - (4 * b - 2) * (x₁ - x₀)) (x₁ - (4 * a - 2) * (x₁ - x₀)) y₁ y₁
    refine ⟨hB.2, fun s hs => ?_⟩
    rw [hB.1]
    have haR : (1 / 2 : ℝ) ≤ s := le_trans (by
      have : ((1 / 2 : ℚ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h3.1
      simpa using this) hs.1
    have hbR : s ≤ (3 / 4 : ℝ) := hs.2.trans (by
      have : (b : ℝ) ≤ ((3 / 4 : ℚ) : ℝ) := by exact_mod_cast h3.2
      simpa using this)
    have hval : rectLoop x₀ x₁ y₀ y₁ s =
        ((x₁ - (4 * s - 2) * (x₁ - x₀) : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I := by
      simp only [rectLoop]
      have h14 : ¬(s ≤ (1 / 4 : ℝ)) := by linarith
      by_cases h12 : s ≤ (1 / 2 : ℝ)
      · have hseq : s = 1 / 2 := le_antisymm h12 haR
        simp only [h14, h12, ↓reduceIte]; rw [hseq]; apply Complex.ext <;> simp <;> ring
      · simp only [h14, h12, hbR, ↓reduceIte]; push_cast; rfl
    rw [hval]
    refine CBox.mem_ofRatRect ?_ ?_ ?_ ?_ <;> simp <;> nlinarith [hs.1, hs.2]
  · have hB := KCBox.ofRatRect_toCBox x₀ x₀ (y₁ - (4 * b - 3) * (y₁ - y₀)) (y₁ - (4 * a - 3) * (y₁ - y₀))
    refine ⟨hB.2, fun s hs => ?_⟩
    rw [hB.1]
    have haR : (3 / 4 : ℝ) ≤ s := le_trans (by
      have : ((3 / 4 : ℚ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h4
      simpa using this) hs.1
    have hval : rectLoop x₀ x₁ y₀ y₁ s =
        (x₀ : ℂ) + ((y₁ - (4 * s - 3) * (y₁ - y₀) : ℝ) : ℂ) * Complex.I := by
      simp only [rectLoop]
      have h14 : ¬(s ≤ (1 / 4 : ℝ)) := by linarith
      have h12 : ¬(s ≤ (1 / 2 : ℝ)) := by linarith
      by_cases h34 : s ≤ (3 / 4 : ℝ)
      · have hseq : s = 3 / 4 := le_antisymm h34 haR
        simp only [h14, h12, h34, ↓reduceIte]; rw [hseq]; apply Complex.ext <;> simp <;> ring
      · simp only [h14, h12, h34, ↓reduceIte]; push_cast; rfl
    rw [hval]
    refine CBox.mem_ofRatRect ?_ ?_ ?_ ?_ <;> simp <;> nlinarith [hs.1, hs.2]
  · exact ⟨KCBox.whole_toCBox.2, fun _ _ => by rw [KCBox.whole_toCBox.1]; exact CBox.mem_whole _⟩

/-- Kernel-checked certificate theorem: count roots of `polyOfCoeffs cs` in the open disk
`‖z - (cr + ci*I)‖ < R` with multiplicity. -/
theorem poly_roots_in_disk_of_cert (cs : List (ℚ × ℚ)) (cr ci R : ℚ) (hR : 0 < R)
    (t : WindTree) (N : ℕ)
    (hchk : t.checkLoop (fun a b => evalPolyK cs (circleSegK cr ci R a b)) (N : ℤ) = true) :
    let p := polyOfCoeffs cs
    let c : ℂ := (cr : ℂ) + (ci : ℂ) * Complex.I
    (∀ z : ℂ, ‖z - c‖ = (R : ℝ) → p.eval z ≠ 0) ∧
    (p.roots.filter (fun r => ‖r - c‖ < (R : ℝ))).card = N := by
  intro p c
  have hcont : ContinuousOn (fun s => p.eval (circleLoop c (R : ℝ) s)) (Icc 0 1) :=
    p.continuous.continuousOn.comp (circleLoop_continuousOn c (R : ℝ)) (mapsTo_univ _ _)
  have h01 : p.eval (circleLoop c (R : ℝ) 0) = p.eval (circleLoop c (R : ℝ) 1) := by
    rw [circleLoop_zero_eq_one]
  have heval : ∀ a b : ℚ, a ≤ b →
      (evalPolyK cs (circleSegK cr ci R a b)).WF ∧
      ∀ s ∈ Icc (a : ℝ) (b : ℝ),
        p.eval (circleLoop c (R : ℝ) s) ∈ (evalPolyK cs (circleSegK cr ci R a b)).toCBox := by
    intro a b hab
    obtain ⟨hSw, hSm⟩ := circleSegK_sound cr ci R a b hab
    obtain ⟨hPw, hPm⟩ := evalPolyK_sound cs hSw
    exact ⟨hPw, fun s hs => hPm _ (hSm s hs)⟩
  have hwind : HasWind (fun s => p.eval (circleLoop c (R : ℝ) s)) (N : ℤ) :=
    WindTree.checkLoop_sound hcont h01 heval hchk
  have hp : p ≠ 0 := fun h0 => by
    have := hwind.2.2.1 0 ⟨le_rfl, zero_le_one⟩
    simp [h0] at this
  have hR' : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  obtain ⟨hbd, hcard⟩ := poly_roots_in_disk hp hR' hwind
  exact ⟨hbd, by exact_mod_cast hcard⟩

/-- Kernel-checked certificate theorem: count roots of `polyOfCoeffs cs` in the open rectangle
`(x₀, x₁) × (y₀, y₁)` with multiplicity. -/
theorem poly_roots_in_rect_of_cert (cs : List (ℚ × ℚ)) (x₀ x₁ y₀ y₁ : ℚ)
    (hx : x₀ < x₁) (hy : y₀ < y₁) (t : WindTree) (N : ℕ)
    (hchk : t.checkLoop (fun a b => evalPolyK cs (rectSegK x₀ x₁ y₀ y₁ a b)) (N : ℤ) = true) :
    let p := polyOfCoeffs cs
    (p.roots.filter (fun r => (x₀ : ℝ) < r.re ∧ r.re < (x₁ : ℝ) ∧
      (y₀ : ℝ) < r.im ∧ r.im < (y₁ : ℝ))).card = N := by
  intro p
  have hcont : ContinuousOn (fun s => p.eval (rectLoop x₀ x₁ y₀ y₁ s)) (Icc 0 1) :=
    p.continuous.continuousOn.comp (rectLoop_continuousOn x₀ x₁ y₀ y₁) (mapsTo_univ _ _)
  have h01 : p.eval (rectLoop x₀ x₁ y₀ y₁ 0) = p.eval (rectLoop x₀ x₁ y₀ y₁ 1) := by
    rw [rectLoop_zero_eq_one]
  have heval : ∀ a b : ℚ, a ≤ b →
      (evalPolyK cs (rectSegK x₀ x₁ y₀ y₁ a b)).WF ∧
      ∀ s ∈ Icc (a : ℝ) (b : ℝ),
        p.eval (rectLoop x₀ x₁ y₀ y₁ s) ∈ (evalPolyK cs (rectSegK x₀ x₁ y₀ y₁ a b)).toCBox := by
    intro a b hab
    obtain ⟨hSw, hSm⟩ := rectSegK_sound hx.le hy.le a b hab
    obtain ⟨hPw, hPm⟩ := evalPolyK_sound cs hSw
    exact ⟨hPw, fun s hs => hPm _ (hSm s hs)⟩
  have hwind : HasWind (fun s => p.eval (rectLoop x₀ x₁ y₀ y₁ s)) (N : ℤ) :=
    WindTree.checkLoop_sound hcont h01 heval hchk
  have hp : p ≠ 0 := fun h0 => by
    have := hwind.2.2.1 0 ⟨le_rfl, zero_le_one⟩
    simp [h0] at this
  have hx' : (x₀ : ℝ) < (x₁ : ℝ) := by exact_mod_cast hx
  have hy' : (y₀ : ℝ) < (y₁ : ℝ) := by exact_mod_cast hy
  exact_mod_cast poly_roots_in_rect hp hx' hy' hwind

/-- Untrusted search helper: build a `WindTree` on `[a, b]` by subdividing until each leaf
box lies in one of the four open half-planes. Used by the tactic; only the resulting tree is
checked by the kernel via `decide +kernel`. -/
def buildWindTree (evalQ : ℚ → ℚ → KCBox) (maxDepth : Nat) (a b : ℚ) : Option WindTree :=
  let B := evalQ a b
  let found : Option (Fin 4) :=
    if boxInHP B ⟨0, by decide⟩ then some ⟨0, by decide⟩
    else if boxInHP B ⟨1, by decide⟩ then some ⟨1, by decide⟩
    else if boxInHP B ⟨2, by decide⟩ then some ⟨2, by decide⟩
    else if boxInHP B ⟨3, by decide⟩ then some ⟨3, by decide⟩
    else none
  match found with
  | some hp => some (.leaf hp)
  | none =>
    match maxDepth with
    | 0 => none
    | d + 1 =>
      let m := (a + b) / 2
      match buildWindTree evalQ d a m, buildWindTree evalQ d m b with
      | some l, some r => some (.split l r)
      | _, _ => none

end RealFP.ComplexZeroCount
