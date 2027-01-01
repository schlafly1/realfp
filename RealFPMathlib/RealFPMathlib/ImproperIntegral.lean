/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel-checked lemmas for improper integrals:
* Infinite domains (`Set.Ioi`, `Set.Ici`, `Set.Iio`, `Set.Iic`, `ℝ`) split at a finite
  cutoff `T` with explicit or ready-made tail bounds (exponential, Gaussian, power-law).
* Integrable endpoint singularities (`Real.log x`, `x ^ (-α)` for `α < 1`, `1 / Real.sqrt x`)
  via endpoint cutting at `δ` or square-root desingularization `x = u^2`.

Combine with `integral_bound` on the smooth finite subinterval and `interval` on any
remaining numerical inequality (such as comparing with `Real.sqrt Real.pi / 2 + ε`).
All theorems use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory Filter Topology intervalIntegral

noncomputable section

namespace RealFP.ImproperIntegral

/-! ### Infinite-domain splitting lemmas -/

/-- Split `∫ x in Ioi a, f x` at a finite cutoff `T ≥ a`. -/
theorem integral_Ioi_eq_add {f : ℝ → ℝ} {a T : ℝ} (haT : a ≤ T)
    (h1 : IntegrableOn f (Ioc a T)) (h2 : IntegrableOn f (Ioi T)) :
    (∫ x in Ioi a, f x) = (∫ x in a..T, f x) + ∫ x in Ioi T, f x := by
  have hunion : Ioi a = Ioc a T ∪ Ioi T := (Set.Ioc_union_Ioi_eq_Ioi haT).symm
  have hdisj : Disjoint (Ioc a T) (Ioi T) := Set.Ioc_disjoint_Ioi_same
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi h1 h2,
    intervalIntegral.integral_of_le haT]

/-- Split `∫ x in Ici a, f x` at a finite cutoff `T ≥ a`. -/
theorem integral_Ici_eq_add {f : ℝ → ℝ} {a T : ℝ} (haT : a ≤ T)
    (h1 : IntegrableOn f (Ioc a T)) (h2 : IntegrableOn f (Ioi T)) :
    (∫ x in Ici a, f x) = (∫ x in a..T, f x) + ∫ x in Ioi T, f x := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_eq_add haT h1 h2

/-- Split `∫ x in Iio b, f x` at a finite cutoff `T ≤ b`. -/
theorem integral_Iio_eq_add {f : ℝ → ℝ} {T b : ℝ} (hTb : T ≤ b)
    (h1 : IntegrableOn f (Iio T)) (h2 : IntegrableOn f (Ioc T b)) :
    (∫ x in Iio b, f x) = (∫ x in Iio T, f x) + ∫ x in T..b, f x := by
  have hunion : Iic b = Iio T ∪ Icc T b := by
    ext x; simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
    constructor
    · intro hx
      by_cases h : x < T
      · exact Or.inl h
      · exact Or.inr ⟨le_of_not_gt h, hx⟩
    · rintro (h | ⟨_, h⟩)
      · exact le_trans h.le hTb
      · exact h
  have hdisj : Disjoint (Iio T) (Icc T b) := Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2.1 h1
  have h2' : IntegrableOn f (Icc T b) := (integrableOn_Icc_iff_integrableOn_Ioc).2 h2
  rw [← MeasureTheory.integral_Iic_eq_integral_Iio, hunion,
    MeasureTheory.setIntegral_union hdisj measurableSet_Icc h1 h2',
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hTb]

/-- Split `∫ x in Iic b, f x` at a finite cutoff `T ≤ b`. -/
theorem integral_Iic_eq_add {f : ℝ → ℝ} {T b : ℝ} (hTb : T ≤ b)
    (h1 : IntegrableOn f (Iio T)) (h2 : IntegrableOn f (Ioc T b)) :
    (∫ x in Iic b, f x) = (∫ x in Iio T, f x) + ∫ x in T..b, f x := by
  rw [MeasureTheory.integral_Iic_eq_integral_Iio]
  exact integral_Iio_eq_add hTb h1 h2

/-- Split `∫ x : ℝ, f x` into left tail `(-∞, A)`, finite interval `[A, B]`, and right tail `(B, ∞)`. -/
theorem integral_univ_eq_add {f : ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (hL : IntegrableOn f (Iio A)) (hM : IntegrableOn f (Ioc A B)) (hR : IntegrableOn f (Ioi B)) :
    (∫ x : ℝ, f x) = (∫ x in Iio A, f x) + (∫ x in A..B, f x) + ∫ x in Ioi B, f x := by
  have hunion : (univ : Set ℝ) = Iic B ∪ Ioi B := (Set.Iic_union_Ioi).symm
  have hdisj : Disjoint (Iic B) (Ioi B) := Set.Iic_disjoint_Ioi le_rfl
  have hIic : IntegrableOn f (Iic B) := by
    have hu : Iic B = Iio A ∪ Icc A B := by
      ext x; simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
      constructor
      · intro hx
        by_cases h : x < A
        · exact Or.inl h
        · exact Or.inr ⟨le_of_not_gt h, hx⟩
      · rintro (h | ⟨_, h⟩)
        · exact le_trans h.le hAB
        · exact h
    rw [hu]
    exact hL.union ((integrableOn_Icc_iff_integrableOn_Ioc).2 hM)
  rw [← MeasureTheory.setIntegral_univ, hunion,
    MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hIic hR,
    integral_Iic_eq_add hAB hL hM]

/-- Combine finite-part bounds on `[a, T]` with tail bounds on `(T, ∞)`. -/
theorem integral_Ioi_bounds_of_tail {f : ℝ → ℝ} {a T lo₁ hi₁ lo₂ hi₂ : ℝ} (haT : a ≤ T)
    (h1 : IntegrableOn f (Ioc a T)) (h2 : IntegrableOn f (Ioi T))
    (hfin : lo₁ ≤ (∫ x in a..T, f x) ∧ (∫ x in a..T, f x) ≤ hi₁)
    (htail : lo₂ ≤ (∫ x in Ioi T, f x) ∧ (∫ x in Ioi T, f x) ≤ hi₂) :
    lo₁ + lo₂ ≤ (∫ x in Ioi a, f x) ∧ (∫ x in Ioi a, f x) ≤ hi₁ + hi₂ := by
  rw [integral_Ioi_eq_add haT h1 h2]
  exact ⟨add_le_add hfin.1 htail.1, add_le_add hfin.2 htail.2⟩

theorem integral_Ioi_le_of_tail {f : ℝ → ℝ} {a T hi₁ hi₂ : ℝ} (haT : a ≤ T)
    (h1 : IntegrableOn f (Ioc a T)) (h2 : IntegrableOn f (Ioi T))
    (hfin : (∫ x in a..T, f x) ≤ hi₁) (htail : (∫ x in Ioi T, f x) ≤ hi₂) :
    (∫ x in Ioi a, f x) ≤ hi₁ + hi₂ := by
  rw [integral_Ioi_eq_add haT h1 h2]
  exact add_le_add hfin htail

theorem integral_Ioi_ge_of_tail {f : ℝ → ℝ} {a T lo₁ lo₂ : ℝ} (haT : a ≤ T)
    (h1 : IntegrableOn f (Ioc a T)) (h2 : IntegrableOn f (Ioi T))
    (hfin : lo₁ ≤ ∫ x in a..T, f x) (htail : lo₂ ≤ ∫ x in Ioi T, f x) :
    lo₁ + lo₂ ≤ ∫ x in Ioi a, f x := by
  rw [integral_Ioi_eq_add haT h1 h2]
  exact add_le_add hfin htail

/-! ### Ready-to-use infinite tail bounds -/

/-- Exact exponential tail: `∫ x in Ioi T, exp (-c * x) = exp (-c * T) / c` for `c > 0`. -/
theorem integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (T : ℝ) :
    (∫ x in Ioi T, Real.exp (-c * x)) = Real.exp (-c * T) / c := by
  have h := integral_exp_mul_Ioi (a := -c) (by linarith) T
  rw [h]; field_simp [hc.ne']

/-- Exponential dominating tail: if `0 ≤ f x ≤ M * exp (-c * x)` on `Ioi T` (`c > 0`),
then `f` is integrable on `Ioi T` and `0 ≤ ∫_{Ioi T} f ≤ M * exp (-c * T) / c`. -/
theorem integral_Ioi_tail_of_le_exp {f : ℝ → ℝ} {T c M : ℝ} (hc : 0 < c)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi T)))
    (hnn : ∀ x ∈ Ioi T, 0 ≤ f x) (hle : ∀ x ∈ Ioi T, f x ≤ M * Real.exp (-c * x)) :
    IntegrableOn f (Ioi T) ∧
      0 ≤ (∫ x in Ioi T, f x) ∧ (∫ x in Ioi T, f x) ≤ M * Real.exp (-c * T) / c := by
  have hg : IntegrableOn (fun x => M * Real.exp (-c * x)) (Ioi T) :=
    (integrableOn_exp_mul_Ioi (a := -c) (by linarith) T).const_mul M
  have hf : IntegrableOn f (Ioi T) := by
    refine hg.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hnn x hx)]
    exact hle x hx
  refine ⟨hf, ?_, ?_⟩
  · exact setIntegral_nonneg measurableSet_Ioi fun x hx => hnn x hx
  · have hmono := setIntegral_mono_on hf hg measurableSet_Ioi hle
    rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul hc T] at hmono
    simpa [mul_div_assoc] using hmono

/-- Exact integral `∫ x in Ioi T, x * exp (-c * x^2) = exp (-c * T^2) / (2 * c)` for `c > 0`. -/
theorem integral_Ioi_mul_exp_neg_sq {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-c * x ^ 2)) (Ioi T) ∧
      (∫ x in Ioi T, x * Real.exp (-c * x ^ 2)) = Real.exp (-c * T ^ 2) / (2 * c) := by
  let F : ℝ → ℝ := fun x => -(Real.exp (-c * x ^ 2) / (2 * c))
  have hderiv : ∀ x ∈ Ici T, HasDerivAt F (x * Real.exp (-c * x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -c * t ^ 2) (-c * (2 * x)) x := by
      have hp := hasDerivAt_pow 2 x
      simpa [pow_one] using hp.const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * t ^ 2))
        (Real.exp (-c * x ^ 2) * (-c * (2 * x))) x := h1.exp
    have h3 : HasDerivAt F (-(Real.exp (-c * x ^ 2) * (-c * (2 * x)) / (2 * c))) x :=
      (h2.div_const (2 * c)).neg
    convert h3 using 1
    field_simp [hc.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => -c * x ^ 2) atTop atBot := by
      have h1 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      exact (tendsto_id.const_mul_atTop_of_neg (by linarith : -c < 0)).comp h1
    have hexp : Tendsto (fun x : ℝ => Real.exp (-c * x ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hsq
    simpa [F] using (hexp.div_const (2 * c)).neg
  have hnn : ∀ x ∈ Ioi T, 0 ≤ x * Real.exp (-c * x ^ 2) := fun x hx =>
    mul_nonneg (le_trans hT (le_of_lt hx)) (Real.exp_pos _).le
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-c * x ^ 2)) (Ioi T) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [F, zero_sub, neg_neg] at heval
  exact ⟨hint, heval⟩

/-- **Gaussian tail bound**: for `T > 0` and `c > 0`,
`0 ≤ ∫ x in Ioi T, exp (-c * x^2) ≤ exp (-c * T^2) / (2 * c * T)`. -/
theorem integral_exp_neg_sq_Ioi_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x ^ 2)) (Ioi T) ∧
      0 ≤ (∫ x in Ioi T, Real.exp (-c * x ^ 2)) ∧
      (∫ x in Ioi T, Real.exp (-c * x ^ 2)) ≤ Real.exp (-c * T ^ 2) / (2 * c * T) := by
  obtain ⟨hg0, hgeval⟩ := integral_Ioi_mul_exp_neg_sq hc hT.le
  have hg : IntegrableOn (fun x : ℝ => (1 / T) * (x * Real.exp (-c * x ^ 2))) (Ioi T) :=
    hg0.const_mul (1 / T)
  have hle : ∀ x ∈ Ioi T, Real.exp (-c * x ^ 2) ≤ (1 / T) * (x * Real.exp (-c * x ^ 2)) := by
    intro x hx
    have hxT : T < x := hx
    have h1 : (1 : ℝ) ≤ (1 / T) * x := by
      rw [one_div_mul_eq_div, one_le_div hT]; exact hxT.le
    calc Real.exp (-c * x ^ 2) = 1 * Real.exp (-c * x ^ 2) := (one_mul _).symm
      _ ≤ ((1 / T) * x) * Real.exp (-c * x ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (1 / T) * (x * Real.exp (-c * x ^ 2)) := by ring
  have hf : IntegrableOn (fun x : ℝ => Real.exp (-c * x ^ 2)) (Ioi T) := by
    refine hg.mono' (by fun_prop : Continuous fun x : ℝ => Real.exp (-c * x ^ 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle x hx
  refine ⟨hf, setIntegral_nonneg measurableSet_Ioi fun x _ => (Real.exp_pos _).le, ?_⟩
  have hmono := setIntegral_mono_on hf hg measurableSet_Ioi hle
  rw [MeasureTheory.integral_const_mul, hgeval] at hmono
  refine le_trans hmono (le_of_eq ?_)
  field_simp [hc.ne', hT.ne']

/-- **Standard Gaussian tail bound** (`c = 1`):
for `T > 0`, `0 ≤ ∫ x in Ioi T, exp (-x^2) ≤ exp (-T^2) / (2 * T)`. -/
theorem integral_gauss_Ioi_le {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2)) (Ioi T) ∧
      0 ≤ (∫ x in Ioi T, Real.exp (-x ^ 2)) ∧
      (∫ x in Ioi T, Real.exp (-x ^ 2)) ≤ Real.exp (-T ^ 2) / (2 * T) := by
  have h := integral_exp_neg_sq_Ioi_le (c := 1) one_pos hT
  simpa using h

/-- Power-law dominating tail: if `0 ≤ f x ≤ M * x ^ (-p)` on `Ioi T` (`T > 0`, `p > 1`),
then `f` is integrable on `Ioi T` and `0 ≤ ∫_{Ioi T} f ≤ M * T ^ (1 - p) / (p - 1)`. -/
theorem integral_Ioi_tail_of_le_rpow {f : ℝ → ℝ} {T p M : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi T)))
    (hnn : ∀ x ∈ Ioi T, 0 ≤ f x) (hle : ∀ x ∈ Ioi T, f x ≤ M * x ^ (-p)) :
    IntegrableOn f (Ioi T) ∧
      0 ≤ (∫ x in Ioi T, f x) ∧ (∫ x in Ioi T, f x) ≤ M * T ^ (1 - p) / (p - 1) := by
  have hg0 : IntegrableOn (fun x : ℝ => x ^ (-p)) (Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hT
  have hg : IntegrableOn (fun x : ℝ => M * x ^ (-p)) (Ioi T) := hg0.const_mul M
  have hf : IntegrableOn f (Ioi T) := by
    refine hg.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hnn x hx)]
    exact hle x hx
  refine ⟨hf, setIntegral_nonneg measurableSet_Ioi fun x hx => hnn x hx, ?_⟩
  have hmono := setIntegral_mono_on hf hg measurableSet_Ioi hle
  rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hT] at hmono
  refine le_trans hmono (le_of_eq ?_)
  have he : -p + 1 = 1 - p := by ring
  rw [he]
  have hne : p - 1 ≠ 0 := by linarith
  have hne2 : 1 - p ≠ 0 := by linarith
  field_simp [hne, hne2]
  ring

/-! ### Endpoint-singularity lemmas -/

/-- Combine singular left-endpoint bounds on `[a, δ]` with smooth bounds on `[δ, b]`. -/
theorem intervalIntegral_bounds_of_left_cut {f : ℝ → ℝ} {a δ b lo₁ hi₁ lo₂ hi₂ : ℝ}
    (h1 : IntervalIntegrable f volume a δ) (h2 : IntervalIntegrable f volume δ b)
    (hhead : lo₁ ≤ (∫ x in a..δ, f x) ∧ (∫ x in a..δ, f x) ≤ hi₁)
    (hbody : lo₂ ≤ (∫ x in δ..b, f x) ∧ (∫ x in δ..b, f x) ≤ hi₂) :
    lo₁ + lo₂ ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ hi₁ + hi₂ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  exact ⟨add_le_add hhead.1 hbody.1, add_le_add hhead.2 hbody.2⟩

/-- Combine smooth bounds on `[a, δ]` with singular right-endpoint bounds on `[δ, b]`. -/
theorem intervalIntegral_bounds_of_right_cut {f : ℝ → ℝ} {a δ b lo₁ hi₁ lo₂ hi₂ : ℝ}
    (h1 : IntervalIntegrable f volume a δ) (h2 : IntervalIntegrable f volume δ b)
    (hbody : lo₁ ≤ (∫ x in a..δ, f x) ∧ (∫ x in a..δ, f x) ≤ hi₁)
    (htail : lo₂ ≤ (∫ x in δ..b, f x) ∧ (∫ x in δ..b, f x) ≤ hi₂) :
    lo₁ + lo₂ ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ hi₁ + hi₂ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  exact ⟨add_le_add hbody.1 htail.1, add_le_add hbody.2 htail.2⟩

/-- `Real.log` is integrable on `[0, δ]`. -/
theorem intervalIntegrable_log_zero (δ : ℝ) : IntervalIntegrable Real.log volume 0 δ :=
  intervalIntegrable_log'

/-- Exact logarithmic corner integral: `∫ x in 0..δ, Real.log x = δ * Real.log δ - δ`. -/
theorem integral_log_zero (δ : ℝ) :
    (∫ x in (0 : ℝ)..δ, Real.log x) = δ * Real.log δ - δ := by
  rw [integral_log]; simp

/-- Dominating logarithmic singularity bound on `(0, δ]` (`0 < δ ≤ 1`):
if `|f x| ≤ M * (-Real.log x)` for `x ∈ Ioc 0 δ`, then `f` is integrable on `[0, δ]` and
`|∫ x in 0..δ, f x| ≤ M * (δ - δ * Real.log δ)`. -/
theorem integral_zero_bounds_of_log_sing {f : ℝ → ℝ} {δ M : ℝ} (hδ0 : 0 < δ)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 δ)))
    (hle : ∀ x ∈ Ioc 0 δ, |f x| ≤ M * (-Real.log x)) :
    IntervalIntegrable f volume 0 δ ∧
      -(M * (δ - δ * Real.log δ)) ≤ (∫ x in (0 : ℝ)..δ, f x) ∧
      (∫ x in (0 : ℝ)..δ, f x) ≤ M * (δ - δ * Real.log δ) := by
  have hgI : IntervalIntegrable (fun x => M * (-Real.log x)) volume 0 δ :=
    (intervalIntegrable_log_zero δ).neg.const_mul M
  have hg : IntegrableOn (fun x => M * (-Real.log x)) (Ioc 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le).1 hgI
  have hfOn : IntegrableOn f (Ioc 0 δ) := by
    refine hg.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa [Real.norm_eq_abs] using hle x hx
  have hfI : IntervalIntegrable f volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le).2 hfOn
  have hgEval : (∫ x in (0 : ℝ)..δ, M * (-Real.log x)) = M * (δ - δ * Real.log δ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_log_zero]
    ring
  have hU : (∫ x in (0 : ℝ)..δ, f x) ≤ M * (δ - δ * Real.log δ) := by
    rw [← hgEval]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hδ0.le hfI hgI fun x hx =>
      le_trans (le_abs_self _) (hle x ⟨hx.1, hx.2.le⟩)
  have hL : -(M * (δ - δ * Real.log δ)) ≤ (∫ x in (0 : ℝ)..δ, f x) := by
    have : (∫ x in (0 : ℝ)..δ, -(M * (-Real.log x))) ≤ ∫ x in (0 : ℝ)..δ, f x :=
      intervalIntegral.integral_mono_on_of_le_Ioo hδ0.le hgI.neg hfI fun x hx => by
        linarith [(abs_le.1 (hle x ⟨hx.1, hx.2.le⟩)).1]
    rwa [intervalIntegral.integral_neg, hgEval] at this
  exact ⟨hfI, hL, hU⟩

/-- Exact power-singularity corner integral:
`∫ x in 0..δ, x ^ (-α) = δ ^ (1 - α) / (1 - α)` for `0 ≤ δ` and `α < 1`. -/
theorem integral_rpow_neg_zero {δ α : ℝ} (hα : α < 1) :
    (∫ x in (0 : ℝ)..δ, x ^ (-α)) = δ ^ (1 - α) / (1 - α) := by
  have h := integral_rpow (a := 0) (b := δ) (r := -α) (Or.inl (by linarith))
  rw [h, Real.zero_rpow (by linarith)]
  have he : -α + 1 = 1 - α := by ring
  rw [he]; ring

/-- Exact `1 / √x` corner integral: `∫ x in 0..δ, 1 / Real.sqrt x = 2 * Real.sqrt δ` for `0 ≤ δ`. -/
theorem integral_inv_sqrt_zero {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ x in (0 : ℝ)..δ, 1 / Real.sqrt x) = 2 * Real.sqrt δ := by
  have hcongr : EqOn (fun x : ℝ => 1 / Real.sqrt x) (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioc 0 δ) := by
    intro x hx
    dsimp only
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hx.1.le]
  rw [intervalIntegral.integral_of_le hδ, setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le hδ, integral_rpow_neg_zero (by norm_num)]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, ← Real.sqrt_eq_rpow]; ring

/-- Dominating power-singularity bound on `(0, δ]` (`0 < δ`, `α < 1`):
if `0 ≤ f x ≤ M * x ^ (-α)` on `Ioc 0 δ`, then `f` is integrable on `[0, δ]` and
`0 ≤ ∫ x in 0..δ, f x ≤ M * (δ ^ (1 - α) / (1 - α))`. -/
theorem integral_zero_bounds_of_rpow_sing {f : ℝ → ℝ} {δ α M : ℝ} (hδ : 0 < δ) (hα : α < 1)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 δ)))
    (hnn : ∀ x ∈ Ioc 0 δ, 0 ≤ f x) (hle : ∀ x ∈ Ioc 0 δ, f x ≤ M * x ^ (-α)) :
    IntervalIntegrable f volume 0 δ ∧
      0 ≤ (∫ x in (0 : ℝ)..δ, f x) ∧
      (∫ x in (0 : ℝ)..δ, f x) ≤ M * (δ ^ (1 - α) / (1 - α)) := by
  have hgI : IntervalIntegrable (fun x : ℝ => M * x ^ (-α)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul M
  have hg : IntegrableOn (fun x : ℝ => M * x ^ (-α)) (Ioc 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).1 hgI
  have hfOn : IntegrableOn f (Ioc 0 δ) := by
    refine hg.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (hnn x hx)]
    exact hle x hx
  have hfI : IntervalIntegrable f volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).2 hfOn
  have hL : 0 ≤ ∫ x in (0 : ℝ)..δ, f x := by
    rw [intervalIntegral.integral_of_le hδ.le]
    exact setIntegral_nonneg measurableSet_Ioc hnn
  have hU : (∫ x in (0 : ℝ)..δ, f x) ≤ M * (δ ^ (1 - α) / (1 - α)) := by
    rw [← integral_rpow_neg_zero hα, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hδ.le hfI hgI fun x hx =>
      hle x ⟨hx.1, hx.2.le⟩
  exact ⟨hfI, hL, hU⟩

/-- **Square-root desingularization (`x = u²`)**: for `r ≥ 0` and `g` continuous on `[0, r²]`,
`∫ x in 0..(r^2), g x / Real.sqrt x = ∫ u in 0..r, 2 * g (u ^ 2)`.
This eliminates the `1 / √x` singularity completely so `integral_bound` can enclose the
integral to high precision. -/
theorem integral_div_sqrt_eq {g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ContinuousOn g (Icc 0 (r ^ 2))) :
    (∫ x in (0 : ℝ)..(r ^ 2), g x / Real.sqrt x) = ∫ u in (0 : ℝ)..r, 2 * g (u ^ 2) := by
  have hsub : ∀ δ ∈ Ioo 0 r,
      (∫ x in (δ ^ 2)..(r ^ 2), g x / Real.sqrt x) = ∫ u in δ..r, 2 * g (u ^ 2) := by
    intro δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδr : δ ≤ r := hδ.2.le
    have hderiv : ∀ u ∈ uIcc δ r, HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := fun u _ => by
      simpa [pow_one] using hasDerivAt_pow 2 u
    have hcont' : ContinuousOn (fun u : ℝ => 2 * u) (uIcc δ r) := by fun_prop
    have hcontg : ContinuousOn (fun x : ℝ => g x / Real.sqrt x) ((fun t : ℝ => t ^ 2) '' uIcc δ r) := by
      have himg : (fun t : ℝ => t ^ 2) '' uIcc δ r ⊆ Icc (δ ^ 2) (r ^ 2) := by
        rintro _ ⟨u, hu, rfl⟩
        rw [uIcc_of_le hδr] at hu
        exact ⟨sq_le_sq' (by linarith [hδ0, hu.1]) hu.1, sq_le_sq' (by linarith [hδ0, hu.1, hu.2]) hu.2⟩
      refine ContinuousOn.mono ?_ himg
      refine (hg.mono (Icc_subset_Icc (sq_nonneg δ) le_rfl)).div
        Real.continuous_sqrt.continuousOn fun x hx => ?_
      have hx0 : 0 < x := lt_of_lt_of_le (sq_pos_of_pos hδ0) hx.1
      exact (Real.sqrt_pos.2 hx0).ne'
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := δ) (b := r)
      (f := fun t : ℝ => t ^ 2) (f' := fun u => 2 * u)
      (g := fun x => g x / Real.sqrt x) hderiv hcont' hcontg
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hδr] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hδ0 hu.1
    simp only [Function.comp_apply, Real.sqrt_sq hu0.le]
    field_simp [hu0.ne']
  -- Pass to the limit δ → 0⁺ using integrability of g(x)/√x on [0, r²] and 2*g(u²) on [0, r]
  rcases hr.eq_or_lt with rfl | hrpos
  · simp
  have hM : ∃ M : ℝ, ∀ x ∈ Icc 0 (r ^ 2), |g x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨M, fun x hx => ?_⟩
    have := hM ⟨x, hx, rfl⟩
    simpa [Metric.mem_closedBall, Real.dist_eq] using this
  obtain ⟨M, hM⟩ := hM
  have hfInt : IntervalIntegrable (fun x : ℝ => g x / Real.sqrt x) volume 0 (r ^ 2) := by
    have hgI : IntervalIntegrable (fun x : ℝ => M * x ^ (-(1 / 2 : ℝ))) volume 0 (r ^ 2) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul M
    have hgOn : IntegrableOn (fun x : ℝ => M * x ^ (-(1 / 2 : ℝ))) (Ioc 0 (r ^ 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg r)).1 hgI
    have hcont : ContinuousOn (fun x : ℝ => g x / Real.sqrt x) (Ioc 0 (r ^ 2)) :=
      (hg.mono Ioc_subset_Icc_self).div Real.continuous_sqrt.continuousOn fun x hx =>
        (Real.sqrt_pos.2 hx.1).ne'
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg r)).2 ?_
    refine hgOn.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.2 hx.1),
      Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hx.1.le]
    exact mul_le_mul_of_nonneg_right (hM x ⟨hx.1.le, hx.2⟩) (Real.rpow_nonneg hx.1.le _)
  have hguCont : ContinuousOn (fun u : ℝ => 2 * g (u ^ 2)) (Icc 0 r) :=
    continuousOn_const.mul (hg.comp (continuous_pow 2).continuousOn fun u hu =>
      ⟨sq_nonneg u, sq_le_sq' (by linarith [hu.1, hu.2]) hu.2⟩)
  have hguInt : IntervalIntegrable (fun u : ℝ => 2 * g (u ^ 2)) volume 0 r :=
    hguCont.intervalIntegrable_of_Icc hrpos.le
  -- Both sides are continuous in δ at 0, and agree for δ ∈ (0, r)
  have hL : Tendsto (fun δ : ℝ => ∫ x in (δ ^ 2)..(r ^ 2), g x / Real.sqrt x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in (0 : ℝ)..(r ^ 2), g x / Real.sqrt x)) := by
    have h1 : Tendsto (fun a : ℝ => ∫ x in a..(r ^ 2), g x / Real.sqrt x)
        (𝓝[Icc 0 (r ^ 2)] 0) (𝓝 (∫ x in (0 : ℝ)..(r ^ 2), g x / Real.sqrt x)) := by
      have hfU : IntegrableOn (fun x : ℝ => g x / Real.sqrt x) (uIcc 0 (r ^ 2)) := by
        rw [uIcc_of_le (sq_nonneg r)]; exact (integrableOn_Icc_iff_integrableOn_Ioc).2 hfInt.1
      have hc := intervalIntegral.continuousOn_primitive_interval_left hfU
      rw [uIcc_of_le (sq_nonneg r)] at hc
      exact hc 0 ⟨le_rfl, sq_nonneg r⟩
    have h2 : Tendsto (fun δ : ℝ => δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 (r ^ 2)] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun δ : ℝ => δ ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
          (continuous_pow 2).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hrpos] with δ hδ
        exact ⟨sq_nonneg δ, sq_le_sq' (by linarith [hδ.1, hδ.2]) hδ.2.le⟩
    exact h1.comp h2
  have hR : Tendsto (fun δ : ℝ => ∫ u in δ..r, 2 * g (u ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (0 : ℝ)..r, 2 * g (u ^ 2))) := by
    have h1 : Tendsto (fun a : ℝ => ∫ u in a..r, 2 * g (u ^ 2))
        (𝓝[Icc 0 r] 0) (𝓝 (∫ u in (0 : ℝ)..r, 2 * g (u ^ 2))) := by
      have hguU : IntegrableOn (fun u : ℝ => 2 * g (u ^ 2)) (uIcc 0 r) := by
        rw [uIcc_of_le hrpos.le]; exact (integrableOn_Icc_iff_integrableOn_Ioc).2 hguInt.1
      have hc := intervalIntegral.continuousOn_primitive_interval_left hguU
      rw [uIcc_of_le hrpos.le] at hc
      exact hc 0 ⟨le_rfl, hrpos.le⟩
    have h2 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 r] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsGT hrpos] with δ hδ; exact ⟨hδ.1.le, hδ.2.le⟩)
    exact h1.comp h2
  have heq : (fun δ : ℝ => ∫ x in (δ ^ 2)..(r ^ 2), g x / Real.sqrt x) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ => ∫ u in δ..r, 2 * g (u ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsGT hrpos] with δ hδ
    exact hsub δ hδ
  exact tendsto_nhds_unique (hL.congr' heq) hR


/-- Square-root desingularization for `g x * x ^ (-(1/2 : ℝ))`. -/
theorem integral_mul_rpow_neg_half_eq {g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ContinuousOn g (Icc 0 (r ^ 2))) :
    (∫ x in (0 : ℝ)..(r ^ 2), g x * x ^ (-(1 / 2 : ℝ))) = ∫ u in (0 : ℝ)..r, 2 * g (u ^ 2) := by
  have hcongr : EqOn (fun x : ℝ => g x * x ^ (-(1 / 2 : ℝ)))
      (fun x : ℝ => g x / Real.sqrt x) (Ioc 0 (r ^ 2)) := by
    intro x hx
    dsimp only
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hx.1.le, ← div_eq_mul_inv]
  rw [intervalIntegral.integral_of_le (sq_nonneg r),
    setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le (sq_nonneg r)]
  exact integral_div_sqrt_eq hr hg

end RealFP.ImproperIntegral
