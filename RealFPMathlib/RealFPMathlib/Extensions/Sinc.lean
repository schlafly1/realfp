/-
`Real.sinc` (Mathlib: `sinc x = sin x / x`, `sinc 0 = 1`) as a smooth realfp extension
everywhere on `ℝ`, including across `0`.

* Value enclosure (`sincExt`):
  - `X ⊆ [-3, 3]`: `sinc` is even and decreasing in `|x|` on `[0, π] ⊇ [0, 3]`, so the bounds
    come from point enclosures at the endpoints (upper bound `1` when `0 ∈ X`). For small
    `|q| ≤ 1/2`, the point enclosure uses the alternating Taylor series
    `1 - q²/6 + q⁴/120 - q⁶/5040 ≤ sinc q ≤ 1 - q²/6 + q⁴/120 - q⁶/5040 + q⁸/362880`
    (pure rational arithmetic, no `sin q / q` cancellation near `0`); otherwise `sin q / q`.
  - `0 ∉ X` otherwise: `sin x / x`.
  - Otherwise `[-1, 1]`.
* Smooth derivatives across `0`:
  - `sincD1 x = (x cos x - sin x)/x²` (`0` at `0`) is registered with `domK = true` everywhere,
    using its alternating Taylor series on `[-1, 1]` (and `(x cos x - sin x)/x²` away from `0`).
  - `sincD2 x = ((2 - x²) sin x - 2 x cos x)/x³` (`-1/3` at `0`) is registered with its
    alternating Taylor series on `[-1, 1]` (and the closed form away from `0`).
  - `sinc` registers `ExtSoundDep` pointing to `sincD1`, and `sincD1` registers `ExtSoundDep`
    pointing to `sincD2`. This enables centred forms, monotonicity pruning, optimization,
    root finding, and Taylor `integral_bound` across `0`, all under `decide +kernel` with
    standard axioms only.
-/
import RealFPMathlib.Registry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real Filter Topology
open Interval64 Interval64.KF

namespace RealFP.Sinc

/-! ### Alternating Taylor bounds for `sin`, `cos`, `sinc`, `sinc'`, `sinc''` -/

private theorem cos_ge_2 {x : ℝ} (h0 : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ cos x := by
  have h := nonneg_of_hasDerivAt (F := fun y => cos y - (1 - y ^ 2 / 2))
    (F' := fun y => y - sin y) (by simp)
    (fun y _ _ => by
      have := (hasDerivAt_cos y).sub ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2))
      refine this.congr_deriv ?_; simp; ring)
    (fun y hy _ => by linarith [sin_le hy]) h0
  linarith

private theorem sin_ge_3 {x : ℝ} (h0 : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have h := nonneg_of_hasDerivAt (F := fun y => sin y - (y - y ^ 3 / 6))
    (F' := fun y => cos y - (1 - y ^ 2 / 2)) (by simp)
    (fun y _ _ => by
      have := (hasDerivAt_sin y).sub ((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6))
      refine this.congr_deriv ?_; simp; ring)
    (fun y hy _ => by linarith [cos_ge_2 hy]) h0
  linarith

private theorem cos_le_4 {x : ℝ} (h0 : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt (F := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
    (F' := fun y => sin y - (y - y ^ 3 / 6)) (by simp)
    (fun y _ _ => by
      have := (((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
        (((hasDerivAt_id y).pow 4).div_const 24)).sub (hasDerivAt_cos y)
      refine this.congr_deriv ?_; simp; ring)
    (fun y hy _ => by linarith [sin_ge_3 hy]) h0
  linarith

private theorem sin_le_5 {x : ℝ} (h0 : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt (F := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
    (F' := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) (by simp)
    (fun y _ _ => by
      have := (((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6)).add
        (((hasDerivAt_id y).pow 5).div_const 120)).sub (hasDerivAt_sin y)
      refine this.congr_deriv ?_; simp; ring)
    (fun y hy _ => by linarith [cos_le_4 hy]) h0
  linarith

private theorem cos_ge_6 {x : ℝ} (h0 : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h := nonneg_of_hasDerivAt (F := fun y => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (F' := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y) (by simp)
    (fun y _ _ => by
      have := (hasDerivAt_cos y).sub
        ((((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
          (((hasDerivAt_id y).pow 4).div_const 24)).sub (((hasDerivAt_id y).pow 6).div_const 720))
      refine this.congr_deriv ?_; simp; ring)
    (fun y hy _ => by linarith [sin_le_5 hy]) h0
  linarith

private theorem sin_ge_7 {x : ℝ} (h0 : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have h := nonneg_of_hasDerivAt (F := fun y => sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
    (F' := fun y => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)) (by simp)
    (fun y _ _ => by
      have := (hasDerivAt_sin y).sub
        ((((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6)).add
          (((hasDerivAt_id y).pow 5).div_const 120)).sub (((hasDerivAt_id y).pow 7).div_const 5040))
      refine this.congr_deriv ?_; simp; ring)
    (fun y hy _ => by linarith [cos_ge_6 hy]) h0
  linarith

private theorem cos_le_8 {x : ℝ} (h0 : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt
    (F := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - cos y)
    (F' := fun y => sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040)) (by simp)
    (fun y _ _ => by
      have := (((((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
          (((hasDerivAt_id y).pow 4).div_const 24)).sub (((hasDerivAt_id y).pow 6).div_const 720)).add
          (((hasDerivAt_id y).pow 8).div_const 40320)).sub (hasDerivAt_cos y)
      refine this.congr_deriv ?_; simp; ring)
    (fun y hy _ => by linarith [sin_ge_7 hy]) h0
  linarith

private theorem sin_le_9 {x : ℝ} (h0 : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_hasDerivAt
    (F := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - sin y)
    (F' := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - cos y) (by simp)
    (fun y _ _ => by
      have := (((((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6)).add
          (((hasDerivAt_id y).pow 5).div_const 120)).sub (((hasDerivAt_id y).pow 7).div_const 5040)).add
          (((hasDerivAt_id y).pow 9).div_const 362880)).sub (hasDerivAt_sin y)
      refine this.congr_deriv ?_; simp; ring)
    (fun y hy _ => by linarith [cos_le_8 hy]) h0
  linarith

theorem sinc_taylor_bounds (x : ℝ) :
    1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 ≤ sinc x ∧
    sinc x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 + x ^ 8 / 362880 := by
  suffices ∀ y : ℝ, 0 ≤ y →
      1 - y ^ 2 / 6 + y ^ 4 / 120 - y ^ 6 / 5040 ≤ sinc y ∧
      sinc y ≤ 1 - y ^ 2 / 6 + y ^ 4 / 120 - y ^ 6 / 5040 + y ^ 8 / 362880 by
    rcases le_total 0 x with hx | hx
    · exact this x hx
    · have h := this (-x) (by linarith)
      rw [sinc_neg] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  intro y hy
  rcases hy.eq_or_lt with rfl | hypos
  · simp
  · rw [sinc_of_ne_zero hypos.ne']
    have h1 := sin_ge_7 hy
    have h2 := sin_le_9 hy
    constructor
    · rw [le_div_iff₀ hypos]; nlinarith
    · rw [div_le_iff₀ hypos]; nlinarith

/-! ### `sinc`, `sincD1`, `sincD2` definitions and derivatives everywhere -/

/-- First derivative of `Real.sinc`, extended smoothly to `0` by `0`. -/
noncomputable def sincD1 (x : ℝ) : ℝ :=
  if x = 0 then 0 else (x * cos x - sin x) / x ^ 2

/-- Second derivative of `Real.sinc`, extended smoothly to `0` by `-1/3`. -/
noncomputable def sincD2 (x : ℝ) : ℝ :=
  if x = 0 then -1 / 3 else ((2 - x ^ 2) * sin x - 2 * x * cos x) / x ^ 3

theorem sincD1_neg (x : ℝ) : sincD1 (-x) = -sincD1 x := by
  unfold sincD1
  by_cases h : x = 0
  · subst h; simp
  · have hn : -x ≠ 0 := neg_ne_zero.2 h
    simp only [h, hn, ↓reduceIte, cos_neg, sin_neg]
    ring

theorem sincD2_neg (x : ℝ) : sincD2 (-x) = sincD2 x := by
  unfold sincD2
  by_cases h : x = 0
  · subst h; simp
  · have hn : -x ≠ 0 := neg_ne_zero.2 h
    simp only [h, hn, ↓reduceIte, cos_neg, sin_neg]
    ring

theorem hasDerivAt_sinc_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sinc ((x * cos x - sin x) / x ^ 2) x := by
  have h := (hasDerivAt_sin x).div (hasDerivAt_id x) hx
  have hev : sinc =ᶠ[𝓝 x] fun y => sin y / id y :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => sinc_of_ne_zero hy
  convert h.congr_of_eventuallyEq hev using 1
  simp; ring

theorem hasDerivAt_sinc (x : ℝ) : HasDerivAt sinc (sincD1 x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [sincD1, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ • (sinc (0 + t) - sinc 0)‖ ≤ |t| / 6 := by
      intro t ht
      simp only [zero_add, sinc_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have h1 : 1 - t ^ 2 / 6 ≤ sinc t := by
        have hlo := (sinc_taylor_bounds t).1
        -- actually use sin_ge_3 directly for all t:
        suffices ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 6 ≤ sinc y by
          rcases le_total 0 t with h | h
          · exact this t h
          · simpa [sinc_neg] using this (-t) (by linarith)
        intro y hy
        rcases hy.eq_or_lt with rfl | hypos
        · simp
        · rw [sinc_of_ne_zero hypos.ne', le_div_iff₀ hypos]
          nlinarith [sin_ge_3 hy]
      have h2 : sinc t ≤ 1 := sinc_le_one t
      have habs : |sinc t - 1| ≤ t ^ 2 / 6 := abs_le.2 ⟨by linarith, by linarith⟩
      calc |t|⁻¹ * |sinc t - 1| ≤ |t|⁻¹ * (t ^ 2 / 6) := by
            gcongr
        _ = |t| / 6 := by
            rw [← sq_abs t]; field_simp [abs_ne_zero.2 ht]
    refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin hbound) ?_
    have h0 : Tendsto (fun t : ℝ => |t| / 6) (𝓝[≠] 0) (𝓝 (|0| / 6)) :=
      ((continuous_abs.div_const 6).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0
  · simp only [sincD1, hx, ↓reduceIte]
    exact hasDerivAt_sinc_ne hx

private theorem sin_sub_mul_cos_ge {x : ℝ} (h0 : 0 ≤ x) :
    x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840 - x ^ 9 / 45360 ≤ sin x - x * cos x := by
  have h := nonneg_of_hasDerivAt
    (F := fun y => sin y - y * cos y - (y ^ 3 / 3 - y ^ 5 / 30 + y ^ 7 / 840 - y ^ 9 / 45360))
    (F' := fun y => y * (sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))) (by simp)
    (fun y _ _ => by
      have h1 := (hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (hasDerivAt_cos y))
      have h2 := ((((hasDerivAt_id y).pow 3).div_const 3).sub (((hasDerivAt_id y).pow 5).div_const 30)).add
        ((((hasDerivAt_id y).pow 7).div_const 840).sub (((hasDerivAt_id y).pow 9).div_const 45360))
      have h3 := h1.sub h2
      convert h3 using 1
      · funext z; simp; ring
      · simp; ring)
    (fun y hy _ => mul_nonneg hy (by linarith [sin_ge_7 hy])) h0
  linarith

private theorem sin_sub_mul_cos_le {x : ℝ} (h0 : 0 ≤ x) :
    sin x - x * cos x ≤ x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840 - x ^ 9 / 45360 + x ^ 11 / 3991680 := by
  have h := nonneg_of_hasDerivAt
    (F := fun y => (y ^ 3 / 3 - y ^ 5 / 30 + y ^ 7 / 840 - y ^ 9 / 45360 + y ^ 11 / 3991680) - (sin y - y * cos y))
    (F' := fun y => y * ((y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) - sin y)) (by simp)
    (fun y _ _ => by
      have h1 := (hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (hasDerivAt_cos y))
      have h2 := (((((hasDerivAt_id y).pow 3).div_const 3).sub (((hasDerivAt_id y).pow 5).div_const 30)).add
        (((hasDerivAt_id y).pow 7).div_const 840)).sub (((hasDerivAt_id y).pow 9).div_const 45360)
      have h3 := (h2.add (((hasDerivAt_id y).pow 11).div_const 3991680)).sub h1
      convert h3 using 1
      · funext z; simp
      · simp; ring)
    (fun y hy _ => mul_nonneg hy (by linarith [sin_le_9 hy])) h0
  linarith

private theorem sin_sub_mul_cos_le_3 {x : ℝ} (h0 : 0 ≤ x) : sin x - x * cos x ≤ x ^ 3 / 3 := by
  have h := nonneg_of_hasDerivAt
    (F := fun y => y ^ 3 / 3 - (sin y - y * cos y))
    (F' := fun y => y * (y - sin y)) (by simp)
    (fun y _ _ => by
      have h1 := (hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (hasDerivAt_cos y))
      have h2 := (((hasDerivAt_id y).pow 3).div_const 3).sub h1
      convert h2 using 1
      · funext z; simp
      · simp; ring)
    (fun y hy _ => mul_nonneg hy (by linarith [sin_le hy])) h0
  linarith

private theorem sin_sub_mul_cos_ge_5 {x : ℝ} (h0 : 0 ≤ x) :
    x ^ 3 / 3 - x ^ 5 / 30 ≤ sin x - x * cos x := by
  have h := nonneg_of_hasDerivAt
    (F := fun y => (sin y - y * cos y) - (y ^ 3 / 3 - y ^ 5 / 30))
    (F' := fun y => y * (sin y - (y - y ^ 3 / 6))) (by simp)
    (fun y _ _ => by
      have h1 := (hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (hasDerivAt_cos y))
      have h2 := h1.sub ((((hasDerivAt_id y).pow 3).div_const 3).sub (((hasDerivAt_id y).pow 5).div_const 30))
      convert h2 using 1
      · funext z; simp
      · simp; ring)
    (fun y hy _ => mul_nonneg hy (by linarith [sin_ge_3 hy])) h0
  linarith

theorem sincD1_taylor_bounds_nonneg {x : ℝ} (h0 : 0 ≤ x) :
    -x / 3 + x ^ 3 / 30 - x ^ 5 / 840 + x ^ 7 / 45360 - x ^ 9 / 3991680 ≤ sincD1 x ∧
    sincD1 x ≤ -x / 3 + x ^ 3 / 30 - x ^ 5 / 840 + x ^ 7 / 45360 := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp [sincD1]
  · simp only [sincD1, hpos.ne', ↓reduceIte]
    have hsq : 0 < x ^ 2 := sq_pos_of_pos hpos
    have h1 := sin_sub_mul_cos_ge h0
    have h2 := sin_sub_mul_cos_le h0
    constructor
    · rw [le_div_iff₀ hsq]; nlinarith
    · rw [div_le_iff₀ hsq]; nlinarith

theorem sincD1_taylor_err (x : ℝ) :
    |sincD1 x - (-x / 3 + x ^ 3 / 30 - x ^ 5 / 840 + x ^ 7 / 45360)| ≤ |x| ^ 9 / 3991680 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨h1, h2⟩ := sincD1_taylor_bounds_nonneg hx
    rw [abs_of_nonneg hx]
    exact abs_le.2 ⟨by linarith, by linarith [pow_nonneg hx 9]⟩
  · have hn : 0 ≤ -x := by linarith
    obtain ⟨h1, h2⟩ := sincD1_taylor_bounds_nonneg hn
    rw [sincD1_neg] at h1 h2
    rw [abs_of_nonpos hx]
    have hp : (-x) ^ 9 ≥ 0 := pow_nonneg hn 9
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem hasDerivAt_sincD1_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sincD1 (((2 - x ^ 2) * sin x - 2 * x * cos x) / x ^ 3) x := by
  have hnum : HasDerivAt (fun y : ℝ => y * Real.cos y - Real.sin y) (-x * Real.sin x) x := by
    have h := ((hasDerivAt_id x).mul (hasDerivAt_cos x)).sub (hasDerivAt_sin x)
    convert h using 1
    · funext z; simp
    · simp
  have hden : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hq := hnum.div hden (pow_ne_zero 2 hx)
  have hev : sincD1 =ᶠ[𝓝 x] fun y => (y * Real.cos y - Real.sin y) / y ^ 2 :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => ite_eq_right hy
  refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hx]; ring

theorem hasDerivAt_sincD1 (x : ℝ) : HasDerivAt sincD1 (sincD2 x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [sincD2, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [← tendsto_sub_nhds_zero_iff]
    have hbound : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ • (sincD1 (0 + t) - sincD1 0) - (-1 / 3)‖ ≤ t ^ 2 / 30 := by
      intro t ht
      simp only [zero_add, sincD1, ht, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      suffices ∀ y : ℝ, 0 < y → |y⁻¹ * ((y * cos y - sin y) / y ^ 2) - (-1 / 3)| ≤ y ^ 2 / 30 by
        rcases lt_or_gt_of_ne ht with hneg | hpos
        · have h := this (-t) (by linarith)
          simp only [cos_neg, sin_neg] at h
          convert h using 2
          · field_simp [ht]; ring
          · ring
        · exact this t hpos
      intro y hy
      have hsq : 0 < y ^ 3 := pow_pos hy 3
      have h1 := sin_sub_mul_cos_ge_5 hy.le
      have h2 := sin_sub_mul_cos_le_3 hy.le
      have heq : y⁻¹ * ((y * cos y - sin y) / y ^ 2) - (-1 / 3) =
          (y ^ 3 / 3 - (sin y - y * cos y)) / y ^ 3 := by
        field_simp [hy.ne']; ring
      rw [heq, abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin hbound) ?_
    have h0 : Tendsto (fun t : ℝ => t ^ 2 / 30) (𝓝[≠] 0) (𝓝 ((0 : ℝ) ^ 2 / 30)) :=
      (((continuous_id.pow 2).div_const 30).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0
  · simp only [sincD2, hx, ↓reduceIte]
    exact hasDerivAt_sincD1_ne hx

private theorem g2_ge {x : ℝ} (h0 : 0 ≤ x) :
    x ^ 3 / 3 - x ^ 5 / 10 + x ^ 7 / 168 - x ^ 9 / 6480 ≤ 2 * x * cos x - (2 - x ^ 2) * sin x := by
  have h := nonneg_of_hasDerivAt
    (F := fun y => (2 * y * cos y - (2 - y ^ 2) * sin y) - (y ^ 3 / 3 - y ^ 5 / 10 + y ^ 7 / 168 - y ^ 9 / 6480))
    (F' := fun y => y ^ 2 * (cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))) (by simp)
    (fun y _ _ => by
      have ha := ((hasDerivAt_const y (2 : ℝ)).mul (hasDerivAt_id y)).mul (hasDerivAt_cos y)
      have hb := ((hasDerivAt_const y (2 : ℝ)).sub ((hasDerivAt_id y).pow 2)).mul (hasDerivAt_sin y)
      have hc := ((((hasDerivAt_id y).pow 3).div_const 3).sub (((hasDerivAt_id y).pow 5).div_const 10)).add
        ((((hasDerivAt_id y).pow 7).div_const 168).sub (((hasDerivAt_id y).pow 9).div_const 6480))
      have h3 := (ha.sub hb).sub hc
      convert h3 using 1
      · funext z; simp; ring
      · simp; ring)
    (fun y hy _ => mul_nonneg (sq_nonneg y) (by linarith [cos_ge_6 hy])) h0
  linarith

private theorem g2_le {x : ℝ} (h0 : 0 ≤ x) :
    2 * x * cos x - (2 - x ^ 2) * sin x ≤
      x ^ 3 / 3 - x ^ 5 / 10 + x ^ 7 / 168 - x ^ 9 / 6480 + x ^ 11 / 443520 := by
  have h := nonneg_of_hasDerivAt
    (F := fun y => (y ^ 3 / 3 - y ^ 5 / 10 + y ^ 7 / 168 - y ^ 9 / 6480 + y ^ 11 / 443520) -
      (2 * y * cos y - (2 - y ^ 2) * sin y))
    (F' := fun y => y ^ 2 * ((1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - cos y)) (by simp)
    (fun y _ _ => by
      have ha := ((hasDerivAt_const y (2 : ℝ)).mul (hasDerivAt_id y)).mul (hasDerivAt_cos y)
      have hb := ((hasDerivAt_const y (2 : ℝ)).sub ((hasDerivAt_id y).pow 2)).mul (hasDerivAt_sin y)
      have hc := (((((hasDerivAt_id y).pow 3).div_const 3).sub (((hasDerivAt_id y).pow 5).div_const 10)).add
        (((hasDerivAt_id y).pow 7).div_const 168)).sub (((hasDerivAt_id y).pow 9).div_const 6480)
      have h3 := (hc.add (((hasDerivAt_id y).pow 11).div_const 443520)).sub (ha.sub hb)
      convert h3 using 1
      · funext z; simp
      · simp; ring)
    (fun y hy _ => mul_nonneg (sq_nonneg y) (by linarith [cos_le_8 hy])) h0
  linarith

theorem sincD2_taylor_bounds (x : ℝ) :
    -1 / 3 + x ^ 2 / 10 - x ^ 4 / 168 + x ^ 6 / 6480 - x ^ 8 / 443520 ≤ sincD2 x ∧
    sincD2 x ≤ -1 / 3 + x ^ 2 / 10 - x ^ 4 / 168 + x ^ 6 / 6480 := by
  suffices ∀ y : ℝ, 0 ≤ y →
      -1 / 3 + y ^ 2 / 10 - y ^ 4 / 168 + y ^ 6 / 6480 - y ^ 8 / 443520 ≤ sincD2 y ∧
      sincD2 y ≤ -1 / 3 + y ^ 2 / 10 - y ^ 4 / 168 + y ^ 6 / 6480 by
    rcases le_total 0 x with hx | hx
    · exact this x hx
    · have h := this (-x) (by linarith)
      rw [sincD2_neg] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  intro y hy
  rcases hy.eq_or_lt with rfl | hpos
  · simp [sincD2]
  · simp only [sincD2, hpos.ne', ↓reduceIte]
    have hcube : 0 < y ^ 3 := pow_pos hpos 3
    have h1 := g2_ge hy
    have h2 := g2_le hy
    constructor
    · rw [le_div_iff₀ hcube]; nlinarith
    · rw [div_le_iff₀ hcube]; nlinarith

theorem hasDerivAt_sincD2_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sincD2 (((6 * x - x ^ 3) * cos x + (3 * x ^ 2 - 6) * sin x) / x ^ 4) x := by
  have ha := ((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_id x).pow 2)).mul (hasDerivAt_sin x)
  have hb := ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x)).mul (hasDerivAt_cos x)
  have hnum := ha.sub hb
  have hden : HasDerivAt (fun y => y ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hq := hnum.div hden (pow_ne_zero 3 hx)
  have hev : sincD2 =ᶠ[𝓝 x] fun y => ((2 - y ^ 2) * sin y - 2 * y * cos y) / y ^ 3 :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => ite_eq_right hy
  refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
  field_simp [hx]; ring

/-! ### Monotonicity of `sinc` on `[0, 3]` -/

theorem sin_sub_mul_cos_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : 0 ≤ sin x - x * cos x := by
  have := nonneg_of_hasDerivAt (F := fun y => sin y - y * cos y) (F' := fun y => y * sin y)
    (by simp)
    (fun y _ _ => by
      have := (hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (hasDerivAt_cos y))
      convert this using 1
      · funext z; simp
      · simp)
    (fun y hy0 hy1 => mul_nonneg hy0 (sin_nonneg_of_nonneg_of_le_pi hy0 (hy1.trans h1))) h0
  simpa using this

theorem sinc_antitoneOn : AntitoneOn sinc (Set.Icc 0 π) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 π) continuous_sinc.continuousOn
  · intro y hy; rw [interior_Icc] at hy
    exact (hasDerivAt_sinc_ne hy.1.ne').differentiableAt.differentiableWithinAt
  · intro y hy; rw [interior_Icc] at hy
    rw [(hasDerivAt_sinc_ne hy.1.ne').deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg y)
    linarith [sin_sub_mul_cos_nonneg hy.1.le hy.2.le]

theorem sinc_abs (x : ℝ) : sinc |x| = sinc x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; exact sinc_neg x

theorem sinc_le_of_abs {y z : ℝ} (hyz : |y| ≤ |z|) (hz : |z| ≤ 3) : sinc z ≤ sinc y := by
  rw [← sinc_abs z, ← sinc_abs y]
  have hp := pi_gt_three
  exact sinc_antitoneOn ⟨abs_nonneg y, by linarith⟩ ⟨abs_nonneg z, by linarith⟩ hyz

/-! ### Kernel enclosures for `sinc`, `sincD1`, `sincD2` -/

/-- `sin x / x`. -/
def g : IExpr := .div (.sin (.var 0)) (.var 0)

/-- Point enclosure of `sinc` at bit pattern `b`: alternating Taylor series for `|q| ≤ 1/4`
(avoiding `sin q / q` cancellation near `0`), `sin q / q` otherwise. -/
def pt (b : Nat) : KI :=
  match ratOfBits b with
  | some q =>
    if q = 0 then KI.ofRatInterval 1 1
    else if |q| ≤ 1 / 4 then
      let q2 := q * q
      let q4 := q2 * q2
      let q6 := q4 * q2
      let q8 := q4 * q4
      let lo := 1 - q2 / 6 + q4 / 120 - q6 / 5040
      KI.ofRatInterval lo (lo + q8 / 362880)
    else evalK [ptK b] g
  | none => KI.whole

theorem pt_mem {b : Nat} {q : ℚ} (hb : b < 2 ^ 64) (hq : ratOfBits b = some q) :
    sinc q ∈ (toI (pt b)).toSet := by
  unfold pt; rw [hq]; dsimp only
  split_ifs with h hsmall
  · rw [(KF.ofRatInterval_toI _ _).1]; subst h
    apply mem_toSet_ofRatInterval <;> simp
  · rw [(KF.ofRatInterval_toI _ _).1]
    have ht := sinc_taylor_bounds (q : ℝ)
    apply mem_toSet_ofRatInterval <;> push_cast <;> linarith [ht.1, ht.2]
  · have := denote_mem_evalK_pt hb hq g
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast h
    rw [sinc_of_ne_zero hq0]; simpa [g, IExpr.denote] using this

/-- `[-1, 1]`. -/
def pm1 : KI := KI.ofRatInterval (-1) 1

theorem mem_pm1 (x : ℝ) : sinc x ∈ (toI pm1).toSet := by
  unfold pm1; rw [(KF.ofRatInterval_toI _ _).1]
  apply mem_toSet_ofRatInterval <;> push_cast
  · exact neg_one_le_sinc x
  · exact sinc_le_one x

/-- The interval extension of `sinc`. -/
def evK (X : KI) : KI :=
  match ratOfBits X.lo, ratOfBits X.hi with
  | some a, some c =>
    if -3 ≤ a ∧ c ≤ 3 then
      ⟨if |c| ≤ |a| then (pt X.lo).lo else (pt X.hi).lo,
       if a ≤ 0 ∧ 0 ≤ c then (KI.ofRatInterval 1 1).hi
       else if |a| ≤ |c| then (pt X.lo).hi else (pt X.hi).hi⟩
    else if 0 < a ∨ c < 0 then evalK [X] g
    else pm1
  | _, _ => pm1

theorem one_mem : (1 : ℝ) ∈ (toI (KI.ofRatInterval 1 1)).toSet := by
  rw [(KF.ofRatInterval_toI _ _).1]; apply mem_toSet_ofRatInterval <;> simp

theorem cast_abs_le {a c : ℚ} (h : |c| ≤ |a|) : |(c : ℝ)| ≤ |(a : ℝ)| := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

theorem min_abs_le {a c x : ℝ} (h1 : a ≤ x) (h2 : x ≤ c) (h : ¬(a ≤ 0 ∧ 0 ≤ c)) :
    min |a| |c| ≤ |x| := by
  rcases lt_or_ge 0 a with ha | ha
  · rw [abs_of_pos ha, abs_of_pos (by linarith : 0 < x)]; exact (min_le_left _ _).trans h1
  · have hc : c < 0 := by by_contra hc; exact h ⟨ha, le_of_not_gt hc⟩
    rw [abs_of_neg hc, abs_of_neg (by linarith : x < 0)]
    exact (min_le_right _ _).trans (by linarith)

theorem evK_mem {X : KI} (hX : WF X) (hlo : isNaN X.lo = false) (hhi : isNaN X.hi = false)
    {x : ℝ} (hx : x ∈ (toI X).toSet) : sinc x ∈ (toI (evK X)).toSet := by
  unfold evK
  split
  · rename_i a c ha hc
    have h1 : (a : ℝ) ≤ x := le_of_mem_lo hX hlo ha hx
    have h2 : x ≤ (c : ℝ) := ge_of_mem_hi hX hhi hc hx
    have hPa := mem_toSet_iff_toE.1 (pt_mem hX.1 ha)
    have hPc := mem_toSet_iff_toE.1 (pt_mem hX.2 hc)
    have hmax : |x| ≤ max |(a : ℝ)| |(c : ℝ)| := abs_le_max_abs_abs h1 h2
    by_cases h3 : -3 ≤ a ∧ c ≤ 3
    · simp only [h3.1, h3.2, and_self, ↓reduceIte]
      have e1 : (-3 : ℝ) ≤ a := by exact_mod_cast h3.1
      have e2 : (c : ℝ) ≤ 3 := by exact_mod_cast h3.2
      have ha3 : |(a : ℝ)| ≤ 3 := abs_le.2 ⟨e1, by linarith⟩
      have hc3 : |(c : ℝ)| ≤ 3 := abs_le.2 ⟨by linarith, e2⟩
      have hL : ∀ l, l = (if |c| ≤ |a| then (pt X.lo).lo else (pt X.hi).lo) →
          (toF l).isNaN = false ∧ (toF l).toE ≤ ((sinc x : ℝ) : EReal) := by
        intro l hl; subst hl
        split_ifs with h4
        · have h4' := cast_abs_le h4
          refine ⟨hPa.1.1, hPa.1.2.trans ?_⟩
          exact_mod_cast sinc_le_of_abs (hmax.trans (max_le le_rfl h4')) ha3
        · have h4' : |(a : ℝ)| ≤ |(c : ℝ)| := cast_abs_le (le_of_lt (not_le.1 h4))
          refine ⟨hPc.1.1, hPc.1.2.trans ?_⟩
          exact_mod_cast sinc_le_of_abs (hmax.trans (max_le h4' le_rfl)) hc3
      have hU : ∀ u, u = (if a ≤ 0 ∧ 0 ≤ c then (KI.ofRatInterval 1 1).hi
          else if |a| ≤ |c| then (pt X.lo).hi else (pt X.hi).hi) →
          (toF u).isNaN = false ∧ ((sinc x : ℝ) : EReal) ≤ (toF u).toE := by
        intro u hu; subst hu
        split_ifs with h4 h5
        · have h1m := mem_toSet_iff_toE.1 one_mem
          refine ⟨h1m.2.1, le_trans ?_ h1m.2.2⟩
          exact_mod_cast sinc_le_one x
        · have hnot : ¬((a : ℝ) ≤ 0 ∧ 0 ≤ (c : ℝ)) := by
            rintro ⟨p, q⟩; exact h4 ⟨by exact_mod_cast p, by exact_mod_cast q⟩
          have hm : |(a : ℝ)| ≤ |x| := by
            have := min_abs_le h1 h2 hnot
            rwa [min_eq_left (cast_abs_le h5)] at this
          refine ⟨hPa.2.1, le_trans ?_ hPa.2.2⟩
          exact_mod_cast sinc_le_of_abs hm (hmax.trans (max_le ha3 hc3))
        · have hnot : ¬((a : ℝ) ≤ 0 ∧ 0 ≤ (c : ℝ)) := by
            rintro ⟨p, q⟩; exact h4 ⟨by exact_mod_cast p, by exact_mod_cast q⟩
          have hm : |(c : ℝ)| ≤ |x| := by
            have := min_abs_le h1 h2 hnot
            rwa [min_eq_right (cast_abs_le (le_of_lt (not_le.1 h5)))] at this
          refine ⟨hPc.2.1, le_trans ?_ hPc.2.2⟩
          exact_mod_cast sinc_le_of_abs hm (hmax.trans (max_le ha3 hc3))
      exact mem_toSet_iff_toE.2 ⟨hL _ rfl, hU _ rfl⟩
    · simp only [h3, ↓reduceIte]
      split_ifs with h4
      · have hx0 : x ≠ 0 := by
          rcases h4 with h4 | h4
          · have : (0 : ℝ) < a := by exact_mod_cast h4
            exact (by linarith : 0 < x).ne'
          · have : (c : ℝ) < 0 := by exact_mod_cast h4
            exact (by linarith : x < 0).ne
        rw [sinc_of_ne_zero hx0]
        simpa [g, IExpr.denote] using denote_mem_evalK hX hx g
      · exact mem_pm1 x
  · exact mem_pm1 x

/-! ### `sincD1` kernel enclosure -/

/-- Closed-form `(x cos x - sin x)/x²` (used away from `0`). -/
def g1 : IExpr := .div (.sub (.mul (.var 0) (.cos (.var 0))) (.sin (.var 0))) (.pow (.var 0) 2)

/-- Taylor polynomial `-x/3 + x³/30 - x⁵/840 + x⁷/45360`. -/
def p1E : IExpr :=
  .add (.sub (.add (.mul (.rat (-1 / 3)) (.var 0)) (.mul (.rat (1 / 30)) (.pow (.var 0) 3)))
    (.mul (.rat (1 / 840)) (.pow (.var 0) 5))) (.mul (.rat (1 / 45360)) (.pow (.var 0) 7))

/-- `[-2, 2]` fallback bound for `sincD1`. -/
def pm2 : KI := KI.ofRatInterval (-2) 2

theorem sincD1_abs_le_two (x : ℝ) : |sincD1 x| ≤ 2 := by
  by_cases hx : |x| ≤ 1
  · have h := sincD1_taylor_err x
    have habs : |x| ≤ 1 := hx
    have h1 : |-x / 3 + x ^ 3 / 30 - x ^ 5 / 840 + x ^ 7 / 45360| ≤ 1 := by
      have hx1 : -1 ≤ x ∧ x ≤ 1 := abs_le.1 habs
      have hp3 : |x ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) habs
      have hp5 : |x ^ 5| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) habs
      have hp7 : |x ^ 7| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) habs
      have h3 := abs_le.1 hp3; have h5 := abs_le.1 hp5; have h7 := abs_le.1 hp7
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hp9 : |x| ^ 9 / 3991680 ≤ 1 := by
      have := pow_le_one₀ (n := 9) (abs_nonneg x) habs; linarith
    have := abs_sub_abs_le_abs_sub (sincD1 x) (-x / 3 + x ^ 3 / 30 - x ^ 5 / 840 + x ^ 7 / 45360)
    linarith
  · push Not at hx
    have hx0 : x ≠ 0 := fun h => by rw [h, abs_zero] at hx; linarith
    simp only [sincD1, hx0, ↓reduceIte, abs_div, abs_pow]
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < |x|))]
    have h1 : |x * cos x - sin x| ≤ |x| + 1 := by
      calc |x * cos x - sin x| ≤ |x * cos x| + |sin x| := abs_sub _ _
        _ = |x| * |cos x| + |sin x| := by rw [abs_mul]
        _ ≤ |x| * 1 + 1 := by gcongr; exact abs_cos_le_one x; exact abs_sin_le_one x
        _ = |x| + 1 := by ring
    nlinarith

theorem mem_pm2 (x : ℝ) : sincD1 x ∈ (toI pm2).toSet := by
  unfold pm2; rw [(KF.ofRatInterval_toI _ _).1]
  have h := abs_le.1 (sincD1_abs_le_two x)
  apply mem_toSet_ofRatInterval <;> push_cast <;> linarith

/-- Enclosure of `sincD1`: Taylor polynomial `± |X|⁹/3991680` on `[-1, 1]`,
`(x cos x - sin x)/x²` away from `0`, `[-2, 2]` otherwise. -/
def evK1 (X : KI) : KI :=
  match ratOfBits X.lo, ratOfBits X.hi with
  | some a, some c =>
    if -1 ≤ a ∧ c ≤ 1 then
      let m := max |a| |c|
      let err := m ^ 9 / 3991680
      KI.add (evalK [X] p1E) (KI.ofRatInterval (-err) err)
    else if 0 < a ∨ c < 0 then evalK [X] g1
    else pm2
  | _, _ => pm2

theorem evK1_mem {X : KI} (hX : WF X) (hlo : isNaN X.lo = false) (hhi : isNaN X.hi = false)
    {x : ℝ} (hx : x ∈ (toI X).toSet) : sincD1 x ∈ (toI (evK1 X)).toSet := by
  unfold evK1
  split
  · rename_i a c ha hc
    have h1 : (a : ℝ) ≤ x := le_of_mem_lo hX hlo ha hx
    have h2 : x ≤ (c : ℝ) := ge_of_mem_hi hX hhi hc hx
    split_ifs with h3 h4
    · have hp := denote_mem_evalK hX hx p1E
      have hwfP : WF (evalK [X] p1E) := (evalK_toI (by simpa using hX) p1E).2
      have hmax : |x| ≤ ((max |a| |c| : ℚ) : ℝ) := by
        have hm := abs_le_max_abs_abs h1 h2
        push_cast; exact hm
      have herr : |sincD1 x - (-x / 3 + x ^ 3 / 30 - x ^ 5 / 840 + x ^ 7 / 45360)| ≤
          (((max |a| |c|) ^ 9 / 3991680 : ℚ) : ℝ) := by
        calc _ ≤ |x| ^ 9 / 3991680 := sincD1_taylor_err x
          _ ≤ ((max |a| |c| : ℚ) : ℝ) ^ 9 / 3991680 := by
              gcongr
          _ = _ := by push_cast; rfl
      have hE : sincD1 x - (-x / 3 + x ^ 3 / 30 - x ^ 5 / 840 + x ^ 7 / 45360) ∈
          (toI (KI.ofRatInterval (-((max |a| |c|) ^ 9 / 3991680)) ((max |a| |c|) ^ 9 / 3991680))).toSet := by
        rw [(KF.ofRatInterval_toI _ _).1]
        have hb := abs_le.1 herr
        push_cast at hb
        apply mem_toSet_ofRatInterval <;> push_cast <;> linarith
      have hadd := add_mem_toSet hp hE
      rw [← add_toI hwfP (KF.ofRatInterval_toI _ _).2] at hadd
      have heq : p1E.denote [x] + (sincD1 x - (-x / 3 + x ^ 3 / 30 - x ^ 5 / 840 + x ^ 7 / 45360)) =
          sincD1 x := by
        simp only [p1E, IExpr.denote, List.getD_cons_zero]; push_cast; ring
      rwa [heq] at hadd
    · have hx0 : x ≠ 0 := by
        rcases h4 with h4 | h4
        · have : (0 : ℝ) < a := by exact_mod_cast h4
          exact (by linarith : 0 < x).ne'
        · have : (c : ℝ) < 0 := by exact_mod_cast h4
          exact (by linarith : x < 0).ne
      simp only [sincD1, hx0, ↓reduceIte]
      simpa [g1, IExpr.denote] using denote_mem_evalK hX hx g1
    · exact mem_pm2 x
  · exact mem_pm2 x

/-! ### `sincD2` kernel enclosure -/

/-- Closed-form `((2 - x²) sin x - 2 x cos x)/x³` (used away from `0`). -/
def g2E : IExpr :=
  .div (.sub (.mul (.sub (.rat 2) (.pow (.var 0) 2)) (.sin (.var 0)))
    (.mul (.mul (.rat 2) (.var 0)) (.cos (.var 0)))) (.pow (.var 0) 3)

/-- Taylor polynomial `-1/3 + x²/10 - x⁴/168 + x⁶/6480`. -/
def p2E : IExpr :=
  .add (.sub (.add (.rat (-1 / 3)) (.mul (.rat (1 / 10)) (.pow (.var 0) 2)))
    (.mul (.rat (1 / 168)) (.pow (.var 0) 4))) (.mul (.rat (1 / 6480)) (.pow (.var 0) 6))

/-- `[-5, 5]` fallback bound for `sincD2`. -/
def pm5 : KI := KI.ofRatInterval (-5) 5

theorem sincD2_abs_le_five (x : ℝ) : |sincD2 x| ≤ 5 := by
  by_cases hx : |x| ≤ 1
  · obtain ⟨h1, h2⟩ := sincD2_taylor_bounds x
    have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    have hx4 : x ^ 4 ≤ 1 := by nlinarith [sq_nonneg x]
    have hx6 : x ^ 6 ≤ 1 := by nlinarith [sq_nonneg (x ^ 2)]
    have hx8 : x ^ 8 ≤ 1 := by nlinarith [sq_nonneg (x ^ 3)]
    exact abs_le.2 ⟨by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), sq_nonneg (x ^ 3), sq_nonneg (x ^ 4)],
      by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), sq_nonneg (x ^ 3), sq_nonneg (x ^ 4)]⟩
  · push Not at hx
    have hx0 : x ≠ 0 := fun h => by rw [h, abs_zero] at hx; linarith
    simp only [sincD2, hx0, ↓reduceIte, abs_div, abs_pow]
    rw [div_le_iff₀ (pow_pos (by linarith : 0 < |x|) 3)]
    have h1 : |(2 - x ^ 2) * sin x - 2 * x * cos x| ≤ 2 + |x| ^ 2 + 2 * |x| := by
      calc |(2 - x ^ 2) * sin x - 2 * x * cos x|
          ≤ |(2 - x ^ 2) * sin x| + |2 * x * cos x| := abs_sub _ _
        _ = |2 - x ^ 2| * |sin x| + 2 * |x| * |cos x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ |2 - x ^ 2| * 1 + 2 * |x| * 1 := by
            gcongr; exact abs_sin_le_one x; exact abs_cos_le_one x
        _ ≤ (2 + |x| ^ 2) + 2 * |x| := by
            have h2 : |2 - x ^ 2| ≤ 2 + |x| ^ 2 := by
              calc |2 - x ^ 2| ≤ |2| + |x ^ 2| := abs_sub _ _
                _ = 2 + |x| ^ 2 := by rw [abs_of_pos (by norm_num), abs_pow]
            linarith
    have h2 : 2 + |x| ^ 2 + 2 * |x| ≤ 5 * |x| ^ 3 := by nlinarith
    linarith

theorem mem_pm5 (x : ℝ) : sincD2 x ∈ (toI pm5).toSet := by
  unfold pm5; rw [(KF.ofRatInterval_toI _ _).1]
  have h := abs_le.1 (sincD2_abs_le_five x)
  apply mem_toSet_ofRatInterval <;> push_cast <;> linarith

/-- Enclosure of `sincD2`: Taylor polynomial `- [0, |X|⁸/443520]` on `[-1, 1]`,
closed form away from `0`, `[-5, 5]` otherwise. -/
def evK2 (X : KI) : KI :=
  match ratOfBits X.lo, ratOfBits X.hi with
  | some a, some c =>
    if -1 ≤ a ∧ c ≤ 1 then
      let m := max |a| |c|
      let err := m ^ 8 / 443520
      KI.add (evalK [X] p2E) (KI.ofRatInterval (-err) 0)
    else if 0 < a ∨ c < 0 then evalK [X] g2E
    else pm5
  | _, _ => pm5

theorem evK2_mem {X : KI} (hX : WF X) (hlo : isNaN X.lo = false) (hhi : isNaN X.hi = false)
    {x : ℝ} (hx : x ∈ (toI X).toSet) : sincD2 x ∈ (toI (evK2 X)).toSet := by
  unfold evK2
  split
  · rename_i a c ha hc
    have h1 : (a : ℝ) ≤ x := le_of_mem_lo hX hlo ha hx
    have h2 : x ≤ (c : ℝ) := ge_of_mem_hi hX hhi hc hx
    split_ifs with h3 h4
    · have hp := denote_mem_evalK hX hx p2E
      have hwfP : WF (evalK [X] p2E) := (evalK_toI (by simpa using hX) p2E).2
      have hmax : |x| ≤ ((max |a| |c| : ℚ) : ℝ) := by
        have hm := abs_le_max_abs_abs h1 h2; push_cast; exact hm
      obtain ⟨ht1, ht2⟩ := sincD2_taylor_bounds x
      have hx8 : x ^ 8 ≤ ((max |a| |c| : ℚ) : ℝ) ^ 8 := by
        rw [← (by decide : Even 8).pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg x) hmax 8
      have hE : sincD2 x - (-1 / 3 + x ^ 2 / 10 - x ^ 4 / 168 + x ^ 6 / 6480) ∈
          (toI (KI.ofRatInterval (-((max |a| |c|) ^ 8 / 443520)) 0)).toSet := by
        rw [(KF.ofRatInterval_toI _ _).1]
        push_cast at hx8
        apply mem_toSet_ofRatInterval <;> push_cast <;> linarith
      have hadd := add_mem_toSet hp hE
      rw [← add_toI hwfP (KF.ofRatInterval_toI _ _).2] at hadd
      have heq : p2E.denote [x] + (sincD2 x - (-1 / 3 + x ^ 2 / 10 - x ^ 4 / 168 + x ^ 6 / 6480)) =
          sincD2 x := by
        simp only [p2E, IExpr.denote, List.getD_cons_zero]; push_cast; ring
      rwa [heq] at hadd
    · have hx0 : x ≠ 0 := by
        rcases h4 with h4 | h4
        · have : (0 : ℝ) < a := by exact_mod_cast h4
          exact (by linarith : 0 < x).ne'
        · have : (c : ℝ) < 0 := by exact_mod_cast h4
          exact (by linarith : x < 0).ne
      simp only [sincD2, hx0, ↓reduceIte]
      simpa [g2E, IExpr.denote] using denote_mem_evalK hX hx g2E
    · exact mem_pm5 x
  · exact mem_pm5 x

/-- `0 ∉ X` domain test (used for `sincD2`'s 3rd derivative). -/
def domKNe (X : KI) : Bool :=
  match ratOfBits X.lo, ratOfBits X.hi with
  | some a, some c => decide (0 < a) || decide (c < 0)
  | _, _ => false

theorem domKNe_sound {X : KI} (hX : WF X) (hlo : isNaN X.lo = false) (hhi : isNaN X.hi = false)
    (h : domKNe X = true) {x : ℝ} (hx : x ∈ (toI X).toSet) : x ≠ 0 := by
  unfold domKNe at h
  split at h
  · rename_i a c ha hc
    have h1 := le_of_mem_lo hX hlo ha hx
    have h2 := ge_of_mem_hi hX hhi hc hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have : (0 : ℝ) < a := by exact_mod_cast h
      exact (by linarith : 0 < x).ne'
    · have : (c : ℝ) < 0 := by exact_mod_cast h
      exact (by linarith : x < 0).ne
  · simp at h

/-- Third derivative template `((6x - x³) cos x + (3x² - 6) sin x) / x⁴` (for `x ≠ 0`). -/
def sincD3Expr : IExpr :=
  .div (.add (.mul (.sub (.mul (.rat 6) (.var 0)) (.pow (.var 0) 3)) (.cos (.var 0)))
    (.mul (.sub (.mul (.rat 3) (.pow (.var 0) 2)) (.rat 6)) (.sin (.var 0)))) (.pow (.var 0) 4)

end RealFP.Sinc

namespace RealFP
open Sinc

/-- The kernel implementation of `sincD2` (second derivative of `Real.sinc`). -/
def sincD2Ext : ExtFn where
  name := "sinc''"
  evK := Sinc.evK2
  domK := Sinc.domKNe
  deriv := sincD3Expr

/-- Registers `sincD2` (smooth enclosure everywhere, derivative away from `0`). -/
@[realfp_fn] theorem sincD2_sound : ExtSound sincD2 (fun x => x ≠ 0) sincD2Ext where
  enc _ hX hlo hhi _ _ hx := evK2_mem hX hlo hhi hx
  dom _ hX hlo hhi h _ hx := domKNe_sound hX hlo hhi h hx
  deriv_extFree := rfl
  deriv x hx := by
    simpa [sincD2Ext, sincD3Expr, IExpr.denoteB] using hasDerivAt_sincD2_ne hx

/-- The kernel implementation of `sincD1` (first derivative of `Real.sinc`, smooth everywhere). -/
def sincD1Ext : ExtFn where
  name := "sinc'"
  evK := Sinc.evK1
  domK := fun _ => true
  deriv := .ext (extKey ``sincD2Ext) sincD2Ext.deriv (.var 0)

/-- Registers `sincD1` with smooth derivative `sincD2` everywhere on `ℝ`. -/
@[realfp_fn] theorem sincD1_sound :
    ExtSoundDep sincD1 (fun _ => True) sincD1Ext (extKey ``sincD2Ext) sincD2 where
  enc _ hX hlo hhi _ _ hx := evK1_mem hX hlo hhi hx
  dom _ _ _ _ _ _ _ := trivial
  deriv_eq := ⟨sincD2Ext.deriv, rfl⟩
  deriv x _ := hasDerivAt_sincD1 x

/-- The kernel implementation of `Real.sinc` (smooth everywhere, including across `0`). -/
def sincExt : ExtFn where
  name := "sinc"
  evK := Sinc.evK
  domK := fun _ => true
  deriv := .ext (extKey ``sincD1Ext) sincD1Ext.deriv (.var 0)

/-- Registers `Real.sinc` for all realfp tactics, smoothly everywhere on `ℝ` including `0`. -/
@[realfp_fn] theorem sinc_sound :
    ExtSoundDep sinc (fun _ => True) sincExt (extKey ``sincD1Ext) sincD1 where
  enc _ hX hlo hhi _ _ hx := evK_mem hX hlo hhi hx
  dom _ _ _ _ _ _ _ := trivial
  deriv_eq := ⟨sincD1Ext.deriv, rfl⟩
  deriv x _ := hasDerivAt_sinc x

end RealFP
