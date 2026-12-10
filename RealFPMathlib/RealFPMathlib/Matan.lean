/-
Flyspeck's `matan` (the real function behind `IExpr.matan`):

  `matan x = arctan (√x) / √x` for `x > 0`, `1` for `x = 0`, `artanh (√-x) / √-x` for `x < 0`.

It is analytic on `x > -1`, with `matan x = ∑ (-x)^k / (2k+1)` for `|x| < 1` (`hasSum_matan`).
Convention for `x ≤ -1`: the same formula with Mathlib's `Real.artanh` and `Real.sqrt` (junk
values: `matan (-1) = 0`); the interval enclosure (`Interval64.KF.matanK`) is the whole line
there, so no result depends on these values.

Proved here: the series (`hasSum_matan`), its remainder bound (`abs_matan_sub_le`), the integral
form on `x ≥ 0` (`matan_eq_integral`), monotonicity (`matan_antitoneOn`: decreasing on
`(-1, ∞)`) and `0 ≤ matan x` for `x > -1`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open Real

noncomputable section

namespace RealFP

/-- Flyspeck's `matan`. -/
def matan (x : ℝ) : ℝ :=
  if 0 < x then arctan (√x) / √x
  else if x = 0 then 1
  else artanh (√(-x)) / √(-x)

theorem matan_zero : matan 0 = 1 := by simp [matan]

theorem matan_of_pos {x : ℝ} (h : 0 < x) : matan x = arctan (√x) / √x := by
  simp [matan, h]

theorem matan_of_neg {x : ℝ} (h : x < 0) : matan x = artanh (√(-x)) / √(-x) := by
  simp [matan, not_lt.2 h.le, h.ne]

/-- `artanh s / s` as `log ((1 + s) / (1 - s)) / (2 s)`. -/
theorem matan_of_neg' {x : ℝ} (h : x < 0) (h1 : -1 < x) :
    matan x = Real.log ((1 + √(-x)) * (1 - √(-x))⁻¹) * (2 * √(-x))⁻¹ := by
  have hs0 : 0 ≤ √(-x) := Real.sqrt_nonneg _
  have hs1 : √(-x) < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  rw [matan_of_neg h, artanh_eq_half_log ⟨by linarith, hs1.le⟩, div_eq_mul_inv]
  field_simp

/-- The power series of `matan` on `|x| < 1`. -/
theorem hasSum_matan {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (-x) ^ n / (2 * n + 1)) (matan x) := by
  rcases lt_trichotomy x 0 with h | h | h
  · -- `x < 0`: `log (1 + s) - log (1 - s) = 2 ∑ s^(2k+1)/(2k+1)`, `s = √-x`
    have hx1 : -1 < x := by have := neg_abs_le x; linarith
    set s := √(-x) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hs2 : s ^ 2 = -x := Real.sq_sqrt (by linarith)
    have hs1 : s < 1 := by
      rw [hs, show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hl := (Real.hasSum_log_sub_log_of_abs_lt_one (x := s)
      (by rw [abs_of_pos hs0]; exact hs1)).div_const (2 * s)
    have e : matan x = (Real.log (1 + s) - Real.log (1 - s)) / (2 * s) := by
      rw [matan_of_neg h, ← hs, artanh_eq_half_log ⟨by linarith, hs1.le⟩,
        Real.log_div (by linarith) (by linarith)]
      field_simp
    rw [e]
    convert hl using 1
    funext n
    rw [← hs2, ← pow_mul]
    field_simp
    ring
  · subst h
    rw [matan_zero]
    convert hasSum_single (f := fun n : ℕ => (-(0 : ℝ)) ^ n / (2 * n + 1)) 0 _ using 1
    · simp
    · intro n hn; simp [hn]
  · -- `x > 0`: `arctan s = ∑ (-1)^n s^(2n+1)/(2n+1)`, `s = √x`
    set s := √x with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 h
    have hs2 : s ^ 2 = x := Real.sq_sqrt h.le
    have hs1 : s < 1 := by
      rw [hs, show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt h.le (by rw [abs_of_pos h] at hx; exact hx)
    have ha := (Real.hasSum_arctan (x := s) (by rw [Real.norm_eq_abs, abs_of_pos hs0]; exact hs1)).div_const s
    rw [matan_of_pos h]
    convert ha using 1
    funext n
    rw [← hs2, neg_pow, ← pow_mul]
    push_cast
    field_simp
    ring

/-- Remainder of the series: `|matan x - ∑_{k<N} (-x)^k/(2k+1)| ≤ |x|^N / ((2N+1)(1-|x|))`. -/
theorem abs_matan_sub_le {x : ℝ} (hx : |x| < 1) (N : ℕ) :
    |matan x - ∑ n ∈ Finset.range N, (-x) ^ n / (2 * n + 1)| ≤
      |x| ^ N / ((2 * N + 1) * (1 - |x|)) := by
  have ht := (hasSum_nat_add_iff' N).2 (hasSum_matan hx)
  have hg := (hasSum_geometric_of_lt_one (abs_nonneg x) hx).mul_left (|x| ^ N / (2 * N + 1))
  have hb := ht.norm_le_of_bounded hg (fun n => by
    have h1 : (0 : ℝ) < 2 * ((n + N : ℕ) : ℝ) + 1 := by positivity
    have h2 : 2 * (N : ℝ) + 1 ≤ 2 * ((n + N : ℕ) : ℝ) + 1 := by
      push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h1, abs_pow, abs_neg]
    calc |x| ^ (n + N) / (2 * ((n + N : ℕ) : ℝ) + 1) ≤ |x| ^ (n + N) / (2 * N + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      _ = _ := by rw [pow_add]; ring)
  rw [Real.norm_eq_abs] at hb
  calc _ ≤ _ := hb
    _ = _ := by
      have : 0 < 1 - |x| := by linarith
      field_simp

/-- The remainder bound used by the kernel: `N = 18`, `|x| ≤ 1/8`. -/
theorem abs_matan_sub_le18 {x : ℝ} (hx : |x| ≤ 1 / 8) :
    |matan x - ∑ n ∈ Finset.range 18, (-x) ^ n / (2 * n + 1)| ≤ 8 / 259 * x ^ 18 := by
  refine (abs_matan_sub_le (by linarith) 18).trans ?_
  have h18 : |x| ^ 18 = x ^ 18 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
  rw [h18]
  have h0 : 0 ≤ x ^ 18 := by positivity
  have h1 : 0 ≤ |x| := abs_nonneg x
  rw [div_le_iff₀ (by push_cast; nlinarith)]
  push_cast
  nlinarith [mul_nonneg h0 h1]

/-- `matan x = ∫₀¹ dt / (1 + x t²)` for `x ≥ 0`. -/
theorem matan_eq_integral {x : ℝ} (hx : 0 ≤ x) :
    matan x = ∫ t in (0 : ℝ)..1, 1 / (1 + x * t ^ 2) := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp [matan_zero]
  · have hs0 : 0 < √x := Real.sqrt_pos.2 h
    have hs2 : √x ^ 2 = x := Real.sq_sqrt h.le
    have e : (fun t : ℝ => 1 / (1 + x * t ^ 2)) = fun t => (fun u : ℝ => 1 / (1 + u ^ 2)) (√x * t) := by
      funext t; show 1 / (1 + x * t ^ 2) = 1 / (1 + (√x * t) ^ 2); rw [mul_pow, hs2]
    rw [e, intervalIntegral.integral_comp_mul_left (fun u : ℝ => 1 / (1 + u ^ 2)) hs0.ne',
      mul_zero, mul_one]
    have := integral_one_div_one_add_sq (a := 0) (b := √x)
    rw [this, arctan_zero, sub_zero, matan_of_pos h, smul_eq_mul, div_eq_inv_mul]

theorem continuous_matan_integrand {x : ℝ} (hx : 0 ≤ x) : Continuous fun t : ℝ => 1 / (1 + x * t ^ 2) := by
  have hc : Continuous fun t : ℝ => 1 + x * t ^ 2 := by fun_prop
  exact continuous_const.div hc fun t =>
    (by nlinarith [mul_nonneg hx (sq_nonneg t)] : (0 : ℝ) < 1 + x * t ^ 2).ne'

theorem matan_antitoneOn_nonneg : AntitoneOn matan (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  rw [matan_eq_integral hx, matan_eq_integral hy]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_matan_integrand hy).intervalIntegrable _ _)
    ((continuous_matan_integrand hx).intervalIntegrable _ _)
  intro t _
  have h1 : 0 < 1 + x * t ^ 2 := by have := mul_nonneg hx (sq_nonneg t); linarith
  apply one_div_le_one_div_of_le h1
  have := mul_le_mul_of_nonneg_right hxy (sq_nonneg t); linarith

theorem matan_antitoneOn_nonpos : AntitoneOn matan (Set.Ioc (-1) 0) := by
  intro x hx y hy hxy
  have ax : |x| < 1 := abs_lt.2 ⟨hx.1, by linarith [hx.2]⟩
  have ay : |y| < 1 := abs_lt.2 ⟨hy.1, by linarith [hy.2]⟩
  refine hasSum_le (fun n => ?_) (hasSum_matan ay) (hasSum_matan ax)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) n

/-- `matan` is decreasing on `(-1, ∞)`. -/
theorem matan_antitoneOn : AntitoneOn matan (Set.Ioi (-1)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  rcases le_total 0 x with h0 | h0
  · exact matan_antitoneOn_nonneg h0 (h0.trans hxy) hxy
  · rcases le_total y 0 with h1 | h1
    · exact matan_antitoneOn_nonpos ⟨hx, h0⟩ ⟨hy, h1⟩ hxy
    · exact (matan_antitoneOn_nonneg (Set.mem_Ici.2 le_rfl) h1 h1).trans
        (matan_antitoneOn_nonpos ⟨hx, h0⟩ ⟨by norm_num, le_rfl⟩ h0)

theorem matan_nonneg {x : ℝ} (hx : -1 < x) : 0 ≤ matan x := by
  rcases le_total 0 x with h | h
  · rw [matan_eq_integral h]
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    have := mul_nonneg h (sq_nonneg t); positivity
  · have := matan_antitoneOn (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (by norm_num : (-1 : ℝ) < 0)) h
    rw [matan_zero] at this; linarith

end RealFP
