import RealFPMathlib.Pow
import RealFPMathlib.Matrix
import RealFPMathlib.Unbounded
import RealFPGridX.ArgMod2

/-! # Soundness of `Interval64.argMod2` (format 5)

`argMod2_mem`: if `argMod2 Y X = some A`, `x ∈ X`, `y ∈ Y`, then some `arg (x + y i) + 2πk`
(`k : ℤ`) lies in `A`. Each chart writes `x + y i = r · exp (θ i)` with `r > 0` and `θ` the chart's
real value, and Mathlib's `Complex.arg_exp_mul_I` gives `arg = toIocMod 2π (−π) θ`. -/

open Interval64 Interval64.Spec Complex

namespace RealFP.Grid

theorem neg_of_mem_hi {R : Interval64} {x : ℝ} (hx : x ∈ R) (h : R.hi < (0 : Float)) : x < 0 := by
  obtain ⟨-, ⟨hh, hh'⟩⟩ := mem_toSet_iff_toE.1 hx
  have : R.hi.toE < (0 : EReal) := (lt_zero_iff_toE hh).1 h
  exact EReal.coe_neg'.1 (lt_of_le_of_lt hh' this)

/-- Polar form gives the argument up to a multiple of `2π`. -/
theorem arg_polar {x y r θ : ℝ} (hr : 0 < r) (hx : x = r * Real.cos θ) (hy : y = r * Real.sin θ) :
    ∃ k : ℤ, Complex.arg ((x : ℂ) + (y : ℂ) * I) + k * (2 * Real.pi) = θ := by
  have hz : ((x : ℂ) + (y : ℂ) * I) = (r : ℂ) * exp ((θ : ℂ) * I) := by
    rw [exp_mul_I, hx, hy]; push_cast
    rw [← ofReal_cos, ← ofReal_sin]; ring
  rw [hz, arg_ofReal_mul hr, arg_exp_mul_I, toIocMod]
  exact ⟨toIocDiv Real.two_pi_pos (-Real.pi) θ, by simp [zsmul_eq_mul]⟩

theorem sqrt_one_add_pos (t : ℝ) : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem sqrt_one_add_ne (t : ℝ) : √(1 + t ^ 2) ≠ 0 := (sqrt_one_add_pos t).ne'

/-- `y / x ∈ Y * inv X` (the quotient `argMod2` uses). -/
theorem qmem {X Y : Interval64} {x y : ℝ} (hy : y ∈ Y) (hx : x ∈ X) (hx0 : x ≠ 0) :
    y / x ∈ (Y * inv X).toSet := by
  rw [div_eq_mul_inv]; exact RealFP.mem_toSet_mul hy (RealFP.mem_inv hx hx0)

/-- **Soundness of `argMod2`.** -/
theorem argMod2_mem {X Y A : Interval64} {x y : ℝ} (h : argMod2 Y X = some A) (hx : x ∈ X)
    (hy : y ∈ Y) : ∃ k : ℤ, Complex.arg ((x : ℂ) + (y : ℂ) * I) + k * (2 * Real.pi) ∈ A := by
  unfold argMod2 at h
  split_ifs at h with h1 h2 h3 h4 <;> simp only [Option.some.injEq] at h <;> subst h
  · -- x > 0: θ = arctan (y / x)
    have x0 := RealFP.Mat.pos_of_mem_lo hx h1
    have hm : Real.arctan (y / x) ∈ atan (Y * inv X) :=
      RealFP.InvTrig.atan_mem_toSet ((qmem hy hx x0.ne'))
    obtain ⟨k, hk⟩ := arg_polar (x := x) (y := y) (r := x * √(1 + (y / x) ^ 2)) (θ := Real.arctan (y / x))
      (mul_pos x0 (sqrt_one_add_pos _))
      (by rw [Real.cos_arctan]; (have hs := sqrt_one_add_ne (y / x); generalize √(1 + (y / x) ^ 2) = s at hs ⊢; field_simp))
      (by rw [Real.sin_arctan]; (have hs := sqrt_one_add_ne (y / x); generalize √(1 + (y / x) ^ 2) = s at hs ⊢; field_simp))
    exact ⟨k, hk ▸ hm⟩
  · -- x < 0: θ = arctan (y / x) + π
    have x0 := neg_of_mem_hi hx h2
    have hm : Real.arctan (y / x) + Real.pi ∈ atan (Y * inv X) + pi :=
      RealFP.add_mem_toSet (RealFP.InvTrig.atan_mem_toSet ((qmem hy hx x0.ne)))
        RealFP.InvTrig.pi_mem_toSet
    obtain ⟨k, hk⟩ := arg_polar (x := x) (y := y) (r := -x * √(1 + (y / x) ^ 2)) (θ := Real.arctan (y / x) + Real.pi)
      (mul_pos (neg_pos.2 x0) (sqrt_one_add_pos _))
      (by rw [Real.cos_add_pi, Real.cos_arctan]; (have hs := sqrt_one_add_ne (y / x); generalize √(1 + (y / x) ^ 2) = s at hs ⊢; field_simp [x0.ne]))
      (by rw [Real.sin_add_pi, Real.sin_arctan]; (have hs := sqrt_one_add_ne (y / x); generalize √(1 + (y / x) ^ 2) = s at hs ⊢; field_simp [x0.ne]))
    exact ⟨k, hk ▸ hm⟩
  · -- y > 0: θ = π/2 − arctan (x / y)
    have y0 := RealFP.Mat.pos_of_mem_lo hy h3
    have hm : Real.pi / 2 - Real.arctan (x / y) ∈ halfPi - atan (X * inv Y) :=
      RealFP.sub_mem_toSet RealFP.InvTrig.halfPi_mem_toSet
        (RealFP.InvTrig.atan_mem_toSet ((qmem hx hy y0.ne')))
    obtain ⟨k, hk⟩ := arg_polar (x := x) (y := y) (r := y * √(1 + (x / y) ^ 2))
      (θ := Real.pi / 2 - Real.arctan (x / y)) (mul_pos y0 (sqrt_one_add_pos _))
      (by rw [Real.cos_pi_div_two_sub, Real.sin_arctan]; (have hs := sqrt_one_add_ne (x / y); generalize √(1 + (x / y) ^ 2) = s at hs ⊢; field_simp))
      (by rw [Real.sin_pi_div_two_sub, Real.cos_arctan]; (have hs := sqrt_one_add_ne (x / y); generalize √(1 + (x / y) ^ 2) = s at hs ⊢; field_simp))
    exact ⟨k, hk ▸ hm⟩
  · -- y < 0: θ = π/2 − arctan (x / y) − π
    have y0 := neg_of_mem_hi hy h4
    have hm : Real.pi / 2 - Real.arctan (x / y) - Real.pi ∈ halfPi - atan (X * inv Y) - pi :=
      RealFP.sub_mem_toSet (RealFP.sub_mem_toSet RealFP.InvTrig.halfPi_mem_toSet
        (RealFP.InvTrig.atan_mem_toSet ((qmem hx hy y0.ne))))
        RealFP.InvTrig.pi_mem_toSet
    obtain ⟨k, hk⟩ := arg_polar (x := x) (y := y) (r := -y * √(1 + (x / y) ^ 2))
      (θ := Real.pi / 2 - Real.arctan (x / y) - Real.pi) (mul_pos (neg_pos.2 y0) (sqrt_one_add_pos _))
      (by rw [Real.cos_sub_pi, Real.cos_pi_div_two_sub, Real.sin_arctan]
          (have hs := sqrt_one_add_ne (x / y); generalize √(1 + (x / y) ^ 2) = s at hs ⊢; field_simp [y0.ne]))
      (by rw [Real.sin_sub_pi, Real.sin_pi_div_two_sub, Real.cos_arctan]
          (have hs := sqrt_one_add_ne (x / y); generalize √(1 + (x / y) ^ 2) = s at hs ⊢; field_simp [y0.ne]))
    exact ⟨k, hk ▸ hm⟩

end RealFP.Grid
