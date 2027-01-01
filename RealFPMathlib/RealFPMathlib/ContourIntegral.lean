/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Certified contour integral enclosures for circles (`circleIntegral`) and rectangles
(`rectIntegral`), reducing real and imaginary parts to 1D `intervalIntegral`s on
rational endpoints so `integral_bound` certifies them in kernel mode with standard
axioms only.
-/
import Mathlib.MeasureTheory.Integral.CircleIntegral
import RealFPMathlib.IntegralTactic

open Complex MeasureTheory Set Filter

namespace RealFP.ContourIntegral

/-! ## 1. Circle integral reduction to `[0, 1]` -/

/-- Real-parameterized point on the circle `C(c, R)` at normalized parameter `t ∈ [0, 1]`. -/
noncomputable def circlePt (c : ℂ) (R t : ℝ) : ℂ :=
  c + ((R * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
    ((R * Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I

theorem circleMap_eq_circlePt (c : ℂ) (R t : ℝ) :
    circleMap c R (2 * Real.pi * t) = circlePt c R t := by
  simp only [circleMap, circlePt, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private theorem deriv_circleMap_eq (c : ℂ) (R θ : ℝ) :
    deriv (circleMap c R) θ =
      ((-(R * Real.sin θ) : ℝ) : ℂ) + ((R * Real.cos θ : ℝ) : ℂ) * Complex.I := by
  rw [deriv_circleMap, circleMap_zero, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem circleIntegrable_iff_integrable (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : CircleIntegrable f c R) :
    IntervalIntegrable (fun θ : ℝ => deriv (circleMap c R) θ * f (circleMap c R θ))
      volume 0 (2 * Real.pi) := by
  have h := hf.out
  simpa [smul_eq_mul, mul_comm] using h

private theorem intervalIntegral_re_eq {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..b, g x).re = ∫ x in a..b, (g x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm hg).symm

private theorem intervalIntegral_im_eq {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..b, g x).im = ∫ x in a..b, (g x).im :=
  (Complex.imCLM.intervalIntegral_comp_comm hg).symm

private theorem intervalIntegrable_re {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x => (g x).re) volume a b :=
  ⟨Complex.reCLM.integrable_comp hg.1, Complex.reCLM.integrable_comp hg.2⟩

private theorem intervalIntegrable_im {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x => (g x).im) volume a b :=
  ⟨Complex.imCLM.integrable_comp hg.1, Complex.imCLM.integrable_comp hg.2⟩

/-- Exact formula for the real part of `∮ z in C(c, R), f z` as a 1D integral on `[0, 1]`. -/
theorem circleIntegral_re_eq (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : CircleIntegrable f c R) :
    (∮ z in C(c, R), f z).re =
      ∫ t in (0 : ℝ)..1,
        (2 * Real.pi * R) *
          (-((f (circlePt c R t)).re * Real.sin (2 * Real.pi * t) +
             (f (circlePt c R t)).im * Real.cos (2 * Real.pi * t))) := by
  have hint := circleIntegrable_iff_integrable f c R hf
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap c R) θ * f (circleMap c R θ)).re = _
  rw [intervalIntegral_re_eq hint]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fun θ : ℝ => (deriv (circleMap c R) θ * f (circleMap c R θ)).re)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (2 * Real.pi)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [deriv_circleMap_eq, circleMap_eq_circlePt,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
    Complex.add_im, Complex.ofReal_im, Complex.I_im, mul_zero,
    sub_zero, add_zero, zero_add, mul_one]
  ring

/-- Exact formula for the imaginary part of `∮ z in C(c, R), f z` as a 1D integral on `[0, 1]`. -/
theorem circleIntegral_im_eq (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : CircleIntegrable f c R) :
    (∮ z in C(c, R), f z).im =
      ∫ t in (0 : ℝ)..1,
        (2 * Real.pi * R) *
          ((f (circlePt c R t)).re * Real.cos (2 * Real.pi * t) -
           (f (circlePt c R t)).im * Real.sin (2 * Real.pi * t)) := by
  have hint := circleIntegrable_iff_integrable f c R hf
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap c R) θ * f (circleMap c R θ)).im = _
  rw [intervalIntegral_im_eq hint]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fun θ : ℝ => (deriv (circleMap c R) θ * f (circleMap c R θ)).im)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (2 * Real.pi)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [deriv_circleMap_eq, circleMap_eq_circlePt,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
    Complex.add_im, Complex.ofReal_im, Complex.I_im, mul_zero,
    sub_zero, add_zero, zero_add, mul_one]
  ring

/-- Helper: `ContinuousOn f (Metric.sphere c |R|)` implies `CircleIntegrable f c R`. -/
theorem circleIntegrable_of_continuousOn {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ContinuousOn f (Metric.sphere c |R|)) : CircleIntegrable f c R :=
  hf.circleIntegrable'

/-! ## 2. Counterclockwise rectangle contour integral -/

/-- Counterclockwise contour integral of `f : ℂ → ℂ` around the boundary of the rectangle
`[x₀, x₁] × [y₀, y₁]`:
`∫_{x₀}^{x₁} f(x + i y₀) dx + i ∫_{y₀}^{y₁} f(x₁ + i y) dy
 - ∫_{x₀}^{x₁} f(x + i y₁) dx - i ∫_{y₀}^{y₁} f(x₀ + i y) dy`. -/
noncomputable def rectIntegral (f : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  (∫ x in x₀..x₁, f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) +
  Complex.I * (∫ y in y₀..y₁, f ((x₁ : ℂ) + (y : ℂ) * Complex.I)) -
  (∫ x in x₀..x₁, f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) -
  Complex.I * (∫ y in y₀..y₁, f ((x₀ : ℂ) + (y : ℂ) * Complex.I))

/-- Real part of `rectIntegral f x₀ x₁ y₀ y₁` combined into one `x`-integral and one `y`-integral. -/
theorem rectIntegral_re_eq (f : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ)
    (hbot : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) volume x₀ x₁)
    (hrt  : IntervalIntegrable (fun y : ℝ => f ((x₁ : ℂ) + (y : ℂ) * Complex.I)) volume y₀ y₁)
    (htop : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) volume x₀ x₁)
    (hlft : IntervalIntegrable (fun y : ℝ => f ((x₀ : ℂ) + (y : ℂ) * Complex.I)) volume y₀ y₁) :
    (rectIntegral f x₀ x₁ y₀ y₁).re =
      (∫ x in x₀..x₁, (f ((x : ℂ) + (y₀ : ℂ) * Complex.I)).re -
                        (f ((x : ℂ) + (y₁ : ℂ) * Complex.I)).re) +
      (∫ y in y₀..y₁, (f ((x₀ : ℂ) + (y : ℂ) * Complex.I)).im -
                        (f ((x₁ : ℂ) + (y : ℂ) * Complex.I)).im) := by
  rw [intervalIntegral.integral_sub (intervalIntegrable_re hbot) (intervalIntegrable_re htop),
      intervalIntegral.integral_sub (intervalIntegrable_im hlft) (intervalIntegrable_im hrt)]
  simp only [rectIntegral, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    intervalIntegral_re_eq hbot, intervalIntegral_re_eq htop,
    intervalIntegral_im_eq hrt, intervalIntegral_im_eq hlft]
  ring

/-- Imaginary part of `rectIntegral f x₀ x₁ y₀ y₁` combined into one `x`-integral and one `y`-integral. -/
theorem rectIntegral_im_eq (f : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ)
    (hbot : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) volume x₀ x₁)
    (hrt  : IntervalIntegrable (fun y : ℝ => f ((x₁ : ℂ) + (y : ℂ) * Complex.I)) volume y₀ y₁)
    (htop : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) volume x₀ x₁)
    (hlft : IntervalIntegrable (fun y : ℝ => f ((x₀ : ℂ) + (y : ℂ) * Complex.I)) volume y₀ y₁) :
    (rectIntegral f x₀ x₁ y₀ y₁).im =
      (∫ x in x₀..x₁, (f ((x : ℂ) + (y₀ : ℂ) * Complex.I)).im -
                        (f ((x : ℂ) + (y₁ : ℂ) * Complex.I)).im) +
      (∫ y in y₀..y₁, (f ((x₁ : ℂ) + (y : ℂ) * Complex.I)).re -
                        (f ((x₀ : ℂ) + (y : ℂ) * Complex.I)).re) := by
  rw [intervalIntegral.integral_sub (intervalIntegrable_im hbot) (intervalIntegrable_im htop),
      intervalIntegral.integral_sub (intervalIntegrable_re hrt) (intervalIntegrable_re hlft)]
  simp only [rectIntegral, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    intervalIntegral_im_eq hbot, intervalIntegral_im_eq htop,
    intervalIntegral_re_eq hrt, intervalIntegral_re_eq hlft]
  ring

/-- Helper: `ContinuousOn` on an edge implies `IntervalIntegrable`. -/
theorem intervalIntegrable_of_continuousOn_edge {g : ℝ → ℂ} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) : IntervalIntegrable g volume a b :=
  hg.intervalIntegrable

end RealFP.ContourIntegral
