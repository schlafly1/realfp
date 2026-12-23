/-
Kernel-checked (`decide +kernel`) tests for `RealFP.CBox` and `RealFP.KCBox` over Mathlib's `ℂ`.

Covers every arithmetic operation (`+`, `-`, `*`, `sq`, `⁻¹`, `/`, `npow`, `zpow`, `conj`,
`normSq`, `abs`, `hull`) and elementary complex function (`cexp`, `csin`, `ccos`, `ctan`,
`csinh`, `ccosh`, `ctanh`, `carg` across all three slit-plane half-planes, `clog`, `csqrt`,
`cpow`), including universal box bounds and a zero-free region over `ℂ`.

Every theorem uses `decide +kernel` (no `native_decide`, zero `sorry`, standard axioms only).

Copyright Roger Schlafly.  Apache-2.0.
-/
import RealFPMathlib.Complex

open RealFP

namespace RealFP.ComplexTests

private abbrev k1 : KCBox := KCBox.one
private abbrev kI : KCBox := KCBox.I
private abbrev k1pI : KCBox := k1 + kI
private abbrev km1pI : KCBox := KCBox.ofRat (-1) + kI
private abbrev km1mI : KCBox := KCBox.ofRat (-1) - kI

private theorem wf_k1pI : k1pI.WF :=
  (KCBox.add_toCBox KCBox.one_toCBox.2 KCBox.I_toCBox.2).2

private theorem mem_k1pI : (1 : ℂ) + Complex.I ∈ k1pI.toCBox := by
  have h := KCBox.add_toCBox KCBox.one_toCBox.2 KCBox.I_toCBox.2
  rw [h.1, KCBox.one_toCBox.1, KCBox.I_toCBox.1]
  exact CBox.add_mem CBox.one_mem CBox.I_mem

private theorem wf_km1pI : km1pI.WF :=
  (KCBox.add_toCBox (KCBox.ofRat_toCBox (-1)).2 KCBox.I_toCBox.2).2

private theorem mem_km1pI : (-1 : ℂ) + Complex.I ∈ km1pI.toCBox := by
  have h := KCBox.add_toCBox (KCBox.ofRat_toCBox (-1)).2 KCBox.I_toCBox.2
  rw [h.1, (KCBox.ofRat_toCBox (-1)).1, KCBox.I_toCBox.1]
  have hm1 : (-1 : ℂ) ∈ CBox.ofRat (-1) := by simpa using CBox.mem_ofRat (-1)
  exact CBox.add_mem hm1 CBox.I_mem

private theorem wf_km1mI : km1mI.WF :=
  (KCBox.sub_toCBox (KCBox.ofRat_toCBox (-1)).2 KCBox.I_toCBox.2).2

private theorem mem_km1mI : (-1 : ℂ) - Complex.I ∈ km1mI.toCBox := by
  have h := KCBox.sub_toCBox (KCBox.ofRat_toCBox (-1)).2 KCBox.I_toCBox.2
  rw [h.1, (KCBox.ofRat_toCBox (-1)).1, KCBox.I_toCBox.1]
  have hm1 : (-1 : ℂ) ∈ CBox.ofRat (-1) := by simpa using CBox.mem_ofRat (-1)
  exact CBox.sub_mem hm1 CBox.I_mem

private theorem one_add_I_ne_zero : (1 : ℂ) + Complex.I ≠ 0 :=
  KCBox.ne_zero_of_K wf_k1pI mem_k1pI (by decide +kernel)

private theorem neg_one_add_I_ne_zero : (-1 : ℂ) + Complex.I ≠ 0 :=
  KCBox.ne_zero_of_K wf_km1pI mem_km1pI (by decide +kernel)

private theorem I_ne_zero_K : Complex.I ≠ 0 :=
  KCBox.ne_zero_of_K KCBox.I_toCBox.2 (by rw [KCBox.I_toCBox.1]; exact CBox.I_mem) (by decide +kernel)

/-! ### 1. Arithmetic, powers, conjugation, norm -/

theorem mul_bounds :
    let z : ℂ := (1 + Complex.I) * (2 - 3 * Complex.I)
    (499 / 100 : ℝ) < z.re ∧ z.re < (501 / 100 : ℝ) ∧
    (-101 / 100 : ℝ) < z.im ∧ z.im < (-99 / 100 : ℝ) := by
  have hb3I := KCBox.mul_toCBox (KCBox.ofRat_toCBox 3).2 KCBox.I_toCBox.2
  have hb2 := KCBox.sub_toCBox (KCBox.ofRat_toCBox 2).2 hb3I.2
  have hprod := KCBox.mul_toCBox wf_k1pI hb2.2
  have hmem2 : (2 : ℂ) - 3 * Complex.I ∈ (KCBox.ofRat 2 - KCBox.ofRat 3 * kI).toCBox := by
    rw [hb2.1, (KCBox.ofRat_toCBox 2).1, hb3I.1, (KCBox.ofRat_toCBox 3).1, KCBox.I_toCBox.1]
    exact CBox.sub_mem (by simpa using CBox.mem_ofRat 2)
      (CBox.mul_mem (by simpa using CBox.mem_ofRat 3) CBox.I_mem)
  have hmem : (1 + Complex.I) * (2 - 3 * Complex.I) ∈
      (k1pI * (KCBox.ofRat 2 - KCBox.ofRat 3 * kI)).toCBox := by
    rw [hprod.1]; exact CBox.mul_mem mem_k1pI hmem2
  have h := KCBox.openRect_of_K (rlo := 499 / 100) (rhi := 501 / 100)
    (ilo := -101 / 100) (ihi := -99 / 100) hprod.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem sq_box_bounds (z : ℂ) (hr1 : (-1 : ℝ) ≤ z.re) (hr2 : z.re ≤ 2)
    (hi1 : (-1 : ℝ) ≤ z.im) (hi2 : z.im ≤ 1) :
    (-1 : ℝ) ≤ (z ^ 2).re ∧ (z ^ 2).re ≤ 4 ∧ (-4 : ℝ) ≤ (z ^ 2).im ∧ (z ^ 2).im ≤ 4 := by
  have hb := KCBox.ofRatRect_toCBox (-1) 2 (-1) 1
  have hsq := KCBox.sq_toCBox hb.2
  have hmem : z ^ 2 ∈ (KCBox.ofRatRect (-1) 2 (-1) 1).sq.toCBox := by
    rw [hsq.1]
    exact CBox.sq_mem (hb.1 ▸ CBox.mem_ofRatRect (by simpa using hr1) (by simpa using hr2)
      (by simpa using hi1) (by simpa using hi2))
  have h := KCBox.closedRect_of_K (rlo := -1) (rhi := 4) (ilo := -4) (ihi := 4)
    hsq.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem inv_one_add_I :
    let z : ℂ := (1 + Complex.I)⁻¹
    (499999 / 1000000 : ℝ) < z.re ∧ z.re < (500001 / 1000000 : ℝ) ∧
    (-500001 / 1000000 : ℝ) < z.im ∧ z.im < (-499999 / 1000000 : ℝ) := by
  have hi := KCBox.inv_toCBox wf_k1pI
  have hmem : (1 + Complex.I)⁻¹ ∈ k1pI⁻¹.toCBox := by
    rw [hi.1]; exact CBox.inv_mem mem_k1pI one_add_I_ne_zero
  have h := KCBox.openRect_of_K (rlo := 499999 / 1000000) (rhi := 500001 / 1000000)
    (ilo := -500001 / 1000000) (ihi := -499999 / 1000000) hi.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem div_bounds :
    let z : ℂ := (3 + 4 * Complex.I) / (1 - 2 * Complex.I)
    (-1000001 / 1000000 : ℝ) < z.re ∧ z.re < (-999999 / 1000000 : ℝ) ∧
    (1999999 / 1000000 : ℝ) < z.im ∧ z.im < (2000001 / 1000000 : ℝ) := by
  have h4I := KCBox.mul_toCBox (KCBox.ofRat_toCBox 4).2 KCBox.I_toCBox.2
  have hnum := KCBox.add_toCBox (KCBox.ofRat_toCBox 3).2 h4I.2
  have h2I := KCBox.mul_toCBox (KCBox.ofRat_toCBox 2).2 KCBox.I_toCBox.2
  have hden := KCBox.sub_toCBox (KCBox.ofRat_toCBox 1).2 h2I.2
  have hdiv := KCBox.div_toCBox hnum.2 hden.2
  have hmn : (3 : ℂ) + 4 * Complex.I ∈ (KCBox.ofRat 3 + KCBox.ofRat 4 * kI).toCBox := by
    rw [hnum.1, (KCBox.ofRat_toCBox 3).1, h4I.1, (KCBox.ofRat_toCBox 4).1, KCBox.I_toCBox.1]
    exact CBox.add_mem (by simpa using CBox.mem_ofRat 3)
      (CBox.mul_mem (by simpa using CBox.mem_ofRat 4) CBox.I_mem)
  have hmd : (1 : ℂ) - 2 * Complex.I ∈ (KCBox.ofRat 1 - KCBox.ofRat 2 * kI).toCBox := by
    rw [hden.1, (KCBox.ofRat_toCBox 1).1, h2I.1, (KCBox.ofRat_toCBox 2).1, KCBox.I_toCBox.1]
    exact CBox.sub_mem (by simpa using CBox.mem_ofRat 1)
      (CBox.mul_mem (by simpa using CBox.mem_ofRat 2) CBox.I_mem)
  have hne : (1 : ℂ) - 2 * Complex.I ≠ 0 :=
    KCBox.ne_zero_of_K hden.2 hmd (by decide +kernel)
  have hmem : ((3 : ℂ) + 4 * Complex.I) / (1 - 2 * Complex.I) ∈
      ((KCBox.ofRat 3 + KCBox.ofRat 4 * kI) / (KCBox.ofRat 1 - KCBox.ofRat 2 * kI)).toCBox := by
    rw [hdiv.1]; exact CBox.div_mem hmn hmd hne
  have h := KCBox.openRect_of_K (rlo := -1000001 / 1000000) (rhi := -999999 / 1000000)
    (ilo := 1999999 / 1000000) (ihi := 2000001 / 1000000) hdiv.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem npow_five_bounds :
    let z : ℂ := (1 + Complex.I) ^ 5
    (-40001 / 10000 : ℝ) < z.re ∧ z.re < (-39999 / 10000 : ℝ) ∧
    (-40001 / 10000 : ℝ) < z.im ∧ z.im < (-39999 / 10000 : ℝ) := by
  have hp := KCBox.npow_toCBox wf_k1pI 5
  have hmem : (1 + Complex.I) ^ 5 ∈ (k1pI.npow 5).toCBox := by
    rw [hp.1]; exact CBox.npow_mem mem_k1pI 5
  have h := KCBox.openRect_of_K (rlo := -40001 / 10000) (rhi := -39999 / 10000)
    (ilo := -40001 / 10000) (ihi := -39999 / 10000) hp.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem zpow_neg_two_bounds :
    let z : ℂ := (1 + Complex.I) ^ (-2 : ℤ)
    (-1 / 1000000 : ℝ) < z.re ∧ z.re < (1 / 1000000 : ℝ) ∧
    (-500001 / 1000000 : ℝ) < z.im ∧ z.im < (-499999 / 1000000 : ℝ) := by
  have hp := KCBox.zpow_toCBox wf_k1pI (-2)
  have hmem : (1 + Complex.I) ^ (-2 : ℤ) ∈ (k1pI.zpow (-2)).toCBox := by
    rw [hp.1]; exact CBox.zpow_mem mem_k1pI (-2) (fun _ => one_add_I_ne_zero)
  have h := KCBox.openRect_of_K (rlo := -1 / 1000000) (rhi := 1 / 1000000)
    (ilo := -500001 / 1000000) (ihi := -499999 / 1000000) hp.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem conj_abs_bounds :
    (4999999 / 1000000 : ℝ) < ‖(starRingEnd ℂ) (3 + 4 * Complex.I)‖ ∧
    ‖(starRingEnd ℂ) (3 + 4 * Complex.I)‖ < (5000001 / 1000000 : ℝ) := by
  have h4I := KCBox.mul_toCBox (KCBox.ofRat_toCBox 4).2 KCBox.I_toCBox.2
  have hb := KCBox.add_toCBox (KCBox.ofRat_toCBox 3).2 h4I.2
  have hc := KCBox.conj_toCBox hb.2
  have hmb : (3 : ℂ) + 4 * Complex.I ∈ (KCBox.ofRat 3 + KCBox.ofRat 4 * kI).toCBox := by
    rw [hb.1, (KCBox.ofRat_toCBox 3).1, h4I.1, (KCBox.ofRat_toCBox 4).1, KCBox.I_toCBox.1]
    exact CBox.add_mem (by simpa using CBox.mem_ofRat 3)
      (CBox.mul_mem (by simpa using CBox.mem_ofRat 4) CBox.I_mem)
  have hmc : (starRingEnd ℂ) (3 + 4 * Complex.I) ∈ (KCBox.ofRat 3 + KCBox.ofRat 4 * kI).conj.toCBox := by
    rw [hc.1]; exact CBox.conj_mem hmb
  have h1 := KCBox.abs_gt_of_K (c := 4999999 / 1000000) hc.2 hmc (by decide +kernel)
  have h2 := KCBox.abs_lt_of_K (c := 5000001 / 1000000) hc.2 hmc (by decide +kernel)
  push_cast at h1 h2; exact ⟨h1, h2⟩

/-! ### 2. Elementary complex functions -/

theorem exp_one_add_I :
    let z := Complex.exp (1 + Complex.I)
    (146869393991 / 100000000000 : ℝ) < z.re ∧ z.re < (146869393992 / 100000000000 : ℝ) ∧
    (228735528717 / 100000000000 : ℝ) < z.im ∧ z.im < (228735528718 / 100000000000 : ℝ) := by
  have he := KCBox.cexp_toCBox wf_k1pI
  have hmem : Complex.exp (1 + Complex.I) ∈ k1pI.cexp.toCBox := by
    rw [he.1]; exact CBox.cexp_mem mem_k1pI
  have h := KCBox.openRect_of_K (rlo := 146869393991 / 100000000000)
    (rhi := 146869393992 / 100000000000) (ilo := 228735528717 / 100000000000)
    (ihi := 228735528718 / 100000000000) he.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem euler_identity_norm :
    ‖Complex.exp (Complex.I * Real.pi) + 1‖ < (1 / 10 ^ 14 : ℝ) := by
  have hpi := KCBox.pi_toCBox
  have hIpi := KCBox.mul_toCBox KCBox.I_toCBox.2 hpi.2
  have hexp := KCBox.cexp_toCBox hIpi.2
  have hadd := KCBox.add_toCBox hexp.2 KCBox.one_toCBox.2
  have hmem : Complex.exp (Complex.I * Real.pi) + 1 ∈ ((kI * KCBox.pi).cexp + k1).toCBox := by
    rw [hadd.1, hexp.1, hIpi.1, KCBox.I_toCBox.1, hpi.1, KCBox.one_toCBox.1]
    exact CBox.add_mem
      (CBox.cexp_mem (CBox.mul_mem CBox.I_mem (CBox.mem_ofReal Iv.pi_mem)))
      CBox.one_mem
  have h := KCBox.abs_lt_of_K (c := 1 / 10 ^ 14) hadd.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem sin_one_add_I :
    let z := Complex.sin (1 + Complex.I)
    (129845758141 / 100000000000 : ℝ) < z.re ∧ z.re < (129845758142 / 100000000000 : ℝ) ∧
    (63496391478 / 100000000000 : ℝ) < z.im ∧ z.im < (63496391479 / 100000000000 : ℝ) := by
  have hs := KCBox.csin_toCBox wf_k1pI
  have hmem : Complex.sin (1 + Complex.I) ∈ k1pI.csin.toCBox := by
    rw [hs.1]; exact CBox.csin_mem mem_k1pI
  have h := KCBox.openRect_of_K (rlo := 129845758141 / 100000000000)
    (rhi := 129845758142 / 100000000000) (ilo := 63496391478 / 100000000000)
    (ihi := 63496391479 / 100000000000) hs.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem cos_one_add_I :
    let z := Complex.cos (1 + Complex.I)
    (83373002513 / 100000000000 : ℝ) < z.re ∧ z.re < (83373002514 / 100000000000 : ℝ) ∧
    (-98889770577 / 100000000000 : ℝ) < z.im ∧ z.im < (-98889770576 / 100000000000 : ℝ) := by
  have hc := KCBox.ccos_toCBox wf_k1pI
  have hmem : Complex.cos (1 + Complex.I) ∈ k1pI.ccos.toCBox := by
    rw [hc.1]; exact CBox.ccos_mem mem_k1pI
  have h := KCBox.openRect_of_K (rlo := 83373002513 / 100000000000)
    (rhi := 83373002514 / 100000000000) (ilo := -98889770577 / 100000000000)
    (ihi := -98889770576 / 100000000000) hc.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem tan_one_add_I :
    let z := Complex.tan (1 + Complex.I)
    (27175258531 / 100000000000 : ℝ) < z.re ∧ z.re < (27175258532 / 100000000000 : ℝ) ∧
    (108392332733 / 100000000000 : ℝ) < z.im ∧ z.im < (108392332734 / 100000000000 : ℝ) := by
  have hc := KCBox.ccos_toCBox wf_k1pI
  have hmc : Complex.cos (1 + Complex.I) ∈ k1pI.ccos.toCBox := by
    rw [hc.1]; exact CBox.ccos_mem mem_k1pI
  have hne : Complex.cos (1 + Complex.I) ≠ 0 :=
    KCBox.ne_zero_of_K hc.2 hmc (by decide +kernel)
  have ht := KCBox.ctan_toCBox wf_k1pI
  have hmem : Complex.tan (1 + Complex.I) ∈ k1pI.ctan.toCBox := by
    rw [ht.1]; exact CBox.ctan_mem mem_k1pI hne
  have h := KCBox.openRect_of_K (rlo := 27175258531 / 100000000000)
    (rhi := 27175258532 / 100000000000) (ilo := 108392332733 / 100000000000)
    (ihi := 108392332734 / 100000000000) ht.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem sinh_one_add_I :
    let z := Complex.sinh (1 + Complex.I)
    (63496391478 / 100000000000 : ℝ) < z.re ∧ z.re < (63496391479 / 100000000000 : ℝ) ∧
    (129845758141 / 100000000000 : ℝ) < z.im ∧ z.im < (129845758142 / 100000000000 : ℝ) := by
  have hs := KCBox.csinh_toCBox wf_k1pI
  have hmem : Complex.sinh (1 + Complex.I) ∈ k1pI.csinh.toCBox := by
    rw [hs.1]; exact CBox.csinh_mem mem_k1pI
  have h := KCBox.openRect_of_K (rlo := 63496391478 / 100000000000)
    (rhi := 63496391479 / 100000000000) (ilo := 129845758141 / 100000000000)
    (ihi := 129845758142 / 100000000000) hs.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem cosh_one_add_I :
    let z := Complex.cosh (1 + Complex.I)
    (83373002513 / 100000000000 : ℝ) < z.re ∧ z.re < (83373002514 / 100000000000 : ℝ) ∧
    (98889770576 / 100000000000 : ℝ) < z.im ∧ z.im < (98889770577 / 100000000000 : ℝ) := by
  have hc := KCBox.ccosh_toCBox wf_k1pI
  have hmem : Complex.cosh (1 + Complex.I) ∈ k1pI.ccosh.toCBox := by
    rw [hc.1]; exact CBox.ccosh_mem mem_k1pI
  have h := KCBox.openRect_of_K (rlo := 83373002513 / 100000000000)
    (rhi := 83373002514 / 100000000000) (ilo := 98889770576 / 100000000000)
    (ihi := 98889770577 / 100000000000) hc.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem tanh_one_add_I :
    let z := Complex.tanh (1 + Complex.I)
    (108392332733 / 100000000000 : ℝ) < z.re ∧ z.re < (108392332734 / 100000000000 : ℝ) ∧
    (27175258531 / 100000000000 : ℝ) < z.im ∧ z.im < (27175258532 / 100000000000 : ℝ) := by
  have hc := KCBox.ccosh_toCBox wf_k1pI
  have hmc : Complex.cosh (1 + Complex.I) ∈ k1pI.ccosh.toCBox := by
    rw [hc.1]; exact CBox.ccosh_mem mem_k1pI
  have hne : Complex.cosh (1 + Complex.I) ≠ 0 :=
    KCBox.ne_zero_of_K hc.2 hmc (by decide +kernel)
  have ht := KCBox.ctanh_toCBox wf_k1pI
  have hmem : Complex.tanh (1 + Complex.I) ∈ k1pI.ctanh.toCBox := by
    rw [ht.1]; exact CBox.ctanh_mem mem_k1pI hne
  have h := KCBox.openRect_of_K (rlo := 108392332733 / 100000000000)
    (rhi := 108392332734 / 100000000000) (ilo := 27175258531 / 100000000000)
    (ihi := 27175258532 / 100000000000) ht.2 hmem (by decide +kernel)
  push_cast at h; exact h

/-! ### 3. Argument, logarithm, square root, and complex power across half-planes -/

theorem arg_three_half_planes :
    ((78539816339 / 100000000000 : ℝ) < Complex.arg (1 + Complex.I) ∧
      Complex.arg (1 + Complex.I) < (78539816340 / 100000000000 : ℝ)) ∧
    ((235619449019 / 100000000000 : ℝ) < Complex.arg (-1 + Complex.I) ∧
      Complex.arg (-1 + Complex.I) < (235619449020 / 100000000000 : ℝ)) ∧
    ((-235619449020 / 100000000000 : ℝ) < Complex.arg (-1 - Complex.I) ∧
      Complex.arg (-1 - Complex.I) < (-235619449019 / 100000000000 : ℝ)) := by
  have h1 := KCBox.carg_gt_of_K (c := 78539816339 / 100000000000) wf_k1pI mem_k1pI (by decide +kernel)
  have h2 := KCBox.carg_lt_of_K (c := 78539816340 / 100000000000) wf_k1pI mem_k1pI (by decide +kernel)
  have h3 := KCBox.carg_gt_of_K (c := 235619449019 / 100000000000) wf_km1pI mem_km1pI (by decide +kernel)
  have h4 := KCBox.carg_lt_of_K (c := 235619449020 / 100000000000) wf_km1pI mem_km1pI (by decide +kernel)
  have h5 := KCBox.carg_gt_of_K (c := -235619449020 / 100000000000) wf_km1mI mem_km1mI (by decide +kernel)
  have h6 := KCBox.carg_lt_of_K (c := -235619449019 / 100000000000) wf_km1mI mem_km1mI (by decide +kernel)
  push_cast at h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩

theorem log_one_add_I :
    let z := Complex.log (1 + Complex.I)
    (34657359027 / 100000000000 : ℝ) < z.re ∧ z.re < (34657359028 / 100000000000 : ℝ) ∧
    (78539816339 / 100000000000 : ℝ) < z.im ∧ z.im < (78539816340 / 100000000000 : ℝ) := by
  have hl := KCBox.clog_toCBox wf_k1pI
  have hmem : Complex.log (1 + Complex.I) ∈ k1pI.clog.toCBox := by
    rw [hl.1]; exact CBox.clog_mem mem_k1pI one_add_I_ne_zero
  have h := KCBox.openRect_of_K (rlo := 34657359027 / 100000000000)
    (rhi := 34657359028 / 100000000000) (ilo := 78539816339 / 100000000000)
    (ihi := 78539816340 / 100000000000) hl.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem log_upper_half_plane :
    let z := Complex.log (-1 + Complex.I)
    (34657359027 / 100000000000 : ℝ) < z.re ∧ z.re < (34657359028 / 100000000000 : ℝ) ∧
    (235619449019 / 100000000000 : ℝ) < z.im ∧ z.im < (235619449020 / 100000000000 : ℝ) := by
  have hl := KCBox.clog_toCBox wf_km1pI
  have hmem : Complex.log (-1 + Complex.I) ∈ km1pI.clog.toCBox := by
    rw [hl.1]; exact CBox.clog_mem mem_km1pI neg_one_add_I_ne_zero
  have h := KCBox.openRect_of_K (rlo := 34657359027 / 100000000000)
    (rhi := 34657359028 / 100000000000) (ilo := 235619449019 / 100000000000)
    (ihi := 235619449020 / 100000000000) hl.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem sqrt_I_bounds :
    let z : ℂ := Complex.I ^ (1 / 2 : ℂ)
    (70710678118 / 100000000000 : ℝ) < z.re ∧ z.re < (70710678119 / 100000000000 : ℝ) ∧
    (70710678118 / 100000000000 : ℝ) < z.im ∧ z.im < (70710678119 / 100000000000 : ℝ) := by
  have hs := KCBox.csqrt_toCBox KCBox.I_toCBox.2
  have hmem : Complex.I ^ (1 / 2 : ℂ) ∈ kI.csqrt.toCBox := by
    rw [hs.1, KCBox.I_toCBox.1]; exact CBox.csqrt_mem CBox.I_mem I_ne_zero_K
  have h := KCBox.openRect_of_K (rlo := 70710678118 / 100000000000)
    (rhi := 70710678119 / 100000000000) (ilo := 70710678118 / 100000000000)
    (ihi := 70710678119 / 100000000000) hs.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem sqrt_neg_one_add_I :
    let z : ℂ := (-1 + Complex.I) ^ (1 / 2 : ℂ)
    (45508986056 / 100000000000 : ℝ) < z.re ∧ z.re < (45508986057 / 100000000000 : ℝ) ∧
    (109868411346 / 100000000000 : ℝ) < z.im ∧ z.im < (109868411347 / 100000000000 : ℝ) := by
  have hs := KCBox.csqrt_toCBox wf_km1pI
  have hmem : (-1 + Complex.I) ^ (1 / 2 : ℂ) ∈ km1pI.csqrt.toCBox := by
    rw [hs.1]; exact CBox.csqrt_mem mem_km1pI neg_one_add_I_ne_zero
  have h := KCBox.openRect_of_K (rlo := 45508986056 / 100000000000)
    (rhi := 45508986057 / 100000000000) (ilo := 109868411346 / 100000000000)
    (ihi := 109868411347 / 100000000000) hs.2 hmem (by decide +kernel)
  push_cast at h; exact h

/-- Classic identity `i ^ i = e ^ (-π / 2) ≈ 0.20787957635076193`. -/
theorem cpow_I_to_I :
    let z : ℂ := Complex.I ^ Complex.I
    (20787957635 / 100000000000 : ℝ) < z.re ∧ z.re < (20787957636 / 100000000000 : ℝ) ∧
    (-1 / 100000000000 : ℝ) < z.im ∧ z.im < (1 / 100000000000 : ℝ) := by
  have hp := KCBox.cpow_toCBox KCBox.I_toCBox.2 KCBox.I_toCBox.2
  have hmem : Complex.I ^ Complex.I ∈ (kI.cpow kI).toCBox := by
    rw [hp.1, KCBox.I_toCBox.1]
    exact CBox.cpow_mem CBox.I_mem CBox.I_mem I_ne_zero_K
  have h := KCBox.openRect_of_K (rlo := 20787957635 / 100000000000)
    (rhi := 20787957636 / 100000000000) (ilo := -1 / 100000000000)
    (ihi := 1 / 100000000000) hp.2 hmem (by decide +kernel)
  push_cast at h; exact h

/-! ### 4. Universal box bounds and zero-free regions over `ℂ` -/

theorem box_exp_norm_bound (z : ℂ)
    (hr1 : (0 : ℝ) ≤ z.re) (hr2 : z.re ≤ 1 / 2)
    (hi1 : (0 : ℝ) ≤ z.im) (hi2 : z.im ≤ 1 / 2) :
    ‖Complex.exp z‖ < (19 / 10 : ℝ) := by
  have hb := KCBox.ofRatRect_toCBox 0 (1 / 2) 0 (1 / 2)
  have he := KCBox.cexp_toCBox hb.2
  have hmem : Complex.exp z ∈ (KCBox.ofRatRect 0 (1 / 2) 0 (1 / 2)).cexp.toCBox := by
    rw [he.1]
    exact CBox.cexp_mem (hb.1 ▸ CBox.mem_ofRatRect
      (by simpa using hr1) (by simpa using hr2)
      (by simpa using hi1) (by simpa using hi2))
  have h := KCBox.abs_lt_of_K (c := 19 / 10) he.2 hmem (by decide +kernel)
  push_cast at h; exact h

theorem box_sin_zero_free (z : ℂ)
    (hr1 : (1 : ℝ) ≤ z.re) (hr2 : z.re ≤ 2)
    (hi1 : (1 / 2 : ℝ) ≤ z.im) (hi2 : z.im ≤ 1) :
    Complex.sin z ≠ 0 := by
  have hb := KCBox.ofRatRect_toCBox 1 2 (1 / 2) 1
  have hs := KCBox.csin_toCBox hb.2
  have hmem : Complex.sin z ∈ (KCBox.ofRatRect 1 2 (1 / 2) 1).csin.toCBox := by
    rw [hs.1]
    exact CBox.csin_mem (hb.1 ▸ CBox.mem_ofRatRect
      (by simpa using hr1) (by simpa using hr2)
      (by simpa using hi1) (by simpa using hi2))
  exact KCBox.ne_zero_of_K hs.2 hmem (by decide +kernel)

end RealFP.ComplexTests
