/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Shared foundations for verified dissipative PDE time-evolution enclosures
(Zgliczyński-style self-consistent bounds):

* `MemK` — bundled `WF` + real-membership wrappers for `Interval64.KF.KI` operations.
* Duhamel (exponential-integrator) differential inequalities of orders 1 and 2, proved
  directly from `antitoneOn_of_deriv_nonpos` / `monotoneOn_of_deriv_nonneg` without
  measure theory.
* `TailRegular` and `first_exit_infinite` — infinite-dimensional first-exit theorem
  for a finite Galerkin block coupled with a weighted algebraic tail bound
  `|a_i(t)| ≤ C / w(i)`.
-/
import RealFPMathlib.ODE
import RealFPMathlib.Transc
import RealFPMathlib.Ops
import RealFPMathlib.Unbounded

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Set

noncomputable section

namespace RealFP.PDE

/-! ### Bundled `KI` interval arithmetic helpers -/

/-- `x` lies in the well-formed kernel interval `X`. -/
def MemK (x : ℝ) (X : KI) : Prop :=
  WF X ∧ x ∈ (toI X).toSet

theorem memK_zero : MemK 0 ⟨0, 0⟩ := by
  refine ⟨⟨zero_lt, zero_lt⟩, ?_⟩
  have h0 : toI ⟨0, 0⟩ = zeroI := by
    simp [toI, zeroI, toF_zero]
  rw [h0]
  exact zero_mem_zeroI

theorem memK_ofRat (q : ℚ) : MemK (q : ℝ) (KI.ofRat q) :=
  ⟨(ofRat_toI q).2, mem_ofRatK q⟩

theorem memK_one : MemK 1 KI.one := by
  have h1 : KI.one = KI.ofRat 1 := by decide +kernel
  rw [h1]
  simpa using memK_ofRat 1

theorem memK_ofRatInterval {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    MemK x (KI.ofRatInterval lo hi) :=
  ⟨(ofRatInterval_toI lo hi).2, mem_ofRatIntervalK h1 h2⟩

theorem memK_add {x y : ℝ} {X Y : KI} (hx : MemK x X) (hy : MemK y Y) :
    MemK (x + y) (KI.add X Y) := by
  refine ⟨add_wf hx.1 hy.1, ?_⟩
  rw [add_toI hx.1 hy.1]
  exact add_mem_toSet hx.2 hy.2

theorem memK_sub {x y : ℝ} {X Y : KI} (hx : MemK x X) (hy : MemK y Y) :
    MemK (x - y) (KI.sub X Y) := by
  refine ⟨sub_wf hx.1 hy.1, ?_⟩
  rw [sub_toI hx.1 hy.1]
  exact sub_mem_toSet hx.2 hy.2

theorem memK_neg {x : ℝ} {X : KI} (hx : MemK x X) :
    MemK (-x) (KI.neg X) := by
  refine ⟨neg_wf hx.1, ?_⟩
  rw [neg_toI hx.1]
  exact RealFP.mem_neg hx.2

theorem memK_mul {x y : ℝ} {X Y : KI} (hx : MemK x X) (hy : MemK y Y) :
    MemK (x * y) (KI.mul X Y) := by
  refine ⟨mul_wf hx.1 hy.1, ?_⟩
  rw [mul_toI hx.1 hy.1]
  exact mem_toSet_mul hx.2 hy.2

theorem memK_div {x y : ℝ} {X Y : KI} (hx : MemK x X) (hy : MemK y Y) (hy0 : y ≠ 0) :
    MemK (x / y) (KI.div X Y) := by
  refine ⟨div_wf hx.1 hy.1, ?_⟩
  rw [div_toI hx.1 hy.1]
  exact mem_toSet_div hx.2 hy.2 hy0

theorem memK_exp {x : ℝ} {X : KI} (hx : MemK x X) :
    MemK (Real.exp x) (KI.exp X) := by
  have h := exp_toI hx.1
  refine ⟨h.2, ?_⟩
  rw [h.1]
  exact RealFP.Transc.exp_mem_toSet hx.2

theorem memK_abs {x : ℝ} {X : KI} (hx : MemK x X) :
    MemK |x| (KI.abs X) := by
  refine ⟨abs_wf hx.1, ?_⟩
  rw [abs_toI hx.1]
  exact RealFP.mem_abs hx.2

theorem memK_hull_left {x : ℝ} {X Y : KI} (hx : MemK x X) (hY : WF Y) :
    MemK x (KI.hull X Y) := by
  refine ⟨hull_wf hx.1 hY, ?_⟩
  rw [hull_toI hx.1 hY]
  exact mem_hull_left hx.2

theorem memK_hull_right {y : ℝ} {X Y : KI} (hX : WF X) (hy : MemK y Y) :
    MemK y (KI.hull X Y) := by
  refine ⟨hull_wf hX hy.1, ?_⟩
  rw [hull_toI hX hy.1]
  exact mem_hull_right hy.2

/-- Convexity of `toSet`: if `u, v ∈ X` and `u ≤ z ≤ v`, then `z ∈ X`. -/
theorem mem_toSet_of_le_of_le {X : Interval64} {u v z : ℝ}
    (hu : u ∈ X.toSet) (hv : v ∈ X.toSet) (h1 : u ≤ z) (h2 : z ≤ v) :
    z ∈ X.toSet := by
  obtain ⟨⟨r1, h1'⟩, ⟨_, _⟩⟩ := mem_toSet_iff_toE.1 hu
  obtain ⟨⟨_, _⟩, ⟨r3, h2'⟩⟩ := mem_toSet_iff_toE.1 hv
  exact mem_toSet_of_toE r1 r3
    (le_trans h1' (EReal.coe_le_coe_iff.2 h1))
    (le_trans (EReal.coe_le_coe_iff.2 h2) h2')

theorem memK_of_between {X : KI} {u v z : ℝ}
    (hu : MemK u X) (hv : MemK v X) (h1 : u ≤ z) (h2 : z ≤ v) :
    MemK z X :=
  ⟨hu.1, mem_toSet_of_le_of_le hu.2 hv.2 h1 h2⟩

/-- Symmetric interval `[-r, r]` built from any interval `R` containing `r`. -/
def symK (R : KI) : KI := KI.hull (KI.neg R) R

theorem memK_symK {x r : ℝ} {R : KI} (hr : MemK r R) (hx : |x| ≤ r) :
    MemK x (symK R) := by
  have h1 : MemK (-r) (symK R) := memK_hull_left (memK_neg hr) hr.1
  have h2 : MemK r (symK R) := memK_hull_right (neg_wf hr.1) hr
  have habs := abs_le.1 hx
  exact memK_of_between h1 h2 habs.1 habs.2

/-- Intersection of two kernel intervals. -/
def interK (a b : KI) : KI :=
  bif KI.anyNan a b then KI.invalid
  else ⟨KI.fmax a.lo b.lo, KI.fmin a.hi b.hi⟩

theorem memK_interK {x : ℝ} {A B : KI} (hxA : MemK x A) (hxB : MemK x B) :
    MemK x (interK A B) := by
  obtain ⟨⟨r1, hA1⟩, ⟨r2, hA2⟩⟩ := mem_toSet_iff_toE.1 hxA.2
  obtain ⟨⟨r3, hB1⟩, ⟨r4, hB2⟩⟩ := mem_toSet_iff_toE.1 hxB.2
  simp only [toI] at r1 hA1 r2 hA2 r3 hB1 r4 hB2
  have hnA1 : isNaN A.lo = false := by rw [← isNaN_toF hxA.1.1]; exact r1
  have hnA2 : isNaN A.hi = false := by rw [← isNaN_toF hxA.1.2]; exact r2
  have hnB1 : isNaN B.lo = false := by rw [← isNaN_toF hxB.1.1]; exact r3
  have hnB2 : isNaN B.hi = false := by rw [← isNaN_toF hxB.1.2]; exact r4
  have hnan : KI.anyNan A B = false := by
    simp [KI.anyNan, hnA1, hnA2, hnB1, hnB2]
  have hwf : WF (interK A B) := by
    simp only [interK, hnan, Bool.cond_false]
    exact ⟨fmax_lt hxA.1.1 hxB.1.1, fmin_lt hxA.1.2 hxB.1.2⟩
  refine ⟨hwf, ?_⟩
  simp only [interK, hnan, Bool.cond_false, toI]
  have hmax_eq : toF (KI.fmax A.lo B.lo) = if toF B.lo < toF A.lo then toF A.lo else toF B.lo := by
    rw [← fmax_toF hxA.1.1 hxB.1.1]; simp [fmax]
  have hmin_eq : toF (KI.fmin A.hi B.hi) = if toF A.hi < toF B.hi then toF A.hi else toF B.hi := by
    rw [← fmin_toF hxA.1.2 hxB.1.2]; simp [fmin]
  apply mem_toSet_of_toE
  · change (toF (KI.fmax A.lo B.lo)).isNaN = false
    rw [hmax_eq]; split_ifs <;> assumption
  · change (toF (KI.fmin A.hi B.hi)).isNaN = false
    rw [hmin_eq]; split_ifs <;> assumption
  · change (toF (KI.fmax A.lo B.lo)).toE ≤ (x : EReal)
    rw [hmax_eq]; split_ifs <;> assumption
  · change (x : EReal) ≤ (toF (KI.fmin A.hi B.hi)).toE
    rw [hmin_eq]; split_ifs <;> assumption

/-- Strict interval comparison `A.hi < B.lo` (certifies `∀ a ∈ A, ∀ b ∈ B, a < b`). -/
def ltK (A B : KI) : Bool :=
  wfK A && wfK B && !isNaN A.hi && !isNaN B.lo && lt A.hi B.lo

theorem ltK_sound {A B : KI} (h : ltK A B = true) {a b : ℝ}
    (ha : MemK a A) (hb : MemK b B) : a < b := by
  simp only [ltK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hA, hB⟩, _⟩, _⟩, hlt⟩ := h
  have hA' := wfK_wf hA
  have hB' := wfK_wf hB
  obtain ⟨_, ⟨r2, ha2⟩⟩ := mem_toSet_iff_toE.1 ha.2
  obtain ⟨⟨r3, hb1⟩, _⟩ := mem_toSet_iff_toE.1 hb.2
  simp only [toI] at r2 ha2 r3 hb1
  have c : toF A.hi < toF B.lo := by
    have := lt_toF hA'.2 hB'.1; rw [hlt] at this; exact of_decide_eq_true this
  rw [float_lt_iff_toE r2 r3] at c
  exact EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt ha2 (lt_of_lt_of_le c hb1))

/-- Non-strict interval inclusion `A ⊆ B` (when both are well-formed and non-NaN). -/
def subsetK (A B : KI) : Bool :=
  wfK A && wfK B && !isNaN A.lo && !isNaN A.hi && !isNaN B.lo && !isNaN B.hi &&
    le B.lo A.lo && le A.hi B.hi

theorem subsetK_sound {A B : KI} (h : subsetK A B = true) {x : ℝ} (hx : MemK x A) :
    MemK x B := by
  simp only [subsetK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, _⟩, _⟩, hnB1⟩, hnB2⟩, h1⟩, h2⟩ := h
  have hA' := wfK_wf hA
  have hB' := wfK_wf hB
  obtain ⟨⟨r1, hx1⟩, ⟨r2, hx2⟩⟩ := mem_toSet_iff_toE.1 hx.2
  simp only [toI] at r1 hx1 r2 hx2
  have nb1 : (toF B.lo).isNaN = false := by rw [isNaN_toF hB'.1]; exact hnB1
  have nb2 : (toF B.hi).isNaN = false := by rw [isNaN_toF hB'.2]; exact hnB2
  have c1 : toF B.lo ≤ toF A.lo := by
    have := le_toF hB'.1 hA'.1; rw [h1] at this; exact of_decide_eq_true this
  have c2 : toF A.hi ≤ toF B.hi := by
    have := le_toF hA'.2 hB'.2; rw [h2] at this; exact of_decide_eq_true this
  rw [float_le_iff_toE nb1 r1] at c1
  rw [float_le_iff_toE r2 nb2] at c2
  exact ⟨hB', mem_toSet_of_toE nb1 nb2 (le_trans c1 hx1) (le_trans hx2 c2)⟩

/-- Extract a finite rational midpoint of `X` (or `0` if infinite/NaN). -/
def midRatK (X : KI) : ℚ :=
  match Spec.bitsToRat? (UInt64.ofNat X.lo), Spec.bitsToRat? (UInt64.ofNat X.hi) with
  | some a, some b => (a + b) / 2
  | _, _ => 0

/-- Upper bound of `|x|` for `x ∈ X`, as a well-formed `KI`. -/
def absMaxK (X : KI) : KI := KI.abs X

/-! ### Duhamel (exponential-integrator) differential inequalities -/

/-- First-order Duhamel upper bound: if `y' = -λ y + g` with `λ > 0` and `g ≤ U` on `[a, b]`,
then `y(t) ≤ exp(-λ(t-a)) y(a) + ((1 - exp(-λ(t-a))) / λ) U` for all `t ∈ [a, b]`. -/
theorem duhamel_order1_le {y g : ℝ → ℝ} {lam a b U : ℝ} (hlam : 0 < lam)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (-lam * y t + g t) t)
    (hg : ∀ t ∈ Icc a b, g t ≤ U) :
    ∀ t ∈ Icc a b,
      y t ≤ Real.exp (-lam * (t - a)) * y a + (1 - Real.exp (-lam * (t - a))) / lam * U := by
  intro t ht
  set w : ℝ → ℝ := fun s =>
    Real.exp (lam * (s - a)) * y s - U * ((Real.exp (lam * (s - a)) - 1) / lam)
  have hw_deriv : ∀ s ∈ Icc a b, HasDerivAt w (Real.exp (lam * (s - a)) * (g s - U)) s := by
    intro s hs
    have he : HasDerivAt (fun s => Real.exp (lam * (s - a))) (Real.exp (lam * (s - a)) * lam) s := by
      have hlin : HasDerivAt (fun s => lam * (s - a)) lam s := by
        simpa using ((hasDerivAt_id' s).sub_const a).const_mul lam
      simpa [mul_comm] using hlin.exp
    have h1 := he.mul (hy s hs)
    have h2 : HasDerivAt (fun s => U * ((Real.exp (lam * (s - a)) - 1) / lam))
        (U * ((Real.exp (lam * (s - a)) * lam) / lam)) s :=
      ((he.sub_const 1).div_const lam).const_mul U
    refine (h1.sub h2).congr_deriv ?_
    have hlam0 : lam ≠ 0 := hlam.ne'
    field_simp
    ring
  have hanti : AntitoneOn w (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun s hs => (hw_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hw_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hw_deriv s hs').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.2 (hg s hs'))
  have hwa : w t ≤ w a := hanti ⟨le_rfl, le_trans ht.1 ht.2⟩ ht ht.1
  have hwa_eq : w a = y a := by simp [w]
  rw [hwa_eq] at hwa
  have hpos : 0 < Real.exp (-lam * (t - a)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hwa hpos.le
  have hexp : Real.exp (-lam * (t - a)) * Real.exp (lam * (t - a)) = 1 := by
    rw [← Real.exp_add]; simp
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hlhs : Real.exp (-lam * (t - a)) * w t =
      y t - (1 - Real.exp (-lam * (t - a))) / lam * U := by
    simp only [w]
    rw [mul_sub, ← mul_assoc, hexp, one_mul]
    have hterm : Real.exp (-lam * (t - a)) * (U * ((Real.exp (lam * (t - a)) - 1) / lam)) =
        (1 - Real.exp (-lam * (t - a))) / lam * U := by
      have hnum : Real.exp (-lam * (t - a)) * (U * (Real.exp (lam * (t - a)) - 1)) =
          (1 - Real.exp (-lam * (t - a))) * U := by
        calc Real.exp (-lam * (t - a)) * (U * (Real.exp (lam * (t - a)) - 1))
            = U * (Real.exp (-lam * (t - a)) * Real.exp (lam * (t - a)) - Real.exp (-lam * (t - a))) := by ring
          _ = U * (1 - Real.exp (-lam * (t - a))) := by rw [hexp]
          _ = (1 - Real.exp (-lam * (t - a))) * U := by ring
      calc Real.exp (-lam * (t - a)) * (U * ((Real.exp (lam * (t - a)) - 1) / lam))
          = (Real.exp (-lam * (t - a)) * (U * (Real.exp (lam * (t - a)) - 1))) / lam := by ring
        _ = ((1 - Real.exp (-lam * (t - a))) * U) / lam := by rw [hnum]
        _ = (1 - Real.exp (-lam * (t - a))) / lam * U := by ring
    rw [hterm]
  rw [hlhs] at hmul
  linarith

/-- First-order Duhamel lower bound. -/
theorem duhamel_order1_ge {y g : ℝ → ℝ} {lam a b L : ℝ} (hlam : 0 < lam)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (-lam * y t + g t) t)
    (hg : ∀ t ∈ Icc a b, L ≤ g t) :
    ∀ t ∈ Icc a b,
      Real.exp (-lam * (t - a)) * y a + (1 - Real.exp (-lam * (t - a))) / lam * L ≤ y t := by
  have h := duhamel_order1_le (y := fun t => -y t) (g := fun t => -g t) (U := -L) hlam
    (fun t ht => by
      have := (hy t ht).neg
      refine this.congr_deriv ?_; ring)
    (fun t ht => neg_le_neg (hg t ht))
  intro t ht
  have := h t ht
  linarith

/-- First-order Duhamel tube enclosure: on `[a, b]`, `y(t)` stays in `hull(X, E*X + P1*G)`. -/
theorem duhamel_tube_mem {y g : ℝ → ℝ} {lam a b : ℝ} {X G E P1 : KI}
    (hlam : 0 < lam) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (-lam * y t + g t) t)
    (hx0 : MemK (y a) X)
    (hg : ∀ t ∈ Icc a b, MemK (g t) G)
    (hE : MemK (Real.exp (-lam * (b - a))) E)
    (hP1 : MemK ((1 - Real.exp (-lam * (b - a))) / lam) P1) :
    ∀ t ∈ Icc a b, MemK (y t) (KI.hull X (KI.add (KI.mul E X) (KI.mul P1 G))) := by
  intro t ht
  have hG_wf : WF G := (hg a ⟨le_rfl, hab⟩).1
  have hEnd_wf : WF (KI.add (KI.mul E X) (KI.mul P1 G)) :=
    add_wf (mul_wf hE.1 hx0.1) (mul_wf hP1.1 hG_wf)
  obtain ⟨⟨r1, hG1⟩, ⟨r2, hG2⟩⟩ := mem_toSet_iff_toE.1 (hg a ⟨le_rfl, hab⟩).2
  set H := KI.hull X (KI.add (KI.mul E X) (KI.mul P1 G))
  have hH_wf : WF H := hull_wf hx0.1 hEnd_wf
  refine ⟨hH_wf, ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact (memK_hull_left hx0 hEnd_wf).2
  have hba : 0 < b - a := lt_of_lt_of_le (sub_pos.2 hat) (sub_le_sub_right ht.2 a)
  have hΘ_pos : 0 < 1 - Real.exp (-lam * (b - a)) := by
    have : -lam * (b - a) < 0 := by nlinarith
    linarith [Real.exp_lt_one_iff.2 this]
  have hθ_nonneg : 0 ≤ 1 - Real.exp (-lam * (t - a)) := by
    have : -lam * (t - a) ≤ 0 := by nlinarith
    linarith [Real.exp_le_one_iff.2 this]
  have hθ_le : 1 - Real.exp (-lam * (t - a)) ≤ 1 - Real.exp (-lam * (b - a)) := by
    have : -lam * (b - a) ≤ -lam * (t - a) := by nlinarith [ht.2]
    linarith [Real.exp_le_exp.2 this]
  have hP1_pos : 0 < (1 - Real.exp (-lam * (b - a))) / lam := div_pos hΘ_pos hlam
  have hX_mem : y a ∈ (toI H).toSet := (memK_hull_left hx0 hEnd_wf).2
  obtain ⟨⟨rH1, hHlo_ya⟩, ⟨rH2, hHhi_ya⟩⟩ := mem_toSet_iff_toE.1 hX_mem
  apply mem_toSet_of_toE rH1 rH2
  · by_cases hL : (toI G).lo.toE = ⊥
    · have h_neg_arb : ∀ M : ℝ, ∃ z ∈ (toI H).toSet, z ≤ M := by
        intro M
        set e_h := Real.exp (-lam * (b - a))
        set p1_h := (1 - e_h) / lam
        set L := min (g a) ((M - e_h * y a) / p1_h)
        have hL_mem : MemK L G := by
          refine ⟨hG_wf, mem_toSet_of_toE r1 r2 ?_ ?_⟩
          · rw [hL]; exact bot_le
          · exact le_trans (EReal.coe_le_coe_iff.2 (min_le_left _ _)) hG2
        have hz : MemK (e_h * y a + p1_h * L) H :=
          memK_hull_right hx0.1 (memK_add (memK_mul hE hx0) (memK_mul hP1 hL_mem))
        refine ⟨e_h * y a + p1_h * L, hz.2, ?_⟩
        have : p1_h * L ≤ M - e_h * y a := by
          calc p1_h * L ≤ p1_h * ((M - e_h * y a) / p1_h) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hP1_pos.le
            _ = M - e_h * y a := mul_div_cancel₀ _ hP1_pos.ne'
        linarith
      by_contra hlt
      push Not at hlt
      obtain ⟨z, hz, hzy⟩ := h_neg_arb (y t)
      have hlo_z := (mem_toSet_iff_toE.1 hz).1.2
      exact not_lt_of_ge (le_trans hlo_z (EReal.coe_le_coe_iff.2 hzy)) hlt
    · have hL_ne_top : (toI G).lo.toE ≠ ⊤ := by
        intro htop; rw [htop] at hG1; exact absurd hG1 (by simp)
      set L : ℝ := ((toI G).lo.toE).toReal
      have hL_eq : (toI G).lo.toE = (L : EReal) := (EReal.coe_toReal hL_ne_top hL).symm
      have hgL : ∀ s ∈ Icc a b, L ≤ g s := by
        intro s hs
        have hgs := (mem_toSet_iff_toE.1 (hg s hs).2).1.2
        rw [hL_eq] at hgs
        exact EReal.coe_le_coe_iff.1 hgs
      have hL_mem : MemK L G := by
        refine ⟨hG_wf, mem_toSet_of_toE r1 r2 (by rw [hL_eq]) ?_⟩
        rw [← hL_eq]; exact le_trans hG1 hG2
      have hge := duhamel_order1_ge hlam hy hgL t ht
      have hend : MemK (Real.exp (-lam * (b - a)) * y a +
          (1 - Real.exp (-lam * (b - a))) / lam * L) H :=
        memK_hull_right hx0.1 (memK_add (memK_mul hE hx0) (memK_mul hP1 hL_mem))
      have hHlo_end := (mem_toSet_iff_toE.1 hend.2).1.2
      set θ := 1 - Real.exp (-lam * (t - a))
      set Θ := 1 - Real.exp (-lam * (b - a))
      have hcomb : Real.exp (-lam * (t - a)) * y a + θ / lam * L =
          (1 - θ / Θ) * y a + (θ / Θ) * (Real.exp (-lam * (b - a)) * y a + Θ / lam * L) := by
        have hΘ0 : Θ ≠ 0 := hΘ_pos.ne'
        have hlam0 : lam ≠ 0 := hlam.ne'
        have h1 : Real.exp (-lam * (t - a)) = 1 - θ := by simp [θ]
        have h2 : Real.exp (-lam * (b - a)) = 1 - Θ := by simp [Θ]
        rw [h1, h2]; field_simp; ring
      have hα0 : 0 ≤ θ / Θ := div_nonneg hθ_nonneg hΘ_pos.le
      have hα1 : θ / Θ ≤ 1 := (div_le_one hΘ_pos).2 hθ_le
      have h1m : 0 ≤ 1 - θ / Θ := sub_nonneg.2 hα1
      have hmin : min (y a) (Real.exp (-lam * (b - a)) * y a + Θ / lam * L) ≤ y t := by
        have hstep1 : (1 - θ / Θ) * min (y a) (Real.exp (-lam * (b - a)) * y a + Θ / lam * L) ≤
            (1 - θ / Θ) * y a := mul_le_mul_of_nonneg_left (min_le_left _ _) h1m
        have hstep2 : (θ / Θ) * min (y a) (Real.exp (-lam * (b - a)) * y a + Θ / lam * L) ≤
            (θ / Θ) * (Real.exp (-lam * (b - a)) * y a + Θ / lam * L) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hα0
        linarith
      rcases le_total (y a) (Real.exp (-lam * (b - a)) * y a + Θ / lam * L) with hle | hle
      · rw [min_eq_left hle] at hmin
        exact le_trans hHlo_ya (EReal.coe_le_coe_iff.2 hmin)
      · rw [min_eq_right hle] at hmin
        exact le_trans hHlo_end (EReal.coe_le_coe_iff.2 hmin)
  · by_cases hU : (toI G).hi.toE = ⊤
    · have h_pos_arb : ∀ M : ℝ, ∃ z ∈ (toI H).toSet, M ≤ z := by
        intro M
        set e_h := Real.exp (-lam * (b - a))
        set p1_h := (1 - e_h) / lam
        set U := max (g a) ((M - e_h * y a) / p1_h)
        have hU_mem : MemK U G := by
          refine ⟨hG_wf, mem_toSet_of_toE r1 r2 ?_ ?_⟩
          · exact le_trans hG1 (EReal.coe_le_coe_iff.2 (le_max_left _ _))
          · rw [hU]; exact le_top
        have hz : MemK (e_h * y a + p1_h * U) H :=
          memK_hull_right hx0.1 (memK_add (memK_mul hE hx0) (memK_mul hP1 hU_mem))
        refine ⟨e_h * y a + p1_h * U, hz.2, ?_⟩
        have : M - e_h * y a ≤ p1_h * U := by
          calc M - e_h * y a = p1_h * ((M - e_h * y a) / p1_h) := (mul_div_cancel₀ _ hP1_pos.ne').symm
            _ ≤ p1_h * U := mul_le_mul_of_nonneg_left (le_max_right _ _) hP1_pos.le
        linarith
      by_contra hlt
      push Not at hlt
      obtain ⟨z, hz, hyz⟩ := h_pos_arb (y t)
      have hhi_z := (mem_toSet_iff_toE.1 hz).2.2
      exact not_lt_of_ge (le_trans (EReal.coe_le_coe_iff.2 hyz) hhi_z) hlt
    · have hU_ne_bot : (toI G).hi.toE ≠ ⊥ := by
        intro hbot; rw [hbot] at hG2; exact absurd hG2 (by simp)
      set U : ℝ := ((toI G).hi.toE).toReal
      have hU_eq : (toI G).hi.toE = (U : EReal) := (EReal.coe_toReal hU hU_ne_bot).symm
      have hgU : ∀ s ∈ Icc a b, g s ≤ U := by
        intro s hs
        have hgs := (mem_toSet_iff_toE.1 (hg s hs).2).2.2
        rw [hU_eq] at hgs
        exact EReal.coe_le_coe_iff.1 hgs
      have hU_mem : MemK U G := by
        refine ⟨hG_wf, mem_toSet_of_toE r1 r2 ?_ (by rw [hU_eq])⟩
        rw [← hU_eq]; exact le_trans hG1 hG2
      have hle := duhamel_order1_le hlam hy hgU t ht
      have hend : MemK (Real.exp (-lam * (b - a)) * y a +
          (1 - Real.exp (-lam * (b - a))) / lam * U) H :=
        memK_hull_right hx0.1 (memK_add (memK_mul hE hx0) (memK_mul hP1 hU_mem))
      have hHhi_end := (mem_toSet_iff_toE.1 hend.2).2.2
      set θ := 1 - Real.exp (-lam * (t - a))
      set Θ := 1 - Real.exp (-lam * (b - a))
      have hcomb : Real.exp (-lam * (t - a)) * y a + θ / lam * U =
          (1 - θ / Θ) * y a + (θ / Θ) * (Real.exp (-lam * (b - a)) * y a + Θ / lam * U) := by
        have hΘ0 : Θ ≠ 0 := hΘ_pos.ne'
        have hlam0 : lam ≠ 0 := hlam.ne'
        have h1 : Real.exp (-lam * (t - a)) = 1 - θ := by simp [θ]
        have h2 : Real.exp (-lam * (b - a)) = 1 - Θ := by simp [Θ]
        rw [h1, h2]; field_simp; ring
      have hα0 : 0 ≤ θ / Θ := div_nonneg hθ_nonneg hΘ_pos.le
      have hα1 : θ / Θ ≤ 1 := (div_le_one hΘ_pos).2 hθ_le
      have h1m : 0 ≤ 1 - θ / Θ := sub_nonneg.2 hα1
      have hmax : y t ≤ max (y a) (Real.exp (-lam * (b - a)) * y a + Θ / lam * U) := by
        have hstep1 : (1 - θ / Θ) * y a ≤
            (1 - θ / Θ) * max (y a) (Real.exp (-lam * (b - a)) * y a + Θ / lam * U) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) h1m
        have hstep2 : (θ / Θ) * (Real.exp (-lam * (b - a)) * y a + Θ / lam * U) ≤
            (θ / Θ) * max (y a) (Real.exp (-lam * (b - a)) * y a + Θ / lam * U) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hα0
        linarith
      rcases le_total (y a) (Real.exp (-lam * (b - a)) * y a + Θ / lam * U) with hle' | hle'
      · rw [max_eq_right hle'] at hmax
        exact le_trans (EReal.coe_le_coe_iff.2 hmax) hHhi_end
      · rw [max_eq_left hle'] at hmax
        exact le_trans (EReal.coe_le_coe_iff.2 hmax) hHhi_ya

/-- Second-order Duhamel upper bound: if `g(s) ≤ U0 + (s - a) U1` on `[a, b]`, then
`y(b) ≤ exp(-λ h) y(a) + ((1 - exp(-λ h))/λ) U0 + ((λ h - 1 + exp(-λ h))/λ²) U1`. -/
theorem duhamel_order2_le {y g : ℝ → ℝ} {lam a b U0 U1 : ℝ} (hlam : 0 < lam) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (-lam * y t + g t) t)
    (hg : ∀ t ∈ Icc a b, g t ≤ U0 + (t - a) * U1) :
    y b ≤ Real.exp (-lam * (b - a)) * y a +
      (1 - Real.exp (-lam * (b - a))) / lam * U0 +
      (lam * (b - a) - 1 + Real.exp (-lam * (b - a))) / lam ^ 2 * U1 := by
  set w : ℝ → ℝ := fun s =>
    Real.exp (lam * (s - a)) * y s
      - U0 * ((Real.exp (lam * (s - a)) - 1) / lam)
      - U1 * (((lam * (s - a) - 1) * Real.exp (lam * (s - a)) + 1) / lam ^ 2)
  have hw_deriv : ∀ s ∈ Icc a b,
      HasDerivAt w (Real.exp (lam * (s - a)) * (g s - (U0 + (s - a) * U1))) s := by
    intro s hs
    have hlin : HasDerivAt (fun s => lam * (s - a)) lam s := by
      simpa using ((hasDerivAt_id' s).sub_const a).const_mul lam
    have he : HasDerivAt (fun s => Real.exp (lam * (s - a))) (Real.exp (lam * (s - a)) * lam) s := by
      simpa [mul_comm] using hlin.exp
    have h1 := he.mul (hy s hs)
    have h2 : HasDerivAt (fun s => U0 * ((Real.exp (lam * (s - a)) - 1) / lam))
        (U0 * ((Real.exp (lam * (s - a)) * lam) / lam)) s :=
      ((he.sub_const 1).div_const lam).const_mul U0
    have h3a : HasDerivAt (fun s => (lam * (s - a) - 1) * Real.exp (lam * (s - a)))
        (lam * Real.exp (lam * (s - a)) + (lam * (s - a) - 1) * (Real.exp (lam * (s - a)) * lam)) s :=
      (hlin.sub_const 1).mul he
    have h3 : HasDerivAt (fun s => U1 * (((lam * (s - a) - 1) * Real.exp (lam * (s - a)) + 1) / lam ^ 2))
        (U1 * ((lam * Real.exp (lam * (s - a)) + (lam * (s - a) - 1) * (Real.exp (lam * (s - a)) * lam)) / lam ^ 2)) s :=
      ((h3a.add_const 1).div_const (lam ^ 2)).const_mul U1
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hlam0 : lam ≠ 0 := hlam.ne'
    field_simp
    ring
  have hanti : AntitoneOn w (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun s hs => (hw_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hw_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hw_deriv s hs').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.2 (hg s hs'))
  have hwa : w b ≤ w a := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hwa_eq : w a = y a := by simp [w]
  rw [hwa_eq] at hwa
  have hpos : 0 < Real.exp (-lam * (b - a)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hwa hpos.le
  have hexp : Real.exp (-lam * (b - a)) * Real.exp (lam * (b - a)) = 1 := by
    rw [← Real.exp_add]; simp
  have hlhs : Real.exp (-lam * (b - a)) * w b =
      y b - (1 - Real.exp (-lam * (b - a))) / lam * U0
          - (lam * (b - a) - 1 + Real.exp (-lam * (b - a))) / lam ^ 2 * U1 := by
    simp only [w]
    have h1 : Real.exp (-lam * (b - a)) * (Real.exp (lam * (b - a)) * y b) = y b := by
      rw [← mul_assoc, hexp, one_mul]
    have h2 : Real.exp (-lam * (b - a)) * (U0 * ((Real.exp (lam * (b - a)) - 1) / lam)) =
        (1 - Real.exp (-lam * (b - a))) / lam * U0 := by
      have hnum : Real.exp (-lam * (b - a)) * (U0 * (Real.exp (lam * (b - a)) - 1)) =
          (1 - Real.exp (-lam * (b - a))) * U0 := by
        calc Real.exp (-lam * (b - a)) * (U0 * (Real.exp (lam * (b - a)) - 1))
            = U0 * (Real.exp (-lam * (b - a)) * Real.exp (lam * (b - a)) - Real.exp (-lam * (b - a))) := by ring
          _ = (1 - Real.exp (-lam * (b - a))) * U0 := by rw [hexp]; ring
      calc Real.exp (-lam * (b - a)) * (U0 * ((Real.exp (lam * (b - a)) - 1) / lam))
          = (Real.exp (-lam * (b - a)) * (U0 * (Real.exp (lam * (b - a)) - 1))) / lam := by ring
        _ = ((1 - Real.exp (-lam * (b - a))) * U0) / lam := by rw [hnum]
        _ = (1 - Real.exp (-lam * (b - a))) / lam * U0 := by ring
    have h3 : Real.exp (-lam * (b - a)) * (U1 * (((lam * (b - a) - 1) * Real.exp (lam * (b - a)) + 1) / lam ^ 2)) =
        (lam * (b - a) - 1 + Real.exp (-lam * (b - a))) / lam ^ 2 * U1 := by
      have hnum : Real.exp (-lam * (b - a)) * (U1 * ((lam * (b - a) - 1) * Real.exp (lam * (b - a)) + 1)) =
          (lam * (b - a) - 1 + Real.exp (-lam * (b - a))) * U1 := by
        calc Real.exp (-lam * (b - a)) * (U1 * ((lam * (b - a) - 1) * Real.exp (lam * (b - a)) + 1))
            = U1 * ((lam * (b - a) - 1) * (Real.exp (-lam * (b - a)) * Real.exp (lam * (b - a))) + Real.exp (-lam * (b - a))) := by ring
          _ = (lam * (b - a) - 1 + Real.exp (-lam * (b - a))) * U1 := by rw [hexp]; ring
      calc Real.exp (-lam * (b - a)) * (U1 * (((lam * (b - a) - 1) * Real.exp (lam * (b - a)) + 1) / lam ^ 2))
          = (Real.exp (-lam * (b - a)) * (U1 * ((lam * (b - a) - 1) * Real.exp (lam * (b - a)) + 1))) / lam ^ 2 := by ring
        _ = ((lam * (b - a) - 1 + Real.exp (-lam * (b - a))) * U1) / lam ^ 2 := by rw [hnum]
        _ = (lam * (b - a) - 1 + Real.exp (-lam * (b - a))) / lam ^ 2 * U1 := by ring
    rw [mul_sub, mul_sub, h1, h2, h3]
  rw [hlhs] at hmul
  linarith

/-- Second-order Duhamel lower bound. -/
theorem duhamel_order2_ge {y g : ℝ → ℝ} {lam a b L0 L1 : ℝ} (hlam : 0 < lam) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (-lam * y t + g t) t)
    (hg : ∀ t ∈ Icc a b, L0 + (t - a) * L1 ≤ g t) :
    Real.exp (-lam * (b - a)) * y a +
      (1 - Real.exp (-lam * (b - a))) / lam * L0 +
      (lam * (b - a) - 1 + Real.exp (-lam * (b - a))) / lam ^ 2 * L1 ≤ y b := by
  have h := duhamel_order2_le (y := fun t => -y t) (g := fun t => -g t) (U0 := -L0) (U1 := -L1)
    hlam hab
    (fun t ht => by
      have := (hy t ht).neg
      refine this.congr_deriv ?_; ring)
    (fun t ht => by linarith [hg t ht])
  linarith

/-- Nonnegativity of `φ₂(λ, h) = (λ h - 1 + e^{-λ h}) / λ²`. -/
theorem phi2_nonneg (lam h : ℝ) :
    0 ≤ (lam * h - 1 + Real.exp (-lam * h)) / lam ^ 2 := by
  apply div_nonneg _ (sq_nonneg _)
  have := Real.add_one_le_exp (-lam * h)
  linarith

/-- Second-order Duhamel interval enclosure at `b`, when `g(s) = g0(s) + r(s)` with
`g0(a) ∈ G0`, `g0'(s) ∈ DG`, and `r(s) ∈ R` on `[a, b]`. -/
theorem duhamel_order2_mem {y g0 r dg : ℝ → ℝ} {lam a b : ℝ} {X G0 R DG E P1 P2 : KI}
    (hlam : 0 < lam) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (-lam * y t + (g0 t + r t)) t)
    (hg0 : ∀ t ∈ Icc a b, HasDerivAt g0 (dg t) t)
    (hx0 : MemK (y a) X)
    (hG0 : MemK (g0 a) G0)
    (hR : ∀ t ∈ Icc a b, MemK (r t) R)
    (hDG : ∀ t ∈ Icc a b, MemK (dg t) DG)
    (hE : MemK (Real.exp (-lam * (b - a))) E)
    (hP1 : MemK ((1 - Real.exp (-lam * (b - a))) / lam) P1)
    (hP2 : MemK ((lam * (b - a) - 1 + Real.exp (-lam * (b - a))) / lam ^ 2) P2) :
    MemK (y b) (KI.add (KI.add (KI.mul E X) (KI.mul P1 (KI.add G0 R))) (KI.mul P2 DG)) := by
  set Res := KI.add (KI.add (KI.mul E X) (KI.mul P1 (KI.add G0 R))) (KI.mul P2 DG)
  have hR_wf : WF R := (hR a ⟨le_rfl, hab⟩).1
  have hDG_wf : WF DG := (hDG a ⟨le_rfl, hab⟩).1
  have hRes_wf : WF Res :=
    add_wf (add_wf (mul_wf hE.1 hx0.1) (mul_wf hP1.1 (add_wf hG0.1 hR_wf))) (mul_wf hP2.1 hDG_wf)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have : y a = Real.exp (-lam * (a - a)) * y a +
        (1 - Real.exp (-lam * (a - a))) / lam * (g0 a + r a) +
        (lam * (a - a) - 1 + Real.exp (-lam * (a - a))) / lam ^ 2 * dg a := by simp
    rw [this]
    exact memK_add (memK_add (memK_mul hE hx0) (memK_mul hP1 (memK_add hG0 (hR a ⟨le_rfl, le_rfl⟩))))
      (memK_mul hP2 (hDG a ⟨le_rfl, le_rfl⟩))
  have hΘ_pos : 0 < 1 - Real.exp (-lam * (b - a)) := by
    have : -lam * (b - a) < 0 := by nlinarith
    linarith [Real.exp_lt_one_iff.2 this]
  have hP1_pos : 0 < (1 - Real.exp (-lam * (b - a))) / lam := div_pos hΘ_pos hlam
  have hP2_pos : 0 < (lam * (b - a) - 1 + Real.exp (-lam * (b - a))) / lam ^ 2 := by
    apply div_pos _ (sq_pos_of_pos hlam)
    have hlt : -lam * (b - a) ≠ 0 := by nlinarith
    have := Real.add_one_lt_exp hlt
    linarith
  set e_h := Real.exp (-lam * (b - a))
  set p1_h := (1 - e_h) / lam
  set p2_h := (lam * (b - a) - 1 + e_h) / lam ^ 2
  have hsample : MemK (e_h * y a + p1_h * (g0 a + r a) + p2_h * dg a) Res :=
    memK_add (memK_add (memK_mul hE hx0) (memK_mul hP1 (memK_add hG0 (hR a ⟨le_rfl, hab⟩))))
      (memK_mul hP2 (hDG a ⟨le_rfl, hab⟩))
  obtain ⟨⟨rRes1, _⟩, ⟨rRes2, _⟩⟩ := mem_toSet_iff_toE.1 hsample.2
  obtain ⟨⟨rR1, hR1⟩, ⟨rR2, hR2⟩⟩ := mem_toSet_iff_toE.1 (hR a ⟨le_rfl, hab⟩).2
  obtain ⟨⟨rD1, hD1⟩, ⟨rD2, hD2⟩⟩ := mem_toSet_iff_toE.1 (hDG a ⟨le_rfl, hab⟩).2
  refine ⟨hRes_wf, mem_toSet_of_toE rRes1 rRes2 ?_ ?_⟩
  · by_cases hRbot : (toI R).lo.toE = ⊥
    · by_contra hlt; push Not at hlt
      set L := min (r a) (((y b - e_h * y a - p2_h * dg a) / p1_h) - g0 a)
      have hL : MemK L R := ⟨hR_wf, mem_toSet_of_toE rR1 rR2 (by rw [hRbot]; exact bot_le)
        (le_trans (EReal.coe_le_coe_iff.2 (min_le_left _ _)) hR2)⟩
      have hz := memK_add (memK_add (memK_mul hE hx0) (memK_mul hP1 (memK_add hG0 hL)))
        (memK_mul hP2 (hDG a ⟨le_rfl, hab⟩))
      have hle : e_h * y a + p1_h * (g0 a + L) + p2_h * dg a ≤ y b := by
        have : p1_h * (g0 a + L) ≤ y b - e_h * y a - p2_h * dg a := by
          have h1 : g0 a + L ≤ (y b - e_h * y a - p2_h * dg a) / p1_h := by
            linarith [min_le_right (r a) (((y b - e_h * y a - p2_h * dg a) / p1_h) - g0 a)]
          calc p1_h * (g0 a + L) ≤ p1_h * ((y b - e_h * y a - p2_h * dg a) / p1_h) :=
                mul_le_mul_of_nonneg_left h1 hP1_pos.le
            _ = y b - e_h * y a - p2_h * dg a := mul_div_cancel₀ _ hP1_pos.ne'
        linarith
      exact not_lt_of_ge (le_trans (mem_toSet_iff_toE.1 hz.2).1.2 (EReal.coe_le_coe_iff.2 hle)) hlt
    · by_cases hDbot : (toI DG).lo.toE = ⊥
      · by_contra hlt; push Not at hlt
        set L := min (dg a) ((y b - e_h * y a - p1_h * (g0 a + r a)) / p2_h)
        have hL : MemK L DG := ⟨hDG_wf, mem_toSet_of_toE rD1 rD2 (by rw [hDbot]; exact bot_le)
          (le_trans (EReal.coe_le_coe_iff.2 (min_le_left _ _)) hD2)⟩
        have hz := memK_add (memK_add (memK_mul hE hx0)
          (memK_mul hP1 (memK_add hG0 (hR a ⟨le_rfl, hab⟩)))) (memK_mul hP2 hL)
        have hle : e_h * y a + p1_h * (g0 a + r a) + p2_h * L ≤ y b := by
          have : p2_h * L ≤ y b - e_h * y a - p1_h * (g0 a + r a) := by
            calc p2_h * L ≤ p2_h * ((y b - e_h * y a - p1_h * (g0 a + r a)) / p2_h) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) hP2_pos.le
              _ = y b - e_h * y a - p1_h * (g0 a + r a) := mul_div_cancel₀ _ hP2_pos.ne'
          linarith
        exact not_lt_of_ge (le_trans (mem_toSet_iff_toE.1 hz.2).1.2 (EReal.coe_le_coe_iff.2 hle)) hlt
      · have hRnt : (toI R).lo.toE ≠ ⊤ := fun h => by rw [h] at hR1; exact absurd hR1 (by simp)
        have hDnt : (toI DG).lo.toE ≠ ⊤ := fun h => by rw [h] at hD1; exact absurd hD1 (by simp)
        set LR : ℝ := ((toI R).lo.toE).toReal
        set LD : ℝ := ((toI DG).lo.toE).toReal
        have hLR_eq : (toI R).lo.toE = (LR : EReal) := (EReal.coe_toReal hRnt hRbot).symm
        have hLD_eq : (toI DG).lo.toE = (LD : EReal) := (EReal.coe_toReal hDnt hDbot).symm
        have hLR_mem : MemK LR R := ⟨hR_wf, mem_toSet_of_toE rR1 rR2 (by rw [hLR_eq])
          (by rw [← hLR_eq]; exact le_trans hR1 hR2)⟩
        have hLD_mem : MemK LD DG := ⟨hDG_wf, mem_toSet_of_toE rD1 rD2 (by rw [hLD_eq])
          (by rw [← hLD_eq]; exact le_trans hD1 hD2)⟩
        have hge : e_h * y a + p1_h * (g0 a + LR) + p2_h * LD ≤ y b := by
          apply duhamel_order2_ge hlam hab hy
          intro s hs
          have hrs : LR ≤ r s := by
            have := (mem_toSet_iff_toE.1 (hR s hs).2).1.2
            rw [hLR_eq] at this; exact EReal.coe_le_coe_iff.1 this
          rcases eq_or_lt_of_le hs.1 with rfl | has
          · linarith
          · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g0 dg has
              (fun u hu => (hg0 u ⟨hu.1, hu.2.trans hs.2⟩).continuousAt.continuousWithinAt)
              (fun u hu => hg0 u ⟨hu.1.le, hu.2.le.trans hs.2⟩)
            have hdgξ : LD ≤ dg ξ := by
              have := (mem_toSet_iff_toE.1 (hDG ξ ⟨hξ.1.le, hξ.2.le.trans hs.2⟩).2).1.2
              rw [hLD_eq] at this; exact EReal.coe_le_coe_iff.1 this
            have hg0s : g0 s = g0 a + (s - a) * dg ξ := by
              have hne : s - a ≠ 0 := sub_ne_zero.2 has.ne'
              field_simp at hslope; linarith
            have : (s - a) * LD ≤ (s - a) * dg ξ :=
              mul_le_mul_of_nonneg_left hdgξ (sub_nonneg.2 hs.1)
            linarith
        have hz := memK_add (memK_add (memK_mul hE hx0) (memK_mul hP1 (memK_add hG0 hLR_mem)))
          (memK_mul hP2 hLD_mem)
        exact le_trans (mem_toSet_iff_toE.1 hz.2).1.2 (EReal.coe_le_coe_iff.2 hge)
  · by_cases hRtop : (toI R).hi.toE = ⊤
    · by_contra hlt; push Not at hlt
      set U := max (r a) (((y b - e_h * y a - p2_h * dg a) / p1_h) - g0 a)
      have hU : MemK U R := ⟨hR_wf, mem_toSet_of_toE rR1 rR2
        (le_trans hR1 (EReal.coe_le_coe_iff.2 (le_max_left _ _))) (by rw [hRtop]; exact le_top)⟩
      have hz := memK_add (memK_add (memK_mul hE hx0) (memK_mul hP1 (memK_add hG0 hU)))
        (memK_mul hP2 (hDG a ⟨le_rfl, hab⟩))
      have hle : y b ≤ e_h * y a + p1_h * (g0 a + U) + p2_h * dg a := by
        have : y b - e_h * y a - p2_h * dg a ≤ p1_h * (g0 a + U) := by
          have h1 : (y b - e_h * y a - p2_h * dg a) / p1_h ≤ g0 a + U := by
            linarith [le_max_right (r a) (((y b - e_h * y a - p2_h * dg a) / p1_h) - g0 a)]
          calc y b - e_h * y a - p2_h * dg a
              = p1_h * ((y b - e_h * y a - p2_h * dg a) / p1_h) := (mul_div_cancel₀ _ hP1_pos.ne').symm
            _ ≤ p1_h * (g0 a + U) := mul_le_mul_of_nonneg_left h1 hP1_pos.le
        linarith
      exact not_lt_of_ge (le_trans (EReal.coe_le_coe_iff.2 hle) (mem_toSet_iff_toE.1 hz.2).2.2) hlt
    · by_cases hDtop : (toI DG).hi.toE = ⊤
      · by_contra hlt; push Not at hlt
        set U := max (dg a) ((y b - e_h * y a - p1_h * (g0 a + r a)) / p2_h)
        have hU : MemK U DG := ⟨hDG_wf, mem_toSet_of_toE rD1 rD2
          (le_trans hD1 (EReal.coe_le_coe_iff.2 (le_max_left _ _))) (by rw [hDtop]; exact le_top)⟩
        have hz := memK_add (memK_add (memK_mul hE hx0)
          (memK_mul hP1 (memK_add hG0 (hR a ⟨le_rfl, hab⟩)))) (memK_mul hP2 hU)
        have hle : y b ≤ e_h * y a + p1_h * (g0 a + r a) + p2_h * U := by
          have : y b - e_h * y a - p1_h * (g0 a + r a) ≤ p2_h * U := by
            calc y b - e_h * y a - p1_h * (g0 a + r a)
                = p2_h * ((y b - e_h * y a - p1_h * (g0 a + r a)) / p2_h) :=
                  (mul_div_cancel₀ _ hP2_pos.ne').symm
              _ ≤ p2_h * U := mul_le_mul_of_nonneg_left (le_max_right _ _) hP2_pos.le
          linarith
        exact not_lt_of_ge (le_trans (EReal.coe_le_coe_iff.2 hle) (mem_toSet_iff_toE.1 hz.2).2.2) hlt
      · have hRnb : (toI R).hi.toE ≠ ⊥ := fun h => by rw [h] at hR2; exact absurd hR2 (by simp)
        have hDnb : (toI DG).hi.toE ≠ ⊥ := fun h => by rw [h] at hD2; exact absurd hD2 (by simp)
        set UR : ℝ := ((toI R).hi.toE).toReal
        set UD : ℝ := ((toI DG).hi.toE).toReal
        have hUR_eq : (toI R).hi.toE = (UR : EReal) := (EReal.coe_toReal hRtop hRnb).symm
        have hUD_eq : (toI DG).hi.toE = (UD : EReal) := (EReal.coe_toReal hDtop hDnb).symm
        have hUR_mem : MemK UR R := ⟨hR_wf, mem_toSet_of_toE rR1 rR2
          (by rw [← hUR_eq]; exact le_trans hR1 hR2) (by rw [hUR_eq])⟩
        have hUD_mem : MemK UD DG := ⟨hDG_wf, mem_toSet_of_toE rD1 rD2
          (by rw [← hUD_eq]; exact le_trans hD1 hD2) (by rw [hUD_eq])⟩
        have hle : y b ≤ e_h * y a + p1_h * (g0 a + UR) + p2_h * UD := by
          apply duhamel_order2_le hlam hab hy
          intro s hs
          have hrs : r s ≤ UR := by
            have := (mem_toSet_iff_toE.1 (hR s hs).2).2.2
            rw [hUR_eq] at this; exact EReal.coe_le_coe_iff.1 this
          rcases eq_or_lt_of_le hs.1 with rfl | has
          · linarith
          · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g0 dg has
              (fun u hu => (hg0 u ⟨hu.1, hu.2.trans hs.2⟩).continuousAt.continuousWithinAt)
              (fun u hu => hg0 u ⟨hu.1.le, hu.2.le.trans hs.2⟩)
            have hdgξ : dg ξ ≤ UD := by
              have := (mem_toSet_iff_toE.1 (hDG ξ ⟨hξ.1.le, hξ.2.le.trans hs.2⟩).2).2.2
              rw [hUD_eq] at this; exact EReal.coe_le_coe_iff.1 this
            have hg0s : g0 s = g0 a + (s - a) * dg ξ := by
              have hne : s - a ≠ 0 := sub_ne_zero.2 has.ne'
              field_simp at hslope; linarith
            have : (s - a) * dg ξ ≤ (s - a) * UD :=
              mul_le_mul_of_nonneg_left hdgξ (sub_nonneg.2 hs.1)
            linarith
        have hz := memK_add (memK_add (memK_mul hE hx0) (memK_mul hP1 (memK_add hG0 hUR_mem)))
          (memK_mul hP2 hUD_mem)
        exact le_trans (EReal.coe_le_coe_iff.2 hle) (mem_toSet_iff_toE.1 hz.2).2.2

/-! ### Infinite-dimensional regularity and first-exit theorem -/

/-- Weighted tail regularity on `[t0, t1]`: at each time `t`, `w(i) |a_i(t)| → 0`
(outside finite sets), and `t ↦ a(t)` is continuous in the weighted `ℓ^∞` norm.
Satisfied by every smooth (e.g. `C^{s+1}` or `H^{s+1}`) periodic PDE solution. -/
structure TailRegular {ι : Type*} (w : ι → ℝ) (a : ℝ → ι → ℝ) (t0 t1 : ℝ) : Prop where
  decay : ∀ t ∈ Icc t0 t1, ∀ ε > 0, {i : ι | ε ≤ w i * |a t i|}.Finite
  unif_cont : ∀ t ∈ Icc t0 t1, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc t0 t1, |t' - t| < δ →
    ∀ i, w i * |a t' i - a t i| < ε

/-- Left-derivative sign at a strict right-endpoint maximum: if `f(t) < f(σ)` for all
`t ∈ [a, σ)` (with `a < σ`) and `HasDerivAt f d σ`, then `0 ≤ d`. -/
theorem deriv_nonneg_of_lt_left {f : ℝ → ℝ} {a σ d : ℝ} (hασ : a < σ)
    (hf : HasDerivAt f d σ) (hlt : ∀ t ∈ Ico a σ, f t < f σ) : 0 ≤ d := by
  by_contra hneg
  push Not at hneg
  have htend := hf.tendsto_slope_zero_left
  rw [Metric.tendsto_nhds] at htend
  have hev := htend (-d / 2) (by linarith)
  rw [Filter.Eventually, mem_nhdsWithin] at hev
  obtain ⟨U, hUopen, h0U, hUsub⟩ := hev
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUopen 0 h0U
  set h := min ((σ - a) / 2) (δ / 2)
  have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
  have hmem : -h ∈ U ∩ Iio (0 : ℝ) := by
    refine ⟨hball ?_, by simp [hh_pos]⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hspec : dist ((-h)⁻¹ • (f (σ + -h) - f σ)) d < -d / 2 := hUsub hmem
  rw [Real.dist_eq] at hspec
  have hslope_neg : (-h)⁻¹ • (f (σ + -h) - f σ) < 0 := by
    have := (abs_lt.1 hspec).2
    linarith
  have ht_mem : σ + -h ∈ Ico a σ := by
    constructor
    · have : h ≤ (σ - a) / 2 := min_le_left _ _
      linarith
    · linarith
  have hdiff_neg : f (σ + -h) - f σ < 0 := sub_neg.2 (hlt _ ht_mem)
  have hinv_neg : (-h)⁻¹ < 0 := inv_neg_iff.2 (neg_lt_zero.2 hh_pos)
  have hprod_pos : 0 < (-h)⁻¹ * (f (σ + -h) - f σ) := mul_pos_of_neg_of_neg hinv_neg hdiff_neg
  simp only [smul_eq_mul] at hslope_neg
  linarith

/-- Left-derivative sign at a strict right-endpoint minimum: if `f(σ) < f(t)` for all
`t ∈ [a, σ)` (with `a < σ`) and `HasDerivAt f d σ`, then `d ≤ 0`. -/
theorem deriv_nonpos_of_gt_left {f : ℝ → ℝ} {a σ d : ℝ} (hασ : a < σ)
    (hf : HasDerivAt f d σ) (hgt : ∀ t ∈ Ico a σ, f σ < f t) : d ≤ 0 := by
  have h := deriv_nonneg_of_lt_left hασ hf.neg (fun t ht => neg_lt_neg (hgt t ht))
  linarith

/-- **Infinite-dimensional self-consistent first-exit theorem.**
Given a finite Galerkin index set `S : Finset ι`, interior box predicates `IntB (B i)` on `S`,
and a strict tail bound `w i * |a t i| < C` on `Sᶜ`:
if every solution starting strictly inside stays strictly inside whenever it stays inside on
`[a, σ)` (via Picard inclusion for `i ∈ S` and strict inward drift for `i ∉ S`), then the
solution stays strictly inside for all `t ∈ [a, b]`. -/
theorem first_exit_infinite {ι : Type*} {S : Finset ι} {w : ι → ℝ} {C a b : ℝ}
    {B : ι → KI} {x : ℝ → ι → ℝ}
    (hC : 0 < C)
    (hw : ∀ i, 0 < w i)
    (hreg : TailRegular w x a b)
    (hcont_fin : ∀ i ∈ S, ContinuousOn (fun t => x t i) (Icc a b))
    (hinit_fin : ∀ i ∈ S, IntB (B i) (x a i))
    (hinit_tail : ∀ i ∉ S, w i * |x a i| < C)
    (hpicard : ∀ σ ∈ Ioc a b,
      (∀ t ∈ Ico a σ, (∀ i ∈ S, IntB (B i) (x t i)) ∧ (∀ i ∉ S, w i * |x t i| < C)) →
      ∀ i ∈ S, IntB (B i) (x σ i))
    (htail_iso : ∀ σ ∈ Ioc a b,
      (∀ t ∈ Ico a σ, (∀ i ∈ S, IntB (B i) (x t i)) ∧ (∀ i ∉ S, w i * |x t i| < C)) →
      ∀ i ∉ S, w i * |x σ i| = C → False) :
    ∀ t ∈ Icc a b, (∀ i ∈ S, IntB (B i) (x t i)) ∧ (∀ i ∉ S, w i * |x t i| < C) := by
  classical
  set Good : Set ℝ := {t | (∀ i ∈ S, IntB (B i) (x t i)) ∧ (∀ i ∉ S, w i * |x t i| < C)}
  set Bad : Set ℝ := Icc a b ∩ Goodᶜ
  have hBad_closed : IsClosed Bad := by
    rw [← isOpen_compl_iff]
    rw [Metric.isOpen_iff]
    intro t ht
    by_cases htab : t ∈ Icc a b
    · have htGood : t ∈ Good := by
        by_contra hng; exact ht ⟨htab, hng⟩
      have hfin_big : {i : ι | C / 2 ≤ w i * |x t i|}.Finite := hreg.decay t htab (C / 2) (by linarith)
      set F : Finset ι := hfin_big.toFinset.filter (fun i => i ∉ S)
      have hη : ∃ η > 0, ∀ i ∉ S, w i * |x t i| ≤ C - η := by
        by_cases hF : F.Nonempty
        · have hmax_lt : F.sup' hF (fun i => w i * |x t i|) < C := by
            rw [Finset.sup'_lt_iff]
            intro i hi
            exact htGood.2 i (Finset.mem_filter.1 hi).2
          refine ⟨min (C / 2) (C - F.sup' hF (fun i => w i * |x t i|)),
            lt_min (by linarith) (by linarith), fun i hiS => ?_⟩
          by_cases hiF : i ∈ F
          · have hle := Finset.le_sup' (f := fun i => w i * |x t i|) hiF
            have := min_le_right (C / 2) (C - F.sup' hF (fun i => w i * |x t i|))
            linarith
          · have hnotbig : ¬ (C / 2 ≤ w i * |x t i|) := by
              intro hbig
              exact hiF (Finset.mem_filter.2 ⟨hfin_big.mem_toFinset.2 hbig, hiS⟩)
            have := min_le_left (C / 2) (C - F.sup' hF (fun i => w i * |x t i|))
            linarith
        · refine ⟨C / 2, by linarith, fun i hiS => ?_⟩
          have hnotbig : ¬ (C / 2 ≤ w i * |x t i|) := by
            intro hbig
            exact hF ⟨i, Finset.mem_filter.2 ⟨hfin_big.mem_toFinset.2 hbig, hiS⟩⟩
          linarith
      obtain ⟨η, hη_pos, hη_bound⟩ := hη
      obtain ⟨δ_tail, hδ_tail_pos, hδ_tail⟩ := hreg.unif_cont t htab (η / 2) (by linarith)
      have hfin_open : ∃ δ_fin > 0, ∀ t' ∈ Icc a b, |t' - t| < δ_fin →
          ∀ i ∈ S, IntB (B i) (x t' i) := by
        have hopen_int : ∀ i : ι, IsOpen {y : ℝ | IntB (B i) y} := fun i =>
          isOpen_Ioo.preimage continuous_coe_real_ereal
        have hex : ∀ i ∈ S, ∃ δ > 0, ∀ t' ∈ Icc a b, |t' - t| < δ → IntB (B i) (x t' i) := by
          intro i hi
          have hnbhd : (fun s => x s i) ⁻¹' {y : ℝ | IntB (B i) y} ∈ nhdsWithin t (Icc a b) :=
            (hcont_fin i hi t htab).preimage_mem_nhdsWithin ((hopen_int i).mem_nhds (htGood.1 i hi))
          rw [Metric.mem_nhdsWithin_iff] at hnbhd
          obtain ⟨δ, hδ, hsub⟩ := hnbhd
          exact ⟨δ, hδ, fun t' ht' hdist => hsub ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht'⟩⟩
        choose δf hδf using hex
        by_cases hS : S.Nonempty
        · refine ⟨S.inf' hS (fun i => if h : i ∈ S then δf i h else 1), ?_, ?_⟩
          · show 0 < S.inf' hS (fun i => if h : i ∈ S then δf i h else 1)
            rw [Finset.lt_inf'_iff]
            intro i hi; simp [hi, (hδf i hi).1]
          · intro t' ht' hdist i hi
            have hle : S.inf' hS (fun i => if h : i ∈ S then δf i h else 1) ≤ δf i hi := by
              have h1 := Finset.inf'_le (f := fun j => if h : j ∈ S then δf j h else 1) hi
              simp [hi] at h1
              exact h1
            exact (hδf i hi).2 t' ht' (lt_of_lt_of_le hdist hle)
        · exact ⟨1, one_pos, fun _ _ _ i hi => absurd ⟨i, hi⟩ hS⟩
      obtain ⟨δ_fin, hδ_fin_pos, hδ_fin⟩ := hfin_open
      refine ⟨min δ_tail δ_fin, lt_min hδ_tail_pos hδ_fin_pos, fun t' ht' => ?_⟩
      intro hbad
      have hdist : |t' - t| < min δ_tail δ_fin := by rwa [Metric.mem_ball, Real.dist_eq] at ht'
      apply hbad.2
      refine ⟨hδ_fin t' hbad.1 (lt_of_lt_of_le hdist (min_le_right _ _)), fun i hiS => ?_⟩
      have hdiff := hδ_tail t' hbad.1 (lt_of_lt_of_le hdist (min_le_left _ _)) i
      have htri : |x t' i| ≤ |x t i| + |x t' i - x t i| := by
        have := abs_add_le (x t i) (x t' i - x t i)
        simpa [add_sub_cancel] using this
      have hwi := hw i
      have hmul : w i * |x t' i| ≤ w i * |x t i| + w i * |x t' i - x t i| := by nlinarith
      linarith [hη_bound i hiS]
    · have hopen : IsOpen (Icc a b)ᶜ := isClosed_Icc.isOpen_compl
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t htab
      exact ⟨δ, hδ, fun t' ht' hbad => hball ht' hbad.1⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hbad1⟩ := hcon
  have hne : Bad.Nonempty := ⟨t1, ht1, fun h => by
    obtain ⟨i, hiS, hge⟩ := hbad1 h.1
    exact not_le_of_gt (h.2 i hiS) hge⟩
  have hbdd : BddBelow Bad := ⟨a, fun t ht => ht.1.1⟩
  have hσ_mem : sInf Bad ∈ Bad := hBad_closed.csInf_mem hne hbdd
  set σ := sInf Bad
  have hσ_gt : a < σ := by
    rcases eq_or_lt_of_le hσ_mem.1.1 with haσ | hlt
    · exfalso; apply hσ_mem.2; rw [← haσ]; exact ⟨hinit_fin, hinit_tail⟩
    · exact hlt
  have hprev : ∀ t ∈ Ico a σ, (∀ i ∈ S, IntB (B i) (x t i)) ∧ (∀ i ∉ S, w i * |x t i| < C) := by
    intro t ht
    by_contra hnot
    have hmem : t ∈ Bad := ⟨⟨ht.1, le_trans ht.2.le hσ_mem.1.2⟩, hnot⟩
    exact not_lt_of_ge (csInf_le hbdd hmem) ht.2
  have hσ_fin : ∀ i ∈ S, IntB (B i) (x σ i) := hpicard σ ⟨hσ_gt, hσ_mem.1.2⟩ hprev
  have hσ_tail_ge : ∃ i ∉ S, C ≤ w i * |x σ i| := by
    by_contra hall
    push Not at hall
    exact hσ_mem.2 ⟨hσ_fin, hall⟩
  obtain ⟨i, hiS, hge⟩ := hσ_tail_ge
  have hle : w i * |x σ i| ≤ C := by
    by_contra hgt
    push Not at hgt
    set ε := (w i * |x σ i| - C) / 2
    have hε_pos : 0 < ε := by simp only [ε]; linarith
    obtain ⟨δ, hδ, huc⟩ := hreg.unif_cont σ hσ_mem.1 ε hε_pos
    set t' := max a (σ - δ / 2)
    have ht'_Ico : t' ∈ Ico a σ := ⟨le_max_left _ _, max_lt hσ_gt (by linarith)⟩
    have ht'_Icc : t' ∈ Icc a b := ⟨ht'_Ico.1, le_trans ht'_Ico.2.le hσ_mem.1.2⟩
    have hdist : |t' - σ| < δ := by
      rw [abs_of_neg (sub_neg.2 ht'_Ico.2)]
      have : σ - δ / 2 ≤ t' := le_max_right _ _
      linarith
    have hdiff := huc t' ht'_Icc hdist i
    have htri : |x σ i| ≤ |x t' i| + |x t' i - x σ i| := by
      have h1 : |x σ i - x t' i| = |x t' i - x σ i| := abs_sub_comm _ _
      have h2 := abs_add_le (x t' i) (x σ i - x t' i)
      rw [add_sub_cancel, h1] at h2
      exact h2
    have hwi := hw i
    have hmul : w i * |x σ i| ≤ w i * |x t' i| + w i * |x t' i - x σ i| := by nlinarith
    have hlt' := (hprev t' ht'_Ico).2 i hiS
    have hε_def : ε = (w i * |x σ i| - C) / 2 := rfl
    linarith
  exact htail_iso σ ⟨hσ_gt, hσ_mem.1.2⟩ hprev i hiS (le_antisymm hle hge)

end RealFP.PDE
