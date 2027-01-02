/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Scaled-integer interval arithmetic (`II`) for fast kernel-checked PDE time-evolution proofs.

An `II` value `⟨lo, hi⟩` with scale `S : ℕ` (`0 < S`) represents the closed real interval
`[lo / S, hi / S]`. Because `Int.add`, `Int.mul`, and `Int.tdiv`/`Int.ediv` reduce via
GMP in the Lean 4 kernel, `II` arithmetic is ~500× faster than `KI` (bit-level IEEE-754)
inside `decide +kernel`, while `KI.exp` is used only once at trajectory startup to certify
the Duhamel factors `E_k, P1_k, P2_k` into `II`.
-/
import RealFPMathlib.PDE.Basic

open Interval64 Interval64.Spec Interval64.KF
open Set

noncomputable section

namespace RealFP.PDE

/-- Scaled-integer interval `[lo / S, hi / S]`. -/
structure II where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Real membership in a scaled-integer interval `[X.lo / S, X.hi / S]`. -/
def MemI (S : ℕ) (x : ℝ) (X : II) : Prop :=
  (X.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (X.hi : ℝ) / (S : ℝ)

/-- Strict interior membership `x ∈ (X.lo / S, X.hi / S)`. -/
def IntI (S : ℕ) (X : II) (x : ℝ) : Prop :=
  (X.lo : ℝ) / (S : ℝ) < x ∧ x < (X.hi : ℝ) / (S : ℝ)

@[inline] def iiZero : II := ⟨0, 0⟩
@[inline] def iiOne (S : ℕ) : II := ⟨S, S⟩
@[inline] def iiAdd (a b : II) : II := ⟨a.lo + b.lo, a.hi + b.hi⟩
@[inline] def iiSub (a b : II) : II := ⟨a.lo - b.hi, a.hi - b.lo⟩
@[inline] def iiNeg (a : II) : II := ⟨-a.hi, -a.lo⟩
@[inline] def iiHull (a b : II) : II := ⟨min a.lo b.lo, max a.hi b.hi⟩
@[inline] def iiAbs (a : II) : II := ⟨0, max (max (-a.lo) a.lo) (max (-a.hi) a.hi)⟩
@[inline] def iiSym (a : II) : II := ⟨-a.hi, a.hi⟩

/-- Scaled multiplication `a * b` rounded outward by `1 / S` using integer Euclidean division. -/
@[inline] def iiMul (S : ℕ) (a b : II) : II :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  let s : Int := (S : Int)
  ⟨mn / s, -((-mx) / s)⟩

/-- Strict inclusion `A ⊂ int(B)`. -/
@[inline] def inI (A B : II) : Bool :=
  decide (B.lo < A.lo) && decide (A.hi < B.hi)

/-- Strict comparison `A.hi < B.lo`. -/
@[inline] def ltI (A B : II) : Bool :=
  decide (A.hi < B.lo)

/-- Non-strict comparison `A.hi ≤ B.lo`. -/
@[inline] def leI (A B : II) : Bool :=
  decide (A.hi ≤ B.lo)

/-- Non-strict inclusion `A ⊆ B`. -/
@[inline] def subsetI (A B : II) : Bool :=
  decide (B.lo ≤ A.lo) && decide (A.hi ≤ B.hi)

/-- Outward-rounded rational `q` as an `II` at scale `S`. -/
def iiOfRat (S : ℕ) (q : ℚ) : II :=
  let num : Int := q.num * (S : Int)
  let den : Int := (q.den : Int)
  ⟨num / den, -((-num) / den)⟩

/-- Outward-rounded rational interval `[lo, hi]` as an `II` at scale `S`. -/
def iiOfRatInterval (S : ℕ) (lo hi : ℚ) : II :=
  ⟨(iiOfRat S lo).lo, (iiOfRat S hi).hi⟩

/-- Sum of a list of `II`s. -/
def sumI (L : List II) : II := L.foldl iiAdd iiZero

/-- 1-based lookup into a list of `II`s. -/
@[inline] def getMI (L : List II) (k : ℕ) : II := L.getD (k - 1) iiZero

/-- Fold `iiHull` over a list starting from `init`. -/
def maxListI (init : II) (L : List II) : II := L.foldl iiHull init

/-! ### Soundness lemmas for `II` operations -/

theorem memI_zero {S : ℕ} : MemI S 0 iiZero := by
  simp [MemI, iiZero]

theorem memI_one {S : ℕ} (hS : 0 < S) : MemI S 1 (iiOne S) := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  simp [MemI, iiOne, div_self hSr.ne']

theorem memI_add {S : ℕ} {x y : ℝ} {A B : II} (hx : MemI S x A) (hy : MemI S y B) :
    MemI S (x + y) (iiAdd A B) := by
  simp only [MemI, iiAdd, Int.cast_add, add_div]
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

theorem memI_sub {S : ℕ} {x y : ℝ} {A B : II} (hx : MemI S x A) (hy : MemI S y B) :
    MemI S (x - y) (iiSub A B) := by
  simp only [MemI, iiSub, Int.cast_sub, sub_div]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem memI_neg {S : ℕ} {x : ℝ} {A : II} (hx : MemI S x A) :
    MemI S (-x) (iiNeg A) := by
  simp only [MemI, iiNeg, Int.cast_neg, neg_div]
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem memI_hull_left {S : ℕ} {x : ℝ} {A B : II} (hx : MemI S x A) :
    MemI S x (iiHull A B) := by
  simp only [MemI, iiHull, Int.cast_min, Int.cast_max]
  have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  exact ⟨le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hS) hx.1,
         le_trans hx.2 (div_le_div_of_nonneg_right (le_max_left _ _) hS)⟩

theorem memI_hull_right {S : ℕ} {x : ℝ} {A B : II} (hx : MemI S x B) :
    MemI S x (iiHull A B) := by
  simp only [MemI, iiHull, Int.cast_min, Int.cast_max]
  have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  exact ⟨le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hS) hx.1,
         le_trans hx.2 (div_le_div_of_nonneg_right (le_max_right _ _) hS)⟩

theorem memI_of_between {S : ℕ} {X : II} {u v z : ℝ}
    (hu : MemI S u X) (hv : MemI S v X) (h1 : u ≤ z) (h2 : z ≤ v) :
    MemI S z X :=
  ⟨le_trans hu.1 h1, le_trans h2 hv.2⟩

theorem memI_abs {S : ℕ} {x : ℝ} {A : II} (hS : 0 < S) (hx : MemI S x A) :
    MemI S |x| (iiAbs A) := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  simp only [MemI, iiAbs, Int.cast_zero, zero_div, Int.cast_max, Int.cast_neg]
  refine ⟨abs_nonneg x, ?_⟩
  rw [abs_le]
  constructor
  · have h1 : -(A.lo : ℝ) ≤ max (max (-(A.lo : ℝ)) (A.lo : ℝ)) (max (-(A.hi : ℝ)) (A.hi : ℝ)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 := div_le_div_of_nonneg_right h1 hSr.le
    linarith [hx.1, show -(A.lo : ℝ) / (S : ℝ) = -((A.lo : ℝ) / (S : ℝ)) by ring]
  · have h1 : (A.hi : ℝ) ≤ max (max (-(A.lo : ℝ)) (A.lo : ℝ)) (max (-(A.hi : ℝ)) (A.hi : ℝ)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans hx.2 (div_le_div_of_nonneg_right h1 hSr.le)

theorem memI_sym {S : ℕ} {x r : ℝ} {R : II} (hr : MemI S r R) (hx : |x| ≤ r) :
    MemI S x (iiSym R) := by
  simp only [MemI, iiSym, Int.cast_neg, neg_div]
  have habs := abs_le.1 hx
  exact ⟨by linarith [hr.2, habs.1], by linarith [hr.2, habs.2]⟩

private theorem int_ediv_le_div {a b : Int} (hb : 0 < b) :
    ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbr]
  have h : (a / b) * b ≤ a := by
    have hnn : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
    linarith [Int.mul_ediv_add_emod a b, mul_comm b (a / b)]
  exact_mod_cast h

private theorem div_le_neg_ediv_neg {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((-((-a) / b) : Int) : ℝ) := by
  have h := int_ediv_le_div (a := -a) hb
  push_cast at h ⊢
  linarith [show -(a : ℝ) / (b : ℝ) = -((a : ℝ) / (b : ℝ)) by ring]

theorem memI_mul {S : ℕ} {x y : ℝ} {A B : II} (hS : 0 < S)
    (hx : MemI S x A) (hy : MemI S y B) :
    MemI S (x * y) (iiMul S A B) := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSi : (0 : Int) < (S : Int) := by exact_mod_cast hS
  set a1 : ℝ := (A.lo : ℝ) / (S : ℝ)
  set a2 : ℝ := (A.hi : ℝ) / (S : ℝ)
  set b1 : ℝ := (B.lo : ℝ) / (S : ℝ)
  set b2 : ℝ := (B.hi : ℝ) / (S : ℝ)
  -- x * y lies between min and max of the 4 corner products
  have hcorners : min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
      x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
    have hx1 : a1 ≤ x := hx.1
    have hx2 : x ≤ a2 := hx.2
    have hy1 : b1 ≤ y := hy.1
    have hy2 : y ≤ b2 := hy.2
    have hxy_lo : min (x * b1) (x * b2) ≤ x * y ∧ x * y ≤ max (x * b1) (x * b2) := by
      by_cases hx0 : 0 ≤ x
      · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 hx0),
               le_trans (mul_le_mul_of_nonneg_left hy2 hx0) (le_max_right _ _)⟩
      · push Not at hx0
        exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 hx0.le),
               le_trans (mul_le_mul_of_nonpos_left hy1 hx0.le) (le_max_left _ _)⟩
    have hb1_b : min (a1 * b1) (a2 * b1) ≤ x * b1 ∧ x * b1 ≤ max (a1 * b1) (a2 * b1) := by
      by_cases hb0 : 0 ≤ b1
      · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hb0),
               le_trans (mul_le_mul_of_nonneg_right hx2 hb0) (le_max_right _ _)⟩
      · push Not at hb0
        exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 hb0.le),
               le_trans (mul_le_mul_of_nonpos_right hx1 hb0.le) (le_max_left _ _)⟩
    have hb2_b : min (a1 * b2) (a2 * b2) ≤ x * b2 ∧ x * b2 ≤ max (a1 * b2) (a2 * b2) := by
      by_cases hb0 : 0 ≤ b2
      · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hb0),
               le_trans (mul_le_mul_of_nonneg_right hx2 hb0) (le_max_right _ _)⟩
      · push Not at hb0
        exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 hb0.le),
               le_trans (mul_le_mul_of_nonpos_right hx1 hb0.le) (le_max_left _ _)⟩
    constructor
    · refine le_trans ?_ hxy_lo.1
      exact le_min (le_trans (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
                                     (le_trans (min_le_right _ _) (min_le_left _ _))) hb1_b.1)
                   (le_trans (le_min (le_trans (min_le_left _ _) (min_le_right _ _))
                                     (le_trans (min_le_right _ _) (min_le_right _ _))) hb2_b.1)
    · refine le_trans hxy_lo.2 ?_
      exact max_le (le_trans hb1_b.2 (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
                                             (le_trans (le_max_left _ _) (le_max_right _ _))))
                   (le_trans hb2_b.2 (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
                                             (le_trans (le_max_right _ _) (le_max_right _ _))))
  set mn : Int := min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))
  set mx : Int := max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))
  have hmin_div : ∀ (u v c : ℝ), 0 ≤ c → min u v / c = min (u / c) (v / c) := fun u v c hc => by
    rcases le_total u v with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]
  have hmax_div : ∀ (u v c : ℝ), 0 ≤ c → max u v / c = max (u / c) (v / c) := fun u v c hc => by
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]
  have hmn_eq : (mn : ℝ) / ((S : ℝ) * (S : ℝ)) =
      min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) := by
    have hSS : (0 : ℝ) ≤ (S : ℝ) * (S : ℝ) := (mul_pos hSr hSr).le
    simp only [mn, a1, a2, b1, b2, Int.cast_min, Int.cast_mul, hmin_div _ _ _ hSS]
    congr 1 <;> congr 1 <;> ring
  have hmx_eq : (mx : ℝ) / ((S : ℝ) * (S : ℝ)) =
      max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
    have hSS : (0 : ℝ) ≤ (S : ℝ) * (S : ℝ) := (mul_pos hSr hSr).le
    simp only [mx, a1, a2, b1, b2, Int.cast_max, Int.cast_mul, hmax_div _ _ _ hSS]
    congr 1 <;> congr 1 <;> ring
  unfold MemI iiMul
  dsimp only
  constructor
  · have h1 := int_ediv_le_div (a := mn) hSi
    have h2 : ((mn / (S : Int) : Int) : ℝ) / (S : ℝ) ≤ (mn : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right h1 hSr.le
    rw [hmn_eq] at h2
    exact le_trans h2 hcorners.1
  · have h1 := div_le_neg_ediv_neg (a := mx) hSi
    have h2 : (mx : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ ((-((-mx) / (S : Int)) : Int) : ℝ) / (S : ℝ) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right h1 hSr.le
    rw [hmx_eq] at h2
    exact le_trans hcorners.2 h2

theorem memI_ofRat {S : ℕ} (hS : 0 < S) (q : ℚ) : MemI S (q : ℝ) (iiOfRat S q) := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hden : (0 : Int) < (q.den : Int) := by exact_mod_cast q.pos
  have hq : (q : ℝ) = ((q.num * (S : Int) : Int) : ℝ) / ((q.den : Int) : ℝ) / (S : ℝ) := by
    rw [Rat.cast_def]; push_cast; field_simp
  unfold MemI iiOfRat
  dsimp only
  rw [hq]
  exact ⟨div_le_div_of_nonneg_right (int_ediv_le_div hden) hSr.le,
         div_le_div_of_nonneg_right (div_le_neg_ediv_neg hden) hSr.le⟩

theorem memI_ofRatInterval {S : ℕ} (hS : 0 < S) {lo hi : ℚ} {x : ℝ}
    (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) : MemI S x (iiOfRatInterval S lo hi) :=
  ⟨le_trans (memI_ofRat hS lo).1 h1, le_trans h2 (memI_ofRat hS hi).2⟩

theorem inI_sound {S : ℕ} (hS : 0 < S) {A B : II} (h : inI A B = true) :
    (∀ x, MemI S x A → IntI S B x) ∧ (∀ x, IntI S B x → MemI S x B) := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  simp only [inI, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨hx.1.le, hx.2.le⟩⟩
  · exact lt_of_lt_of_le (div_lt_div_of_pos_right (by exact_mod_cast h.1) hSr) hx.1
  · exact lt_of_le_of_lt hx.2 (div_lt_div_of_pos_right (by exact_mod_cast h.2) hSr)

theorem ltI_sound {S : ℕ} (hS : 0 < S) {A B : II} (h : ltI A B = true) {a b : ℝ}
    (ha : MemI S a A) (hb : MemI S b B) : a < b := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  simp only [ltI, decide_eq_true_eq] at h
  exact lt_of_le_of_lt ha.2 (lt_of_lt_of_le (div_lt_div_of_pos_right (by exact_mod_cast h) hSr) hb.1)

theorem leI_sound {S : ℕ} (hS : 0 < S) {A B : II} (h : leI A B = true) {a b : ℝ}
    (ha : MemI S a A) (hb : MemI S b B) : a ≤ b := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  simp only [leI, decide_eq_true_eq] at h
  exact le_trans ha.2 (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h) hSr.le) hb.1)

theorem subsetI_sound {S : ℕ} (hS : 0 < S) {A B : II} (h : subsetI A B = true) {x : ℝ}
    (hx : MemI S x A) : MemI S x B := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  simp only [subsetI, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h.1) hSr.le) hx.1,
         le_trans hx.2 (div_le_div_of_nonneg_right (by exact_mod_cast h.2) hSr.le)⟩

theorem memI_sumI {S : ℕ} {ι : Type*} (l : List ι) (f : ι → ℝ) (F : ι → II)
    (h : ∀ x ∈ l, MemI S (f x) (F x)) :
    MemI S (l.map f).sum (sumI (l.map F)) := by
  unfold sumI
  suffices ∀ (accR : ℝ) (accI : II), MemI S accR accI →
      MemI S (accR + (l.map f).sum) (List.foldl iiAdd accI (l.map F)) by
    simpa using this 0 iiZero memI_zero
  induction l with
  | nil => intro accR accI hacc; simpa using hacc
  | cons a rest ih =>
    intro accR accI hacc
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have hnext := ih (fun x hx => h x (by simp [hx])) (accR + f a) (iiAdd accI (F a))
      (memI_add hacc (h a (by simp)))
    simpa [add_assoc] using hnext

theorem memI_maxListI {S : ℕ} {ι : Type*} (l : List ι) (f : ι → ℝ) (F : ι → II)
    (initR : ℝ) (initI : II) (hinit : MemI S initR initI)
    (h : ∀ x ∈ l, MemI S (f x) (F x)) :
    ∃ M : ℝ, MemI S M (maxListI initI (l.map F)) ∧ initR ≤ M ∧ ∀ x ∈ l, f x ≤ M := by
  unfold maxListI
  induction l generalizing initR initI with
  | nil => exact ⟨initR, hinit, le_rfl, fun x hx => by simp at hx⟩
  | cons a rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hmax : MemI S (max initR (f a)) (iiHull initI (F a)) := by
      rcases max_choice initR (f a) with h' | h' <;> rw [h']
      · exact memI_hull_left hinit
      · exact memI_hull_right (h a (by simp))
    obtain ⟨M, hMI, hle1, hle2⟩ := ih (max initR (f a)) (iiHull initI (F a))
      hmax (fun x hx => h x (by simp [hx]))
    refine ⟨M, hMI, le_trans (le_max_left _ _) hle1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hrest
    · exact le_trans (le_max_right _ _) hle1
    · exact hle2 x hrest

/-- Convert a `KI` into an outward-rounded `II` at scale `S`, certified by `MemK`. -/
def kiToII (S : ℕ) (K : KI) : II :=
  match Spec.bitsToRat? (UInt64.ofNat K.lo), Spec.bitsToRat? (UInt64.ofNat K.hi) with
  | some lo, some hi => iiOfRatInterval S lo hi
  | _, _ => ⟨0, 0⟩

/-- Executable check that `KI` `K` is enclosed by `II` `I` at scale `S`. -/
def kiSubsetII (S : ℕ) (K : KI) (I : II) : Bool :=
  let loK := KI.ofRat ((I.lo : ℚ) / (S : ℚ))
  let hiK := KI.ofRat ((I.hi : ℚ) / (S : ℚ))
  wfK K && wfK loK && wfK hiK && !isNaN K.lo && !isNaN K.hi &&
    !isNaN loK.hi && !isNaN hiK.lo && le loK.hi K.lo && le K.hi hiK.lo

theorem kiSubsetII_sound {S : ℕ} (_hS : 0 < S) {K : KI} {I : II}
    (h : kiSubsetII S K I = true) {x : ℝ} (hx : MemK x K) : MemI S x I := by
  simp only [kiSubsetII, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hK, hlo⟩, hhi⟩, _⟩, _⟩, _⟩, _⟩, h1⟩, h2⟩ := h
  have hK' := wfK_wf hK
  have hlo' := wfK_wf hlo
  have hhi' := wfK_wf hhi
  obtain ⟨⟨rx1, hx1⟩, ⟨rx2, hx2⟩⟩ := mem_toSet_iff_toE.1 hx.2
  have hloM := memK_ofRat ((I.lo : ℚ) / (S : ℚ))
  have hhiM := memK_ofRat ((I.hi : ℚ) / (S : ℚ))
  obtain ⟨_, ⟨rlo2, hlo2⟩⟩ := mem_toSet_iff_toE.1 hloM.2
  obtain ⟨⟨rhi1, hhi1⟩, _⟩ := mem_toSet_iff_toE.1 hhiM.2
  simp only [toI] at rx1 hx1 rx2 hx2 rlo2 hlo2 rhi1 hhi1
  have c1 : toF (KI.ofRat ((I.lo : ℚ) / (S : ℚ))).hi ≤ toF K.lo := by
    have := le_toF hlo'.2 hK'.1; rw [h1] at this; exact of_decide_eq_true this
  have c2 : toF K.hi ≤ toF (KI.ofRat ((I.hi : ℚ) / (S : ℚ))).lo := by
    have := le_toF hK'.2 hhi'.1; rw [h2] at this; exact of_decide_eq_true this
  rw [float_le_iff_toE rlo2 rx1] at c1
  rw [float_le_iff_toE rx2 rhi1] at c2
  have h1' : (((I.lo : ℚ) / (S : ℚ) : ℚ) : ℝ) ≤ x :=
    EReal.coe_le_coe_iff.1 (le_trans hlo2 (le_trans c1 hx1))
  have h2' : x ≤ (((I.hi : ℚ) / (S : ℚ) : ℚ) : ℝ) :=
    EReal.coe_le_coe_iff.1 (le_trans hx2 (le_trans c2 hhi1))
  unfold MemI
  push_cast at h1' h2'
  exact ⟨h1', h2'⟩

/-! ### Duhamel tube, order-2 endpoint, and first-exit theorem for `II` -/

theorem duhamel_tube_memI {S : ℕ} {y g : ℝ → ℝ} {lam a b : ℝ} {X G E P1 : II}
    (hS : 0 < S) (hlam : 0 < lam) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (-lam * y t + g t) t)
    (hx0 : MemI S (y a) X)
    (hg : ∀ t ∈ Icc a b, MemI S (g t) G)
    (hE : MemI S (Real.exp (-lam * (b - a))) E)
    (hP1 : MemI S ((1 - Real.exp (-lam * (b - a))) / lam) P1) :
    ∀ t ∈ Icc a b, MemI S (y t) (iiHull X (iiAdd (iiMul S E X) (iiMul S P1 G))) := by
  intro t ht
  have hup := duhamel_order1_le hlam hy (U := (G.hi : ℝ) / (S : ℝ)) (fun s hs => (hg s hs).2) t ht
  have hlo := duhamel_order1_ge hlam hy (L := (G.lo : ℝ) / (S : ℝ)) (fun s hs => (hg s hs).1) t ht
  set α := Real.exp (-lam * (t - a))
  set β := (1 - α) / lam
  have hα_pos : 0 < α := Real.exp_pos _
  have hα_le1 : α ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith [ht.1])
  have hα_ge : Real.exp (-lam * (b - a)) ≤ α :=
    Real.exp_le_exp.2 (by nlinarith [ht.2])
  have hβ_nn : 0 ≤ β := div_nonneg (by linarith) hlam.le
  have hβ_le : β ≤ (1 - Real.exp (-lam * (b - a))) / lam :=
    div_le_div_of_nonneg_right (by linarith) hlam.le
  -- Write α * y a + β * U as convex combination of y a and (E_val * y a + P1_val * U)
  set E_val := Real.exp (-lam * (b - a))
  set P1_val := (1 - E_val) / lam
  have hEnd_hi : MemI S (E_val * y a + P1_val * ((G.hi : ℝ) / (S : ℝ)))
      (iiAdd (iiMul S E X) (iiMul S P1 G)) :=
    memI_add (memI_mul hS hE hx0) (memI_mul hS hP1 ⟨(hg a ⟨le_rfl, hab⟩).1.trans (hg a ⟨le_rfl, hab⟩).2, le_rfl⟩)
  have hEnd_lo : MemI S (E_val * y a + P1_val * ((G.lo : ℝ) / (S : ℝ)))
      (iiAdd (iiMul S E X) (iiMul S P1 G)) :=
    memI_add (memI_mul hS hE hx0) (memI_mul hS hP1 ⟨le_rfl, (hg a ⟨le_rfl, hab⟩).1.trans (hg a ⟨le_rfl, hab⟩).2⟩)
  have hH_ya := memI_hull_left (B := iiAdd (iiMul S E X) (iiMul S P1 G)) hx0
  have hH_hi := memI_hull_right (A := X) hEnd_hi
  have hH_lo := memI_hull_right (A := X) hEnd_lo
  -- Convex combination weight θ = (1 - α) / (1 - E_val) ∈ [0, 1] when a < b
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have : t = a := le_antisymm ht.2 ht.1; subst this; exact hH_ya
  have h1E_pos : 0 < 1 - E_val := by
    have : -lam * (b - a) < 0 := by nlinarith
    linarith [Real.exp_lt_one_iff.2 this]
  set θ := (1 - α) / (1 - E_val)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) h1E_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one h1E_pos).2 (by linarith)
  have hconv_hi : α * y a + β * ((G.hi : ℝ) / (S : ℝ)) =
      (1 - θ) * y a + θ * (E_val * y a + P1_val * ((G.hi : ℝ) / (S : ℝ))) := by
    simp only [θ, β, P1_val]; field_simp; ring
  have hconv_lo : α * y a + β * ((G.lo : ℝ) / (S : ℝ)) =
      (1 - θ) * y a + θ * (E_val * y a + P1_val * ((G.lo : ℝ) / (S : ℝ))) := by
    simp only [θ, β, P1_val]; field_simp; ring
  set H := iiHull X (iiAdd (iiMul S E X) (iiMul S P1 G))
  constructor
  · have h1 : (H.lo : ℝ) / (S : ℝ) ≤ (1 - θ) * y a + θ * (E_val * y a + P1_val * ((G.lo : ℝ) / (S : ℝ))) := by
      have := add_le_add (mul_le_mul_of_nonneg_left hH_ya.1 (by linarith : 0 ≤ 1 - θ))
                         (mul_le_mul_of_nonneg_left hH_lo.1 hθ0)
      linarith
    linarith [hconv_lo, hlo]
  · have h2 : (1 - θ) * y a + θ * (E_val * y a + P1_val * ((G.hi : ℝ) / (S : ℝ))) ≤ (H.hi : ℝ) / (S : ℝ) := by
      have := add_le_add (mul_le_mul_of_nonneg_left hH_ya.2 (by linarith : 0 ≤ 1 - θ))
                         (mul_le_mul_of_nonneg_left hH_hi.2 hθ0)
      linarith
    linarith [hconv_hi, hup]

theorem duhamel_order2_memI {S : ℕ} {y g0 r dg : ℝ → ℝ} {lam a b : ℝ} {X G0 R DG E P1 P2 : II}
    (hS : 0 < S) (hlam : 0 < lam) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (-lam * y t + (g0 t + r t)) t)
    (hg0 : ∀ t ∈ Icc a b, HasDerivAt g0 (dg t) t)
    (hx0 : MemI S (y a) X)
    (hG0 : MemI S (g0 a) G0)
    (hR : ∀ t ∈ Icc a b, MemI S (r t) R)
    (hDG : ∀ t ∈ Icc a b, MemI S (dg t) DG)
    (hE : MemI S (Real.exp (-lam * (b - a))) E)
    (hP1 : MemI S ((1 - Real.exp (-lam * (b - a))) / lam) P1)
    (hP2 : MemI S ((lam * (b - a) - 1 + Real.exp (-lam * (b - a))) / lam ^ 2) P2) :
    MemI S (y b) (iiAdd (iiAdd (iiMul S E X) (iiMul S P1 (iiAdd G0 R))) (iiMul S P2 DG)) := by
  have hg0_up : ∀ t ∈ Icc a b, g0 t ≤ g0 a + ((DG.hi : ℝ) / (S : ℝ)) * (t - a) := by
    intro t ht
    have hanti : AntitoneOn (fun s => g0 s - ((DG.hi : ℝ) / (S : ℝ)) * (s - a)) (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      · exact ContinuousOn.sub (fun s hs => (hg0 s hs).continuousAt.continuousWithinAt)
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      · intro s hs
        have h1 := hg0 s (interior_subset hs)
        have h2 : HasDerivAt (fun u => ((DG.hi : ℝ) / (S : ℝ)) * (u - a)) ((DG.hi : ℝ) / (S : ℝ)) s := by
          simpa using ((hasDerivAt_id s).sub_const a).const_mul ((DG.hi : ℝ) / (S : ℝ))
        exact (h1.sub h2).differentiableAt.differentiableWithinAt
      · intro s hs
        have h1 := hg0 s (interior_subset hs)
        have h2 : HasDerivAt (fun u => ((DG.hi : ℝ) / (S : ℝ)) * (u - a)) ((DG.hi : ℝ) / (S : ℝ)) s := by
          simpa using ((hasDerivAt_id s).sub_const a).const_mul ((DG.hi : ℝ) / (S : ℝ))
        have hder : deriv (fun u => g0 u - ((DG.hi : ℝ) / (S : ℝ)) * (u - a)) s =
            dg s - ((DG.hi : ℝ) / (S : ℝ)) := (h1.sub h2).deriv
        rw [hder]
        linarith [(hDG s (interior_subset hs)).2]
    have h := hanti ⟨le_rfl, hab⟩ ht ht.1
    simp only [sub_self, mul_zero, sub_zero] at h
    linarith
  have hg0_lo : ∀ t ∈ Icc a b, g0 a + ((DG.lo : ℝ) / (S : ℝ)) * (t - a) ≤ g0 t := by
    intro t ht
    have hmono : MonotoneOn (fun s => g0 s - ((DG.lo : ℝ) / (S : ℝ)) * (s - a)) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact ContinuousOn.sub (fun s hs => (hg0 s hs).continuousAt.continuousWithinAt)
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      · intro s hs
        have h1 := hg0 s (interior_subset hs)
        have h2 : HasDerivAt (fun u => ((DG.lo : ℝ) / (S : ℝ)) * (u - a)) ((DG.lo : ℝ) / (S : ℝ)) s := by
          simpa using ((hasDerivAt_id s).sub_const a).const_mul ((DG.lo : ℝ) / (S : ℝ))
        exact (h1.sub h2).differentiableAt.differentiableWithinAt
      · intro s hs
        have h1 := hg0 s (interior_subset hs)
        have h2 : HasDerivAt (fun u => ((DG.lo : ℝ) / (S : ℝ)) * (u - a)) ((DG.lo : ℝ) / (S : ℝ)) s := by
          simpa using ((hasDerivAt_id s).sub_const a).const_mul ((DG.lo : ℝ) / (S : ℝ))
        have hder : deriv (fun u => g0 u - ((DG.lo : ℝ) / (S : ℝ)) * (u - a)) s =
            dg s - ((DG.lo : ℝ) / (S : ℝ)) := (h1.sub h2).deriv
        rw [hder]
        linarith [(hDG s (interior_subset hs)).1]
    have h := hmono ⟨le_rfl, hab⟩ ht ht.1
    simp only [sub_self, mul_zero, sub_zero] at h
    linarith
  have hup := duhamel_order2_le hlam hab hy
    (U0 := g0 a + (R.hi : ℝ) / (S : ℝ)) (U1 := (DG.hi : ℝ) / (S : ℝ))
    (fun t ht => by linarith [hg0_up t ht, (hR t ht).2])
  have hlo := duhamel_order2_ge hlam hab hy
    (L0 := g0 a + (R.lo : ℝ) / (S : ℝ)) (L1 := (DG.lo : ℝ) / (S : ℝ))
    (fun t ht => by linarith [hg0_lo t ht, (hR t ht).1])
  have hR_le : (R.lo : ℝ) / (S : ℝ) ≤ (R.hi : ℝ) / (S : ℝ) :=
    (hR a ⟨le_rfl, hab⟩).1.trans (hR a ⟨le_rfl, hab⟩).2
  have hDG_le : (DG.lo : ℝ) / (S : ℝ) ≤ (DG.hi : ℝ) / (S : ℝ) :=
    (hDG a ⟨le_rfl, hab⟩).1.trans (hDG a ⟨le_rfl, hab⟩).2
  have hmem_up : MemI S
      (Real.exp (-lam * (b - a)) * y a +
        (1 - Real.exp (-lam * (b - a))) / lam * (g0 a + (R.hi : ℝ) / (S : ℝ)) +
        (lam * (b - a) - 1 + Real.exp (-lam * (b - a))) / lam ^ 2 * ((DG.hi : ℝ) / (S : ℝ)))
      (iiAdd (iiAdd (iiMul S E X) (iiMul S P1 (iiAdd G0 R))) (iiMul S P2 DG)) :=
    memI_add (memI_add (memI_mul hS hE hx0) (memI_mul hS hP1 (memI_add hG0 ⟨hR_le, le_rfl⟩)))
      (memI_mul hS hP2 ⟨hDG_le, le_rfl⟩)
  have hmem_lo : MemI S
      (Real.exp (-lam * (b - a)) * y a +
        (1 - Real.exp (-lam * (b - a))) / lam * (g0 a + (R.lo : ℝ) / (S : ℝ)) +
        (lam * (b - a) - 1 + Real.exp (-lam * (b - a))) / lam ^ 2 * ((DG.lo : ℝ) / (S : ℝ)))
      (iiAdd (iiAdd (iiMul S E X) (iiMul S P1 (iiAdd G0 R))) (iiMul S P2 DG)) :=
    memI_add (memI_add (memI_mul hS hE hx0) (memI_mul hS hP1 (memI_add hG0 ⟨le_rfl, hR_le⟩)))
      (memI_mul hS hP2 ⟨le_rfl, hDG_le⟩)
  exact ⟨le_trans hmem_lo.1 hlo, le_trans hup hmem_up.2⟩

/-- Infinite-dimensional first-exit theorem for scaled-integer interior boxes `IntI S (B i)`. -/
theorem first_exit_infinite_II {ι : Type*} {S_fin : Finset ι} {scale : ℕ} {w : ι → ℝ} {C a b : ℝ}
    {B : ι → II} {x : ℝ → ι → ℝ}
    (hC : 0 < C)
    (hw : ∀ i, 0 < w i)
    (hreg : TailRegular w x a b)
    (hcont_fin : ∀ i ∈ S_fin, ContinuousOn (fun t => x t i) (Icc a b))
    (hinit_fin : ∀ i ∈ S_fin, IntI scale (B i) (x a i))
    (hinit_tail : ∀ i ∉ S_fin, w i * |x a i| < C)
    (hpicard : ∀ σ ∈ Ioc a b,
      (∀ t ∈ Ico a σ, (∀ i ∈ S_fin, IntI scale (B i) (x t i)) ∧ (∀ i ∉ S_fin, w i * |x t i| < C)) →
      ∀ i ∈ S_fin, IntI scale (B i) (x σ i))
    (htail_iso : ∀ σ ∈ Ioc a b,
      (∀ t ∈ Ico a σ, (∀ i ∈ S_fin, IntI scale (B i) (x t i)) ∧ (∀ i ∉ S_fin, w i * |x t i| < C)) →
      ∀ i ∉ S_fin, w i * |x σ i| = C → False) :
    ∀ t ∈ Icc a b, (∀ i ∈ S_fin, IntI scale (B i) (x t i)) ∧ (∀ i ∉ S_fin, w i * |x t i| < C) := by
  classical
  set Good : Set ℝ := {t | (∀ i ∈ S_fin, IntI scale (B i) (x t i)) ∧ (∀ i ∉ S_fin, w i * |x t i| < C)}
  set Bad : Set ℝ := Icc a b ∩ Goodᶜ
  have hBad_closed : IsClosed Bad := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro t ht
    by_cases htab : t ∈ Icc a b
    · have htGood : t ∈ Good := by by_contra hng; exact ht ⟨htab, hng⟩
      have hfin_big : {i : ι | C / 2 ≤ w i * |x t i|}.Finite := hreg.decay t htab (C / 2) (by linarith)
      set F : Finset ι := hfin_big.toFinset.filter (fun i => i ∉ S_fin)
      have hη : ∃ η > 0, ∀ i ∉ S_fin, w i * |x t i| ≤ C - η := by
        by_cases hF : F.Nonempty
        · have hmax_lt : F.sup' hF (fun i => w i * |x t i|) < C := by
            rw [Finset.sup'_lt_iff]; intro i hi; exact htGood.2 i (Finset.mem_filter.1 hi).2
          refine ⟨min (C / 2) (C - F.sup' hF (fun i => w i * |x t i|)),
            lt_min (by linarith) (by linarith), fun i hiS => ?_⟩
          by_cases hbig : C / 2 ≤ w i * |x t i|
          · have hiF : i ∈ F := Finset.mem_filter.2 ⟨hfin_big.mem_toFinset.2 hbig, hiS⟩
            have hle := Finset.le_sup' (fun j => w j * |x t j|) hiF
            linarith [min_le_right (C / 2) (C - F.sup' hF (fun j => w j * |x t j|))]
          · linarith [min_le_left (C / 2) (C - F.sup' hF (fun j => w j * |x t j|))]
        · refine ⟨C / 2, by linarith, fun i hiS => ?_⟩
          by_contra hgt; push Not at hgt
          have hge : C / 2 ≤ w i * |x t i| := by linarith
          have hiF : i ∈ F := Finset.mem_filter.2 ⟨hfin_big.mem_toFinset.2 hge, hiS⟩
          exact hF ⟨i, hiF⟩
      obtain ⟨η, hη_pos, hη_le⟩ := hη
      obtain ⟨δ_tail, hδ_tail, hunif⟩ := hreg.unif_cont t htab η hη_pos
      have hfin_open : ∃ δ_fin > 0, ∀ t' ∈ Icc a b, |t' - t| < δ_fin →
          ∀ i ∈ S_fin, IntI scale (B i) (x t' i) := by
        have hex : ∀ i ∈ S_fin, ∃ δ > 0, ∀ t' ∈ Icc a b, |t' - t| < δ → IntI scale (B i) (x t' i) := by
          intro i hi
          have hopen : IsOpen {y : ℝ | IntI scale (B i) y} := isOpen_Ioo
          have hnbhd : (fun s => x s i) ⁻¹' {y : ℝ | IntI scale (B i) y} ∈ nhdsWithin t (Icc a b) :=
            (hcont_fin i hi t htab).preimage_mem_nhdsWithin (hopen.mem_nhds (htGood.1 i hi))
          rw [Metric.mem_nhdsWithin_iff] at hnbhd
          obtain ⟨δ, hδ, hsub⟩ := hnbhd
          exact ⟨δ, hδ, fun t' ht' hdist => hsub ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hdist, ht'⟩⟩
        choose δf hδf_pos hδf_spec using hex
        by_cases hS : S_fin.Nonempty
        · refine ⟨S_fin.inf' hS (fun i => if hi : i ∈ S_fin then δf i hi else 1), ?_, fun t' ht' hdist i hi => ?_⟩
          · change 0 < _; rw [Finset.lt_inf'_iff]; intro i hi; simp only [hi, ↓reduceDIte]; exact hδf_pos i hi
          · apply hδf_spec i hi t' ht'
            have hle := Finset.inf'_le (fun j => if hj : j ∈ S_fin then δf j hj else 1) hi
            simp only [hi, ↓reduceDIte] at hle; linarith
        · exact ⟨1, one_pos, fun _ _ _ i hi => absurd ⟨i, hi⟩ hS⟩
      obtain ⟨δ_fin, hδ_fin, hfin_spec⟩ := hfin_open
      refine ⟨min δ_tail δ_fin, lt_min hδ_tail hδ_fin, fun t' ht' hBad => ?_⟩
      have hdist : |t' - t| < min δ_tail δ_fin := by simpa [Metric.mem_ball, Real.dist_eq] using ht'
      have ht'_fin : ∀ i ∈ S_fin, IntI scale (B i) (x t' i) :=
        hfin_spec t' hBad.1 (lt_of_lt_of_le hdist (min_le_right _ _))
      have ht'_tail : ∀ i ∉ S_fin, w i * |x t' i| < C := by
        intro i hiS
        have hdiff := hunif t' hBad.1 (lt_of_lt_of_le hdist (min_le_left _ _)) i
        have htri : |x t' i| ≤ |x t i| + |x t' i - x t i| := by
          have := abs_add_le (x t i) (x t' i - x t i); rwa [add_sub_cancel] at this
        have h1 : w i * |x t' i| ≤ w i * |x t i| + w i * |x t' i - x t i| := by
          nlinarith [hw i]
        linarith [hη_le i hiS]
      exact hBad.2 ⟨ht'_fin, ht'_tail⟩
    · have hopen : IsOpen (Icc a b)ᶜ := isClosed_Icc.isOpen_compl
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t htab
      exact ⟨ε, hε, fun t' ht' hBad => hball ht' hBad.1⟩
  by_contra hnot
  have hBad_ne : Bad.Nonempty := by
    by_contra hemp
    apply hnot
    intro t ht
    by_contra hng
    exact hemp ⟨t, ht, hng⟩
  have hBad_bdd : BddBelow Bad := ⟨a, fun t ht => ht.1.1⟩
  set σ := sInf Bad
  have hσ_mem : σ ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
  have hσ_gt : a < σ := by
    rcases eq_or_lt_of_le hσ_mem.1.1 with heq | hlt
    · exfalso; exact hσ_mem.2 (heq ▸ ⟨hinit_fin, hinit_tail⟩)
    · exact hlt
  have hprev : ∀ t ∈ Ico a σ, (∀ i ∈ S_fin, IntI scale (B i) (x t i)) ∧ (∀ i ∉ S_fin, w i * |x t i| < C) := by
    intro t ht
    by_contra hng
    have ht_bad : t ∈ Bad := ⟨⟨ht.1, le_trans ht.2.le hσ_mem.1.2⟩, hng⟩
    exact not_lt_of_ge (csInf_le hBad_bdd ht_bad) ht.2
  have hσ_fin : ∀ i ∈ S_fin, IntI scale (B i) (x σ i) := hpicard σ ⟨hσ_gt, hσ_mem.1.2⟩ hprev
  have hσ_tail_le : ∀ i ∉ S_fin, w i * |x σ i| ≤ C := by
    intro i hiS
    by_contra hgt; push Not at hgt
    set ε := w i * |x σ i| - C
    obtain ⟨δ, hδ, hunif⟩ := hreg.unif_cont σ hσ_mem.1 ε (by linarith)
    set t' := max a (σ - δ / 2)
    have ht'_Ico : t' ∈ Ico a σ := ⟨le_max_left _ _, max_lt hσ_gt (by linarith)⟩
    have ht'_Icc : t' ∈ Icc a b := ⟨ht'_Ico.1, le_trans ht'_Ico.2.le hσ_mem.1.2⟩
    have hdist : |t' - σ| < δ := by
      rw [abs_of_neg (by linarith [ht'_Ico.2])]
      have : σ - δ / 2 ≤ t' := le_max_right _ _
      linarith
    have hdiff := hunif t' ht'_Icc hdist i
    have htri : |x σ i| ≤ |x t' i| + |x t' i - x σ i| := by
      have := abs_add_le (x t' i) (x σ i - x t' i)
      rw [add_sub_cancel, abs_sub_comm] at this; exact this
    have h1 : w i * |x σ i| ≤ w i * |x t' i| + w i * |x t' i - x σ i| := by nlinarith [hw i]
    linarith [(hprev t' ht'_Ico).2 i hiS]
  have hσ_tail_lt : ∀ i ∉ S_fin, w i * |x σ i| < C := by
    intro i hiS
    rcases eq_or_lt_of_le (hσ_tail_le i hiS) with heq | hlt
    · exact absurd heq (htail_iso σ ⟨hσ_gt, hσ_mem.1.2⟩ hprev i hiS)
    · exact hlt
  exact hσ_mem.2 ⟨hσ_fin, hσ_tail_lt⟩

end RealFP.PDE
