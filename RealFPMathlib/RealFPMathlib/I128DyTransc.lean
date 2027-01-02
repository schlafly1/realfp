/-
Soundness of the 128-bit elementary functions of `Interval128/Dyadic.lean` (`exp`, `log`,
`sin`, `cos`, `sinh`, `cosh`, `tanh`, `logb 2`, `logb 10`) over `ℝ`.

* Taylor polynomials: `mem_horner`, `polyR_coefs`; remainders `Real.exp_bound`,
  `Complex.exp_bound` (at `y * I`), `Real.abs_log_sub_add_sum_range_le`.
* Argument reduction: `exp (y 2^s) = exp y ^ (2^s)` (`mem_sqIter`), double angles
  (`mem_dblIter`), `log x = 2^j log (√…√x)` (`log_sqrt_iter`).
-/
import RealFPMathlib.I128DyBase
import RealFPMathlib.InvTrig

open Interval64 Interval64.KF
open Interval128.Dy (Dy DI)
open Finset

noncomputable section

namespace RealFP.I128Q

/-! ### Small interval facts -/

theorem mem_pt (d : Dy) : mem (val d) (DI.pt d) :=
  ⟨by rintro l ⟨⟩; exact le_rfl, by rintro u ⟨⟩; exact le_rfl⟩

theorem mem_pm {r : ℚ} {x : ℝ} (h : |x| ≤ (r : ℝ)) : mem x (DI.pm r) := by
  have := abs_le.1 h
  refine ⟨by rintro l ⟨⟩; exact le_trans (val_ofRatDn _) (by push_cast; linarith),
    by rintro u ⟨⟩; exact le_trans this.2 (val_ofRatUp _)⟩

theorem val_scale (j : ℤ) (d : Dy) : val (Interval128.Dy.Dy.scale j d) = val d * (2 : ℝ) ^ j := by
  simp only [val, Interval128.Dy.Dy.scale]; rw [zpow_add₀ (by norm_num)]; ring

theorem mem_scale (j : ℤ) {X : DI} {x : ℝ} (hx : mem x X) : mem (x * (2 : ℝ) ^ j) (DI.scale j X) := by
  have hp := two_zpow_pos j
  constructor
  · intro l hl
    simp only [DI.scale, Option.map_eq_some_iff] at hl
    obtain ⟨a, ha, rfl⟩ := hl
    rw [val_scale]; exact mul_le_mul_of_nonneg_right (hx.1 a ha) hp.le
  · intro u hu
    simp only [DI.scale, Option.map_eq_some_iff] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    rw [val_scale]; exact mul_le_mul_of_nonneg_right (hx.2 a ha) hp.le

theorem mem_zeroD : mem 0 DI.zero :=
  ⟨by rintro l ⟨⟩; rw [val_zero], by rintro l ⟨⟩; rw [val_zero]⟩

theorem mem_ofRat' (q : ℚ) {x : ℝ} (h : x = q) : mem x (DI.ofRat q) := h ▸ mem_ofRat q

/-- Scaled point: `val ⟨m, e - s⟩ * 2^s = val d`. -/
theorem val_halve (d : Dy) (s : ℕ) : val ⟨d.m, d.e - s⟩ * (2 : ℝ) ^ s = val d := by
  simp only [val]; rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 2; ring

theorem small_abs {y : Dy} (h : Interval128.Dy.small y = true) : |val y| ≤ 1 / 256 := by
  unfold Interval128.Dy.small at h
  have h' := of_decide_eq_true h
  rw [← toRat_val]
  have h1 := (Rat.cast_le (K := ℝ)).2 h'.1
  have h2 := (Rat.cast_le (K := ℝ)).2 h'.2
  push_cast at h1 h2
  exact abs_le.2 ⟨h1, h2⟩

/-! ### Polynomials -/

/-- `c₀ + x (c₁ + x (…))`. -/
def polyR : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * polyR cs x

theorem mem_mulPt (d : Dy) {X : DI} {x : ℝ} (hx : mem x X) :
    mem (val d * x) (DI.mulPt d X) := by
  unfold DI.mulPt
  split
  · rename_i l h hl hh
    have h1 := hx.1 l hl; have h2 := hx.2 h hh
    split
    · rename_i hd
      have hd' : (0 : ℝ) ≤ val d := by
        simp only [val]; exact mul_nonneg (by exact_mod_cast hd) (zpow_nonneg (by norm_num) _)
      constructor
      · rintro a ⟨⟩
        refine le_trans (val_rdn' _) ?_
        rw [val_mulX]; exact mul_le_mul_of_nonneg_left h1 hd'
      · rintro a ⟨⟩
        refine le_trans ?_ (val_rup' _)
        rw [val_mulX]; exact mul_le_mul_of_nonneg_left h2 hd'
    · rename_i hd
      have hd' : val d ≤ 0 := by
        simp only [val]
        exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.1 hd)))
          (zpow_nonneg (by norm_num) _)
      constructor
      · rintro a ⟨⟩
        refine le_trans (val_rdn' _) ?_
        rw [val_mulX]; exact mul_le_mul_of_nonpos_left h2 hd'
      · rintro a ⟨⟩
        refine le_trans ?_ (val_rup' _)
        rw [val_mulX]; exact mul_le_mul_of_nonpos_left h1 hd'
  · exact mem_whole _

theorem mem_horner (cs : List ℚ) (d : Dy) :
    mem (polyR cs (val d)) (Interval128.Dy.horner cs d) := by
  induction cs with
  | nil => exact mem_zeroD
  | cons c cs ih =>
    unfold Interval128.Dy.horner; exact mem_add (mem_ofRat c) (mem_mulPt d ih)

theorem polyR_coefs (f : ℕ → ℚ) (x : ℝ) :
    ∀ n k, polyR (Interval128.Dy.coefs f k n) x = ∑ m ∈ range n, (f (k + m) : ℝ) * x ^ m := by
  intro n
  induction n with
  | zero => intro k; simp [Interval128.Dy.coefs, polyR]
  | succ n ih =>
    intro k
    simp only [Interval128.Dy.coefs, polyR, ih (k + 1)]
    rw [sum_range_succ', mul_sum]
    simp only [pow_zero, mul_one, add_zero, pow_succ]
    rw [add_comm]; congr 1
    apply sum_congr rfl; intro m _
    rw [show k + (m + 1) = k + 1 + m by ring]; ring

theorem fact_eq (n : ℕ) : Interval128.Dy.fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Interval128.Dy.fact, ih, Nat.factorial_succ]

theorem remT_bound {y : ℝ} (hy : |y| ≤ 1 / 256) :
    |y| ^ Interval128.Dy.nT * ((Interval128.Dy.nT.succ : ℝ) /
      (Interval128.Dy.nT.factorial * Interval128.Dy.nT)) ≤ ((Interval128.Dy.remT : ℚ) : ℝ) := by
  have hc : (0 : ℝ) ≤ (Interval128.Dy.nT.succ : ℝ) / (Interval128.Dy.nT.factorial * Interval128.Dy.nT) := by
    positivity
  have hp : |y| ^ Interval128.Dy.nT ≤ (1 / 256 : ℝ) ^ Interval128.Dy.nT :=
    pow_le_pow_left₀ (abs_nonneg _) hy _
  refine le_trans (mul_le_mul_of_nonneg_right hp hc) (le_of_eq ?_)
  simp only [Interval128.Dy.remT, fact_eq]
  push_cast; ring

/-! ### `exp` -/

theorem mem_taylor (cs : List ℚ) (y : Dy) {f : ℝ} {r : ℚ} (h : |f - polyR cs (val y)| ≤ (r : ℝ)) :
    mem f (DI.add (Interval128.Dy.horner cs y) (DI.pm r)) := by
  have := mem_add (mem_horner cs y) (mem_pm h)
  rwa [add_sub_cancel] at this

theorem expCoef_sum (y : ℝ) (n : ℕ) :
    polyR (Interval128.Dy.coefs Interval128.Dy.expCoef 0 n) y = ∑ m ∈ range n, y ^ m / m.factorial := by
  rw [polyR_coefs]
  apply sum_congr rfl; intro m _
  simp only [Interval128.Dy.expCoef, zero_add, fact_eq]; push_cast; ring

theorem nT_pos : 0 < Interval128.Dy.nT := by decide

theorem exp_taylor (y : Dy) (hy : |val y| ≤ 1 / 256) :
    mem (Real.exp (val y)) (DI.add (Interval128.Dy.horner (Interval128.Dy.coefs
      Interval128.Dy.expCoef 0 Interval128.Dy.nT) y) (DI.pm Interval128.Dy.remT)) := by
  apply mem_taylor
  rw [expCoef_sum]
  exact le_trans (Real.exp_bound (by linarith) nT_pos) (remT_bound hy)

theorem mem_sqIter : ∀ (s : ℕ) {X : DI} {t : ℝ}, mem (Real.exp t) X →
    mem (Real.exp (t * (2 : ℝ) ^ s)) (Interval128.Dy.sqIter s X) := by
  intro s
  induction s with
  | zero => intro X t h; simpa [Interval128.Dy.sqIter] using h
  | succ n ih =>
    intro X t h
    simp only [Interval128.Dy.sqIter]
    have h2 : mem (Real.exp (t * 2)) (DI.mul X X) := by
      rw [show t * 2 = t + t by ring, Real.exp_add]; exact mem_mul h h
    have := ih h2
    rwa [mul_assoc, ← pow_succ'] at this

theorem mem_expPt (d : Dy) : mem (Real.exp (val d)) (Interval128.Dy.expPt d) := by
  unfold Interval128.Dy.expPt
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := mem_sqIter (Interval128.Dy.halvings d) (exp_taylor _ (small_abs h.1))
    rwa [val_halve] at this
  · exact mem_whole _

theorem mem_exp {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.exp x) (DI.exp X) := by
  constructor
  · intro l hl
    simp only [DI.exp] at hl
    split at hl
    · rename_i a ha
      exact le_trans ((mem_expPt a).1 l hl) (Real.exp_le_exp.2 (hx.1 a ha))
    · simp only [Option.some.injEq] at hl; subst hl; rw [val_zero]; exact (Real.exp_pos x).le
  · intro u hu
    simp only [DI.exp] at hu
    split at hu
    · rename_i b hb
      exact le_trans (Real.exp_le_exp.2 (hx.2 b hb)) ((mem_expPt b).2 u hu)
    · simp at hu

/-! ### `sin`, `cos` -/

theorem I_pow_mod (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

theorem cosCoef_eq (m : ℕ) :
    ((Interval128.Dy.cosCoef m : ℚ) : ℝ) = (Complex.I ^ m).re / m.factorial := by
  rw [I_pow_mod]
  simp only [Interval128.Dy.cosCoef, fact_eq]
  have h4 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (m % 4) <;> simp [pow_succ]

theorem sinCoef_eq (m : ℕ) :
    ((Interval128.Dy.sinCoef m : ℚ) : ℝ) = (Complex.I ^ m).im / m.factorial := by
  rw [I_pow_mod]
  simp only [Interval128.Dy.sinCoef, fact_eq]
  have h4 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (m % 4) <;> simp [pow_succ]

theorem trig_sum (y : ℝ) (n : ℕ) :
    ∑ m ∈ range n, ((y : ℂ) * Complex.I) ^ m / m.factorial =
      ∑ m ∈ range n, (((y ^ m / m.factorial : ℝ)) : ℂ) * Complex.I ^ m := by
  apply sum_congr rfl; intro m _
  push_cast; ring

theorem exp_I_re (y : ℝ) : (Complex.exp ((y : ℂ) * Complex.I)).re = Real.cos y := by
  rw [Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

theorem exp_I_im (y : ℝ) : (Complex.exp ((y : ℂ) * Complex.I)).im = Real.sin y := by
  rw [Complex.exp_mul_I]; simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im]

theorem cos_sum_re (y : ℝ) (n : ℕ) :
    (∑ m ∈ range n, (((y ^ m / m.factorial : ℝ)) : ℂ) * Complex.I ^ m).re =
      polyR (Interval128.Dy.coefs Interval128.Dy.cosCoef 0 n) y := by
  rw [Complex.re_sum, polyR_coefs]
  apply sum_congr rfl; intro m _
  rw [Complex.re_ofReal_mul, zero_add, cosCoef_eq]; ring

theorem sin_sum_im (y : ℝ) (n : ℕ) :
    (∑ m ∈ range n, (((y ^ m / m.factorial : ℝ)) : ℂ) * Complex.I ^ m).im =
      polyR (Interval128.Dy.coefs Interval128.Dy.sinCoef 0 n) y := by
  rw [Complex.im_sum, polyR_coefs]
  apply sum_congr rfl; intro m _
  rw [Complex.im_ofReal_mul, zero_add, sinCoef_eq]; ring

theorem cos_taylor_bound {y : ℝ} (hy : |y| ≤ 1) (n : ℕ) (hn : 0 < n) :
    |Real.cos y - polyR (Interval128.Dy.coefs Interval128.Dy.cosCoef 0 n) y| ≤
      |y| ^ n * ((n.succ : ℝ) / (n.factorial * n)) := by
  have hz : ‖(y : ℂ) * Complex.I‖ = |y| := by simp
  have hb := Complex.exp_bound (x := (y : ℂ) * Complex.I) (by rw [hz]; exact hy) hn
  rw [hz, trig_sum] at hb
  have hre := Complex.abs_re_le_norm
    (Complex.exp ((y : ℂ) * Complex.I) - ∑ m ∈ range n, ((y : ℂ) * Complex.I) ^ m / m.factorial)
  rw [Complex.sub_re, trig_sum, exp_I_re, cos_sum_re] at hre
  refine le_trans hre (le_trans hb (le_of_eq ?_))
  field_simp

theorem sin_taylor_bound {y : ℝ} (hy : |y| ≤ 1) (n : ℕ) (hn : 0 < n) :
    |Real.sin y - polyR (Interval128.Dy.coefs Interval128.Dy.sinCoef 0 n) y| ≤
      |y| ^ n * ((n.succ : ℝ) / (n.factorial * n)) := by
  have hz : ‖(y : ℂ) * Complex.I‖ = |y| := by simp
  have hb := Complex.exp_bound (x := (y : ℂ) * Complex.I) (by rw [hz]; exact hy) hn
  rw [hz, trig_sum] at hb
  have him := Complex.abs_im_le_norm
    (Complex.exp ((y : ℂ) * Complex.I) - ∑ m ∈ range n, ((y : ℂ) * Complex.I) ^ m / m.factorial)
  rw [Complex.sub_im, trig_sum, exp_I_im, sin_sum_im] at him
  refine le_trans him (le_trans hb (le_of_eq ?_))
  field_simp

theorem mem_dblIter : ∀ (s : ℕ) {S C : DI} {t : ℝ}, mem (Real.sin t) S → mem (Real.cos t) C →
    mem (Real.sin (t * (2 : ℝ) ^ s)) (Interval128.Dy.dblIter s (S, C)).1 ∧
      mem (Real.cos (t * (2 : ℝ) ^ s)) (Interval128.Dy.dblIter s (S, C)).2 := by
  intro s
  induction s with
  | zero => intro S C t hs hc; simpa [Interval128.Dy.dblIter] using And.intro hs hc
  | succ n ih =>
    intro S C t hs hc
    simp only [Interval128.Dy.dblIter]
    have h1 : mem (Real.sin (t * 2)) (DI.scale 1 (DI.mul S C)) := by
      have := mem_scale 1 (mem_mul hs hc)
      rw [mul_comm t 2, Real.sin_two_mul]; convert this using 1; simp; ring
    have h2 : mem (Real.cos (t * 2)) (DI.sub (DI.mul C C) (DI.mul S S)) := by
      rw [mul_comm t 2, Real.cos_two_mul', sq, sq]; exact mem_sub (mem_mul hc hc) (mem_mul hs hs)
    have := ih h1 h2
    rwa [mul_assoc, ← pow_succ'] at this

theorem mem_sinCosPt (d : Dy) : mem (Real.sin (val d)) (Interval128.Dy.sinCosPt d).1 ∧
    mem (Real.cos (val d)) (Interval128.Dy.sinCosPt d).2 := by
  unfold Interval128.Dy.sinCosPt
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hy := small_abs h.1
    have hy1 : |val ⟨d.m, d.e - (Interval128.Dy.halvings d : ℤ)⟩| ≤ 1 := by linarith
    have hs := mem_taylor (Interval128.Dy.coefs Interval128.Dy.sinCoef 0 Interval128.Dy.nT) _
      (le_trans (sin_taylor_bound hy1 _ nT_pos) (remT_bound hy))
    have hc := mem_taylor (Interval128.Dy.coefs Interval128.Dy.cosCoef 0 Interval128.Dy.nT) _
      (le_trans (cos_taylor_bound hy1 _ nT_pos) (remT_bound hy))
    have := mem_dblIter (Interval128.Dy.halvings d) hs hc
    rwa [val_halve] at this
  · exact ⟨mem_whole _, mem_whole _⟩

theorem val_max_cases (a b : Dy) : val (Interval128.Dy.max a b) = val a ∨ val (Interval128.Dy.max a b) = val b := by
  unfold Interval128.Dy.max; split_ifs <;> simp

theorem val_min_cases (a b : Dy) : val (Interval128.Dy.min a b) = val a ∨ val (Interval128.Dy.min a b) = val b := by
  unfold Interval128.Dy.min; split_ifs <;> simp

theorem val_negOne : val Interval128.Dy.negOne = -1 := by simp [val, Interval128.Dy.negOne]
theorem val_one : val Interval128.Dy.one = 1 := by simp [val, Interval128.Dy.one]

theorem mem_clamp1 {X : DI} {x : ℝ} (hx : mem x X) (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    mem x (DI.clamp1 X) := by
  constructor
  · rintro l ⟨⟩
    split
    · rename_i a ha
      rcases val_max_cases a Interval128.Dy.negOne with h | h <;> rw [h]
      · exact hx.1 a ha
      · rw [val_negOne]; exact h1
    · rw [val_negOne]; exact h1
  · rintro u ⟨⟩
    split
    · rename_i b hb
      rcases val_min_cases b Interval128.Dy.one with h | h <;> rw [h]
      · exact hx.2 b hb
      · rw [val_one]; exact h2
    · rw [val_one]; exact h2

theorem radius_bound {a b : Dy} (c : Dy) {x : ℝ} (ha : val a ≤ x) (hb : x ≤ val b) :
    |x - val c| ≤ val (Interval128.Dy.radius a b c) := by
  unfold Interval128.Dy.radius
  have h1 := dle_max_left (Interval128.Dy.addX b (Interval128.Dy.neg c)) (Interval128.Dy.addX c (Interval128.Dy.neg a))
  have h2 := dle_max_right (Interval128.Dy.addX b (Interval128.Dy.neg c)) (Interval128.Dy.addX c (Interval128.Dy.neg a))
  rw [val_addX, val_neg] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- `DI.sinCos` with the point evaluator abstracted. -/
def scG (P : Dy → DI) (X : DI) : DI :=
  match X.lo, X.hi with
  | some a, some b =>
    DI.clamp1 (DI.add (P (Interval128.Dy.centre a b))
      ⟨some (Interval128.Dy.neg (Interval128.Dy.radius a b (Interval128.Dy.centre a b))),
       some (Interval128.Dy.radius a b (Interval128.Dy.centre a b))⟩)
  | _, _ => DI.clamp1 DI.whole

theorem mem_scG {f : ℝ → ℝ} (hb : ∀ t, -1 ≤ f t ∧ f t ≤ 1) (hL : ∀ s t, |f s - f t| ≤ |s - t|)
    (P : Dy → DI) (hP : ∀ d, mem (f (val d)) (P d)) {X : DI} {x : ℝ} (hx : mem x X) :
    mem (f x) (scG P X) := by
  unfold scG
  split
  · rename_i a b ha hb'
    apply mem_clamp1 _ (hb x).1 (hb x).2
    set c := Interval128.Dy.centre a b
    have hr := radius_bound c (hx.1 a ha) (hx.2 b hb')
    have hL' := le_trans (hL x (val c)) hr
    have hpm : mem (f x - f (val c))
        ⟨some (Interval128.Dy.neg (Interval128.Dy.radius a b c)), some (Interval128.Dy.radius a b c)⟩ := by
      have := abs_le.1 hL'
      exact ⟨by rintro l ⟨⟩; rw [val_neg]; linarith, by rintro u ⟨⟩; linarith⟩
    have := mem_add (hP c) hpm
    rwa [add_sub_cancel] at this
  · exact mem_clamp1 (mem_whole _) (hb x).1 (hb x).2

theorem mem_sin {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.sin x) (DI.sinCos false X) := by
  have : DI.sinCos false X = scG (fun c => (Interval128.Dy.sinCosPt c).1) X := by
    unfold DI.sinCos scG; rfl
  rw [this]
  exact mem_scG (fun t => ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩) Real.abs_sin_sub_sin_le _
    (fun d => (mem_sinCosPt d).1) hx

theorem mem_cos {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.cos x) (DI.sinCos true X) := by
  have : DI.sinCos true X = scG (fun c => (Interval128.Dy.sinCosPt c).2) X := by
    unfold DI.sinCos scG; rfl
  rw [this]
  exact mem_scG (fun t => ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩) Real.abs_cos_sub_cos_le _
    (fun d => (mem_sinCosPt d).2) hx

/-! ### `log` -/

theorem logCoef_sum (u : ℝ) (n : ℕ) :
    u * polyR (Interval128.Dy.coefs Interval128.Dy.logCoef 0 n) u =
      ∑ i ∈ range n, u ^ (i + 1) / (i + 1) := by
  rw [polyR_coefs, mul_sum]
  apply sum_congr rfl; intro m _
  simp only [Interval128.Dy.logCoef, zero_add]; push_cast
  rw [pow_succ]; field_simp

theorem log_taylor (w : Dy) (hu : |val (Interval128.Dy.addX Interval128.Dy.one (Interval128.Dy.neg w))| ≤ 1 / 64) :
    mem (Real.log (val w)) (Interval128.Dy.logSer w) := by
  unfold Interval128.Dy.logSer
  dsimp only
  set u := Interval128.Dy.addX Interval128.Dy.one (Interval128.Dy.neg w)
  have hw : val w = 1 - val u := by
    simp only [u, val_addX, val_neg, val_one]; ring
  have hu' : |val u| < 1 := by linarith
  have hb := Real.abs_log_sub_add_sum_range_le hu' Interval128.Dy.nL
  rw [← logCoef_sum, ← hw] at hb
  have hR : |val u| ^ (Interval128.Dy.nL + 1) / (1 - |val u|) ≤ ((Interval128.Dy.remL : ℚ) : ℝ) := by
    have h0 : 0 ≤ |val u| := abs_nonneg _
    have hp : |val u| ^ (Interval128.Dy.nL + 1) ≤ (1 / 64 : ℝ) ^ (Interval128.Dy.nL + 1) :=
      pow_le_pow_left₀ h0 hu _
    have hd : (1 / 2 : ℝ) ≤ 1 - |val u| := by linarith
    rw [div_le_iff₀ (by linarith)]
    simp only [Interval128.Dy.remL]; push_cast
    have : (0 : ℝ) ≤ (1 / 64) ^ (Interval128.Dy.nL + 1) := by positivity
    nlinarith
  have hdec : decide (-(1 / 64) ≤ Interval128.Dy.toRat u ∧ Interval128.Dy.toRat u ≤ 1 / 64) = true := by
    rw [decide_eq_true_eq]
    have := abs_le.1 hu
    rw [← toRat_val] at this
    refine ⟨(Rat.cast_le (K := ℝ)).1 ?_, (Rat.cast_le (K := ℝ)).1 ?_⟩ <;> push_cast <;> linarith [this.1, this.2]
  rw [ite_eq_left hdec]
  have hneg := mem_neg (mem_mulPt u (mem_horner (Interval128.Dy.coefs Interval128.Dy.logCoef 0
    Interval128.Dy.nL) u))
  have := mem_add hneg (mem_pm (le_trans hb hR))
  convert this using 1; ring

theorem log_taylor' (w : Dy) : ∀ Y, Interval128.Dy.logSer w = Y →
    (Y.lo.isSome ∨ Y.hi.isSome) → mem (Real.log (val w)) Y := by
  intro Y hY hs
  subst hY
  unfold Interval128.Dy.logSer at hs ⊢
  dsimp only at hs ⊢
  split_ifs at hs ⊢ with h
  · have := of_decide_eq_true h
    have hu : |val (Interval128.Dy.addX Interval128.Dy.one (Interval128.Dy.neg w))| ≤ 1 / 64 := by
      rw [← toRat_val, abs_le]
      have t1 := (Rat.cast_le (K := ℝ)).2 this.1
      have t2 := (Rat.cast_le (K := ℝ)).2 this.2
      push_cast at t1 t2
      exact ⟨t1, t2⟩
    have := log_taylor w hu
    unfold Interval128.Dy.logSer at this
    dsimp only at this
    rwa [ite_eq_left h] at this
  · simp [DI.whole] at hs

theorem mem_sqrtIter : ∀ (j : ℕ) {X : DI} {x : ℝ}, mem x X →
    mem (Real.sqrt^[j] x) (Interval128.Dy.sqrtIter j X) := by
  intro j
  induction j with
  | zero => intro X x h; simpa [Interval128.Dy.sqrtIter] using h
  | succ n ih =>
    intro X x h
    simp only [Interval128.Dy.sqrtIter, Function.iterate_succ_apply]
    exact ih (mem_sqrt h)

theorem log_sqrt_iter : ∀ (j : ℕ) {x : ℝ}, 0 ≤ x →
    Real.log x = (2 : ℝ) ^ j * Real.log (Real.sqrt^[j] x) ∧ 0 ≤ Real.sqrt^[j] x := by
  intro j
  induction j with
  | zero => intro x hx; simp [hx]
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih (Real.sqrt_nonneg x)
    refine ⟨?_, h2⟩
    have : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx]; ring
    rw [this, h1, pow_succ]; ring

theorem iter_pos : ∀ (j : ℕ) {x : ℝ}, 0 ≤ x → 0 < Real.sqrt^[j] x → 0 < x := by
  intro j
  induction j with
  | zero => intro x _ h; simpa using h
  | succ n ih =>
    intro x hx h
    simp only [Function.iterate_succ_apply] at h
    exact Real.sqrt_pos.1 (ih (Real.sqrt_nonneg x) h)

theorem iter_zero (k : ℕ) : Real.sqrt^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Real.sqrt_zero]

theorem logLo_spec {d : Dy} {l : Dy} (h : Interval128.Dy.logLo d = some l) :
    0 < val d ∧ val l ≤ Real.log (val d) := by
  unfold Interval128.Dy.logLo at h
  dsimp only at h
  set j := Interval128.Dy.roots d
  split at h
  · rename_i w hw
    split_ifs at h with hpos
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l0, hl0, rfl⟩ := h
    have hm := mem_sqrtIter j (mem_pt d)
    have hwle := hm.1 w hw
    have hwpos : 0 < val w := (val_pos_iff w).2 hpos
    by_cases hd : 0 ≤ val d
    · have hdpos := iter_pos j hd (lt_of_lt_of_le hwpos hwle)
      refine ⟨hdpos, ?_⟩
      obtain ⟨e1, _⟩ := log_sqrt_iter j hd
      have hser := log_taylor' w _ rfl (by rw [hl0]; simp)
      have hl := hser.1 l0 hl0
      rw [val_scale, e1]
      have hlog : Real.log (val w) ≤ Real.log (Real.sqrt^[j] (val d)) :=
        Real.log_le_log hwpos hwle
      have : val l0 ≤ Real.log (Real.sqrt^[j] (val d)) := le_trans hl hlog
      rw [zpow_natCast, mul_comm ((2 : ℝ) ^ j)]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    · exfalso
      have hd' : val d < 0 := lt_of_not_ge hd
      have hz : Real.sqrt^[j] (val d) ≤ 0 := by
        cases j with
        | zero => simpa using hd'.le
        | succ n =>
          simp only [Function.iterate_succ_apply, Real.sqrt_eq_zero'.2 hd'.le]
          rw [iter_zero]
      linarith
  · simp at h

theorem logHi_spec {d : Dy} {u : Dy} (hd : 0 < val d) (h : Interval128.Dy.logHi d = some u) :
    Real.log (val d) ≤ val u := by
  unfold Interval128.Dy.logHi at h
  dsimp only at h
  set j := Interval128.Dy.roots d
  split at h
  · rename_i w hw
    split_ifs at h with hpos
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨u0, hu0, rfl⟩ := h
    have hm := mem_sqrtIter j (mem_pt d)
    have hwge := hm.2 w hw
    obtain ⟨e1, hnn⟩ := log_sqrt_iter j hd.le
    have hipos : 0 < Real.sqrt^[j] (val d) := by
      clear * - hd
      induction j with
      | zero => simpa using hd
      | succ n ih => simp only [Function.iterate_succ_apply']; exact Real.sqrt_pos.2 ih
    have hser := log_taylor' w _ rfl (by rw [hu0]; simp)
    have hu := hser.2 u0 hu0
    rw [val_scale, e1]
    have hlog : Real.log (Real.sqrt^[j] (val d)) ≤ Real.log (val w) := Real.log_le_log hipos hwge
    rw [zpow_natCast, mul_comm ((2 : ℝ) ^ j)]
    exact mul_le_mul_of_nonneg_right (le_trans hlog hu) (by positivity)
  · simp at h

theorem mem_log? {X Y : DI} {x : ℝ} (hx : mem x X) (h : DI.log? X = some Y) :
    mem (Real.log x) Y := by
  unfold DI.log? at h
  split at h
  · rename_i a ha
    split_ifs at h with hpos
    simp only [Option.some.injEq] at h; subst h
    have hva : 0 < val a := (val_pos_iff a).2 hpos
    have hxa := hx.1 a ha
    have hx0 : 0 < x := lt_of_lt_of_le hva hxa
    constructor
    · intro l hl
      obtain ⟨_, h2⟩ := logLo_spec hl
      exact le_trans h2 (Real.log_le_log hva hxa)
    · intro u hu
      simp only [Option.bind_eq_some_iff] at hu
      obtain ⟨b, hb, hu⟩ := hu
      have hxb := hx.2 b hb
      have hvb : 0 < val b := lt_of_lt_of_le hx0 hxb
      exact le_trans (Real.log_le_log hx0 hxb) (logHi_spec hvb hu)
  · simp at h

theorem mem_logConst {q : ℚ} (hq : 0 < q) : mem (Real.log q) (DI.logConst q) := by
  constructor
  · intro l hl
    obtain ⟨h1, h2⟩ := logLo_spec hl
    exact le_trans h2 (Real.log_le_log h1 (val_ofRatDn q))
  · intro u hu
    have h0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hle := val_ofRatUp q
    exact le_trans (Real.log_le_log h0 hle) (logHi_spec (lt_of_lt_of_le h0 hle) hu)

/-! ### Hyperbolic functions -/

theorem sinh_pt (d : Dy) : mem (Real.sinh (val d))
    (DI.scale (-1) (DI.sub (Interval128.Dy.expPt d) (DI.inv (Interval128.Dy.expPt d)))) := by
  have := mem_scale (-1) (mem_sub (mem_expPt d) (mem_inv (mem_expPt d)))
  convert this using 1
  rw [Real.sinh_eq, Real.exp_neg, zpow_neg_one]; ring

theorem cosh_pt (d : Dy) : mem (Real.cosh (val d))
    (DI.scale (-1) (DI.add (Interval128.Dy.expPt d) (DI.inv (Interval128.Dy.expPt d)))) := by
  have := mem_scale (-1) (mem_add (mem_expPt d) (mem_inv (mem_expPt d)))
  convert this using 1
  rw [Real.cosh_eq, Real.exp_neg, zpow_neg_one]; ring

theorem sinhCoef_sum (y : ℝ) (n : ℕ) :
    polyR (Interval128.Dy.coefs Interval128.Dy.sinhCoef 0 n) y =
      ((∑ m ∈ range n, y ^ m / m.factorial) - ∑ m ∈ range n, (-y) ^ m / m.factorial) / 2 := by
  rw [polyR_coefs, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl; intro m _
  simp only [Interval128.Dy.sinhCoef, zero_add, fact_eq]
  rcases Nat.even_or_odd m with h | h
  · have h2 : m % 2 = 0 := Nat.even_iff.1 h
    rw [ite_eq_right (by omega), h.neg_pow]; push_cast; ring
  · have h2 : m % 2 = 1 := Nat.odd_iff.1 h
    rw [ite_eq_left h2, h.neg_pow]; push_cast; ring

theorem sinh_taylor_bound (y : ℝ) (hy : |y| ≤ 1 / 256) :
    |Real.sinh y - polyR (Interval128.Dy.coefs Interval128.Dy.sinhCoef 0 Interval128.Dy.nT) y| ≤
      ((Interval128.Dy.remT : ℚ) : ℝ) := by
  have hy' : |-y| ≤ 1 / 256 := by rwa [abs_neg]
  have h1 := le_trans (Real.exp_bound (by linarith) nT_pos) (remT_bound hy)
  have h2 := le_trans (Real.exp_bound (by linarith) nT_pos) (remT_bound hy')
  rw [sinhCoef_sum, Real.sinh_eq]
  set A := ∑ m ∈ range Interval128.Dy.nT, y ^ m / m.factorial
  set B := ∑ m ∈ range Interval128.Dy.nT, (-y) ^ m / m.factorial
  have : Real.exp y / 2 - Real.exp (-y) / 2 - (A - B) / 2 =
      ((Real.exp y - A) - (Real.exp (-y) - B)) / 2 := by ring
  rw [show (Real.exp y - Real.exp (-y)) / 2 = Real.exp y / 2 - Real.exp (-y) / 2 by ring, this,
    abs_div, abs_two]
  have := abs_sub (Real.exp y - A) (Real.exp (-y) - B)
  linarith

theorem mem_sinhPt (d : Dy) : mem (Real.sinh (val d)) (Interval128.Dy.sinhPt d) := by
  unfold Interval128.Dy.sinhPt
  split_ifs with h
  · exact mem_taylor _ d (sinh_taylor_bound _ (small_abs h))
  · exact sinh_pt d

theorem mem_coshPt (d : Dy) : mem (Real.cosh (val d)) (Interval128.Dy.coshPt d) := cosh_pt d

theorem mem_sinh {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.sinh x) (DI.sinh X) := by
  constructor
  · intro l hl
    simp only [DI.sinh, Option.bind_eq_some_iff] at hl
    obtain ⟨a, ha, hl⟩ := hl
    exact le_trans ((mem_sinhPt a).1 l hl) (Real.sinh_le_sinh.2 (hx.1 a ha))
  · intro u hu
    simp only [DI.sinh, Option.bind_eq_some_iff] at hu
    obtain ⟨b, hb, hu⟩ := hu
    exact le_trans (Real.sinh_le_sinh.2 (hx.2 b hb)) ((mem_sinhPt b).2 u hu)

theorem mem_cosh {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.cosh x) (DI.cosh X) := by
  have hA := mem_abs hx
  constructor
  · intro l hl
    simp only [DI.cosh] at hl
    split at hl
    · rename_i a ha
      split_ifs at hl with hpos
      · have h0 : 0 ≤ val a := (val_nonneg_iff a).2 hpos
        have hle := hA.1 a ha
        refine le_trans ((mem_coshPt a).1 l hl) (Real.cosh_le_cosh.2 ?_)
        rw [abs_of_nonneg h0]; exact hle
      · simp only [Option.some.injEq] at hl; subst hl; rw [val_one]; exact Real.one_le_cosh x
    · simp only [Option.some.injEq] at hl; subst hl; rw [val_one]; exact Real.one_le_cosh x
  · intro u hu
    simp only [DI.cosh, Option.bind_eq_some_iff] at hu
    obtain ⟨b, hb, hu⟩ := hu
    have hle := hA.2 b hb
    refine le_trans (Real.cosh_le_cosh.2 ?_) ((mem_coshPt b).2 u hu)
    rw [abs_of_nonneg (le_trans (abs_nonneg x) hle)]; exact hle

theorem tanh_eq' (x : ℝ) : Real.tanh x = 1 - 2 * (Real.exp (x * 2 ^ (1 : ℤ)) + 1)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, zpow_one]
  have h1 : Real.exp (x * 2) = Real.exp x * Real.exp x := by rw [mul_two, Real.exp_add]
  have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hp := Real.exp_pos x
  rw [h1, h2]
  field_simp
  ring

theorem tanh_le_tanh {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [tanh_eq', tanh_eq']
  have h2 : Real.exp (x * 2 ^ (1 : ℤ)) ≤ Real.exp (y * 2 ^ (1 : ℤ)) :=
    Real.exp_le_exp.2 (by rw [zpow_one]; linarith)
  have hp := Real.exp_pos (x * 2 ^ (1 : ℤ))
  gcongr

theorem mem_tanhPt (d : Dy) : mem (Real.tanh (val d)) (Interval128.Dy.tanhPt d) := by
  unfold Interval128.Dy.tanhPt
  split_ifs with h
  · rw [Real.tanh_eq_sinh_div_cosh]; exact mem_div (mem_sinhPt d) (mem_coshPt d)
  · rw [tanh_eq', ← val_scale]
    exact mem_sub (mem_ofRat' 1 (by simp)) (mem_mul (mem_ofRat' 2 (by simp)) (mem_inv
      (mem_add (mem_expPt _) (mem_ofRat' 1 (by simp)))))

theorem mem_tanh {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.tanh x) (DI.tanh X) := by
  unfold DI.tanh
  apply mem_clamp1 _ (Real.neg_one_lt_tanh x).le (Real.tanh_lt_one x).le
  constructor
  · intro l hl
    simp only [Option.bind_eq_some_iff] at hl
    obtain ⟨a, ha, hl⟩ := hl
    exact le_trans ((mem_tanhPt a).1 l hl) (tanh_le_tanh (hx.1 a ha))
  · intro u hu
    simp only [Option.bind_eq_some_iff] at hu
    obtain ⟨b, hb, hu⟩ := hu
    exact le_trans (tanh_le_tanh (hx.2 b hb)) ((mem_tanhPt b).2 u hu)

/-! ### `arctan` -/

theorem atanCoef_sum (w : ℝ) (n : ℕ) :
    polyR (Interval128.Dy.coefs Interval128.Dy.atanCoef 0 n) w =
      ∑ j ∈ range (n / 2), (-1 : ℝ) ^ j * w ^ (2 * j + 1) / (2 * j + 1) := by
  rw [polyR_coefs]; simp only [zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k) % 2 = 0 := by omega
      have h2 : (k + k + 1) / 2 = (k + k) / 2 := by omega
      rw [h2, ← ih]
      simp [Interval128.Dy.atanCoef, h1]
    · have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      have h3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [ih, h2, h3, sum_range_succ]
      congr 1
      simp only [Interval128.Dy.atanCoef, h1, ↓reduceIte, h2]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : (m + m) % 2 = 0 := by omega
        have hp : (-1 : ℝ) ^ (m + m) = 1 := Even.neg_one_pow ⟨m, rfl⟩
        rw [hm, hp]; simp only [↓reduceIte]; push_cast; ring
      · have hm : (2 * m + 1) % 2 = 1 := by omega
        have hp : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
        rw [ite_eq_right (by omega : ¬(2 * m + 1) % 2 = 0), hp]; push_cast; ring

theorem arctan_taylor_bound {w r : ℝ} (hw : |w| ≤ r) (hr : r < 1) (n : ℕ) :
    |Real.arctan w - polyR (Interval128.Dy.coefs Interval128.Dy.atanCoef 0 n) w| ≤
      r ^ n / (1 - r) := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg w) hw
  have hw1 : ‖w‖ < 1 := by rw [Real.norm_eq_abs]; linarith
  have hs := Real.hasSum_arctan hw1
  set M := n / 2
  have htail := (hasSum_nat_add_iff' M).2 hs
  rw [atanCoef_sum]
  have hnorm : HasSum (fun k : ℕ => r ^ (2 * (k + M) + 1)) (r ^ (2 * M + 1) / (1 - r ^ 2)) := by
    have hgeo := hasSum_geometric_of_lt_one (sq_nonneg r) (by nlinarith : r ^ 2 < 1)
    have hmul := hgeo.mul_left (r ^ (2 * M + 1))
    convert hmul using 1
    · ext k; rw [← pow_mul, ← pow_add]; congr 1; ring
    · ring
  have hle : ∀ k : ℕ, ‖(-1 : ℝ) ^ (k + M) * w ^ (2 * (k + M) + 1) / ↑(2 * (k + M) + 1)‖ ≤
      r ^ (2 * (k + M) + 1) := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
    have hden : (1 : ℝ) ≤ |(↑(2 * (k + M) + 1) : ℝ)| := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * (k + M) + 1)
    calc |w| ^ (2 * (k + M) + 1) / |(↑(2 * (k + M) + 1) : ℝ)|
        ≤ |w| ^ (2 * (k + M) + 1) / 1 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = |w| ^ (2 * (k + M) + 1) := div_one _
      _ ≤ r ^ (2 * (k + M) + 1) := pow_le_pow_left₀ (abs_nonneg _) hw _
  have hbound : ‖Real.arctan w - ∑ j ∈ range M, (-1 : ℝ) ^ j * w ^ (2 * j + 1) / ↑(2 * j + 1)‖ ≤
      r ^ (2 * M + 1) / (1 - r ^ 2) := by
    rw [← htail.tsum_eq]
    calc ‖∑' k, (-1 : ℝ) ^ (k + M) * w ^ (2 * (k + M) + 1) / ↑(2 * (k + M) + 1)‖
        ≤ ∑' k, ‖(-1 : ℝ) ^ (k + M) * w ^ (2 * (k + M) + 1) / ↑(2 * (k + M) + 1)‖ :=
          norm_tsum_le_tsum_norm (htail.summable.norm)
      _ ≤ ∑' k, r ^ (2 * (k + M) + 1) :=
          Summable.tsum_le_tsum hle htail.summable.norm hnorm.summable
      _ = r ^ (2 * M + 1) / (1 - r ^ 2) := hnorm.tsum_eq
  rw [Real.norm_eq_abs] at hbound; push_cast at hbound
  refine le_trans hbound ?_
  have h1r : 0 < 1 - r := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hpow : r ^ (2 * M + 1) ≤ r ^ n := by
    have : n ≤ 2 * M + 1 := by omega
    exact pow_le_pow_of_le_one hr0 hr.le this
  calc r ^ (2 * M + 1) / (1 - r ^ 2)
      ≤ r ^ n / (1 - r ^ 2) := div_le_div_of_nonneg_right hpow h1r2.le
    _ ≤ r ^ n / (1 - r) := div_le_div_of_nonneg_left (by positivity) h1r (by nlinarith)

theorem atan_ser_mem (w : Dy) : ∀ Y, Interval128.Dy.atanSer w = Y →
    (Y.lo.isSome ∨ Y.hi.isSome) → mem (Real.arctan (val w)) Y := by
  intro Y hY hs
  subst hY
  unfold Interval128.Dy.atanSer at hs ⊢
  split_ifs at hs ⊢ with h
  · have h' := of_decide_eq_true h
    have hw : |val w| ≤ 1 / 32 := by
      rw [← toRat_val, abs_le]
      have t1 := (Rat.cast_le (K := ℝ)).2 h'.1
      have t2 := (Rat.cast_le (K := ℝ)).2 h'.2
      push_cast at t1 t2; exact ⟨t1, t2⟩
    have hb := arctan_taylor_bound hw (by norm_num : (1 / 32 : ℝ) < 1) Interval128.Dy.nAtan
    have hR : (1 / 32 : ℝ) ^ Interval128.Dy.nAtan / (1 - 1 / 32) ≤ ((Interval128.Dy.remAtan : ℚ) : ℝ) := by
      simp only [Interval128.Dy.remAtan]; push_cast
      rw [div_le_iff₀ (by norm_num)]
      have : (0 : ℝ) ≤ (1 / 32 : ℝ) ^ Interval128.Dy.nAtan := by positivity
      linarith
    exact mem_taylor _ w (le_trans hb hR)
  · simp [DI.whole] at hs

def halfAtanR (x : ℝ) : ℝ := x / (1 + Real.sqrt (1 + x ^ 2))

theorem arctan_eq_two_halfAtan (x : ℝ) : Real.arctan x = 2 * Real.arctan (halfAtanR x) := by
  set s := Real.sqrt (1 + x ^ 2)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 0 < 1 + s := by linarith
  set u := x / (1 + s)
  have hu2 : u * u < 1 := by
    rw [show u * u = x ^ 2 / (1 + s) ^ 2 by simp only [u, div_mul_div_comm, sq]]
    rw [div_lt_one (by positivity)]
    nlinarith [hs2]
  have hadd := Real.arctan_add hu2
  have hfrac : (u + u) / (1 - u * u) = x := by
    have h1 : 1 - u * u = 2 / (1 + s) := by
      simp only [u]; field_simp; nlinarith [hs2]
    rw [h1]
    simp only [u]; field_simp; ring
  rw [hfrac] at hadd
  change Real.arctan x = 2 * Real.arctan u
  linarith

theorem mem_halfAtan {X : DI} {x : ℝ} (hx : mem x X) :
    mem (halfAtanR x) (Interval128.Dy.halfAtan X) := by
  unfold halfAtanR Interval128.Dy.halfAtan
  have hsq : mem (x ^ 2) (DI.mul X X) := by rw [sq]; exact mem_mul hx hx
  exact mem_div hx (mem_add (by simpa [val_one] using mem_pt Interval128.Dy.one)
    (mem_sqrt (mem_add (by simpa [val_one] using mem_pt Interval128.Dy.one) hsq)))

theorem mem_halfAtanIter : ∀ (j : ℕ) {X : DI} {x : ℝ}, mem x X →
    mem (halfAtanR^[j] x) (Interval128.Dy.halfAtanIter j X) := by
  intro j
  induction j with
  | zero => intro X x h; simpa [Interval128.Dy.halfAtanIter] using h
  | succ n ih =>
    intro X x h
    simp only [Interval128.Dy.halfAtanIter, Function.iterate_succ_apply]
    exact ih (mem_halfAtan h)

theorem arctan_halfAtanIter : ∀ (j : ℕ) (x : ℝ),
    Real.arctan x = (2 : ℝ) ^ j * Real.arctan (halfAtanR^[j] x) := by
  intro j
  induction j with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    simp only [Function.iterate_succ_apply]
    rw [arctan_eq_two_halfAtan x, ih (halfAtanR x), pow_succ]; ring

theorem mem_atanUnit {X : DI} {x : ℝ} (hx : mem x X) :
    mem (Real.arctan x) (Interval128.Dy.atanUnit X) := by
  have hm := mem_halfAtanIter 5 hx
  have heq := arctan_halfAtanIter 5 x
  constructor
  · intro l hl
    simp only [Interval128.Dy.atanUnit, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
    obtain ⟨w, hw, l0, hl0, rfl⟩ := hl
    have hser := atan_ser_mem w _ rfl (by rw [hl0]; simp)
    have h1 := le_trans (hser.1 l0 hl0) (Real.arctan_strictMono.monotone (hm.1 w hw))
    rw [val_scale, heq]; linarith
  · intro u hu
    simp only [Interval128.Dy.atanUnit, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hu
    obtain ⟨w, hw, u0, hu0, rfl⟩ := hu
    have hser := atan_ser_mem w _ rfl (by rw [hu0]; simp)
    have h1 := le_trans (Real.arctan_strictMono.monotone (hm.2 w hw)) (hser.2 u0 hu0)
    rw [val_scale, heq]; linarith

theorem mem_atanPos (d : Dy) (hd : 0 < val d) :
    mem (Real.arctan (val d)) (Interval128.Dy.atanPos d) := by
  unfold Interval128.Dy.atanPos
  split_ifs with h
  · exact mem_atanUnit (mem_pt d)
  · have hpi : mem (Real.pi / 2) (DI.scale (-1) DI.pi) := by
      convert mem_scale (-1) mem_pi using 1; rw [zpow_neg_one]; ring
    have hinv := mem_atanUnit (mem_inv (mem_pt d))
    have hsub := mem_sub hpi hinv
    have hinvEq := Real.arctan_inv_of_pos hd
    rwa [show Real.pi / 2 - Real.arctan (val d)⁻¹ = Real.arctan (val d) by linarith] at hsub

theorem mem_atanPt (d : Dy) : mem (Real.arctan (val d)) (Interval128.Dy.atanPt d) := by
  unfold Interval128.Dy.atanPt
  split_ifs with h0 hp
  · have hd : val d = 0 := by simp [val, h0]
    rw [hd, Real.arctan_zero]; exact mem_zeroD
  · exact mem_atanPos d ((val_pos_iff d).2 hp)
  · have hneg : 0 < val (Interval128.Dy.neg d) := by
      rw [val_neg]
      have : val d < 0 := by
        have hm : d.m < 0 := by omega
        simp only [val]; exact mul_neg_of_neg_of_pos (by exact_mod_cast hm) (two_zpow_pos _)
      linarith
    have h1 := mem_neg (mem_atanPos (Interval128.Dy.neg d) hneg)
    rwa [val_neg, Real.arctan_neg, neg_neg] at h1

theorem mem_atan {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.arctan x) (DI.atan X) := by
  unfold DI.atan
  cases hlo : X.lo with
  | none =>
    cases hhi : X.hi with
    | none => simp [mem]
    | some b =>
      constructor
      · intro l hl; simp at hl
      · intro u hu
        simp only [Option.bind_eq_some_iff] at hu
        obtain ⟨b', hb', hu⟩ := hu
        cases hb'
        exact le_trans (Real.arctan_strictMono.monotone (hx.2 b hhi)) ((mem_atanPt b).2 u hu)
  | some a =>
    cases hhi : X.hi with
    | none =>
      constructor
      · intro l hl
        simp only [Option.bind_eq_some_iff] at hl
        obtain ⟨a', ha', hl⟩ := hl
        cases ha'
        exact le_trans ((mem_atanPt a).1 l hl) (Real.arctan_strictMono.monotone (hx.1 a hlo))
      · intro u hu; simp at hu
    | some b =>
      dsimp only
      split_ifs with hab
      · have heq : a = b := eq_of_beq hab
        subst heq
        have hxa : x = val a := le_antisymm (hx.2 a hhi) (hx.1 a hlo)
        rw [hxa]; exact mem_atanPt a
      · constructor
        · intro l hl
          exact le_trans ((mem_atanPt a).1 l hl) (Real.arctan_strictMono.monotone (hx.1 a hlo))
        · intro u hu
          exact le_trans (Real.arctan_strictMono.monotone (hx.2 b hhi)) ((mem_atanPt b).2 u hu)

/-! ### `tan` -/

theorem ne_zero_of_nzQ {X : DI} (h : Interval128.Dy.nzQ X = true) {x : ℝ} (hx : mem x X) :
    x ≠ 0 := by
  unfold Interval128.Dy.nzQ Interval128.Dy.posQ Interval128.Dy.negQ at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · split at h
    · rename_i a ha
      exact (lt_of_lt_of_le ((val_pos_iff a).2 (of_decide_eq_true h)) (hx.1 a ha)).ne'
    · simp at h
  · split at h
    · rename_i b hb
      exact (lt_of_le_of_lt (hx.2 b hb) ((val_neg_iff b).2 (of_decide_eq_true h))).ne
    · simp at h

theorem mem_tanPt (d : Dy) : mem (Real.tan (val d)) (Interval128.Dy.tanPt d) := by
  unfold Interval128.Dy.tanPt
  rw [Real.tan_eq_sin_div_cos]
  have h := mem_sinCosPt d
  exact mem_div h.1 h.2

theorem mem_tan {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.tan x) (DI.tan X) := by
  unfold DI.tan
  cases hlo : X.lo with
  | none => exact mem_whole _
  | some a =>
    cases hhi : X.hi with
    | none => exact mem_whole _
    | some b =>
      dsimp only
      split_ifs with hab hnz
      · have heq : a = b := eq_of_beq hab
        subst heq
        have hxa : x = val a := le_antisymm (hx.2 a hhi) (hx.1 a hlo)
        rw [hxa]; exact mem_tanPt a
      · have hax : val a ≤ x := hx.1 a hlo
        have hxb : x ≤ val b := hx.2 b hhi
        have hcos : ∀ t ∈ Set.Icc (val a) (val b), Real.cos t ≠ 0 := by
          intro t ht
          have htX : mem t X := by
            constructor
            · intro l hl; rw [hlo] at hl; cases hl; exact ht.1
            · intro u hu; rw [hhi] at hu; cases hu; exact ht.2
          exact ne_zero_of_nzQ hnz (mem_cos htX)
        have hcont : ContinuousOn Real.tan (Set.Icc (val a) (val b)) := fun t ht =>
          (Real.continuousAt_tan.2 (hcos t ht)).continuousWithinAt
        have hderiv : ∀ t ∈ interior (Set.Icc (val a) (val b)),
            HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := fun t ht =>
          Real.hasDerivAt_tan (hcos t (interior_subset ht))
        have hmono : MonotoneOn Real.tan (Set.Icc (val a) (val b)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
            (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
            (fun t ht => by rw [(hderiv t ht).deriv]; positivity)
        have hta : Real.tan (val a) ≤ Real.tan x :=
          hmono ⟨le_rfl, le_trans hax hxb⟩ ⟨hax, hxb⟩ hax
        have htb : Real.tan x ≤ Real.tan (val b) :=
          hmono ⟨hax, hxb⟩ ⟨le_trans hax hxb, le_rfl⟩ hxb
        constructor
        · intro l hl; exact le_trans ((mem_tanPt a).1 l hl) hta
        · intro u hu; exact le_trans htb ((mem_tanPt b).2 u hu)
      · exact mem_whole _

/-! ### `arcsin` and `arccos` -/

theorem val_half : val Interval128.Dy.half = 1 / 2 := by
  simp [val, Interval128.Dy.half]

theorem arccos_eq_arctan_of_pos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    Real.arccos x = Real.arctan (Real.sqrt ((1 - x) * (1 + x)) / x) := by
  have hlt : Real.arccos x < Real.pi / 2 := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    have : 0 < Real.arcsin x := Real.arcsin_pos.2 h0
    linarith
  have hnn : 0 ≤ Real.arccos x := Real.arccos_nonneg x
  have htan : Real.tan (Real.arccos x) = Real.sqrt ((1 - x) * (1 + x)) / x := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_arccos, Real.cos_arccos (by linarith) h1]
    congr 2; ring
  rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) hlt]

theorem arcsin_eq_arctan_of_lt_one {x : ℝ} (hm : -1 < x) (hp : x < 1) :
    Real.arcsin x = Real.arctan (x / Real.sqrt ((1 - x) * (1 + x))) := by
  have hlo : -(Real.pi / 2) < Real.arcsin x := by
    rw [← Real.arcsin_neg_one]; exact Real.arcsin_lt_arcsin (by linarith) hm hp.le
  have hhi : Real.arcsin x < Real.pi / 2 := by
    rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hp le_rfl
  have htan : Real.tan (Real.arcsin x) = x / Real.sqrt ((1 - x) * (1 + x)) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin hm.le hp.le, Real.cos_arcsin]
    congr 2; ring
  rw [← htan, Real.arctan_tan hlo hhi]

theorem mem_pi_div_two : mem (Real.pi / 2) (DI.scale (-1) DI.pi) := by
  convert mem_scale (-1) mem_pi using 1; rw [zpow_neg_one]; ring

theorem mem_asinPos (d : Dy) (hd : 0 < val d) :
    mem (Real.arcsin (val d)) (Interval128.Dy.asinPos d) := by
  unfold Interval128.Dy.asinPos
  split_ifs with h1 h2
  · have hle : val d ≤ 1 / 2 := by
      have := (le_iff d Interval128.Dy.half).1 h1; rwa [val_half] at this
    have hu : mem ((1 - val d) * (1 + val d))
        (DI.mul (DI.sub (DI.pt Interval128.Dy.one) (DI.pt d))
          (DI.add (DI.pt Interval128.Dy.one) (DI.pt d))) := by
      have h1m : mem (1 - val d) (DI.sub (DI.pt Interval128.Dy.one) (DI.pt d)) := by
        simpa [val_one] using mem_sub (mem_pt Interval128.Dy.one) (mem_pt d)
      have h1p : mem (1 + val d) (DI.add (DI.pt Interval128.Dy.one) (DI.pt d)) := by
        simpa [val_one] using mem_add (mem_pt Interval128.Dy.one) (mem_pt d)
      exact mem_mul h1m h1p
    rw [arcsin_eq_arctan_of_lt_one (by linarith) (by linarith)]
    exact mem_atan (mem_div (mem_pt d) (mem_sqrt hu))
  · have hle : val d ≤ 1 := by
      have := (le_iff d Interval128.Dy.one).1 h2; rwa [val_one] at this
    have hu : mem ((1 - val d) * (1 + val d))
        (DI.mul (DI.sub (DI.pt Interval128.Dy.one) (DI.pt d))
          (DI.add (DI.pt Interval128.Dy.one) (DI.pt d))) := by
      have h1m : mem (1 - val d) (DI.sub (DI.pt Interval128.Dy.one) (DI.pt d)) := by
        simpa [val_one] using mem_sub (mem_pt Interval128.Dy.one) (mem_pt d)
      have h1p : mem (1 + val d) (DI.add (DI.pt Interval128.Dy.one) (DI.pt d)) := by
        simpa [val_one] using mem_add (mem_pt Interval128.Dy.one) (mem_pt d)
      exact mem_mul h1m h1p
    have harc := arccos_eq_arctan_of_pos hd hle
    have hsum := Real.arccos_eq_pi_div_two_sub_arcsin (val d)
    rw [show Real.arcsin (val d) = Real.pi / 2 - Real.arctan (Real.sqrt ((1 - val d) * (1 + val d)) / val d)
        by linarith]
    exact mem_sub mem_pi_div_two (mem_atan (mem_div (mem_sqrt hu) (mem_pt d)))
  · have hgt : 1 ≤ val d := by
      have : ¬ val d ≤ val Interval128.Dy.one := fun h => h2 ((le_iff d Interval128.Dy.one).2 h)
      rw [val_one] at this; linarith
    rw [Real.arcsin_eq_pi_div_two.2 hgt]
    exact mem_pi_div_two

theorem mem_asinPt (d : Dy) : mem (Real.arcsin (val d)) (Interval128.Dy.asinPt d) := by
  unfold Interval128.Dy.asinPt
  split_ifs with h0 hp
  · have hd : val d = 0 := by simp [val, h0]
    rw [hd, Real.arcsin_zero]; exact mem_zeroD
  · exact mem_asinPos d ((val_pos_iff d).2 hp)
  · have hneg : 0 < val (Interval128.Dy.neg d) := by
      rw [val_neg]
      have : val d < 0 := by
        have hm : d.m < 0 := by omega
        simp only [val]; exact mul_neg_of_neg_of_pos (by exact_mod_cast hm) (two_zpow_pos _)
      linarith
    have h1 := mem_neg (mem_asinPos (Interval128.Dy.neg d) hneg)
    rwa [val_neg, Real.arcsin_neg, neg_neg] at h1

theorem mem_asin {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.arcsin x) (DI.asin X) := by
  unfold DI.asin
  have hnegPi : mem (-(Real.pi / 2)) (DI.neg (DI.scale (-1) DI.pi)) := mem_neg mem_pi_div_two
  cases hlo : X.lo with
  | none =>
    cases hhi : X.hi with
    | none =>
      constructor
      · intro l hl; exact le_trans (hnegPi.1 l hl) (Real.neg_pi_div_two_le_arcsin x)
      · intro u hu; exact le_trans (Real.arcsin_le_pi_div_two x) (mem_pi_div_two.2 u hu)
    | some b =>
      constructor
      · intro l hl; exact le_trans (hnegPi.1 l hl) (Real.neg_pi_div_two_le_arcsin x)
      · intro u hu; exact le_trans (Real.arcsin_le_arcsin (hx.2 b hhi)) ((mem_asinPt b).2 u hu)
  | some a =>
    cases hhi : X.hi with
    | none =>
      constructor
      · intro l hl; exact le_trans ((mem_asinPt a).1 l hl) (Real.arcsin_le_arcsin (hx.1 a hlo))
      · intro u hu; exact le_trans (Real.arcsin_le_pi_div_two x) (mem_pi_div_two.2 u hu)
    | some b =>
      dsimp only
      split_ifs with hab
      · have heq : a = b := eq_of_beq hab
        subst heq
        have hxa : x = val a := le_antisymm (hx.2 a hhi) (hx.1 a hlo)
        rw [hxa]; exact mem_asinPt a
      · constructor
        · intro l hl; exact le_trans ((mem_asinPt a).1 l hl) (Real.arcsin_le_arcsin (hx.1 a hlo))
        · intro u hu; exact le_trans (Real.arcsin_le_arcsin (hx.2 b hhi)) ((mem_asinPt b).2 u hu)

theorem mem_acosPt (d : Dy) : mem (Real.arccos (val d)) (Interval128.Dy.acosPt d) := by
  unfold Interval128.Dy.acosPt
  split_ifs with h1 h2 h3
  · have hge : 1 ≤ val d := by
      have := (le_iff Interval128.Dy.one d).1 h1; rwa [val_one] at this
    rw [Real.arccos_eq_zero.2 hge]; exact mem_zeroD
  · have hle : val d ≤ -1 := by
      have := (le_iff d Interval128.Dy.negOne).1 h2; rwa [val_negOne] at this
    rw [Real.arccos_eq_pi.2 hle]; exact mem_pi
  · have hge : 1 / 2 ≤ val d := by
      have := (le_iff Interval128.Dy.half d).1 h3; rwa [val_half] at this
    have hlt : val d < 1 := by
      have : ¬ val Interval128.Dy.one ≤ val d := fun h => h1 ((le_iff Interval128.Dy.one d).2 h)
      rw [val_one] at this; linarith
    have hu : mem ((1 - val d) * (1 + val d))
        (DI.mul (DI.sub (DI.pt Interval128.Dy.one) (DI.pt d))
          (DI.add (DI.pt Interval128.Dy.one) (DI.pt d))) := by
      have h1m : mem (1 - val d) (DI.sub (DI.pt Interval128.Dy.one) (DI.pt d)) := by
        simpa [val_one] using mem_sub (mem_pt Interval128.Dy.one) (mem_pt d)
      have h1p : mem (1 + val d) (DI.add (DI.pt Interval128.Dy.one) (DI.pt d)) := by
        simpa [val_one] using mem_add (mem_pt Interval128.Dy.one) (mem_pt d)
      exact mem_mul h1m h1p
    rw [arccos_eq_arctan_of_pos (by linarith) hlt.le]
    exact mem_atan (mem_div (mem_sqrt hu) (mem_pt d))
  · rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    exact mem_sub mem_pi_div_two (mem_asinPt d)

theorem mem_acos {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.arccos x) (DI.acos X) := by
  unfold DI.acos
  cases hlo : X.lo with
  | none =>
    cases hhi : X.hi with
    | none =>
      constructor
      · intro l hl; cases hl; rw [val_zero]; exact Real.arccos_nonneg x
      · intro u hu; exact le_trans (Real.arccos_le_pi x) (mem_pi.2 u hu)
    | some b =>
      constructor
      · intro l hl; exact le_trans ((mem_acosPt b).1 l hl) (Real.arccos_le_arccos (hx.2 b hhi))
      · intro u hu; exact le_trans (Real.arccos_le_pi x) (mem_pi.2 u hu)
  | some a =>
    cases hhi : X.hi with
    | none =>
      constructor
      · intro l hl; cases hl; rw [val_zero]; exact Real.arccos_nonneg x
      · intro u hu; exact le_trans (Real.arccos_le_arccos (hx.1 a hlo)) ((mem_acosPt a).2 u hu)
    | some b =>
      dsimp only
      split_ifs with hab
      · have heq : a = b := eq_of_beq hab
        subst heq
        have hxa : x = val a := le_antisymm (hx.2 a hhi) (hx.1 a hlo)
        rw [hxa]; exact mem_acosPt a
      · constructor
        · intro l hl; exact le_trans ((mem_acosPt b).1 l hl) (Real.arccos_le_arccos (hx.2 b hhi))
        · intro u hu; exact le_trans (Real.arccos_le_arccos (hx.1 a hlo)) ((mem_acosPt a).2 u hu)

/-! ### `log` on arbitrary intervals -/

theorem mem_log {X : DI} {x : ℝ} (hx : mem x X) : mem (Real.log x) (DI.log X) := by
  unfold DI.log
  cases hpos : DI.log? X with
  | some Y => exact mem_log? hx hpos
  | none =>
    cases hneg : DI.log? (DI.neg X) with
    | some Y =>
      have h1 := mem_log? (mem_neg hx) hneg
      rwa [Real.log_neg_eq_log] at h1
    | none =>
      have hiBound : ∀ u : Dy,
          ((DI.abs X).hi.bind fun w =>
            if 0 < w.m then (Interval128.Dy.logHi w).map (fun r => Interval128.Dy.max Interval128.Dy.zero r)
            else some Interval128.Dy.zero) = some u →
          Real.log x ≤ val u := by
        intro u hu
        simp only [Option.bind_eq_some_iff] at hu
        obtain ⟨w, hw, hu⟩ := hu
        have habs : |x| ≤ val w := (mem_abs hx).2 w hw
        split_ifs at hu with hwm
        · simp only [Option.map_eq_some_iff] at hu
          obtain ⟨r, hr, rfl⟩ := hu
          have hwpos : 0 < val w := (val_pos_iff w).2 hwm
          have hlogw : Real.log (val w) ≤ val r := logHi_spec hwpos hr
          have hmax : max (0 : ℝ) (val r) ≤ val (Interval128.Dy.max Interval128.Dy.zero r) := by
            unfold Interval128.Dy.max
            split_ifs with hle
            · have h0r : (0 : ℝ) ≤ val r := by
                have := (le_iff Interval128.Dy.zero r).1 hle; rwa [val_zero] at this
              exact max_le h0r le_rfl
            · have hr0 : val r ≤ 0 := by
                have : ¬ val Interval128.Dy.zero ≤ val r := fun h => hle ((le_iff Interval128.Dy.zero r).2 h)
                rw [val_zero] at this; linarith
              rw [val_zero]; exact max_le le_rfl hr0
          by_cases hx0 : x = 0
          · rw [hx0, Real.log_zero]; exact le_trans (le_max_left _ _) hmax
          · have hxp : 0 < |x| := abs_pos.2 hx0
            rw [← Real.log_abs]
            exact le_trans (le_trans (Real.log_le_log hxp habs) hlogw) (le_trans (le_max_right _ _) hmax)
        · cases hu
          have hwle : val w ≤ 0 := by
            have hm : w.m ≤ 0 := by omega
            simp only [val]
            exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm) (two_zpow_pos _).le
          have hx0 : x = 0 := abs_eq_zero.1 (le_antisymm (le_trans habs hwle) (abs_nonneg x))
          rw [hx0, Real.log_zero, val_zero]
      cases hlo : X.lo with
      | none =>
        constructor
        · intro l hl; simp at hl
        · intro u hu; exact hiBound u hu
      | some a =>
        cases hhi : X.hi with
        | none =>
          constructor
          · intro l hl; simp at hl
          · intro u hu; exact hiBound u hu
        | some b =>
          dsimp only
          split_ifs with hab
          · simp only [Bool.and_eq_true, beq_iff_eq] at hab
            have ha0 : val a = 0 := by simp [val, hab.1]
            have hb0 : val b = 0 := by simp [val, hab.2]
            have hx0 : x = 0 := le_antisymm (hb0 ▸ hx.2 b hhi) (ha0 ▸ hx.1 a hlo)
            rw [hx0, Real.log_zero]; exact mem_zeroD
          · constructor
            · intro l hl; simp at hl
            · intro u hu; exact hiBound u hu

/-! ### `atan2` -/

theorem pos_of_posQ' {X : DI} (h : Interval128.Dy.posQ X = true) {x : ℝ} (hx : mem x X) : 0 < x := by
  unfold Interval128.Dy.posQ at h
  split at h
  · rename_i a ha
    exact lt_of_lt_of_le ((val_pos_iff a).2 (of_decide_eq_true h)) (hx.1 a ha)
  · simp at h

theorem neg_of_negQ' {X : DI} (h : Interval128.Dy.negQ X = true) {x : ℝ} (hx : mem x X) : x < 0 := by
  unfold Interval128.Dy.negQ at h
  split at h
  · rename_i b hb
    exact lt_of_le_of_lt (hx.2 b hb) ((val_neg_iff b).2 (of_decide_eq_true h))
  · simp at h

theorem mem_arg_hull (z : ℂ) : mem (Complex.arg z) ⟨(DI.neg DI.pi).lo, DI.pi.hi⟩ := by
  have hneg : mem (-Real.pi) (DI.neg DI.pi) := mem_neg mem_pi
  constructor
  · intro l hl; exact le_trans (hneg.1 l hl) (Complex.neg_pi_lt_arg z).le
  · intro u hu; exact le_trans (Complex.arg_le_pi z) (mem_pi.2 u hu)

theorem mem_atan2 {Y X : DI} {y x : ℝ} (hy : mem y Y) (hx : mem x X) :
    mem (Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)) (DI.atan2 Y X) := by
  unfold DI.atan2
  by_cases hxpos : Interval128.Dy.posQ X = true
  · simp only [hxpos, ↓reduceIte]
    have hxp : 0 < x := pos_of_posQ' hxpos hx
    rw [RealFP.InvTrig.arg_right hxp]
    exact mem_atan (mem_div hy hx)
  simp only [hxpos]
  by_cases hypos : Interval128.Dy.posQ Y = true
  · simp only [hypos, ↓reduceIte]
    have hyp : 0 < y := pos_of_posQ' hypos hy
    rw [RealFP.InvTrig.arg_upper hyp]
    exact mem_sub mem_pi_div_two (mem_atan (mem_div hx hy))
  simp only [hypos]
  by_cases hyneg : Interval128.Dy.negQ Y = true
  · simp only [hyneg, ↓reduceIte]
    have hyn : y < 0 := neg_of_negQ' hyneg hy
    rw [RealFP.InvTrig.arg_lower hyn]
    exact mem_sub (mem_neg mem_pi_div_two) (mem_atan (mem_div hx hy))
  simp only [hyneg]
  cases hylo : Y.lo with
  | none => exact mem_arg_hull _
  | some ya =>
    cases hyhi : Y.hi with
    | none => exact mem_arg_hull _
    | some yb =>
      dsimp only
      by_cases hy0 : (ya.m == 0 && yb.m == 0) = true
      · simp only [hy0, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hy0
        have hya : val ya = 0 := by simp [val, hy0.1]
        have hyb : val yb = 0 := by simp [val, hy0.2]
        have hyz : y = 0 := le_antisymm (hyb ▸ hy.2 yb hyhi) (hya ▸ hy.1 ya hylo)
        by_cases hxneg : Interval128.Dy.negQ X = true
        · simp only [hxneg]
          have hxn : x < 0 := neg_of_negQ' hxneg hx
          have harg : Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) = Real.pi := by
            rw [hyz]; simp [Complex.arg_ofReal_of_neg hxn]
          rw [harg]; exact mem_pi
        · simp only [hxneg]
          cases hxlo : X.lo with
          | none => exact mem_arg_hull _
          | some xa =>
            cases hxhi : X.hi with
            | none => exact mem_arg_hull _
            | some xb =>
              dsimp only
              by_cases hx0 : (xa.m == 0 && xb.m == 0) = true
              · simp only [hx0, ↓reduceIte]
                simp only [Bool.and_eq_true, beq_iff_eq] at hx0
                have hxa : val xa = 0 := by simp [val, hx0.1]
                have hxb : val xb = 0 := by simp [val, hx0.2]
                have hxz : x = 0 := le_antisymm (hxb ▸ hx.2 xb hxhi) (hxa ▸ hx.1 xa hxlo)
                rw [hxz, hyz]; simp [Complex.arg_zero]; exact mem_zeroD
              · simp only [hx0]; exact mem_arg_hull _
      · simp only [hy0]; exact mem_arg_hull _

end RealFP.I128Q
