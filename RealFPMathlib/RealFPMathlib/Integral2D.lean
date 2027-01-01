/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel-checked 2D integral bounds over rectangles via multivariate Taylor models
(`RealFP.TaylorSOS.mtmEval`) and adaptive binary split trees (`RectCert`).

* `integral2_bounds_of_checkRectCert` : bounds on `∫ x in a..b, ∫ y in c..d, e.denote [x, y]`.
* `setIntegral_rect_bounds_of_checkRectCert` : bounds on
  `∫ p in Set.Icc a b ×ˢ Set.Icc c d, e.denote [p.1, p.2]` (via Fubini).
* `integral2_bound` : tactic proving bounds on 2D iterated or product-rectangle integrals.
-/
import RealFPMathlib.TaylorSOS
import RealFPMathlib.Quad2
import RealFPMathlib.IntervalTactic

open Interval64 Interval64.KF RealFP.SOS RealFP.TaylorSOS
open Set intervalIntegral MeasureTheory

namespace RealFP.Integral2D

/-! ### Exact rational 2D integration of shifted polynomials -/

/-- Exact 1D integral `∫_{-h}^{h} t^e dt`: `0` for odd `e`, `2 * h^(e+1) / (e+1)` for even `e`. -/
def symPowInt (h : Rat) (e : Nat) : Rat :=
  if e % 2 == 0 then 2 * h ^ (e + 1) / ((e + 1 : Nat) : Rat) else 0

/-- Exact 2D integral of a shifted monomial `m` over `[-hx, hx] × [-hy, hy]`. -/
def monIntegral2 (hx hy : Rat) : Mon → Rat
  | [] => 4 * hx * hy
  | [i] => symPowInt hx i * (2 * hy)
  | i :: j :: rest =>
    if rest.all (· == 0) then symPowInt hx i * symPowInt hy j else 0

/-- Exact 2D integral of a sparse polynomial `p` over `[-hx, hx] × [-hy, hy]`. -/
def polyIntegral2 (hx hy : Rat) : SOS.Poly → Rat
  | [] => 0
  | t :: p => t.2 * monIntegral2 hx hy t.1 + polyIntegral2 hx hy p

/-! ### Adaptive rectangle split tree certificate -/

/-- Binary split tree over a rectangle `[xl, xh] × [yl, yh]`. -/
inductive RectCert where
  | leaf (ord prec : Nat)
  | splitX (mid : Rat) (l r : RectCert)
  | splitY (mid : Rat) (l r : RectCert)
  deriving Repr, Inhabited

/-- Extract finite rational endpoints from a `KI`. -/
def kiBounds? (X : KI) : Option (Rat × Rat) :=
  if !isNaN X.lo && !isNaN X.hi then
    match Spec.bitsToRat? (UInt64.ofNat X.lo), Spec.bitsToRat? (UInt64.ofNat X.hi) with
    | some lo, some hi => some (lo, hi)
    | _, _ => none
  else none

set_option linter.concreteInstances false in
/-- One-cell 2D Taylor-model enclosure on `[xl, xh] × [yl, yh]`. -/
def cell2D [ExtTbl] (ord prec : Nat) (e : IExpr) (xl xh yl yh : Rat) : Option (Rat × Rat) :=
  if xl ≤ xh && yl ≤ yh && e.extFree then
    if domOK [KI.ofRatInterval xl xh, KI.ofRatInterval yl yh] e then
      let mx := (xl + xh) / 2
      let my := (yl + yh) / 2
      let hx := (xh - xl) / 2
      let hy := (yh - yl) / 2
      let A := mtmEval ord prec [mx, my] [hx, hy] e
      match kiBounds? A.R with
      | some (rLo, rHi) =>
        let pInt := polyIntegral2 hx hy A.P
        let area := (xh - xl) * (yh - yl)
        some (pInt + rLo * area, pInt + rHi * area)
      | none => none
    else none
  else none

set_option linter.concreteInstances false in
/-- Evaluate a `RectCert` tree on `[xl, xh] × [yl, yh]`. -/
def evalRectCert [ExtTbl] (e : IExpr) : Rat → Rat → Rat → Rat → RectCert → Option (Rat × Rat)
  | xl, xh, yl, yh, .leaf ord prec => cell2D ord prec e xl xh yl yh
  | xl, xh, yl, yh, .splitX mid l r =>
    if xl ≤ mid && mid ≤ xh then
      match evalRectCert e xl mid yl yh l, evalRectCert e mid xh yl yh r with
      | some (l1, u1), some (l2, u2) => some (l1 + l2, u1 + u2)
      | _, _ => none
    else none
  | xl, xh, yl, yh, .splitY mid l r =>
    if yl ≤ mid && mid ≤ yh then
      match evalRectCert e xl xh yl mid l, evalRectCert e xl xh mid yh r with
      | some (l1, u1), some (l2, u2) => some (l1 + l2, u1 + u2)
      | _, _ => none
    else none

set_option linter.concreteInstances false in
/-- Kernel-checkable 2D integral bound certificate. -/
def checkRectCert [ExtTbl] (e : IExpr) (xl xh yl yh ql qh : Rat) (cert : RectCert) : Bool :=
  match evalRectCert e xl xh yl yh cert with
  | some (lo, hi) => decide (ql ≤ lo) && decide (hi ≤ qh)
  | none => false

/-! ### Soundness proofs -/

section Soundness

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem]

/-- Continuity of `p ↦ e.denote [p.1, p.2]` at a point where `Dom [p.1, p.2] e` holds. -/
theorem continuousAt_denote2 (p : ℝ × ℝ) :
    ∀ e : IExpr, e.extFree = true → Dom [p.1, p.2] e →
      ContinuousAt (fun q : ℝ × ℝ => e.denote [q.1, q.2]) p
  | .var 0, _, _ => by simpa [IExpr.denote] using continuous_fst.continuousAt
  | .var 1, _, _ => by simpa [IExpr.denote] using continuous_snd.continuousAt
  | .var (_ + 2), _, _ => by simpa [IExpr.denote] using continuousAt_const
  | .rat _, _, _ => by simpa [IExpr.denote] using continuousAt_const
  | .pi, _, _ => by simpa [IExpr.denote] using continuousAt_const
  | .add a b, hf, ⟨ha, hb⟩ => by
    simp only [IExpr.extFree, Bool.and_eq_true] at hf
    exact (continuousAt_denote2 p a hf.1 ha).add (continuousAt_denote2 p b hf.2 hb)
  | .sub a b, hf, ⟨ha, hb⟩ => by
    simp only [IExpr.extFree, Bool.and_eq_true] at hf
    exact (continuousAt_denote2 p a hf.1 ha).sub (continuousAt_denote2 p b hf.2 hb)
  | .mul a b, hf, ⟨ha, hb⟩ => by
    simp only [IExpr.extFree, Bool.and_eq_true] at hf
    exact (continuousAt_denote2 p a hf.1 ha).mul (continuousAt_denote2 p b hf.2 hb)
  | .div a b, hf, ⟨ha, hb, hne⟩ => by
    simp only [IExpr.extFree, Bool.and_eq_true] at hf
    exact (continuousAt_denote2 p a hf.1 ha).div (continuousAt_denote2 p b hf.2 hb) hne
  | .neg a, hf, ha => (continuousAt_denote2 p a hf ha).neg
  | .inv a, hf, ⟨ha, hne⟩ => (continuousAt_denote2 p a hf ha).inv₀ hne
  | .sqrt a, hf, ⟨ha, _⟩ => Real.continuous_sqrt.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .abs a, hf, ⟨ha, _⟩ => continuous_abs.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .pow a n, hf, ha => (continuousAt_denote2 p a hf ha).pow n
  | .exp a, hf, ha => Real.continuous_exp.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .log a, hf, ⟨ha, hpos⟩ =>
    ContinuousAt.comp (g := Real.log) (f := fun q : ℝ × ℝ => a.denote [q.1, q.2])
      (Real.continuousAt_log (ne_of_gt hpos)) (continuousAt_denote2 p a hf ha)
  | .sin a, hf, ha => Real.continuous_sin.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .cos a, hf, ha => Real.continuous_cos.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .atan a, hf, ha => Real.continuous_arctan.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .atan2 _ _, _, h => False.elim h
  | .sinh a, hf, ha => Real.continuous_sinh.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .cosh a, hf, ha => Real.continuous_cosh.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .tanh a, hf, ha => by
    have ht : Continuous Real.tanh := by
      have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
      rw [this]
      exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
    exact ht.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .log2 a, hf, ⟨ha, hpos⟩ => by
    change ContinuousAt (fun q : ℝ × ℝ => Real.log (a.denote [q.1, q.2]) / Real.log 2) p
    exact (ContinuousAt.comp (g := Real.log) (f := fun q : ℝ × ℝ => a.denote [q.1, q.2])
      (Real.continuousAt_log (ne_of_gt hpos)) (continuousAt_denote2 p a hf ha)).div_const _
  | .log10 a, hf, ⟨ha, hpos⟩ => by
    change ContinuousAt (fun q : ℝ × ℝ => Real.log (a.denote [q.1, q.2]) / Real.log 10) p
    exact (ContinuousAt.comp (g := Real.log) (f := fun q : ℝ × ℝ => a.denote [q.1, q.2])
      (Real.continuousAt_log (ne_of_gt hpos)) (continuousAt_denote2 p a hf ha)).div_const _
  | .tan a, hf, ⟨ha, hcos⟩ =>
    ContinuousAt.comp (g := Real.tan) (f := fun q : ℝ × ℝ => a.denote [q.1, q.2])
      (Real.continuousAt_tan.2 hcos) (continuousAt_denote2 p a hf ha)
  | .asin a, hf, ⟨ha, _⟩ => Real.continuous_arcsin.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .acos a, hf, ⟨ha, _⟩ => Real.continuous_arccos.continuousAt.comp (continuousAt_denote2 p a hf ha)
  | .matan _, _, h => False.elim h
  | .ext _ _ _, hf, _ => by simp [IExpr.extFree] at hf
  | .extN _ _ _, hf, _ => by simp [IExpr.extFree] at hf

theorem continuousOn_denote2 {e : IExpr} {xl xh yl yh : ℚ} (hef : e.extFree = true)
    (hd : domOK [KI.ofRatInterval xl xh, KI.ofRatInterval yl yh] e = true) :
    ContinuousOn (fun p : ℝ × ℝ => e.denote [p.1, p.2]) (Icc (xl : ℝ) xh ×ˢ Icc (yl : ℝ) yh) := by
  intro p hp
  have hwf : ∀ X ∈ [KI.ofRatInterval xl xh, KI.ofRatInterval yl yh], WF X := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact (ofRatInterval_toI xl xh).2
    · exact (ofRatInterval_toI yl yh).2
  have hmem : List.Forall₂ (fun r X => r ∈ (toI X).toSet) [p.1, p.2]
      [KI.ofRatInterval xl xh, KI.ofRatInterval yl yh] := by
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · rw [(ofRatInterval_toI xl xh).1]; exact mem_toSet_ofRatInterval hp.1.1 hp.1.2
    · rw [(ofRatInterval_toI yl yh).1]; exact mem_toSet_ofRatInterval hp.2.1 hp.2.2
  have hdom := domOK_sound hwf hmem e hd
  exact (continuousAt_denote2 p e hef hdom).continuousWithinAt

omit [ExtTbl] [ExtSem] in
theorem mon_evalFrom_zero_rest (env : ℕ → ℝ) (k : ℕ) (h0 : ∀ j ≥ k, env j = 0) :
    ∀ rest : Mon, Mon.evalFrom env k rest = if rest.all (· == 0) then 1 else 0
  | [] => by simp [Mon.evalFrom]
  | e :: rest => by
    have hek : env k = 0 := h0 k (le_rfl)
    have ih := mon_evalFrom_zero_rest env (k + 1) (fun j hj => h0 j (by omega)) rest
    simp only [Mon.evalFrom, hek, ih, List.all_cons]
    cases e with
    | zero => simp
    | succ n => simp

omit [ExtTbl] [ExtSem] in
theorem integral_sub_pow_sym (xl xh : ℚ) (e : ℕ) :
    (∫ x in (xl : ℝ)..xh, (x - (((xl + xh) / 2 : ℚ) : ℝ)) ^ e) =
      (symPowInt ((xh - xl) / 2) e : ℝ) := by
  set mx : ℝ := (((xl + xh) / 2 : ℚ) : ℝ)
  set hx : ℝ := (((xh - xl) / 2 : ℚ) : ℝ)
  have h1 : (xl : ℝ) - mx = -hx := by simp only [mx, hx]; push_cast; ring
  have h2 : (xh : ℝ) - mx = hx := by simp only [mx, hx]; push_cast; ring
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ e) mx, h1, h2, integral_pow]
  unfold symPowInt
  split
  · rename_i he
    have hev : Even e := Nat.even_iff.2 (by simpa using he)
    have hodd : Odd (e + 1) := hev.add_one
    rw [hodd.neg_pow]
    simp only [hx]; push_cast; ring
  · rename_i ho
    have hmod : e % 2 = 1 := by
      have : e % 2 ≠ 0 := by simpa using ho
      omega
    have hodd : Odd e := Nat.odd_iff.2 hmod
    have hev : Even (e + 1) := hodd.add_one
    rw [hev.neg_pow]
    simp

omit [ExtTbl] [ExtSem] in
theorem mon_eval_shift2 (x y : ℝ) (mx my : ℚ) (m : Mon) :
    m.eval (shiftEnv [x, y] [mx, my]) =
      match m with
      | [] => 1
      | [i] => (x - (mx : ℝ)) ^ i
      | i :: j :: rest =>
        if rest.all (· == 0) then (x - (mx : ℝ)) ^ i * (y - (my : ℝ)) ^ j else 0 := by
  have h0 : shiftEnv [x, y] [mx, my] 0 = x - (mx : ℝ) := by simp [shiftEnv]
  have h1 : shiftEnv [x, y] [mx, my] 1 = y - (my : ℝ) := by simp [shiftEnv]
  have h2 : ∀ k ≥ 2, shiftEnv [x, y] [mx, my] k = 0 := by
    intro k hk
    rcases k with _ | _ | k
    · omega
    · omega
    · simp [shiftEnv]
  cases m with
  | nil => simp [Mon.eval, Mon.evalFrom]
  | cons i rest =>
    cases rest with
    | nil => simp [Mon.eval, Mon.evalFrom, h0]
    | cons j rest2 =>
      simp only [Mon.eval, Mon.evalFrom, h0, h1, mon_evalFrom_zero_rest _ 2 h2 rest2]
      split <;> ring

omit [ExtTbl] [ExtSem] in
theorem integral2_mon (xl xh yl yh : ℚ) (m : Mon) :
    (∫ x in (xl : ℝ)..xh, ∫ y in (yl : ℝ)..yh,
        m.eval (shiftEnv [x, y] [(xl + xh) / 2, (yl + yh) / 2])) =
      (monIntegral2 ((xh - xl) / 2) ((yh - yl) / 2) m : ℝ) := by
  set mx : ℚ := (xl + xh) / 2
  set my : ℚ := (yl + yh) / 2
  set hx : ℚ := (xh - xl) / 2
  set hy : ℚ := (yh - yl) / 2
  have heq : ∀ x y : ℝ, m.eval (shiftEnv [x, y] [mx, my]) =
      match m with
      | [] => 1
      | [i] => (x - (mx : ℝ)) ^ i
      | i :: j :: rest =>
        if rest.all (· == 0) then (x - (mx : ℝ)) ^ i * (y - (my : ℝ)) ^ j else 0 :=
    fun x y => mon_eval_shift2 x y mx my m
  simp only [heq]
  cases m with
  | nil =>
    simp only [monIntegral2, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    simp only [hx, hy]; push_cast; ring
  | cons i rest =>
    cases rest with
    | nil =>
      simp only [monIntegral2, intervalIntegral.integral_const, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul, show mx = (xl + xh) / 2 from rfl,
        integral_sub_pow_sym xl xh i]
      simp only [hx, hy]; push_cast; ring
    | cons j rest2 =>
      simp only [monIntegral2]
      split
      · simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
        rw [show mx = (xl + xh) / 2 from rfl, show my = (yl + yh) / 2 from rfl,
          integral_sub_pow_sym xl xh i, integral_sub_pow_sym yl yh j]
        simp only [hx, hy]; push_cast; ring
      · simp

omit [ExtTbl] [ExtSem] in
theorem continuous_mon_shift2 (mx my : ℚ) (m : Mon) :
    Continuous (fun q : ℝ × ℝ => m.eval (shiftEnv [q.1, q.2] [mx, my])) := by
  have heq : (fun q : ℝ × ℝ => m.eval (shiftEnv [q.1, q.2] [mx, my])) =
      fun q => match m with
      | [] => 1
      | [i] => (q.1 - (mx : ℝ)) ^ i
      | i :: j :: rest =>
        if rest.all (· == 0) then (q.1 - (mx : ℝ)) ^ i * (q.2 - (my : ℝ)) ^ j else 0 := by
    funext q; exact mon_eval_shift2 q.1 q.2 mx my m
  rw [heq]
  cases m with
  | nil => exact continuous_const
  | cons i rest =>
    cases rest with
    | nil => fun_prop
    | cons j rest2 =>
      by_cases h : rest2.all (· == 0) = true
      · simp only [h, ↓reduceIte]; fun_prop
      · simp only [h]; exact continuous_const

omit [ExtTbl] [ExtSem] in
theorem continuous_poly_shift2 (mx my : ℚ) (p : SOS.Poly) :
    Continuous (fun q : ℝ × ℝ => Poly.eval (shiftEnv [q.1, q.2] [mx, my]) p) := by
  induction p with
  | nil => simpa [Poly.eval] using continuous_const
  | cons t p ih =>
    exact (continuous_const.mul (continuous_mon_shift2 mx my t.1)).add ih

omit [ExtTbl] [ExtSem] in
theorem integral2_poly (xl xh yl yh : ℚ) (p : SOS.Poly) :
    (∫ x in (xl : ℝ)..xh, ∫ y in (yl : ℝ)..yh,
        Poly.eval (shiftEnv [x, y] [(xl + xh) / 2, (yl + yh) / 2]) p) =
      (polyIntegral2 ((xh - xl) / 2) ((yh - yl) / 2) p : ℝ) := by
  induction p with
  | nil => simp [Poly.eval, polyIntegral2]
  | cons t p ih =>
    set mx : ℚ := (xl + xh) / 2
    set my : ℚ := (yl + yh) / 2
    have htm : ∀ x : ℝ, Continuous (fun y : ℝ => (t.2 : ℝ) * t.1.eval (shiftEnv [x, y] [mx, my])) :=
      fun x => continuous_const.mul ((continuous_mon_shift2 mx my t.1).comp
        (continuous_const.prodMk continuous_id))
    have hpm : ∀ x : ℝ, Continuous (fun y : ℝ => Poly.eval (shiftEnv [x, y] [mx, my]) p) :=
      fun x => (continuous_poly_shift2 mx my p).comp (continuous_const.prodMk continuous_id)
    have hinner : ∀ x : ℝ,
        (∫ y in (yl : ℝ)..yh, (t.2 : ℝ) * t.1.eval (shiftEnv [x, y] [mx, my]) +
            Poly.eval (shiftEnv [x, y] [mx, my]) p) =
        (t.2 : ℝ) * (∫ y in (yl : ℝ)..yh, t.1.eval (shiftEnv [x, y] [mx, my])) +
          (∫ y in (yl : ℝ)..yh, Poly.eval (shiftEnv [x, y] [mx, my]) p) := by
      intro x
      rw [intervalIntegral.integral_add ((htm x).intervalIntegrable _ _) ((hpm x).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    simp only [Poly.eval, polyIntegral2, hinner]
    have hct : Continuous (fun x : ℝ => (t.2 : ℝ) * ∫ y in (yl : ℝ)..yh,
        t.1.eval (shiftEnv [x, y] [mx, my])) :=
      continuous_const.mul (continuous_parametric_intervalIntegral_of_continuous'
        (continuous_mon_shift2 mx my t.1) _ _)
    have hcp : Continuous (fun x : ℝ => ∫ y in (yl : ℝ)..yh,
        Poly.eval (shiftEnv [x, y] [mx, my]) p) :=
      continuous_parametric_intervalIntegral_of_continuous' (continuous_poly_shift2 mx my p) _ _
    rw [intervalIntegral.integral_add (hct.intervalIntegrable _ _) (hcp.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral2_mon, ih]
    push_cast; ring

omit [ExtTbl] [ExtSem] in
theorem kiBounds_sound {X : KI} {lo hi : ℚ} (hwf : WF X) (hb : kiBounds? X = some (lo, hi))
    {r : ℝ} (hr : r ∈ (toI X).toSet) : (lo : ℝ) ≤ r ∧ r ≤ (hi : ℝ) := by
  unfold kiBounds? at hb
  split at hb
  · rename_i hnan
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnan
    cases h1 : Spec.bitsToRat? (UInt64.ofNat X.lo) with
    | none => rw [h1] at hb; simp at hb
    | some l =>
      cases h2 : Spec.bitsToRat? (UInt64.ofNat X.hi) with
      | none => rw [h1, h2] at hb; simp at hb
      | some u =>
        rw [h1, h2] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact bitsToRat_bounds hwf hnan.1 hnan.2 h1 h2 hr
  · simp at hb

theorem cell2D_sound {ord prec : ℕ} {e : IExpr} {xl xh yl yh lo hi : ℚ}
    (hc : cell2D ord prec e xl xh yl yh = some (lo, hi)) :
    xl ≤ xh ∧ yl ≤ yh ∧
      ContinuousOn (fun p : ℝ × ℝ => e.denote [p.1, p.2]) (Icc (xl : ℝ) xh ×ˢ Icc (yl : ℝ) yh) ∧
      (lo : ℝ) ≤ (∫ x in (xl : ℝ)..xh, ∫ y in (yl : ℝ)..yh, e.denote [x, y]) ∧
      (∫ x in (xl : ℝ)..xh, ∫ y in (yl : ℝ)..yh, e.denote [x, y]) ≤ hi := by
  unfold cell2D at hc
  split at hc
  · rename_i hle
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
    obtain ⟨⟨hxle, hyle⟩, hef⟩ := hle
    split at hc
    · rename_i hdom
      dsimp only at hc
      set mx : ℚ := (xl + xh) / 2
      set my : ℚ := (yl + yh) / 2
      set hx : ℚ := (xh - xl) / 2
      set hy : ℚ := (yh - yl) / 2
      set A := mtmEval ord prec [mx, my] [hx, hy] e
      cases hb : kiBounds? A.R with
      | none => rw [hb] at hc; simp at hc
      | some p =>
        rcases p with ⟨rLo, rHi⟩
        rw [hb] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have hcont := continuousOn_denote2 hef hdom
        refine ⟨hxle, hyle, hcont, ?_⟩
        have hA := ok_mtmEval ord prec [mx, my] [hx, hy] e
        have hxle' : (xl : ℝ) ≤ xh := by exact_mod_cast hxle
        have hyle' : (yl : ℝ) ≤ yh := by exact_mod_cast hyle
        have hrem : ∀ x ∈ Icc (xl : ℝ) xh, ∀ y ∈ Icc (yl : ℝ) yh,
            (rLo : ℝ) ≤ e.denote [x, y] - Poly.eval (shiftEnv [x, y] [mx, my]) A.P ∧
            e.denote [x, y] - Poly.eval (shiftEnv [x, y] [mx, my]) A.P ≤ rHi := by
          intro x hxI y hyI
          have hin : InShiftedBox [x, y] [mx, my] [hx, hy] := by
            intro i
            rcases i with _ | _ | i
            · simp only [List.getD_cons_zero, mx, hx]; push_cast
              rw [abs_le]; constructor <;> linarith [hxI.1, hxI.2]
            · simp only [List.getD_cons_succ, List.getD_cons_zero, my, hy]; push_cast
              rw [abs_le]; constructor <;> linarith [hyI.1, hyI.2]
            · simp
          exact kiBounds_sound hA.1 hb (hA.2 [x, y] hin)
        have hpc := continuous_poly_shift2 mx my A.P
        have hinner_le : ∀ x ∈ Icc (xl : ℝ) xh,
            (∫ y in (yl : ℝ)..yh, Poly.eval (shiftEnv [x, y] [mx, my]) A.P) +
              (rLo : ℝ) * ((yh : ℝ) - yl) ≤
            (∫ y in (yl : ℝ)..yh, e.denote [x, y]) ∧
            (∫ y in (yl : ℝ)..yh, e.denote [x, y]) ≤
            (∫ y in (yl : ℝ)..yh, Poly.eval (shiftEnv [x, y] [mx, my]) A.P) +
              (rHi : ℝ) * ((yh : ℝ) - yl) := by
          intro x hxI
          have hfx : IntervalIntegrable (fun y => e.denote [x, y]) volume (yl : ℝ) yh :=
            (hcont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
              ⟨hxI, hy⟩).intervalIntegrable_of_Icc hyle'
          have hpx : IntervalIntegrable (fun y => Poly.eval (shiftEnv [x, y] [mx, my]) A.P) volume
              (yl : ℝ) yh :=
            (hpc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          have hlo1 : (∫ y in (yl : ℝ)..yh, (Poly.eval (shiftEnv [x, y] [mx, my]) A.P + (rLo : ℝ))) ≤
              ∫ y in (yl : ℝ)..yh, e.denote [x, y] :=
            intervalIntegral.integral_mono_on hyle' (hpx.add intervalIntegrable_const) hfx
              fun y hy => by linarith [(hrem x hxI y hy).1]
          have hhi1 : (∫ y in (yl : ℝ)..yh, e.denote [x, y]) ≤
              ∫ y in (yl : ℝ)..yh, (Poly.eval (shiftEnv [x, y] [mx, my]) A.P + (rHi : ℝ)) :=
            intervalIntegral.integral_mono_on hyle' hfx (hpx.add intervalIntegrable_const)
              fun y hy => by linarith [(hrem x hxI y hy).2]
          rw [intervalIntegral.integral_add hpx intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul] at hlo1 hhi1
          exact ⟨by linarith, by linarith⟩
        have hcontU : ContinuousOn (Function.uncurry fun x y : ℝ => e.denote [x, y])
            (uIcc (xl : ℝ) xh ×ˢ uIcc (yl : ℝ) yh) := by
          rwa [uIcc_of_le hxle', uIcc_of_le hyle']
        have hfout : IntervalIntegrable (fun x => ∫ y in (yl : ℝ)..yh, e.denote [x, y]) volume
            (xl : ℝ) xh :=
          (RealFP.Quad2.continuousOn_inner hcontU).mono
            (by rw [uIcc_of_le hxle']) |>.intervalIntegrable_of_Icc hxle'
        have hpout : IntervalIntegrable (fun x => ∫ y in (yl : ℝ)..yh,
            Poly.eval (shiftEnv [x, y] [mx, my]) A.P) volume (xl : ℝ) xh :=
          (continuous_parametric_intervalIntegral_of_continuous' hpc _ _).intervalIntegrable _ _
        have hL : (∫ x in (xl : ℝ)..xh,
            ((∫ y in (yl : ℝ)..yh, Poly.eval (shiftEnv [x, y] [mx, my]) A.P) +
              (rLo : ℝ) * ((yh : ℝ) - yl))) ≤
            ∫ x in (xl : ℝ)..xh, ∫ y in (yl : ℝ)..yh, e.denote [x, y] :=
          intervalIntegral.integral_mono_on hxle' (hpout.add intervalIntegrable_const) hfout
            fun x hxI => (hinner_le x hxI).1
        have hU : (∫ x in (xl : ℝ)..xh, ∫ y in (yl : ℝ)..yh, e.denote [x, y]) ≤
            ∫ x in (xl : ℝ)..xh,
            ((∫ y in (yl : ℝ)..yh, Poly.eval (shiftEnv [x, y] [mx, my]) A.P) +
              (rHi : ℝ) * ((yh : ℝ) - yl)) :=
          intervalIntegral.integral_mono_on hxle' hfout (hpout.add intervalIntegrable_const)
            fun x hxI => (hinner_le x hxI).2
        rw [intervalIntegral.integral_add hpout intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, integral2_poly] at hL hU
        constructor <;> (push_cast; linarith)
    · simp at hc
  · simp at hc

theorem evalRectCert_sound {e : IExpr} :
    ∀ {xl xh yl yh lo hi : ℚ} {cert : RectCert},
      evalRectCert e xl xh yl yh cert = some (lo, hi) →
      xl ≤ xh ∧ yl ≤ yh ∧
      ContinuousOn (fun p : ℝ × ℝ => e.denote [p.1, p.2]) (Icc (xl : ℝ) xh ×ˢ Icc (yl : ℝ) yh) ∧
      (lo : ℝ) ≤ (∫ x in (xl : ℝ)..xh, ∫ y in (yl : ℝ)..yh, e.denote [x, y]) ∧
      (∫ x in (xl : ℝ)..xh, ∫ y in (yl : ℝ)..yh, e.denote [x, y]) ≤ hi
  | xl, xh, yl, yh, lo, hi, .leaf ord prec, hc => cell2D_sound hc
  | xl, xh, yl, yh, lo, hi, .splitX mid l r, hc => by
    unfold evalRectCert at hc
    split at hc
    · rename_i hmid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
      obtain ⟨hm1, hm2⟩ := hmid
      cases h1 : evalRectCert e xl mid yl yh l with
      | none => rw [h1] at hc; simp at hc
      | some p1 =>
        cases h2 : evalRectCert e mid xh yl yh r with
        | none => rw [h1, h2] at hc; simp at hc
        | some p2 =>
          rw [h1, h2] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          obtain ⟨hx1, hy1, hc1, hl1, hu1⟩ := evalRectCert_sound h1
          obtain ⟨hx2, -, hc2, hl2, hu2⟩ := evalRectCert_sound h2
          have hxle : xl ≤ xh := le_trans hm1 hm2
          have hm1' : (xl : ℝ) ≤ mid := by exact_mod_cast hm1
          have hm2' : (mid : ℝ) ≤ xh := by exact_mod_cast hm2
          have hyle' : (yl : ℝ) ≤ yh := by exact_mod_cast hy1
          have hcont : ContinuousOn (fun p : ℝ × ℝ => e.denote [p.1, p.2])
              (Icc (xl : ℝ) xh ×ˢ Icc (yl : ℝ) yh) := by
            have hunion : Icc (xl : ℝ) xh ×ˢ Icc (yl : ℝ) yh =
                (Icc (xl : ℝ) mid ×ˢ Icc (yl : ℝ) yh) ∪ (Icc (mid : ℝ) xh ×ˢ Icc (yl : ℝ) yh) := by
              rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc hm1' hm2']
            rw [hunion]
            exact hc1.union_of_isClosed hc2 (isClosed_Icc.prod isClosed_Icc)
              (isClosed_Icc.prod isClosed_Icc)
          have hcontU1 : ContinuousOn (Function.uncurry fun x y : ℝ => e.denote [x, y])
              (uIcc (xl : ℝ) mid ×ˢ uIcc (yl : ℝ) yh) := by
            rwa [uIcc_of_le hm1', uIcc_of_le hyle']
          have hcontU2 : ContinuousOn (Function.uncurry fun x y : ℝ => e.denote [x, y])
              (uIcc (mid : ℝ) xh ×ˢ uIcc (yl : ℝ) yh) := by
            rwa [uIcc_of_le hm2', uIcc_of_le hyle']
          have hi1 : IntervalIntegrable (fun x => ∫ y in (yl : ℝ)..yh, e.denote [x, y]) volume
              (xl : ℝ) mid :=
            (RealFP.Quad2.continuousOn_inner hcontU1).mono (by rw [uIcc_of_le hm1']) |>.intervalIntegrable_of_Icc hm1'
          have hi2 : IntervalIntegrable (fun x => ∫ y in (yl : ℝ)..yh, e.denote [x, y]) volume
              (mid : ℝ) xh :=
            (RealFP.Quad2.continuousOn_inner hcontU2).mono (by rw [uIcc_of_le hm2']) |>.intervalIntegrable_of_Icc hm2'
          have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
          refine ⟨hxle, hy1, hcont, ?_, ?_⟩ <;> (rw [hsplit]; push_cast; linarith)
    · simp at hc
  | xl, xh, yl, yh, lo, hi, .splitY mid l r, hc => by
    unfold evalRectCert at hc
    split at hc
    · rename_i hmid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
      obtain ⟨hm1, hm2⟩ := hmid
      cases h1 : evalRectCert e xl xh yl mid l with
      | none => rw [h1] at hc; simp at hc
      | some p1 =>
        cases h2 : evalRectCert e xl xh mid yh r with
        | none => rw [h1, h2] at hc; simp at hc
        | some p2 =>
          rw [h1, h2] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          obtain ⟨hx1, hy1, hc1, hl1, hu1⟩ := evalRectCert_sound h1
          obtain ⟨-, hy2, hc2, hl2, hu2⟩ := evalRectCert_sound h2
          have hyle : yl ≤ yh := le_trans hm1 hm2
          have hxle' : (xl : ℝ) ≤ xh := by exact_mod_cast hx1
          have hm1' : (yl : ℝ) ≤ mid := by exact_mod_cast hm1
          have hm2' : (mid : ℝ) ≤ yh := by exact_mod_cast hm2
          have hcont : ContinuousOn (fun p : ℝ × ℝ => e.denote [p.1, p.2])
              (Icc (xl : ℝ) xh ×ˢ Icc (yl : ℝ) yh) := by
            have hunion : Icc (xl : ℝ) xh ×ˢ Icc (yl : ℝ) yh =
                (Icc (xl : ℝ) xh ×ˢ Icc (yl : ℝ) mid) ∪ (Icc (xl : ℝ) xh ×ˢ Icc (mid : ℝ) yh) := by
              rw [← Set.prod_union, Set.Icc_union_Icc_eq_Icc hm1' hm2']
            rw [hunion]
            exact hc1.union_of_isClosed hc2 (isClosed_Icc.prod isClosed_Icc)
              (isClosed_Icc.prod isClosed_Icc)
          have hinner : ∀ x ∈ uIcc (xl : ℝ) xh,
              (∫ y in (yl : ℝ)..yh, e.denote [x, y]) =
                (∫ y in (yl : ℝ)..mid, e.denote [x, y]) +
                (∫ y in (mid : ℝ)..yh, e.denote [x, y]) := by
            intro x hxI
            rw [uIcc_of_le hxle'] at hxI
            have hi1 : IntervalIntegrable (fun y => e.denote [x, y]) volume (yl : ℝ) mid :=
              (hc1.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
                ⟨hxI, hy⟩).intervalIntegrable_of_Icc hm1'
            have hi2 : IntervalIntegrable (fun y => e.denote [x, y]) volume (mid : ℝ) yh :=
              (hc2.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
                ⟨hxI, hy⟩).intervalIntegrable_of_Icc hm2'
            exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
          have hcontU1 : ContinuousOn (Function.uncurry fun x y : ℝ => e.denote [x, y])
              (uIcc (xl : ℝ) xh ×ˢ uIcc (yl : ℝ) mid) := by
            rwa [uIcc_of_le hxle', uIcc_of_le hm1']
          have hcontU2 : ContinuousOn (Function.uncurry fun x y : ℝ => e.denote [x, y])
              (uIcc (xl : ℝ) xh ×ˢ uIcc (mid : ℝ) yh) := by
            rwa [uIcc_of_le hxle', uIcc_of_le hm2']
          have ho1 : IntervalIntegrable (fun x => ∫ y in (yl : ℝ)..mid, e.denote [x, y]) volume
              (xl : ℝ) xh :=
            (RealFP.Quad2.continuousOn_inner hcontU1).mono (by rw [uIcc_of_le hxle']) |>.intervalIntegrable_of_Icc hxle'
          have ho2 : IntervalIntegrable (fun x => ∫ y in (mid : ℝ)..yh, e.denote [x, y]) volume
              (xl : ℝ) xh :=
            (RealFP.Quad2.continuousOn_inner hcontU2).mono (by rw [uIcc_of_le hxle']) |>.intervalIntegrable_of_Icc hxle'
          have hsplit : (∫ x in (xl : ℝ)..xh, ∫ y in (yl : ℝ)..yh, e.denote [x, y]) =
              (∫ x in (xl : ℝ)..xh, ∫ y in (yl : ℝ)..mid, e.denote [x, y]) +
              (∫ x in (xl : ℝ)..xh, ∫ y in (mid : ℝ)..yh, e.denote [x, y]) := by
            rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_add ho1 ho2]
          refine ⟨hx1, hyle, hcont, ?_, ?_⟩ <;> (rw [hsplit]; push_cast; linarith)
    · simp at hc

/-- **Kernel-checked 2D iterated integral bounds** from a `RectCert` certificate. -/
theorem integral2_bounds_of_checkRectCert (e : IExpr) (qa qb qc qd ql qh : ℚ) (cert : RectCert)
    (h : checkRectCert e qa qb qc qd ql qh cert = true) :
    (ql : ℝ) ≤ (∫ x in (qa : ℝ)..qb, ∫ y in (qc : ℝ)..qd, e.denote [x, y]) ∧
      (∫ x in (qa : ℝ)..qb, ∫ y in (qc : ℝ)..qd, e.denote [x, y]) ≤ qh := by
  unfold checkRectCert at h
  cases he : evalRectCert e qa qb qc qd cert with
  | none => rw [he] at h; simp at h
  | some p =>
    rcases p with ⟨lo, hi⟩
    rw [he] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, -, -, hlo, hhi⟩ := evalRectCert_sound he
    exact ⟨le_trans (by exact_mod_cast h.1) hlo, le_trans hhi (by exact_mod_cast h.2)⟩

/-- **Kernel-checked 2D product-rectangle Bochner integral bounds** (via Fubini). -/
theorem setIntegral_rect_bounds_of_checkRectCert (e : IExpr) (qa qb qc qd ql qh : ℚ)
    (cert : RectCert) (h : checkRectCert e qa qb qc qd ql qh cert = true) :
    (ql : ℝ) ≤ (∫ p in Icc (qa : ℝ) qb ×ˢ Icc (qc : ℝ) qd, e.denote [p.1, p.2]) ∧
      (∫ p in Icc (qa : ℝ) qb ×ˢ Icc (qc : ℝ) qd, e.denote [p.1, p.2]) ≤ qh := by
  unfold checkRectCert at h
  cases he : evalRectCert e qa qb qc qd cert with
  | none => rw [he] at h; simp at h
  | some p =>
    rcases p with ⟨lo, hi⟩
    rw [he] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hxle, hyle, hcont, hlo, hhi⟩ := evalRectCert_sound he
    have hfub := RealFP.Quad2.setIntegral_rect_eq (f := fun x y => e.denote [x, y])
      (by exact_mod_cast hxle) (by exact_mod_cast hyle) hcont
    rw [hfub]
    exact ⟨le_trans (by exact_mod_cast h.1) hlo, le_trans hhi (by exact_mod_cast h.2)⟩

end Soundness

end RealFP.Integral2D
