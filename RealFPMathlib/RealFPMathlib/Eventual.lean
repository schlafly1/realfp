/-
Soundness for the `eventually_bound` tactic (`docs/EVENTUAL_BOUNDS.md`).

* `halfK X` — the half-line `[X, +∞]` as a kernel interval (lower end `X` rounded down, upper end
  `+∞`); `lowK X` — the half-line `[-∞, X]`.
* `tail_le` … `tail_gt` — a derivative certificate (`DCert`, the same checker `checkD` as the
  `interval` tactic) accepted on the one-variable box `[X, +∞]` proves `e x ≤ c` (`<`, `≥`, `>`)
  for **every** real `x ≥ X`; `low_le` … for every `x ≤ X`.
* `tail_le_nat` … — the same for natural numbers `n ≥ N` (`e` evaluated at `(n : ℝ)`).
* `step_antitone` / `step_monotone` — a sequence whose one-step change has a sign from `N` on is
  bounded by its value at `N` (used for sums `∑ i ∈ range n` and factorial / geometric ratios).
* `eventually_of_tail` … — the `Filter.atTop` corollaries.

The half-line is an ordinary box for the checker: `checkD_sound` is proved for every well-formed
box, and the interval operations are proved for infinite endpoints (`Unbounded.lean`). A monotone
step towards `+∞` is refused by `checkD` itself (`finK` on the endpoint), so the certificates the
tactic finds evaluate the tail directly, bisect it into bounded pieces and one half-line, or use
monotonicity towards the finite end. Nothing new is assumed.
-/
import RealFPMathlib.IntervalDeriv
import RealFPMathlib.Registry
import RealFPMathlib.Touch

open Interval64 Interval64.KF
open Interval64Proofs.FloatBits

noncomputable section

namespace RealFP.Eventual
set_option linter.concreteInstances false  -- the `[ExtTbl]` binders are deliberate (statements stay general)

set_option linter.concreteInstances false

/-- The half-line `[X, +∞]`. -/
def halfK (X : ℚ) : KI := ⟨(KI.ofRat X).lo, KI.whole.hi⟩
/-- The half-line `[-∞, X]`. -/
def lowK (X : ℚ) : KI := ⟨KI.whole.lo, (KI.ofRat X).hi⟩

theorem halfK_wf (X : ℚ) : WF (halfK X) := ⟨(ofRat_toI X).2.1, wf_whole.2⟩
theorem lowK_wf (X : ℚ) : WF (lowK X) := ⟨wf_whole.1, (ofRat_toI X).2.2⟩

theorem mem_halfK {X : ℚ} {x : ℝ} (hx : (X : ℝ) ≤ x) : x ∈ (toI (halfK X)).toSet := by
  obtain ⟨h1, h2⟩ := toE_ofRatDown_le X
  obtain ⟨h3, h4⟩ := whole_hi_toE x
  exact mem_toSet_of_toE h2 h3 (le_trans h1 (EReal.coe_le_coe_iff.2 hx)) h4

theorem mem_lowK {X : ℚ} {x : ℝ} (hx : x ≤ (X : ℝ)) : x ∈ (toI (lowK X)).toSet := by
  obtain ⟨h1, h2⟩ := le_toE_ofRatUp X
  obtain ⟨h3, h4⟩ := whole_lo_toE x
  exact mem_toSet_of_toE h3 h2 h4 (le_trans (EReal.coe_le_coe_iff.2 hx) h1)

theorem one_wf {X : KI} (h : WF X) : ∀ Y ∈ [X], WF Y := by
  intro Y hY; rw [List.mem_singleton] at hY; exact hY ▸ h

theorem P_le (c : ℚ) : ∀ y z : ℝ, (if true then z ≤ y else y ≤ z) → y ≤ (c : ℝ) → z ≤ (c : ℝ) := by
  intro y z h hy; simp only [↓reduceIte] at h; linarith
theorem P_lt (c : ℚ) : ∀ y z : ℝ, (if true then z ≤ y else y ≤ z) → y < (c : ℝ) → z < (c : ℝ) := by
  intro y z h hy; simp only [↓reduceIte] at h; linarith
theorem P_ge (c : ℚ) : ∀ y z : ℝ, (if false then z ≤ y else y ≤ z) → (c : ℝ) ≤ y → (c : ℝ) ≤ z := by
  intro y z h hy; simp only [Bool.false_eq_true, ↓reduceIte] at h; linarith
theorem P_gt (c : ℚ) : ∀ y z : ℝ, (if false then z ≤ y else y ≤ z) → (c : ℝ) < y → (c : ℝ) < z := by
  intro y z h hy; simp only [Bool.false_eq_true, ↓reduceIte] at h; linarith

variable [ExtTbl] [ExtSem]

/-- Generic form: an accepted certificate on a one-variable box `B` proves `P (e x)` for every
`x ∈ B`. -/
theorem one_box (cert : DCert) (e : IExpr) (g : KI → Bool) (upper : Bool) (P : ℝ → Prop)
    (hg : ∀ F, WF F → g F = true → ∀ y ∈ (toI F).toSet, P y)
    (hP : ∀ y z, (if upper then z ≤ y else y ≤ z) → P y → P z) (B : KI) (hB : WF B)
    (h : checkD e g upper cert [B] = true) (x : ℝ) (hx : x ∈ (toI B).toSet) :
    P (e.denote [x]) :=
  checkD_sound cert e g upper P hg hP [B] [x] (one_wf hB) (List.Forall₂.cons hx List.Forall₂.nil) h

/-! ### Real tails `x ≥ X` -/

theorem tail_le (e : IExpr) (X c : ℚ) (cert : DCert)
    (h : checkD e (gLe (KI.ofRat c).lo) true cert [halfK X] = true) :
    ∀ x : ℝ, (X : ℝ) ≤ x → e.denote [x] ≤ (c : ℝ) := fun x hx =>
  one_box cert e _ true _ (gLe_sound c) (P_le c) _ (halfK_wf X) h x (mem_halfK hx)
theorem tail_lt (e : IExpr) (X c : ℚ) (cert : DCert)
    (h : checkD e (gLt (KI.ofRat c).lo) true cert [halfK X] = true) :
    ∀ x : ℝ, (X : ℝ) ≤ x → e.denote [x] < (c : ℝ) := fun x hx =>
  one_box cert e _ true _ (gLt_sound c) (P_lt c) _ (halfK_wf X) h x (mem_halfK hx)
theorem tail_ge (e : IExpr) (X c : ℚ) (cert : DCert)
    (h : checkD e (gGe (KI.ofRat c).hi) false cert [halfK X] = true) :
    ∀ x : ℝ, (X : ℝ) ≤ x → (c : ℝ) ≤ e.denote [x] := fun x hx =>
  one_box cert e _ false _ (gGe_sound c) (P_ge c) _ (halfK_wf X) h x (mem_halfK hx)
theorem tail_gt (e : IExpr) (X c : ℚ) (cert : DCert)
    (h : checkD e (gGt (KI.ofRat c).hi) false cert [halfK X] = true) :
    ∀ x : ℝ, (X : ℝ) ≤ x → (c : ℝ) < e.denote [x] := fun x hx =>
  one_box cert e _ false _ (gGt_sound c) (P_gt c) _ (halfK_wf X) h x (mem_halfK hx)

/-! ### Real tails `x ≤ X` -/

theorem low_le (e : IExpr) (X c : ℚ) (cert : DCert)
    (h : checkD e (gLe (KI.ofRat c).lo) true cert [lowK X] = true) :
    ∀ x : ℝ, x ≤ (X : ℝ) → e.denote [x] ≤ (c : ℝ) := fun x hx =>
  one_box cert e _ true _ (gLe_sound c) (P_le c) _ (lowK_wf X) h x (mem_lowK hx)
theorem low_lt (e : IExpr) (X c : ℚ) (cert : DCert)
    (h : checkD e (gLt (KI.ofRat c).lo) true cert [lowK X] = true) :
    ∀ x : ℝ, x ≤ (X : ℝ) → e.denote [x] < (c : ℝ) := fun x hx =>
  one_box cert e _ true _ (gLt_sound c) (P_lt c) _ (lowK_wf X) h x (mem_lowK hx)
theorem low_ge (e : IExpr) (X c : ℚ) (cert : DCert)
    (h : checkD e (gGe (KI.ofRat c).hi) false cert [lowK X] = true) :
    ∀ x : ℝ, x ≤ (X : ℝ) → (c : ℝ) ≤ e.denote [x] := fun x hx =>
  one_box cert e _ false _ (gGe_sound c) (P_ge c) _ (lowK_wf X) h x (mem_lowK hx)
theorem low_gt (e : IExpr) (X c : ℚ) (cert : DCert)
    (h : checkD e (gGt (KI.ofRat c).hi) false cert [lowK X] = true) :
    ∀ x : ℝ, x ≤ (X : ℝ) → (c : ℝ) < e.denote [x] := fun x hx =>
  one_box cert e _ false _ (gGt_sound c) (P_gt c) _ (lowK_wf X) h x (mem_lowK hx)

/-! ### Natural-number tails `n ≥ N` -/

theorem tail_le_nat (e : IExpr) (N : ℕ) (c : ℚ) (cert : DCert)
    (h : checkD e (gLe (KI.ofRat c).lo) true cert [halfK (N : ℚ)] = true) :
    ∀ n : ℕ, N ≤ n → e.denote [(n : ℝ)] ≤ (c : ℝ) := fun n hn =>
  tail_le e N c cert h n (by push_cast; exact_mod_cast hn)
theorem tail_lt_nat (e : IExpr) (N : ℕ) (c : ℚ) (cert : DCert)
    (h : checkD e (gLt (KI.ofRat c).lo) true cert [halfK (N : ℚ)] = true) :
    ∀ n : ℕ, N ≤ n → e.denote [(n : ℝ)] < (c : ℝ) := fun n hn =>
  tail_lt e N c cert h n (by push_cast; exact_mod_cast hn)
theorem tail_ge_nat (e : IExpr) (N : ℕ) (c : ℚ) (cert : DCert)
    (h : checkD e (gGe (KI.ofRat c).hi) false cert [halfK (N : ℚ)] = true) :
    ∀ n : ℕ, N ≤ n → (c : ℝ) ≤ e.denote [(n : ℝ)] := fun n hn =>
  tail_ge e N c cert h n (by push_cast; exact_mod_cast hn)
theorem tail_gt_nat (e : IExpr) (N : ℕ) (c : ℚ) (cert : DCert)
    (h : checkD e (gGt (KI.ofRat c).hi) false cert [halfK (N : ℚ)] = true) :
    ∀ n : ℕ, N ≤ n → (c : ℝ) < e.denote [(n : ℝ)] := fun n hn =>
  tail_gt e N c cert h n (by push_cast; exact_mod_cast hn)

/-! ### Monotone tails: `e x ≤ e X` (or `≥`) for every `x ≥ X`

The derivative sign on the whole half-line is proved by a certificate for `∂e` (any `DCert`);
the bound at the end point `X` is then a closed goal (checked exactly in `ℚ` when possible),
so bounds that are attained exactly at `X` work. -/

theorem mono_aux (e : IExpr) (X : ℚ) (inc : Bool) (hdom : domOK [halfK X] e = true)
    (hsign : ∀ t : ℝ, (X : ℝ) ≤ t → if inc then 0 ≤ (e.deriv 0).denote [t]
      else (e.deriv 0).denote [t] ≤ 0)
    (x : ℝ) (hx : (X : ℝ) ≤ x) :
    if inc then e.denote [(X : ℝ)] ≤ e.denote [x] else e.denote [x] ≤ e.denote [(X : ℝ)] := by
  have hw := one_wf (halfK_wf X)
  have hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) [x] [halfK X] :=
    List.Forall₂.cons (mem_halfK hx) List.Forall₂.nil
  obtain ⟨d, hd, hmv⟩ := mvt_uIcc (S := fun d => if inc then 0 ≤ d else d ≤ 0)
    (φ := fun s => e.denote ([x].set 0 s)) (a := (X : ℝ)) (b := x) (fun t ht => by
      have htX : (X : ℝ) ≤ t := by
        rw [Set.uIcc_of_le hx] at ht; exact ht.1
      have hm : t ∈ (toI ([halfK X].getD 0 zeroK)).toSet := mem_halfK htX
      have := hasDerivAt_box hw hxs (i := 0) (by simp) hdom hm
      refine ⟨_, ?_, this⟩
      simpa using hsign t htX)
  simp only [List.set_cons_zero] at hmv
  cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> nlinarith

/-- Decreasing on `[X, ∞)`: `∂e ≤ 0` there (certificate `dc`), so `e x ≤ e X`. -/
theorem tail_antitone (e : IExpr) (X : ℚ) (dc : DCert) (hdom : domOK [halfK X] e = true)
    (h : checkD (e.deriv 0) (gLe zeroLo) true dc [halfK X] = true) :
    ∀ x : ℝ, (X : ℝ) ≤ x → e.denote [x] ≤ e.denote [(X : ℝ)] := fun x hx => by
  have := mono_aux e X false hdom (fun t ht => by
    simpa using tail_le (e.deriv 0) X 0 dc h t ht) x hx
  simpa using this

/-- Increasing on `[X, ∞)`: `∂e ≥ 0` there (certificate `dc`), so `e X ≤ e x`. -/
theorem tail_monotone (e : IExpr) (X : ℚ) (dc : DCert) (hdom : domOK [halfK X] e = true)
    (h : checkD (e.deriv 0) (gGe zeroHi) false dc [halfK X] = true) :
    ∀ x : ℝ, (X : ℝ) ≤ x → e.denote [(X : ℝ)] ≤ e.denote [x] := fun x hx => by
  have := mono_aux e X true hdom (fun t ht => by
    simpa using tail_ge (e.deriv 0) X 0 dc h t ht) x hx
  simpa using this

omit [ExtTbl] [ExtSem] in
/-- Closing step for a monotone tail: the end-point bound and the monotonicity give the bound. -/
theorem le_of_mono {f : ℝ → ℝ} {X c : ℝ} (hm : ∀ x, X ≤ x → f x ≤ f X) (h0 : f X ≤ c) :
    ∀ x, X ≤ x → f x ≤ c := fun x hx => le_trans (hm x hx) h0
omit [ExtTbl] [ExtSem] in
theorem lt_of_mono {f : ℝ → ℝ} {X c : ℝ} (hm : ∀ x, X ≤ x → f x ≤ f X) (h0 : f X < c) :
    ∀ x, X ≤ x → f x < c := fun x hx => lt_of_le_of_lt (hm x hx) h0
omit [ExtTbl] [ExtSem] in
theorem ge_of_mono {f : ℝ → ℝ} {X c : ℝ} (hm : ∀ x, X ≤ x → f X ≤ f x) (h0 : c ≤ f X) :
    ∀ x, X ≤ x → c ≤ f x := fun x hx => le_trans h0 (hm x hx)
omit [ExtTbl] [ExtSem] in
theorem gt_of_mono {f : ℝ → ℝ} {X c : ℝ} (hm : ∀ x, X ≤ x → f X ≤ f x) (h0 : c < f X) :
    ∀ x, X ≤ x → c < f x := fun x hx => lt_of_lt_of_le h0 (hm x hx)

/-! ### Values at a rational point -/

/-- `e (p) ≤ c` for a rational point `p`: exactly in `ℚ` when `evalQ` applies, else by interval
evaluation on the point enclosure. -/
def ptLe (e : IExpr) (p c : ℚ) : Bool :=
  match evalQ [p] e with
  | some v => decide (v ≤ c)
  | none => gLe (KI.ofRat c).lo (evalK [KI.ofRat p] e)
def ptLt (e : IExpr) (p c : ℚ) : Bool :=
  match evalQ [p] e with
  | some v => decide (v < c)
  | none => gLt (KI.ofRat c).lo (evalK [KI.ofRat p] e)
def ptGe (e : IExpr) (p c : ℚ) : Bool :=
  match evalQ [p] e with
  | some v => decide (c ≤ v)
  | none => gGe (KI.ofRat c).hi (evalK [KI.ofRat p] e)
def ptGt (e : IExpr) (p c : ℚ) : Bool :=
  match evalQ [p] e with
  | some v => decide (c < v)
  | none => gGt (KI.ofRat c).hi (evalK [KI.ofRat p] e)

theorem pt_aux (e : IExpr) (p : ℚ) (P : ℝ → Prop) (g : KI → Bool)
    (hg : ∀ F, WF F → g F = true → ∀ y ∈ (toI F).toSet, P y)
    (hq : ∀ v : ℚ, evalQ [p] e = some v → P (v : ℝ))
    (h : (match evalQ [p] e with | some _ => true | none => g (evalK [KI.ofRat p] e)) = true
      ∨ ∃ v, evalQ [p] e = some v ∧ P (v : ℝ)) :
    P (e.denote [(p : ℝ)]) := by
  have hpt : ptR [p] = [(p : ℝ)] := rfl
  cases hv : evalQ [p] e with
  | some v =>
    have := evalQ_sound [p] e v hv
    rw [hpt] at this; rw [this]; exact hq v hv
  | none =>
    rcases h with h | ⟨v, hv', _⟩
    · rw [hv] at h
      have hw : ∀ Y ∈ [KI.ofRat p], WF Y := one_wf (ofRat_toI p).2
      have hx : List.Forall₂ (fun x X => x ∈ (toI X).toSet) [(p : ℝ)] [KI.ofRat p] := by
        refine List.Forall₂.cons ?_ List.Forall₂.nil
        rw [(ofRat_toI p).1]; exact mem_toSet_ofRat p
      have m := memK hw hx e
      exact hg _ m.2 h _ m.1
    · rw [hv] at hv'; cases hv'

theorem pt_le (e : IExpr) (p c : ℚ) (h : ptLe e p c = true) : e.denote [(p : ℝ)] ≤ (c : ℝ) := by
  unfold ptLe at h
  refine pt_aux e p _ _ (gLe_sound c) (fun v hv => ?_) (Or.inl ?_)
  · rw [hv] at h; exact_mod_cast of_decide_eq_true h
  · cases hv : evalQ [p] e <;> simp_all
theorem pt_lt (e : IExpr) (p c : ℚ) (h : ptLt e p c = true) : e.denote [(p : ℝ)] < (c : ℝ) := by
  unfold ptLt at h
  refine pt_aux e p _ _ (gLt_sound c) (fun v hv => ?_) (Or.inl ?_)
  · rw [hv] at h; exact_mod_cast of_decide_eq_true h
  · cases hv : evalQ [p] e <;> simp_all
theorem pt_ge (e : IExpr) (p c : ℚ) (h : ptGe e p c = true) : (c : ℝ) ≤ e.denote [(p : ℝ)] := by
  unfold ptGe at h
  refine pt_aux e p _ _ (gGe_sound c) (fun v hv => ?_) (Or.inl ?_)
  · rw [hv] at h; exact_mod_cast of_decide_eq_true h
  · cases hv : evalQ [p] e <;> simp_all
theorem pt_gt (e : IExpr) (p c : ℚ) (h : ptGt e p c = true) : (c : ℝ) < e.denote [(p : ℝ)] := by
  unfold ptGt at h
  refine pt_aux e p _ _ (gGt_sound c) (fun v hv => ?_) (Or.inl ?_)
  · rw [hv] at h; exact_mod_cast of_decide_eq_true h
  · cases hv : evalQ [p] e <;> simp_all

end RealFP.Eventual
/-! ### Sequences: one-step criteria and `Filter.atTop` corollaries (no interval arithmetic) -/

namespace RealFP.Eventual
set_option linter.concreteInstances false  -- the `[ExtTbl]` binders are deliberate (statements stay general)

/-- If `a (n+1) ≤ a n` from `N` on, then `a n ≤ a N` for `n ≥ N`. -/
theorem step_antitone {a : ℕ → ℝ} {N : ℕ} (h : ∀ n, N ≤ n → a (n + 1) ≤ a n) :
    ∀ n, N ≤ n → a n ≤ a N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact le_trans (h k hk) ih

/-- If `a n ≤ a (n+1)` from `N` on, then `a N ≤ a n` for `n ≥ N`. -/
theorem step_monotone {a : ℕ → ℝ} {N : ℕ} (h : ∀ n, N ≤ n → a n ≤ a (n + 1)) :
    ∀ n, N ≤ n → a N ≤ a n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact le_trans ih (h k hk)

/-- Increment form: `a (n+1) - a n ≤ 0` from `N` on and `a N ≤ c` give `a n ≤ c`. -/
theorem le_of_incr {a : ℕ → ℝ} {N : ℕ} {c : ℝ} (h : ∀ n, N ≤ n → a (n + 1) - a n ≤ 0)
    (h0 : a N ≤ c) : ∀ n, N ≤ n → a n ≤ c := fun n hn =>
  le_trans (step_antitone (fun k hk => sub_nonpos.1 (h k hk)) n hn) h0
theorem lt_of_incr {a : ℕ → ℝ} {N : ℕ} {c : ℝ} (h : ∀ n, N ≤ n → a (n + 1) - a n ≤ 0)
    (h0 : a N < c) : ∀ n, N ≤ n → a n < c := fun n hn =>
  lt_of_le_of_lt (step_antitone (fun k hk => sub_nonpos.1 (h k hk)) n hn) h0
theorem ge_of_incr {a : ℕ → ℝ} {N : ℕ} {c : ℝ} (h : ∀ n, N ≤ n → 0 ≤ a (n + 1) - a n)
    (h0 : c ≤ a N) : ∀ n, N ≤ n → c ≤ a n := fun n hn =>
  le_trans h0 (step_monotone (fun k hk => sub_nonneg.1 (h k hk)) n hn)
theorem gt_of_incr {a : ℕ → ℝ} {N : ℕ} {c : ℝ} (h : ∀ n, N ≤ n → 0 ≤ a (n + 1) - a n)
    (h0 : c < a N) : ∀ n, N ≤ n → c < a n := fun n hn =>
  lt_of_lt_of_le h0 (step_monotone (fun k hk => sub_nonneg.1 (h k hk)) n hn)

/-- Ratio form: `a (n+1) = a n * r n` with `0 ≤ a n` and `r n ≤ 1` from `N` on is a decreasing
step. -/
theorem step_of_ratio_le {a r : ℕ → ℝ} {N : ℕ} (hq : ∀ n, N ≤ n → a (n + 1) = a n * r n)
    (hpos : ∀ n, N ≤ n → 0 ≤ a n) (hr : ∀ n, N ≤ n → r n ≤ 1) :
    ∀ n, N ≤ n → a (n + 1) - a n ≤ 0 := fun n hn => by
  rw [hq n hn, sub_nonpos]; exact mul_le_of_le_one_right (hpos n hn) (hr n hn)
/-- Ratio form: `a (n+1) = a n * r n` with `0 ≤ a n` and `1 ≤ r n` is an increasing step. -/
theorem step_of_ratio_ge {a r : ℕ → ℝ} {N : ℕ} (hq : ∀ n, N ≤ n → a (n + 1) = a n * r n)
    (hpos : ∀ n, N ≤ n → 0 ≤ a n) (hr : ∀ n, N ≤ n → 1 ≤ r n) :
    ∀ n, N ≤ n → 0 ≤ a (n + 1) - a n := fun n hn => by
  rw [hq n hn, sub_nonneg]; exact le_mul_of_one_le_right (hpos n hn) (hr n hn)

/-- `∀ n ≥ N, P n` gives `∀ᶠ n in atTop, P n`. -/
theorem eventually_of_tail_nat {P : ℕ → Prop} {N : ℕ} (h : ∀ n, N ≤ n → P n) :
    ∀ᶠ n in Filter.atTop, P n := Filter.eventually_atTop.2 ⟨N, h⟩
theorem eventually_of_tail_real {P : ℝ → Prop} {X : ℝ} (h : ∀ x, X ≤ x → P x) :
    ∀ᶠ x in Filter.atTop, P x := Filter.eventually_atTop.2 ⟨X, h⟩

end RealFP.Eventual

/-! ### Glue lemmas for the tactic (variable changes, logarithms, cut-offs) -/

namespace RealFP.Eventual
set_option linter.concreteInstances false  -- the `[ExtTbl]` binders are deliberate (statements stay general)

theorem nat_of_real {P : ℝ → Prop} {N : ℕ} (h : ∀ x : ℝ, ((N : ℚ) : ℝ) ≤ x → P x) :
    ∀ n : ℕ, N ≤ n → P (n : ℝ) := fun n hn => h n (by push_cast; exact_mod_cast hn)

theorem real_of_rat {P : ℝ → Prop} {X : ℝ} (q : ℚ) (hq : X = (q : ℝ))
    (h : ∀ x : ℝ, (q : ℝ) ≤ x → P x) : ∀ x : ℝ, X ≤ x → P x := fun x hx => h x (hq ▸ hx)

theorem tail_and {P Q : ℝ → Prop} {X : ℝ} (h1 : ∀ x, X ≤ x → P x) (h2 : ∀ x, X ≤ x → Q x) :
    ∀ x, X ≤ x → P x ∧ Q x := fun x hx => ⟨h1 x hx, h2 x hx⟩
theorem nat_and {P Q : ℕ → Prop} {N : ℕ} (h1 : ∀ n, N ≤ n → P n) (h2 : ∀ n, N ≤ n → Q n) :
    ∀ n, N ≤ n → P n ∧ Q n := fun n hn => ⟨h1 n hn, h2 n hn⟩

/-- Cut-off split: a tail from `M` and the finitely many `n ∈ [N, M)`. -/
theorem nat_split {P : ℕ → Prop} {N : ℕ} (M : ℕ) (h : ∀ n, M ≤ n → P n)
    (hp : ∀ n, N ≤ n → n < M → P n) : ∀ n, N ≤ n → P n := fun n hn =>
  if hm : M ≤ n then h n hm else hp n hn (Nat.lt_of_not_le hm)

/-- Change of variable `x = exp u` (`U` a lower bound for `log X`). -/
theorem of_exp_subst {P : ℝ → Prop} {X : ℝ} (U : ℝ) (hU : Real.exp U ≤ X)
    (h : ∀ u : ℝ, U ≤ u → P (Real.exp u)) : ∀ x, X ≤ x → P x := fun x hx => by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos U) (hU.trans hx)
  have := h (Real.log x) (by rw [Real.le_log_iff_exp_le hx0]; linarith)
  rwa [Real.exp_log hx0] at this

/-- Change of variable `x = 1 / t`: the tail `[X, ∞)` becomes `(0, 1/X]`. -/
theorem of_inv_subst {P : ℝ → Prop} {X : ℝ} (hX : 0 < X)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ X⁻¹ → 0 < t → P (1 / t)) : ∀ x, X ≤ x → P x := fun x hx => by
  have hx0 : 0 < x := lt_of_lt_of_le hX hx
  have := h x⁻¹ (inv_nonneg.2 hx0.le) (inv_anti₀ hX hx) (inv_pos.2 hx0)
  rwa [one_div, inv_inv] at this

/-- Compare logarithms of positive sides. -/
theorem tail_log_le {f g : ℝ → ℝ} {X : ℝ} (hf : ∀ x, X ≤ x → 0 < f x) (hg : ∀ x, X ≤ x → 0 < g x)
    (h : ∀ x, X ≤ x → Real.log (f x) ≤ Real.log (g x)) : ∀ x, X ≤ x → f x ≤ g x := fun x hx =>
  (Real.log_le_log_iff (hf x hx) (hg x hx)).1 (h x hx)
theorem tail_log_lt {f g : ℝ → ℝ} {X : ℝ} (hf : ∀ x, X ≤ x → 0 < f x) (hg : ∀ x, X ≤ x → 0 < g x)
    (h : ∀ x, X ≤ x → Real.log (f x) < Real.log (g x)) : ∀ x, X ≤ x → f x < g x := fun x hx =>
  (Real.log_lt_log_iff (hf x hx) (hg x hx)).1 (h x hx)

theorem pow_eq_exp_log {a : ℝ} (ha : 0 < a) (n : ℕ) : a ^ n = Real.exp (n * Real.log a) := by
  rw [← Real.exp_log ha, ← Real.exp_natCast_mul, Real.log_exp]

theorem sqrt_exp' (u : ℝ) : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf
theorem exp_pow' (u : ℝ) (n : ℕ) : Real.exp u ^ n = Real.exp (n * u) := (Real.exp_natCast_mul n u).symm
theorem inv_exp' (u : ℝ) : (Real.exp u)⁻¹ = Real.exp (-u) := (Real.exp_neg u).symm
theorem one_div_exp' (u : ℝ) : 1 / Real.exp u = Real.exp (-u) := by rw [one_div, inv_exp']

/-- Point evaluation at a natural number. -/
theorem pt_le_nat [ExtTbl] [ExtSem] (e : IExpr) (k : ℕ) (c : ℚ) (h : ptLe e (k : ℚ) c = true) :
    e.denote [(k : ℝ)] ≤ (c : ℝ) := by simpa using pt_le e k c h
theorem pt_lt_nat [ExtTbl] [ExtSem] (e : IExpr) (k : ℕ) (c : ℚ) (h : ptLt e (k : ℚ) c = true) :
    e.denote [(k : ℝ)] < (c : ℝ) := by simpa using pt_lt e k c h
theorem pt_ge_nat [ExtTbl] [ExtSem] (e : IExpr) (k : ℕ) (c : ℚ) (h : ptGe e (k : ℚ) c = true) :
    (c : ℝ) ≤ e.denote [(k : ℝ)] := by simpa using pt_ge e k c h
theorem pt_gt_nat [ExtTbl] [ExtSem] (e : IExpr) (k : ℕ) (c : ℚ) (h : ptGt e (k : ℚ) c = true) :
    (c : ℝ) < e.denote [(k : ℝ)] := by simpa using pt_gt e k c h

/-! ### Step method (sums, products, factorials): induction from `N` -/

/-- Increments: `f N ≤ g N` and `f (n+1) - f n ≤ g (n+1) - g n` from `N` on. -/
theorem le_of_step_incr {f g : ℕ → ℝ} {N : ℕ} (h0 : f N ≤ g N)
    (h : ∀ n, N ≤ n → f (n + 1) - f n ≤ g (n + 1) - g n) : ∀ n, N ≤ n → f n ≤ g n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ k hk ih => have := h k hk; linarith
theorem lt_of_step_incr {f g : ℕ → ℝ} {N : ℕ} (h0 : f N < g N)
    (h : ∀ n, N ≤ n → f (n + 1) - f n ≤ g (n + 1) - g n) : ∀ n, N ≤ n → f n < g n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ k hk ih => have := h k hk; linarith

/-- Ratios: positive `f, g`, `f N ≤ g N` and `f (n+1) / f n ≤ g (n+1) / g n` from `N` on. -/
theorem le_of_step_ratio {f g : ℕ → ℝ} {N : ℕ} (h0 : f N ≤ g N) (hf : ∀ n, N ≤ n → 0 < f n)
    (hg : ∀ n, N ≤ n → 0 < g n) (h : ∀ n, N ≤ n → f (n + 1) / f n ≤ g (n + 1) / g n) :
    ∀ n, N ≤ n → f n ≤ g n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    have hfk := hf k hk
    have hgk := hg k hk
    have e1 : f (k + 1) = f k * (f (k + 1) / f k) := by field_simp
    have e2 : g (k + 1) = g k * (g (k + 1) / g k) := by field_simp
    rw [e1, e2]
    exact mul_le_mul ih (h k hk) (div_pos (hf (k + 1) (by omega)) hfk).le hgk.le
theorem lt_of_step_ratio {f g : ℕ → ℝ} {N : ℕ} (h0 : f N < g N) (hf : ∀ n, N ≤ n → 0 < f n)
    (hg : ∀ n, N ≤ n → 0 < g n) (h : ∀ n, N ≤ n → f (n + 1) / f n ≤ g (n + 1) / g n) :
    ∀ n, N ≤ n → f n < g n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    have hfk := hf k hk
    have hgk := hg k hk
    have e1 : f (k + 1) = f k * (f (k + 1) / f k) := by field_simp
    have e2 : g (k + 1) = g k * (g (k + 1) / g k) := by field_simp
    rw [e1, e2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h k hk) hfk.le)
      (mul_lt_mul_of_pos_right ih (div_pos (hg (k + 1) (by omega)) hgk))

end RealFP.Eventual
