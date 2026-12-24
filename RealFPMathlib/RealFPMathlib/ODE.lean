/-
Verified enclosures of ODE solutions: soundness over `ℝ` of `Interval64.KF.odeCheck`
(`Interval64/Kernel/ODE.lean`).

The system is `x' = f(t, x)` with `x : ℝ → Fin n → ℝ` and `f = odeField fs`
(`fs : List IExpr`, `var 0 = t`, `var (i+1) = xᵢ`). Main results:

* `hasDerivAt_tdiff` — chain rule along a curve for `IExpr.tdiff` (multivariate).
* `picard_sound` — Picard inclusion ⇒ every solution starting in `X` stays in the a priori box
  `B` on the whole step (first exit argument; no Lipschitz condition, no uniqueness needed).
* `nextX_sound` — the computed end box contains `x(b)` (mean value / Taylor–Lagrange).
* `ode_end`, `ode_tube` — the checker's verdict: bounds on `x(t₁)` and on `x(t)` for all
  `t ∈ [t₀, t₁]`, for **every** solution with `x(t₀)` in the initial box.

Existence is not claimed (and not needed): the statements are about any differentiable `x`
satisfying the ODE on `[t₀, t₁]`.
-/
import RealFPMathlib.IntervalDeriv
import Interval64.Kernel.ODE
import Interval64.Kernel.ODECert
import Mathlib.Data.List.GetD

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Set

noncomputable section

namespace RealFP

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem]

/-! ### Chain rule along a curve -/

theorem hasDerivAt_tdiff {u : ℝ → List ℝ} {vel : List IExpr} {t0 : ℝ}
    (hu : ∀ j, HasDerivAt (fun t => (u t).getD j 0) ((vel.getD j (.rat 0)).denote (u t0)) t0) :
    ∀ e : IExpr, Dom (u t0) e →
      HasDerivAt (fun t => e.denote (u t)) ((e.tdiff vel).denote (u t0)) t0 := by
  intro e
  induction e with
  | var j => intro _; exact hu j
  | rat q =>
    intro _; simpa [IExpr.tdiff, IExpr.denote] using hasDerivAt_const t0 (q : ℝ)
  | add a b iha ihb => intro h; exact (iha h.1).add (ihb h.2)
  | sub a b iha ihb => intro h; exact (iha h.1).sub (ihb h.2)
  | mul a b iha ihb =>
    intro h
    have := (iha h.1).mul (ihb h.2)
    exact this
  | div a b iha ihb =>
    intro h
    have := (iha h.1).div (ihb h.2.1) (by exact h.2.2)
    cases b
    case pow c n =>
      cases n with
      | zero => exact this
      | succ n =>
        refine this.congr_deriv ?_
        have hc : c.denote (u t0) ≠ 0 := fun h0 => h.2.2 (by simp [IExpr.denote, h0])
        simp only [IExpr.tdiff, IExpr.denote]
        push_cast
        field_simp
        ring
    all_goals exact this
  | neg a iha => intro h; exact (iha h).neg
  | inv a iha =>
    intro h
    have := (iha h.1).inv (by exact h.2)
    convert this using 1
    · funext t; simp [IExpr.denote]
    · show -((a.tdiff vel).denote (u t0) / a.denote (u t0) ^ 2) = _
      ring
  | sqrt a iha =>
    intro h
    have := (iha h.1).sqrt (by exact h.2.ne')
    refine this.congr_deriv ?_
    show _ = (a.tdiff vel).denote (u t0) / (((2 : ℚ) : ℝ) * Real.sqrt (a.denote (u t0)))
    push_cast; rfl
  | abs a iha => intro h; exact hasDerivAt_abs_comp (iha h.1) h.2
  | pow a n iha =>
    intro h
    have := (iha h).pow n
    convert this using 1
    · funext t; simp [IExpr.denote]
    · show ((n : ℚ) : ℝ) * a.denote (u t0) ^ (n - 1) * (a.tdiff vel).denote (u t0) = _
      push_cast; rfl
  | exp a iha =>
    intro h
    have := (iha h).exp
    exact this
  | log a iha =>
    intro h
    have := (iha h.1).log (by exact h.2.ne')
    exact this
  | sin a iha =>
    intro h
    have := (iha h).sin
    exact this
  | cos a iha =>
    intro h
    have := (iha h).cos
    refine this.congr_deriv ?_
    show _ = -(Real.sin (a.denote (u t0)) * (a.tdiff vel).denote (u t0))
    ring
  | pi => intro _; simpa [IExpr.tdiff, IExpr.denote] using hasDerivAt_const t0 Real.pi
  | atan a iha =>
    intro h
    have := (iha h).arctan
    refine this.congr_deriv ?_
    show _ = (a.tdiff vel).denote (u t0) / (((1 : ℚ) : ℝ) + a.denote (u t0) ^ 2)
    push_cast; ring
  | atan2 a b _ _ => intro h; exact h.elim
  | sinh a iha =>
    intro h
    have := (iha h).sinh
    exact this
  | cosh a iha =>
    intro h
    have := (iha h).cosh
    exact this
  | tanh a iha =>
    intro h
    have hc : Real.cosh (a.denote (u t0)) ≠ 0 := (Real.cosh_pos _).ne'
    have := (iha h).sinh.div (iha h).cosh (by exact hc)
    convert this using 1
    · funext t; simp [IExpr.denote, Real.tanh_eq_sinh_div_cosh]
    · show (a.tdiff vel).denote (u t0) / Real.cosh (a.denote (u t0)) ^ 2 = _
      have h1 := Real.cosh_sq_sub_sinh_sq (a.denote (u t0))
      congr 1
      linear_combination (-(a.tdiff vel).denote (u t0)) * h1
  | log2 a iha =>
    intro h
    have := ((iha h.1).log (by exact h.2.ne')).div_const (Real.log 2)
    convert this using 1
    · funext t; simp [IExpr.denote, Real.logb]
    · show (a.tdiff vel).denote (u t0) / a.denote (u t0) / Real.log ((2 : ℚ) : ℝ) = _
      push_cast; rfl
  | log10 a iha =>
    intro h
    have := ((iha h.1).log (by exact h.2.ne')).div_const (Real.log 10)
    convert this using 1
    · funext t; simp [IExpr.denote, Real.logb]
    · show (a.tdiff vel).denote (u t0) / a.denote (u t0) / Real.log ((10 : ℚ) : ℝ) = _
      push_cast; rfl
  | tan a iha =>
    intro h
    have hc : HasDerivAt Real.tan (1 / Real.cos (a.denote (u t0)) ^ 2)
        ((fun t => a.denote (u t)) t0) := by
      exact Real.hasDerivAt_tan h.2
    have := hc.comp t0 (iha h.1)
    refine this.congr_deriv ?_
    show _ = (a.tdiff vel).denote (u t0) / Real.cos (a.denote (u t0)) ^ 2
    ring
  | asin a iha =>
    intro h
    have hp : 0 < 1 - a.denote (u t0) ^ 2 := h.2
    have h1 : a.denote (u t0) ≠ -1 := fun e => by rw [e] at hp; norm_num at hp
    have h2 : a.denote (u t0) ≠ 1 := fun e => by rw [e] at hp; norm_num at hp
    have hc : HasDerivAt Real.arcsin (1 / √(1 - a.denote (u t0) ^ 2))
        ((fun t => a.denote (u t)) t0) := by
      exact Real.hasDerivAt_arcsin h1 h2
    have := hc.comp t0 (iha h.1)
    refine this.congr_deriv ?_
    show _ = (a.tdiff vel).denote (u t0) / √(((1 : ℚ) : ℝ) - a.denote (u t0) ^ 2)
    push_cast; ring
  | acos a iha =>
    intro h
    have hp : 0 < 1 - a.denote (u t0) ^ 2 := h.2
    have h1 : a.denote (u t0) ≠ -1 := fun e => by rw [e] at hp; norm_num at hp
    have h2 : a.denote (u t0) ≠ 1 := fun e => by rw [e] at hp; norm_num at hp
    have hc : HasDerivAt Real.arccos (-(1 / √(1 - a.denote (u t0) ^ 2)))
        ((fun t => a.denote (u t)) t0) := by
      exact Real.hasDerivAt_arccos h1 h2
    have hd := iha h.1
    have h3 := HasDerivAt.comp (h₂ := Real.arccos) (h := fun t => a.denote (u t)) t0 hc hd
    have h4 := h3.congr_deriv (g' :=
      -((a.tdiff vel).denote (u t0) / √(((1 : ℚ) : ℝ) - a.denote (u t0) ^ 2))) (by push_cast; ring)
    exact h4
  | matan _ _ => intro h; exact h.elim
  | ext k d a _ iha =>
    intro h
    obtain ⟨ha, hD, hd⟩ := h
    subst hd
    have hc : HasDerivAt (ExtSem.fn k)
        ((ExtTbl.get k).deriv.denoteWith ExtSem.fn ExtSem.fnN [a.denote (u t0)])
        ((fun t => a.denote (u t)) t0) :=
      ExtSem.deriv_sound k _ hD
    have h3 := HasDerivAt.comp (h₂ := ExtSem.fn k) (h := fun t => a.denote (u t))
      t0 hc (iha ha)
    refine h3.congr_deriv ?_
    show _ = ((ExtTbl.get k).deriv.subst a.subst0).denote (u t0) * (a.tdiff vel).denote (u t0)
    rw [denote_template]
  | extN k ds args _ ih =>
    intro h
    obtain ⟨hdom, hD, hlen, hds, _⟩ := h
    subst hds
    let gs : List (ℝ → ℝ) := args.map fun a t => a.denote (u t)
    let g's : List ℝ := args.map fun a => (a.tdiff vel).denote (u t0)
    have hgs_at : gs.map (· t0) = args.map (IExpr.denote (u t0)) := by
      simp only [gs, List.map_map]; rfl
    have hfor2 : List.Forall₂ (fun g g' => HasDerivAt g g' t0) gs g's := by
      have hgo : ∀ l : List IExpr,
          (∀ a ∈ l, HasDerivAt (fun t => a.denote (u t)) ((a.tdiff vel).denote (u t0)) t0) →
          List.Forall₂ (fun g g' => HasDerivAt g g' t0)
            (l.map fun a t => a.denote (u t)) (l.map fun a => (a.tdiff vel).denote (u t0)) := by
        intro l hl; induction l with
        | nil => simp
        | cons a rest ih' =>
          exact List.Forall₂.cons (hl a (by simp)) (ih' (fun b hb => hl b (by simp [hb])))
      exact hgo args (fun a ha => ih a ha ((domList_iff (u t0) args).1 hdom a ha))
    have hchain := (ExtSem.soundN k).deriv t0 gs g's
      (by simp [gs, hlen]) (by simp [g's, hlen]) (hgs_at ▸ hD) hfor2
    have hfn : (fun t => ExtSem.fnN k (gs.map (· t))) =
        (fun t => (IExpr.extN k (ExtTbl.getN k).derivs args).denote (u t)) := by
      funext t; simp [gs, IExpr.denote, denoteList_eq_map, List.map_map]; rfl
    rw [hfn] at hchain
    refine hchain.congr_deriv ?_
    rw [hgs_at]
    have hgo : ∀ (dl al : List IExpr), dl.all IExpr.extFree = true →
        (IExpr.tdiffExtN vel args dl al).denote (u t0) =
          (List.zipWith (fun d g' => d.denoteB (args.map (IExpr.denote (u t0))) * g')
            dl (al.map fun a => (a.tdiff vel).denote (u t0))).sum := by
      intro dl
      induction dl with
      | nil => intro al _; cases al <;> simp [IExpr.tdiffExtN, IExpr.denote]
      | cons d dr ihd =>
        intro al hfree
        simp only [List.all_cons, Bool.and_eq_true] at hfree
        cases al with
        | nil => simp [IExpr.tdiffExtN, IExpr.denote]
        | cons a ar =>
          have hd_eq : (d.subst (IExpr.substL args)).denote (u t0) =
              d.denoteB (args.map (IExpr.denote (u t0))) := by
            rw [denote_subst _ (substL_denote args), denote_of_extFree _ hfree.1]
          cases dr with
          | nil =>
            cases ar with
            | nil => simp [IExpr.tdiffExtN, IExpr.denote, hd_eq]
            | cons _ _ => simp [IExpr.tdiffExtN, IExpr.denote, hd_eq]
          | cons d2 dr2 =>
            cases ar with
            | nil => simp [IExpr.tdiffExtN, IExpr.denote, hd_eq]
            | cons a2 ar2 =>
              simp only [IExpr.tdiffExtN, IExpr.denote, hd_eq, List.map_cons, List.zipWith_cons_cons,
                List.sum_cons]
              rw [ihd (a2 :: ar2) hfree.2]
              simp
    exact (hgo (ExtTbl.getN k).derivs args (ExtSem.soundN k).derivs_extFree).symm
/-! ### Boxes -/

/-- The vector field of `fs`: `fᵢ(t, y) = fs[i].denote (t :: y)`. -/
def odeField (fs : List IExpr) {n : ℕ} (t : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (fs.getD i (.rat 0)).denote (t :: List.ofFn y)

/-- `y` lies in the box `X` (coordinate `i` in `X[i]`). -/
def InBox {n : ℕ} (y : Fin n → ℝ) (X : List KI) : Prop :=
  ∀ i : Fin n, y i ∈ (toI (X.getD i zeroK)).toSet

/-- Interior of an interval, in extended-real terms. -/
def IntB (B : KI) (y : ℝ) : Prop := (y : EReal) ∈ Ioo (toF B.lo).toE (toF B.hi).toE

omit [ExtTbl] [ExtSem] in
theorem wfK_wf {X : KI} (h : wfK X = true) : WF X := by
  simp only [wfK, Bool.and_eq_true, Nat.blt_eq] at h; exact h

omit [ExtTbl] [ExtSem] in
theorem inK_sound {R B : KI} (h : inK R B = true) :
    WF R ∧ WF B ∧ (∀ y : ℝ, y ∈ (toI R).toSet → IntB B y) ∧
      (∀ y : ℝ, IntB B y → y ∈ (toI B).toSet) := by
  simp only [inK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hR, hB⟩, -⟩, -⟩, hbl⟩, hbh⟩, h1⟩, h2⟩ := h
  have hR' := wfK_wf hR
  have hB' := wfK_wf hB
  have n1 : (toF B.lo).isNaN = false := by rw [isNaN_toF hB'.1]; exact hbl
  have n2 : (toF B.hi).isNaN = false := by rw [isNaN_toF hB'.2]; exact hbh
  refine ⟨hR', hB', fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨⟨r1, hy1⟩, ⟨r2, hy2⟩⟩ := mem_toSet_iff_toE.1 hy
    simp only [toI] at r1 hy1 r2 hy2
    have c1 : toF B.lo < toF R.lo := by
      have := lt_toF hB'.1 hR'.1; rw [h1] at this; exact of_decide_eq_true this
    have c2 : toF R.hi < toF B.hi := by
      have := lt_toF hR'.2 hB'.2; rw [h2] at this; exact of_decide_eq_true this
    rw [float_lt_iff_toE n1 r1] at c1
    rw [float_lt_iff_toE r2 n2] at c2
    exact ⟨lt_of_lt_of_le c1 hy1, lt_of_le_of_lt hy2 c2⟩
  · exact mem_toSet_of_toE n1 n2 hy.1.le hy.2.le

omit [ExtTbl] [ExtSem] in
theorem isOpen_intBox {n : ℕ} (B : List KI) :
    IsOpen {y : Fin n → ℝ | ∀ i : Fin n, IntB (B.getD i zeroK) (y i)} := by
  have : {y : Fin n → ℝ | ∀ i : Fin n, IntB (B.getD i zeroK) (y i)} =
      ⋂ i : Fin n, (fun y : Fin n → ℝ => ((y i : ℝ) : EReal)) ⁻¹'
        Ioo (toF (B.getD i zeroK).lo).toE (toF (B.getD i zeroK).hi).toE := by
    ext y; simp [IntB]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_coe_real_ereal.comp (continuous_apply i))

omit [ExtTbl] [ExtSem] in
theorem mem_ofRatIntervalK {lo hi : ℚ} {y : ℝ} (h1 : (lo : ℝ) ≤ y) (h2 : y ≤ (hi : ℝ)) :
    y ∈ (toI (KI.ofRatInterval lo hi)).toSet := by
  rw [(ofRatInterval_toI _ _).1]; exact mem_toSet_ofRatInterval h1 h2

omit [ExtTbl] [ExtSem] in
theorem mem_ofRatK (q : ℚ) : (q : ℝ) ∈ (toI (KI.ofRat q)).toSet := by
  rw [(ofRat_toI _).1]; exact mem_toSet_ofRat q

omit [ExtTbl] [ExtSem] in
theorem getD_ofFn_succ {n : ℕ} (y : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    (t :: List.ofFn y).getD (i.val + 1) 0 = y i := by
  simp [List.getD_eq_getElem?_getD]

omit [ExtTbl] [ExtSem] in
theorem forall2_ofFn {n : ℕ} {y : Fin n → ℝ} {B : List KI} (hl : B.length = n)
    (hy : InBox y B) : List.Forall₂ (fun x X => x ∈ (toI X).toSet) (List.ofFn y) B := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
  have := hy ⟨i, by simpa using h1⟩
  simpa [List.getD_eq_getElem?_getD, h2] using this

/-! ### Step lemmas -/

section step

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

theorem coord_deriv {t : ℝ} (h : HasDerivAt x (odeField fs t (x t)) t) (i : Fin n) :
    HasDerivAt (fun s => x s i) ((fs.getD i (.rat 0)).denote (t :: List.ofFn (x t))) t :=
  hasDerivAt_pi.1 h i

/-- The field value at a point of the time box and the a priori box is in `fBox`. -/
theorem field_mem_fBox {a b : ℚ} {B : List KI} (hBl : B.length = n) (hBw : ∀ K ∈ B, WF K)
    {ξ : ℝ} (h1 : (a : ℝ) ≤ ξ) (h2 : ξ ≤ (b : ℝ)) {y : Fin n → ℝ} (hy : InBox y B) (i : Nat) :
    (fs.getD i (.rat 0)).denote (ξ :: List.ofFn y) ∈
      (toI (fBox fs (KI.ofRatInterval a b) B i)).toSet ∧
      WF (fBox fs (KI.ofRatInterval a b) B i) := by
  have hw : ∀ K ∈ KI.ofRatInterval a b :: B, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact (ofRatInterval_toI _ _).2
    · exact hBw K hK
  exact memK hw (List.Forall₂.cons (mem_ofRatIntervalK h1 h2) (forall2_ofFn hBl hy)) _

/-- Mean value step: `x(τ) = x(a) + (τ - a)·c` with `c ∈ F`. -/
theorem euler_mem {a b : ℚ} {B : List KI} (hBl : B.length = n) (hBw : ∀ K ∈ B, WF K)
    {τ : ℝ} (haτ : (a : ℝ) < τ) (hτb : τ ≤ b) {Sl Sh : ℚ} (hS1 : (Sl : ℝ) ≤ τ - a)
    (hS2 : τ - a ≤ (Sh : ℝ))
    (hsol : ∀ t ∈ Icc (a : ℝ) τ, HasDerivAt x (odeField fs t (x t)) t)
    (hB : ∀ ξ ∈ Ioo (a : ℝ) τ, InBox (x ξ) B) (i : Fin n) {Xi : KI} (hXi : WF Xi)
    (hx0 : x a i ∈ (toI Xi).toSet) :
    x τ i ∈ (toI (evalK [KI.ofRatInterval Sl Sh, Xi, fBox fs (KI.ofRatInterval a b) B i]
      eulerE)).toSet ∧
    WF (evalK [KI.ofRatInterval Sl Sh, Xi, fBox fs (KI.ofRatInterval a b) B i] eulerE) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => x s i)
    (fun s => (fs.getD i (.rat 0)).denote (s :: List.ofFn (x s))) haτ
    (fun s hs => (coord_deriv (hsol s hs) i).continuousAt.continuousWithinAt)
    (fun s hs => coord_deriv (hsol s (Ioo_subset_Icc_self hs)) i)
  have hF := field_mem_fBox (fs := fs) hBl hBw (le_of_lt hξ.1) (le_trans hξ.2.le hτb)
    (hB ξ hξ) i
  have hw : ∀ K ∈ [KI.ofRatInterval Sl Sh, Xi, fBox fs (KI.ofRatInterval a b) B i], WF K := by
    intro K hK
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl
    · exact (ofRatInterval_toI _ _).2
    · exact hXi
    · exact hF.2
  have hm := memK hw (List.Forall₂.cons (mem_ofRatIntervalK hS1 hS2)
    (List.Forall₂.cons hx0 (List.Forall₂.cons hF.1 List.Forall₂.nil))) eulerE
  have hne : τ - a ≠ 0 := sub_ne_zero.2 (ne_of_gt haτ)
  have e : eulerE.denote [τ - a, x a i, (fs.getD i (.rat 0)).denote (ξ :: List.ofFn (x ξ))] =
      x τ i := by
    simp only [eulerE, IExpr.denote, List.getD_cons_succ, List.getD_cons_zero]
    rw [hslope]; field_simp; ring
  rw [e] at hm; exact hm

omit [ExtTbl] [ExtSem] in
theorem all_wf_of_getD {B : List KI} (h : ∀ i < B.length, WF (B.getD i zeroK)) :
    ∀ K ∈ B, WF K := by
  intro K hK
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hK
  have := h i hi
  simpa [List.getD_eq_getElem?_getD, hi] using this

omit [ExtSem] in
theorem picardOK_spec {T S : KI} {X B : List KI} (h : picardOK fs T S X B = true) :
    X.length = fs.length ∧ B.length = fs.length ∧ ∀ i < fs.length,
      inK (X.getD i zeroK) (B.getD i zeroK) = true ∧
      inK (evalK [S, X.getD i zeroK, fBox fs T B i] eulerE) (B.getD i zeroK) = true := by
  simp only [picardOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, fun i hi => h.2 i hi⟩

/-- **Picard inclusion.** If the check passes, every solution starting in `X` at `a` stays in the
a priori box `B` on `[a, b]`. -/
theorem picard_sound (hn : fs.length = n) {a b : ℚ} {X B : List KI}
    (hP : picardOK fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X B = true)
    (hsol : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InBox (x a) X) :
    (∀ K ∈ B, WF K) ∧ B.length = n ∧ ∀ t ∈ Icc (a : ℝ) b, InBox (x t) B := by
  obtain ⟨-, hBl, hP⟩ := picardOK_spec hP
  rw [hn] at hBl
  have hBw : ∀ K ∈ B, WF K := all_wf_of_getD fun i hi => (inK_sound (hP i (by omega)).1).2.1
  refine ⟨hBw, hBl, ?_⟩
  set U := {y : Fin n → ℝ | ∀ i : Fin n, IntB (B.getD i zeroK) (y i)} with hUdef
  have hUB : ∀ y ∈ U, InBox y B := fun y hy i =>
    (inK_sound (hP i (by omega)).1).2.2.2 _ (hy i)
  have hcont : ContinuousOn x (Icc (a : ℝ) b) := fun t ht =>
    (hsol t ht).continuousAt.continuousWithinAt
  have key : ∀ τ ∈ Icc (a : ℝ) b, (∀ ξ ∈ Ioo (a : ℝ) τ, InBox (x ξ) B) → x τ ∈ U := by
    intro τ hτ hB i
    have hi : (i : ℕ) < fs.length := by omega
    obtain ⟨hin, hstep⟩ := hP i hi
    rcases eq_or_lt_of_le hτ.1 with h | h
    · rw [← h]; exact (inK_sound hin).2.2.1 _ (hx0 i)
    · have hm := euler_mem (fs := fs) hBl hBw h hτ.2 (Sl := 0) (Sh := b - a)
        (by push_cast; linarith) (by push_cast; linarith [hτ.2])
        (fun t ht => hsol t ⟨ht.1, ht.2.trans hτ.2⟩) hB i (inK_sound hin).1 (hx0 i)
      exact (inK_sound hstep).2.2.1 _ hm.1
  suffices hU : ∀ t ∈ Icc (a : ℝ) b, x t ∈ U from fun t ht => hUB _ (hU t ht)
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hbad1⟩ := hcon
  have hcl : IsClosed (Icc (a : ℝ) b ∩ x ⁻¹' Uᶜ) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc (isOpen_intBox (n := n) B).isClosed_compl
  have hne : (Icc (a : ℝ) b ∩ x ⁻¹' Uᶜ).Nonempty := ⟨t1, ht1, hbad1⟩
  have hbdd : BddBelow (Icc (a : ℝ) b ∩ x ⁻¹' Uᶜ) := ⟨a, fun t ht => ht.1.1⟩
  have hσ := hcl.csInf_mem hne hbdd
  apply hσ.2
  apply key _ hσ.1
  intro ξ hξ
  apply hUB
  by_contra hξU
  have hmem : ξ ∈ Icc (a : ℝ) b ∩ x ⁻¹' Uᶜ := ⟨⟨hξ.1.le, hξ.2.le.trans hσ.1.2⟩, hξU⟩
  exact absurd (csInf_le hbdd hmem) (not_le.2 hξ.2)

omit [ExtTbl] [ExtSem] in
/-- Taylor–Lagrange of order two (via Cauchy's mean value theorem). -/
theorem taylor2_exists {p q r : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ∀ t ∈ Icc a b, HasDerivAt p (q t) t) (hq : ∀ t ∈ Icc a b, HasDerivAt q (r t) t) :
    ∃ ξ ∈ Ioo a b, p b = p a + (b - a) * q a + (b - a) ^ 2 / 2 * r ξ := by
  have hD : ∀ t ∈ Icc a b, HasDerivAt (fun s => p s - p a - (s - a) * q a) (q t - q a) t := by
    intro t ht
    have := ((hp t ht).sub_const (p a)).sub (((hasDerivAt_id' t).sub_const a).mul_const (q a))
    convert this using 1
    · ring
  have hE : ∀ t, HasDerivAt (fun s => (s - a) ^ 2) (2 * (t - a)) t := by
    intro t
    have := ((hasDerivAt_id' t).sub_const a).pow 2
    convert this using 1
    push_cast; ring
  obtain ⟨ξ1, hξ1, h1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun s => p s - p a - (s - a) * q a) (fun t => q t - q a) hab
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
    (fun s => (s - a) ^ 2) (fun t => 2 * (t - a))
    (fun t _ => (hE t).continuousAt.continuousWithinAt) (fun t _ => hE t)
  obtain ⟨ξ2, hξ2, h2⟩ := exists_hasDerivAt_eq_slope q r hξ1.1
    (fun t ht => (hq t ⟨ht.1, ht.2.trans hξ1.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => hq t ⟨ht.1.le, ht.2.le.trans hξ1.2.le⟩)
  refine ⟨ξ2, ⟨hξ2.1, hξ2.2.trans hξ1.2⟩, ?_⟩
  have hne : ξ1 - a ≠ 0 := sub_ne_zero.2 (ne_of_gt hξ1.1)
  have h2' : q ξ1 - q a = r ξ2 * (ξ1 - a) := by rw [h2]; field_simp
  rw [h2'] at h1
  have h3 : (p b - p a - (b - a) * q a - (b - a) ^ 2 / 2 * r ξ2) * (ξ1 - a) = 0 := by
    linear_combination (-1 / 2 : ℝ) * h1
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact absurd h hne

/-- Velocities of `t :: x(t)` along a solution. -/
theorem vel_deriv (hn : fs.length = n) {a b : ℝ}
    (hsol : ∀ t ∈ Icc a b, HasDerivAt x (odeField fs t (x t)) t) {t : ℝ} (ht : t ∈ Icc a b)
    (j : Nat) :
    HasDerivAt (fun s => (s :: List.ofFn (x s)).getD j 0)
      (((IExpr.rat 1 :: fs).getD j (.rat 0)).denote (t :: List.ofFn (x t))) t := by
  cases j with
  | zero =>
    simpa [IExpr.denote] using hasDerivAt_id' t
  | succ k =>
    by_cases hk : k < n
    · have := coord_deriv (hsol t ht) ⟨k, hk⟩
      convert this using 1
      · funext s; exact getD_ofFn_succ (x s) s ⟨k, hk⟩
      · rfl
    · have h1 : (fun s => (s :: List.ofFn (x s)).getD (k + 1) 0) = fun _ => (0 : ℝ) := by
        funext s
        rw [List.getD_cons_succ, List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)]
      have h2 : fs.getD k (.rat 0) = .rat 0 := by
        exact List.getD_eq_default _ _ (by omega)
      have h3 : (IExpr.rat 1 :: fs).getD (k + 1) (.rat 0) = .rat 0 := by
        rw [List.getD_cons_succ]; exact h2
      rw [h1, h3]
      simpa [IExpr.denote] using hasDerivAt_const t (0 : ℝ)

/-- **End box.** The computed enclosure contains `xᵢ(b)`. -/
theorem nextXi_sound (hn : fs.length = n) (ord : Nat) {a b : ℚ} (hab : (a : ℝ) < b)
    {X B : List KI} (hXw : ∀ K ∈ X, WF K) (hXl : X.length = n) (hBw : ∀ K ∈ B, WF K)
    (hBl : B.length = n)
    (hsol : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InBox (x a) X) (hB : ∀ t ∈ Icc (a : ℝ) b, InBox (x t) B) (i : Fin n) :
    x b i ∈ (toI (nextXi fs ord (KI.ofRat a) (KI.ofRatInterval a b)
      (KI.ofRatInterval (b - a) (b - a)) X B i)).toSet ∧
    WF (nextXi fs ord (KI.ofRat a) (KI.ofRatInterval a b)
      (KI.ofRatInterval (b - a) (b - a)) X B i) := by
  have hbS : (((b - a : ℚ) : ℝ)) = (b : ℝ) - a := by push_cast; ring
  have e1 := euler_mem (fs := fs) hBl hBw hab le_rfl (Sl := b - a) (Sh := b - a)
    hbS.le hbS.symm.le hsol (fun ξ hξ => hB ξ (Ioo_subset_Icc_self hξ)) i (getD_wf hXw i)
    (hx0 i)
  simp only [nextXi]
  cases hc : (Nat.ble 2 ord && domOK (KI.ofRatInterval a b :: B) (fs.getD i (.rat 0))) with
  | false => simpa using e1
  | true =>
    simp only [Bool.cond_true]
    simp only [Bool.and_eq_true] at hc
    set f := fs.getD i (.rat 0) with hf
    have hTw : ∀ K ∈ KI.ofRatInterval a b :: B, WF K := by
      intro K hK
      rcases List.mem_cons.1 hK with rfl | hK
      · exact (ofRatInterval_toI _ _).2
      · exact hBw K hK
    have henv : ∀ t ∈ Icc (a : ℝ) b, List.Forall₂ (fun x X => x ∈ (toI X).toSet)
        (t :: List.ofFn (x t)) (KI.ofRatInterval a b :: B) := fun t ht =>
      List.Forall₂.cons (mem_ofRatIntervalK ht.1 ht.2) (forall2_ofFn hBl (hB t ht))
    -- q = f along the solution, r = its derivative
    have hq : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt (fun s => f.denote (s :: List.ofFn (x s)))
        ((lieDeriv fs f).denote (t :: List.ofFn (x t))) t := by
      intro t ht
      have hdom : Dom (t :: List.ofFn (x t)) f := domOK_sound hTw (henv t ht) f hc.2
      have := hasDerivAt_tdiff (u := fun s => s :: List.ofFn (x s)) (vel := .rat 1 :: fs)
        (t0 := t) (vel_deriv hn hsol ht) f hdom
      rw [lieDeriv, denote_dsimp]; exact this
    have hp : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt (fun s => x s i)
        (f.denote (t :: List.ofFn (x t))) t := fun t ht => coord_deriv (hsol t ht) i
    obtain ⟨ξ, hξ, hT⟩ := taylor2_exists hab hp hq
    have hξI : ξ ∈ Icc (a : ℝ) b := Ioo_subset_Icc_self hξ
    have hC := memK hTw (henv ξ hξI) (lieDeriv fs f)
    -- environment `[h, c, a, x(a)…]`
    have hw2 : ∀ K ∈ KI.ofRatInterval (b - a) (b - a) ::
        evalK (KI.ofRatInterval a b :: B) (lieDeriv fs f) :: KI.ofRat a :: X, WF K := by
      intro K hK
      simp only [List.mem_cons] at hK
      rcases hK with rfl | rfl | rfl | hK
      · exact (ofRatInterval_toI _ _).2
      · exact hC.2
      · exact (ofRat_toI _).2
      · exact hXw K hK
    have hm := memK hw2 (List.Forall₂.cons (mem_ofRatIntervalK hbS.le hbS.symm.le)
      (List.Forall₂.cons hC.1 (List.Forall₂.cons (mem_ofRatK a)
        (forall2_ofFn hXl hx0)))) (taylorE f i)
    have hσ : ∀ j, (IExpr.var (j + 2)).denote (((b : ℝ) - a) ::
        (lieDeriv fs f).denote (ξ :: List.ofFn (x ξ)) :: (a : ℝ) :: List.ofFn (x a)) =
        ((a : ℝ) :: List.ofFn (x a)).getD j 0 := by
      intro j; simp [IExpr.denote]
    have e2 : (taylorE f i).denote (((b : ℝ) - a) ::
        (lieDeriv fs f).denote (ξ :: List.ofFn (x ξ)) :: (a : ℝ) :: List.ofFn (x a)) =
        x b i := by
      simp only [taylorE, shift2, IExpr.denote]
      rw [denote_subst _ hσ, hT]
      have : ((a : ℝ) :: List.ofFn (x a)).getD (i + 1) 0 = x a i := getD_ofFn_succ _ _ i
      simp only [List.getD_cons_succ, List.getD_cons_zero] at this ⊢
      rw [this]; push_cast; ring
    rw [e2] at hm
    exact meet_mem e1.2 hm.2 e1.1 hm.1

omit [ExtSem] in
theorem findB_spec {T S : KI} {X : List KI} :
    ∀ (k : Nat) (B0 B : List KI), findB fs T S X k B0 = some B → picardOK fs T S X B = true
  | 0, _, _, h => by simp [findB] at h
  | k + 1, B0, B, h => by
    simp only [findB] at h
    cases hc : picardOK fs T S X B0 with
    | true =>
      rw [hc] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      subst h; exact hc
    | false =>
      rw [hc] at h
      simp only [Bool.cond_false] at h
      exact findB_spec k _ _ h

omit [ExtSem] in
theorem nextX_getD {ord : Nat} {T0 T H : KI} {X B : List KI} {i : Nat} (hi : i < fs.length) :
    (nextX fs ord T0 T H X B).getD i zeroK = nextXi fs ord T0 T H X B i := by
  simp [nextX, List.getD_eq_getElem?_getD, hi]

/-- One step of the run. -/
theorem odeStep_sound (hn : fs.length = n) {ord iters : Nat} {a b : ℚ} (hab : (a : ℝ) < b)
    {X B X' : List KI} (h : odeStep fs ord iters a b X = some (B, X'))
    (hXw : ∀ K ∈ X, WF K) (hXl : X.length = n)
    (hsol : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InBox (x a) X) :
    (∀ K ∈ B, WF K) ∧ B.length = n ∧ (∀ t ∈ Icc (a : ℝ) b, InBox (x t) B) ∧
      (∀ K ∈ X', WF K) ∧ X'.length = n ∧ InBox (x b) X' := by
  simp only [odeStep] at h
  split at h
  · exact absurd h (by simp)
  · rename_i B1 hB1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hP := findB_spec _ _ _ hB1
    obtain ⟨hBw, hBl, hB⟩ := picard_sound hn hP hsol hx0
    have hs := fun i : Fin n => nextXi_sound hn ord hab hXw hXl hBw hBl hsol hx0 hB i
    refine ⟨hBw, hBl, hB, ?_, by simp [nextX, hn], fun i => ?_⟩
    · apply all_wf_of_getD
      intro i hi
      have hi' : i < n := by simpa [nextX, hn] using hi
      rw [nextX_getD (by omega)]
      exact (hs ⟨i, hi'⟩).2
    · rw [nextX_getD (by omega)]
      exact (hs i).1

omit [ExtTbl] [ExtSem] in
theorem hullL_getD {A B : List KI} {i : Nat} (hA : i < A.length) (hB : i < B.length) :
    (hullL A B).getD i zeroK = KI.hull (A.getD i zeroK) (B.getD i zeroK) := by
  simp [hullL, List.getD_eq_getElem?_getD, hA, hB]

omit [ExtTbl] [ExtSem] in
theorem hullL_spec {A B : List KI} (hAw : ∀ K ∈ A, WF K) (hBw : ∀ K ∈ B, WF K)
    (hAl : A.length = n) (hBl : B.length = n) :
    (∀ K ∈ hullL A B, WF K) ∧ (hullL A B).length = n ∧
      (∀ y : Fin n → ℝ, InBox y A → InBox y (hullL A B)) ∧
      (∀ y : Fin n → ℝ, InBox y B → InBox y (hullL A B)) := by
  have hl : (hullL A B).length = n := by simp [hullL, hAl, hBl]
  have hg : ∀ i : Nat, i < n → (hullL A B).getD i zeroK = KI.hull (A.getD i zeroK) (B.getD i zeroK) :=
    fun i hi => hullL_getD (by omega) (by omega)
  refine ⟨all_wf_of_getD fun i hi => ?_, hl, fun y hy i => ?_, fun y hy i => ?_⟩
  · rw [hg i (by omega)]; exact hull_wf (getD_wf hAw i) (getD_wf hBw i)
  · rw [hg i i.2, hull_toI (getD_wf hAw i) (getD_wf hBw i)]
    exact union_subset_toSet_hull _ _ (Or.inl (hy i))
  · rw [hg i i.2, hull_toI (getD_wf hAw i) (getD_wf hBw i)]
    exact union_subset_toSet_hull _ _ (Or.inr (hy i))

omit [ExtSem] in
/-- The final time is after the start. -/
theorem odeRun_le {ord iters : Nat} :
    ∀ (ts : List ℚ) (a : ℚ) (X tube : List KI) (te : ℚ) (Xf Tf : List KI),
      odeRun fs ord iters a X tube ts = some (te, Xf, Tf) → (a : ℝ) ≤ te := by
  intro ts
  induction ts with
  | nil =>
    intro a X tube te Xf Tf h
    simp only [odeRun, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | cons c ts ih =>
    intro a X tube te Xf Tf h
    simp only [odeRun] at h
    cases hlt : decide (a < c) with
    | false => rw [hlt] at h; simp at h
    | true =>
      rw [hlt] at h
      simp only [Bool.cond_true] at h
      have hac : (a : ℝ) < c := by exact_mod_cast (of_decide_eq_true hlt)
      split at h
      · exact absurd h (by simp)
      · exact hac.le.trans (ih c _ _ te Xf Tf h)

/-- **The run.** Every solution starting in `X` at `a` ends in `Xf` at the final time `te`, and
stays in the tube `Tf` on `[a, te]`. -/
theorem odeRun_sound (hn : fs.length = n) (ord iters : Nat) :
    ∀ (ts : List ℚ) (a : ℚ) (X tube : List KI) (te : ℚ) (Xf Tf : List KI),
      odeRun fs ord iters a X tube ts = some (te, Xf, Tf) →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ tube, WF K) → tube.length = n →
      (∀ t ∈ Icc (a : ℝ) te, HasDerivAt x (odeField fs t (x t)) t) →
      InBox (x a) X → InBox (x a) tube →
      (a : ℝ) ≤ te ∧ InBox (x te) Xf ∧ (∀ y : Fin n → ℝ, InBox y tube → InBox y Tf) ∧
        (∀ t ∈ Icc (a : ℝ) te, InBox (x t) Tf) := by
  intro ts
  induction ts with
  | nil =>
    intro a X tube te Xf Tf h _ _ _ _ _ hx0 hxt
    simp only [odeRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨le_rfl, hx0, fun y hy => hy, fun t ht => ?_⟩
    have : t = a := le_antisymm ht.2 ht.1
    rw [this]; exact hxt
  | cons b ts ih =>
    intro a X tube te Xf Tf h hXw hXl hTw hTl hsol hx0 hxt
    simp only [odeRun] at h
    cases hlt : decide (a < b) with
    | false => rw [hlt] at h; simp at h
    | true =>
      rw [hlt] at h
      simp only [Bool.cond_true] at h
      have hab : a < b := of_decide_eq_true hlt
      have hab' : (a : ℝ) < b := by exact_mod_cast hab
      split at h
      · exact absurd h (by simp)
      · rename_i B X' hst
        -- the run from `b` needs `b ≤ te` first: get it from a weak induction on the rest
        have hrest := ih b X' (hullL tube B) te Xf Tf h
        -- need the solution on `[a, b]`; `b ≤ te` comes from the tail run
        have hbte : (b : ℝ) ≤ te := odeRun_le ts b X' (hullL tube B) te Xf Tf h
        have hsolab : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t :=
          fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩
        obtain ⟨hBw, hBl, hB, hX'w, hX'l, hxb⟩ := odeStep_sound hn hab' hst hXw hXl hsolab hx0
        obtain ⟨hHw, hHl, hHA, hHB⟩ := hullL_spec hTw hBw hTl hBl
        obtain ⟨-, hxe, hmono, htube⟩ := hrest hX'w hX'l hHw hHl
          (fun t ht => hsol t ⟨hab'.le.trans ht.1, ht.2⟩) hxb (hHB _ (hB b ⟨hab'.le, le_rfl⟩))
        refine ⟨hab'.le.trans hbte, hxe, fun y hy => hmono y (hHA y hy), fun t ht => ?_⟩
        rcases le_total t b with htb | htb
        · exact hmono _ (hHB _ (hB t ⟨ht.1, htb⟩))
        · exact htube t ⟨htb, ht.2⟩

end step

/-! ### The checker -/

omit [ExtTbl] [ExtSem] in
theorem boxes_length (bs : List (ℚ × ℚ)) : (boxes bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b t ih => simp [boxes, ih]

omit [ExtTbl] [ExtSem] in
theorem boxes_getD : ∀ (bs : List (ℚ × ℚ)) (i : Nat), i < bs.length →
    (boxes bs).getD i zeroK = KI.ofRatInterval (bs.getD i (0, 0)).1 (bs.getD i (0, 0)).2
  | [], _, h => by simp at h
  | b :: t, 0, _ => by simp [boxes]
  | b :: t, i + 1, h => by
    simp only [boxes, List.getD_cons_succ]
    exact boxes_getD t i (by simpa using h)

omit [ExtTbl] [ExtSem] in
theorem inBox_boxes {n : ℕ} {bs : List (ℚ × ℚ)} (hl : bs.length = n) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, ((bs.getD i (0, 0)).1 : ℝ) ≤ y i ∧ y i ≤ (bs.getD i (0, 0)).2) :
    InBox y (boxes bs) := fun i => by
  rw [boxes_getD bs i (by omega)]
  exact mem_ofRatIntervalK (hy i).1 (hy i).2

omit [ExtTbl] [ExtSem] in
theorem allInRat_sound {Ks : List KI} {bs : List (ℚ × ℚ)} (h : allInRat Ks bs = true)
    {n : ℕ} (hl : bs.length = n) {y : Fin n → ℝ} (hy : InBox y Ks) :
    ∀ i : Fin n, ((bs.getD i (0, 0)).1 : ℝ) ≤ y i ∧ y i ≤ (bs.getD i (0, 0)).2 := by
  simp only [allInRat, Bool.and_eq_true, List.all_eq_true, id] at h
  obtain ⟨hlen, hall⟩ := h
  have hKl : Ks.length = bs.length := Nat.eq_of_beq_eq_true hlen
  intro i
  have hi1 : (i : ℕ) < Ks.length := by omega
  have hi2 : (i : ℕ) < bs.length := by omega
  have hz : (i : ℕ) < (List.zipWith inRat Ks bs).length := by simp; omega
  have hr := hall _ (List.getElem_mem hz)
  rw [List.getElem_zipWith] at hr
  simp only [inRat, Bool.and_eq_true] at hr
  obtain ⟨⟨hw, hge⟩, hle⟩ := hr
  have hK : Ks.getD i zeroK = Ks[(i : ℕ)] := by simp [List.getD_eq_getElem?_getD, hi1]
  have hb : bs.getD i (0, 0) = bs[(i : ℕ)] := by simp [List.getD_eq_getElem?_getD, hi2]
  have hyi := hy i
  rw [hK] at hyi
  rw [hb]
  exact ⟨gGe_sound _ _ (wfK_wf hw) hge _ hyi, gLe_sound _ _ (wfK_wf hw) hle _ hyi⟩

/-- **Soundness of `odeCheck`.** If the checker accepts, then for **every** `x` solving
`x' = odeField fs t x` on `[t₀, t₁]` with `x(t₀)` in the initial box `bs0`:
`x(t₁)` lies in the box `goal`, and (when `tube ≠ []`) `x(t)` lies in `tube` for all
`t ∈ [t₀, t₁]`. -/
theorem ode_sound {fs : List IExpr} {ord iters : Nat} {t0 : ℚ} {bs0 : List (ℚ × ℚ)}
    {ts : List ℚ} {t1 : ℚ} {goal tube : List (ℚ × ℚ)}
    (h : odeCheck fs ord iters t0 bs0 ts t1 goal tube = true) {n : ℕ} (hn : fs.length = n)
    (x : ℝ → Fin n → ℝ)
    (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : ∀ i : Fin n, ((bs0.getD i (0, 0)).1 : ℝ) ≤ x t0 i ∧ x t0 i ≤ (bs0.getD i (0, 0)).2) :
    (∀ i : Fin n, ((goal.getD i (0, 0)).1 : ℝ) ≤ x t1 i ∧ x t1 i ≤ (goal.getD i (0, 0)).2) ∧
    (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, ∀ i : Fin n,
      ((tube.getD i (0, 0)).1 : ℝ) ≤ x t i ∧ x t i ≤ (tube.getD i (0, 0)).2) := by
  simp only [odeCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hlen, hglen⟩, h⟩ := h
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  have hgl : goal.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hglen
  split at h
  · exact absurd h (by simp)
  · rename_i te Xf Tf hrun
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hgoal⟩, htube⟩ := h
    have hwf := boxes_wf bs0
    have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
    have hxb := inBox_boxes hbl hx0
    obtain ⟨-, hxe, -, htb⟩ := odeRun_sound hn ord iters ts t0 _ _ te Xf Tf hrun hwf hl hwf hl
      hsol hxb hxb
    refine ⟨allInRat_sound hgoal hgl hxe, fun hne t ht => ?_⟩
    rcases htube with he | ht'
    · exact absurd (List.isEmpty_iff.1 he) hne
    · exact allInRat_sound ht'.2 (by rw [← hn]; exact Nat.eq_of_beq_eq_true ht'.1) (htb t ht)

/-! ### Certificate mode -/

omit [ExtTbl] [ExtSem] in
theorem subK_sound {R X : KI} (h : subK R X = true) :
    WF R ∧ WF X ∧ ∀ y : ℝ, y ∈ (toI R).toSet → y ∈ (toI X).toSet := by
  simp only [subK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hR, hX⟩, -⟩, -⟩, hxl⟩, hxh⟩, h1⟩, h2⟩ := h
  have hR' := wfK_wf hR
  have hX' := wfK_wf hX
  have n1 : (toF X.lo).isNaN = false := by rw [isNaN_toF hX'.1]; exact hxl
  have n2 : (toF X.hi).isNaN = false := by rw [isNaN_toF hX'.2]; exact hxh
  refine ⟨hR', hX', fun y hy => ?_⟩
  obtain ⟨⟨r1, hy1⟩, ⟨r2, hy2⟩⟩ := mem_toSet_iff_toE.1 hy
  simp only [toI] at r1 hy1 r2 hy2
  have c1 : toF X.lo ≤ toF R.lo := by
    have := le_toF hX'.1 hR'.1; rw [h1] at this; exact of_decide_eq_true this
  have c2 : toF R.hi ≤ toF X.hi := by
    have := le_toF hR'.2 hX'.2; rw [h2] at this; exact of_decide_eq_true this
  rw [float_le_iff_toE n1 r1] at c1
  rw [float_le_iff_toE r2 n2] at c2
  exact mem_toSet_of_toE n1 n2 (le_trans c1 hy1) (le_trans hy2 c2)

omit [ExtTbl] [ExtSem] in
theorem allSub_sound {R X : List KI} (h : allSub R X = true) {n : ℕ} (hl : R.length = n)
    {y : Fin n → ℝ} (hy : InBox y R) :
    X.length = n ∧ (∀ K ∈ X, WF K) ∧ InBox y X := by
  simp only [allSub, Bool.and_eq_true, List.all_eq_true, id] at h
  obtain ⟨hlen, hall⟩ := h
  have hXl : X.length = n := by rw [← hl]; exact (Nat.eq_of_beq_eq_true hlen).symm
  have hsub : ∀ i < n, subK (R.getD i zeroK) (X.getD i zeroK) = true := by
    intro i hi
    have hz : i < (List.zipWith subK R X).length := by simp; omega
    have hr := hall _ (List.getElem_mem hz)
    rw [List.getElem_zipWith] at hr
    simpa [List.getD_eq_getElem?_getD, show i < R.length by omega,
      show i < X.length by omega] using hr
  refine ⟨hXl, all_wf_of_getD fun i hi => (subK_sound (hsub i (by omega))).2.1,
    fun i => (subK_sound (hsub i i.2)).2.2 _ (hy i)⟩

section certrun

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

omit [ExtSem] in
theorem odeRunC_le {ord : Nat} :
    ∀ (ts : List ℚ) (cs : List (List KI × List KI)) (a : ℚ) (X : List KI) (te : ℚ)
      (Xf : List KI), odeRunC fs ord a X ts cs = some (te, Xf) → (a : ℝ) ≤ te := by
  intro ts
  induction ts with
  | nil =>
    intro cs a X te Xf h
    cases cs with
    | nil =>
      simp only [odeRunC, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1]
    | cons c cs => simp [odeRunC] at h
  | cons b ts ih =>
    intro cs a X te Xf h
    cases cs with
    | nil => simp [odeRunC] at h
    | cons c cs =>
      obtain ⟨B, X'⟩ := c
      simp only [odeRunC] at h
      cases hc : (decide (a < b) &&
          picardOK fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X B &&
          allSub (nextX fs ord (KI.ofRat a) (KI.ofRatInterval a b)
            (KI.ofRatInterval (b - a) (b - a)) X B) X') with
      | false => rw [hc] at h; simp at h
      | true =>
        rw [hc] at h
        simp only [Bool.cond_true] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hab : (a : ℝ) < b := by exact_mod_cast hc.1.1
        exact hab.le.trans (ih cs b X' te Xf h)

theorem odeRunC_sound (hn : fs.length = n) (ord : Nat) :
    ∀ (ts : List ℚ) (cs : List (List KI × List KI)) (a : ℚ) (X : List KI) (te : ℚ)
      (Xf : List KI), odeRunC fs ord a X ts cs = some (te, Xf) →
      (∀ K ∈ X, WF K) → X.length = n →
      (∀ t ∈ Icc (a : ℝ) te, HasDerivAt x (odeField fs t (x t)) t) → InBox (x a) X →
      InBox (x te) Xf ∧ ∀ t ∈ Icc (a : ℝ) te, t ≠ a → ∃ c ∈ cs, InBox (x t) c.1 := by
  intro ts
  induction ts with
  | nil =>
    intro cs a X te Xf h _ _ _ hx0
    cases cs with
    | nil =>
      simp only [odeRunC, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hx0, fun t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
    | cons c cs => simp [odeRunC] at h
  | cons b ts ih =>
    intro cs a X te Xf h hXw hXl hsol hx0
    cases cs with
    | nil => simp [odeRunC] at h
    | cons c cs =>
      obtain ⟨B, X'⟩ := c
      simp only [odeRunC] at h
      cases hc : (decide (a < b) &&
          picardOK fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X B &&
          allSub (nextX fs ord (KI.ofRat a) (KI.ofRatInterval a b)
            (KI.ofRatInterval (b - a) (b - a)) X B) X') with
      | false => rw [hc] at h; simp at h
      | true =>
        rw [hc] at h
        simp only [Bool.cond_true] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨habq, hP⟩, hS⟩ := hc
        have hab : (a : ℝ) < b := by exact_mod_cast habq
        have hbte : (b : ℝ) ≤ te := odeRunC_le ts cs b X' te Xf h
        have hsolab : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t :=
          fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩
        obtain ⟨hBw, hBl, hB⟩ := picard_sound hn hP hsolab hx0
        have hs := fun i : Fin n => nextXi_sound hn ord hab hXw hXl hBw hBl hsolab hx0 hB i
        have hNl : (nextX fs ord (KI.ofRat a) (KI.ofRatInterval a b)
            (KI.ofRatInterval (b - a) (b - a)) X B).length = n := by simp [nextX, hn]
        have hNx : InBox (x b) (nextX fs ord (KI.ofRat a) (KI.ofRatInterval a b)
            (KI.ofRatInterval (b - a) (b - a)) X B) := fun i => by
          rw [nextX_getD (by omega)]; exact (hs i).1
        obtain ⟨hX'l, hX'w, hxb⟩ := allSub_sound hS hNl hNx
        obtain ⟨hxe, htube⟩ := ih cs b X' te Xf h hX'w hX'l
          (fun t ht => hsol t ⟨hab.le.trans ht.1, ht.2⟩) hxb
        refine ⟨hxe, fun t ht _ => ?_⟩
        rcases le_or_gt t b with htb | htb
        · exact ⟨(B, X'), List.mem_cons_self .., hB t ⟨ht.1, htb⟩⟩
        · obtain ⟨c, hc, hct⟩ := htube t ⟨htb.le, ht.2⟩ (ne_of_gt htb)
          exact ⟨c, List.mem_cons_of_mem _ hc, hct⟩

end certrun

/-- **Soundness of `odeCheckC`** (certificate mode, for `decide +kernel`): same conclusion as
`ode_sound`. -/
theorem odeC_sound {fs : List IExpr} {ord : Nat} {t0 : ℚ} {bs0 : List (ℚ × ℚ)}
    {ts : List ℚ} {cs : List (List KI × List KI)} {t1 : ℚ} {goal tube : List (ℚ × ℚ)}
    (h : odeCheckC fs ord t0 bs0 ts cs t1 goal tube = true) {n : ℕ} (hn : fs.length = n)
    (x : ℝ → Fin n → ℝ)
    (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : ∀ i : Fin n, ((bs0.getD i (0, 0)).1 : ℝ) ≤ x t0 i ∧ x t0 i ≤ (bs0.getD i (0, 0)).2) :
    (∀ i : Fin n, ((goal.getD i (0, 0)).1 : ℝ) ≤ x t1 i ∧ x t1 i ≤ (goal.getD i (0, 0)).2) ∧
    (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, ∀ i : Fin n,
      ((tube.getD i (0, 0)).1 : ℝ) ≤ x t i ∧ x t i ≤ (tube.getD i (0, 0)).2) := by
  simp only [odeCheckC, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hlen, hglen⟩, htube⟩, h⟩ := h
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  have hgl : goal.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hglen
  split at h
  · exact absurd h (by simp)
  · rename_i te Xf hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hgoal⟩ := h
    have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
    have hxb := inBox_boxes hbl hx0
    obtain ⟨hxe, htb⟩ := odeRunC_sound hn ord ts cs t0 _ te Xf hrun (boxes_wf bs0) hl hsol hxb
    refine ⟨allInRat_sound hgoal hgl hxe, fun hne t ht => ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at htube
    rcases htube with he | ⟨⟨htl, h0⟩, hall⟩
    · exact absurd (List.isEmpty_iff.1 he) hne
    · have htl' : tube.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true htl
      rcases eq_or_ne t t0 with rfl | hne'
      · exact allInRat_sound h0 htl' hxb
      · obtain ⟨c, hc, hct⟩ := htb t ht hne'
        exact allInRat_sound (hall c hc) htl' hct

/-! ### Second-order equations -/

/-- `y'' = g(t, y, y')` (`g` over `var 0 = t`, `var 1 = y`, `var 2 = y'`) as the first-order
system for the state `(y, y')`. -/
def ode2Fs (g : IExpr) : List IExpr := [.var 2, g]

/-- A solution of `y'' = g(t, y, y')` gives a solution `t ↦ ![y t, y' t]` of `ode2Fs g`. -/
theorem ode2_field {g : IExpr} {y v : ℝ → ℝ} {t : ℝ} (hy : HasDerivAt y (v t) t)
    (hv : HasDerivAt v (g.denote [t, y t, v t]) t) :
    HasDerivAt (fun s => ![y s, v s]) (odeField (ode2Fs g) t ![y t, v t]) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [odeField, ode2Fs, IExpr.denote] using hy
  · simpa [odeField, ode2Fs, IExpr.denote] using hv

end RealFP
