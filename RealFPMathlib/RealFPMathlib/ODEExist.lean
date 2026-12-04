/-
Existence and uniqueness for checked Lohner enclosures (`lohCheckV`), via Mathlib's
Picard–Lindelöf theorem (`IsPicardLindelof`) and `ODE_solution_unique_of_mem_Icc_right`.
The Lipschitz constant comes from a checked bound on the Jacobian over the tube (`lipOK`).
-/
import RealFPMathlib.ODELohner
import Mathlib.Analysis.ODE.ExistUnique

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Set Metric

noncomputable section

namespace RealFP

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem]

/-- `y` lies in the rational box `bs`. -/
def InRatBox {n : ℕ} (y : Fin n → ℝ) (bs : List (ℚ × ℚ)) : Prop :=
  ∀ i : Fin n, ((bs.getD i (0, 0)).1 : ℝ) ≤ y i ∧ y i ≤ (bs.getD i (0, 0)).2

omit [ExtTbl] [ExtSem] in
theorem inRat_sound' {K : KI} {b : ℚ × ℚ} (h : inRat K b = true) {y : ℝ}
    (hy : y ∈ (toI K).toSet) : (b.1 : ℝ) ≤ y ∧ y ≤ b.2 := by
  have h1 : allInRat [K] [b] = true := by simp [allInRat, h]
  have := allInRat_sound h1 (n := 1) rfl (y := fun _ => y) (fun i => by
    have : (i : ℕ) = 0 := by omega
    simpa [List.getD_eq_getElem?_getD, this] using hy)
  simpa using this 0

/-! ### Clamping -/

/-- Clamp `y` into `[lo, hi]`. -/
def clampR (lo hi y : ℝ) : ℝ := max lo (min hi y)

omit [ExtTbl] [ExtSem] in
theorem clampR_mem {lo hi : ℝ} (hlh : lo ≤ hi) (y : ℝ) :
    lo ≤ clampR lo hi y ∧ clampR lo hi y ≤ hi :=
  ⟨le_max_left _ _, max_le hlh (min_le_left _ _)⟩

omit [ExtTbl] [ExtSem] in
theorem clampR_eq {lo hi y : ℝ} (h1 : lo ≤ y) (h2 : y ≤ hi) : clampR lo hi y = y := by
  simp [clampR, h1, h2]

omit [ExtTbl] [ExtSem] in
theorem clampR_lip (lo hi y z : ℝ) : |clampR lo hi y - clampR lo hi z| ≤ |y - z| := by
  have h1 : |min hi y - min hi z| ≤ |y - z| := by
    have := abs_min_sub_min_le_max hi y hi z
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
  unfold clampR
  rw [max_comm lo, max_comm lo]
  exact (abs_max_sub_max_le_abs _ _ _).trans h1

omit [ExtTbl] [ExtSem] in
theorem continuous_clampR (lo hi : ℝ) : Continuous (clampR lo hi) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Clamp every coordinate into the rational box `bs`. -/
def clampV {n : ℕ} (bs : List (ℚ × ℚ)) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => clampR ((bs.getD i (0, 0)).1 : ℝ) ((bs.getD i (0, 0)).2 : ℝ) (y i)

section exu

variable {fs : List IExpr} {n : ℕ}

omit [ExtSem] in
theorem lipOK_spec (hn : fs.length = n) {t0 t1 : ℚ} {tube : List (ℚ × ℚ)} {M L : ℚ}
    (h : lipOK fs t0 t1 tube M L = true) :
    tube.length = n ∧ (t0 : ℝ) ≤ t1 ∧ ∀ i : Fin n,
      domOK (KI.ofRatInterval t0 t1 :: boxes tube) (fs.getD i (.rat 0)) = true ∧
      inRat (evalK (KI.ofRatInterval t0 t1 :: boxes tube) (fs.getD i (.rat 0))) (-L, L) = true ∧
      ∀ j : Fin n, inRat (evalK (KI.ofRatInterval t0 t1 :: boxes tube)
        ((fs.getD i (.rat 0)).deriv ((j : ℕ) + 1))) (-M, M) = true := by
  simp only [lipOK, evalKO_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨htl, hle⟩, hall⟩ := h
  refine ⟨by rw [← hn]; exact Nat.eq_of_beq_eq_true htl, by exact_mod_cast hle, fun i => ?_⟩
  have hi : (i : ℕ) < fs.length := by omega
  have hmem : fs.getD i (.rat 0) ∈ fs := by
    have : fs.getD i (.rat 0) = fs[(i : ℕ)] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [this]; exact List.getElem_mem hi
  obtain ⟨⟨hd, hb⟩, hj⟩ := hall _ hmem
  exact ⟨hd, hb, fun j => hj j (by omega)⟩

omit [ExtTbl] [ExtSem] in
theorem tube_env {t0 t1 : ℚ} {tube : List (ℚ × ℚ)} (htl : tube.length = n) {t : ℝ}
    (ht : t ∈ Icc (t0 : ℝ) t1) {y : Fin n → ℝ} (hy : InRatBox y tube) :
    (∀ K ∈ KI.ofRatInterval t0 t1 :: boxes tube, WF K) ∧
    List.Forall₂ (fun x X => x ∈ (toI X).toSet) (t :: List.ofFn y)
      (KI.ofRatInterval t0 t1 :: boxes tube) := by
  refine ⟨fun K hK => ?_, List.Forall₂.cons (mem_ofRatIntervalK ht.1 ht.2)
    (forall2_ofFn (by rw [boxes_length, htl]) (inBox_boxes htl hy))⟩
  rcases List.mem_cons.1 hK with rfl | hK
  · exact (ofRatInterval_toI _ _).2
  · exact boxes_wf tube K hK

/-- The field is bounded by `L` on `[t0, t1] × tube`. -/
theorem field_le (hn : fs.length = n) {t0 t1 : ℚ} {tube : List (ℚ × ℚ)} {M L : ℚ}
    (h : lipOK fs t0 t1 tube M L = true) {t : ℝ} (ht : t ∈ Icc (t0 : ℝ) t1)
    {y : Fin n → ℝ} (hy : InRatBox y tube) (i : Fin n) : |odeField fs t y i| ≤ L := by
  obtain ⟨htl, -, hs⟩ := lipOK_spec hn h
  obtain ⟨hw, hxs⟩ := tube_env htl ht hy
  have hm := memK hw hxs (fs.getD i (.rat 0))
  have := inRat_sound' (hs i).2.1 hm.1
  simp only [Rat.cast_neg] at this
  exact abs_le.2 ⟨this.1, this.2⟩

/-- Coordinatewise Lipschitz bound `n·M` on the tube (mean value theorem with the checked
Jacobian bounds). -/
theorem field_lip (hn : fs.length = n) {t0 t1 : ℚ} {tube : List (ℚ × ℚ)} {M L : ℚ}
    (h : lipOK fs t0 t1 tube M L = true) {t : ℝ} (ht : t ∈ Icc (t0 : ℝ) t1)
    {y z : Fin n → ℝ} (hy : InRatBox y tube) (hz : InRatBox z tube) (i : Fin n) :
    |odeField fs t y i - odeField fs t z i| ≤ n * M * dist y z := by
  obtain ⟨htl, -, hs⟩ := lipOK_spec hn h
  have hEl : (boxes tube).length = n := by rw [boxes_length, htl]
  obtain ⟨d, hd, hdiff⟩ := mvt_shift (boxes_wf tube) hEl (ofRatInterval_toI t0 t1).2 (hs i).1
    (mem_ofRatIntervalK ht.1 ht.2) (inBox_boxes htl hz) (inBox_boxes htl hy)
  simp only [odeField]
  rw [hdiff]
  calc |∑ j : Fin n, d j * (y j - z j)| ≤ ∑ j : Fin n, |d j * (y j - z j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, M * dist y z := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have h1 := inRat_sound' ((hs i).2.2 j) (hd j)
        simp only [Rat.cast_neg] at h1
        have hdj : |d j| ≤ M := abs_le.2 ⟨h1.1, h1.2⟩
        have hyz : |y j - z j| ≤ dist y z := by
          rw [← Real.dist_eq]; exact dist_le_pi_dist y z j
        exact mul_le_mul hdj hyz (abs_nonneg _) ((abs_nonneg _).trans hdj)
    _ = n * M * dist y z := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- **Lipschitz on the tube** (from the checked Jacobian bound). -/
theorem field_lipschitzOn (hn : fs.length = n) {t0 t1 : ℚ} {tube : List (ℚ × ℚ)} {M L : ℚ}
    (h : lipOK fs t0 t1 tube M L = true) {t : ℝ} (ht : t ∈ Icc (t0 : ℝ) t1) :
    LipschitzOnWith (Real.toNNReal (n * M)) (odeField (n := n) fs t)
      {y : Fin n → ℝ | InRatBox y tube} := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq]
  exact (field_lip hn h ht hy hz i).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)

/-! ### Solutions that follow the field only inside the tube -/

variable {x : ℝ → Fin n → ℝ}

/-- `euler_mem` with continuity on `[a, τ]` and the ODE only on `(a, τ)`. -/
theorem euler_mem' {a b : ℚ} {B : List KI} (hBl : B.length = n) (hBw : ∀ K ∈ B, WF K)
    {τ : ℝ} (haτ : (a : ℝ) < τ) (hτb : τ ≤ b) {Sl Sh : ℚ} (hS1 : (Sl : ℝ) ≤ τ - a)
    (hS2 : τ - a ≤ (Sh : ℝ)) (hcont : ContinuousOn x (Icc (a : ℝ) τ))
    (hder : ∀ t ∈ Ioo (a : ℝ) τ, HasDerivAt x (odeField fs t (x t)) t)
    (hB : ∀ ξ ∈ Ioo (a : ℝ) τ, InBox (x ξ) B) (i : Fin n) {Xi : KI} (hXi : WF Xi)
    (hx0 : x a i ∈ (toI Xi).toSet) :
    x τ i ∈ (toI (evalK [KI.ofRatInterval Sl Sh, Xi, fBox fs (KI.ofRatInterval a b) B i]
      eulerE)).toSet := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => x s i)
    (fun s => (fs.getD i (.rat 0)).denote (s :: List.ofFn (x s))) haτ
    (fun s hs => ((continuous_apply i).continuousAt).comp_continuousWithinAt (hcont s hs))
    (fun s hs => coord_deriv (hder s hs) i)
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
  rw [e] at hm; exact hm.1

/-- **Picard inclusion, conditional form.** If `x` is continuous on `[a, b]`, starts in `X`,
and follows the field wherever it is in `B`, then it stays in `B` on `[a, b]`. -/
theorem picard_stay (hn : fs.length = n) {a b : ℚ} {X B : List KI}
    (hP : picardOK fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X B = true)
    (hcont : ContinuousOn x (Icc (a : ℝ) b))
    (hsol : ∀ t ∈ Icc (a : ℝ) b, InBox (x t) B → HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InBox (x a) X) : ∀ t ∈ Icc (a : ℝ) b, InBox (x t) B := by
  obtain ⟨-, hBl, hP⟩ := picardOK_spec hP
  rw [hn] at hBl
  have hBw : ∀ K ∈ B, WF K := all_wf_of_getD fun i hi => (inK_sound (hP i (by omega)).1).2.1
  set U := {y : Fin n → ℝ | ∀ i : Fin n, IntB (B.getD i zeroK) (y i)} with hUdef
  have hUB : ∀ y ∈ U, InBox y B := fun y hy i =>
    (inK_sound (hP i (by omega)).1).2.2.2 _ (hy i)
  have key : ∀ τ ∈ Icc (a : ℝ) b, (∀ ξ ∈ Ioo (a : ℝ) τ, InBox (x ξ) B) → x τ ∈ U := by
    intro τ hτ hB i
    have hi : (i : ℕ) < fs.length := by omega
    obtain ⟨hin, hstep⟩ := hP i hi
    rcases eq_or_lt_of_le hτ.1 with h | h
    · rw [← h]; exact (inK_sound hin).2.2.1 _ (hx0 i)
    · have hm := euler_mem' (fs := fs) hBl hBw h hτ.2 (Sl := 0) (Sh := b - a)
        (by push_cast; linarith) (by push_cast; linarith [hτ.2])
        (hcont.mono (Icc_subset_Icc_right hτ.2))
        (fun t ht => hsol t ⟨ht.1.le, ht.2.le.trans hτ.2⟩ (hB t ht)) hB i
        (inK_sound hin).1 (hx0 i)
      exact (inK_sound hstep).2.2.1 _ hm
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

omit [ExtSem] in
theorem lohStepOK_picard {D : LohData} {a b : ℚ} {X R : List KI} {c : List ℚ}
    {A : List (List ℚ)} {s : LStep} (hck : lohStepOK fs D a b X c A R s = true) :
    picardOK fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X s.1 = true := by
  obtain ⟨B, X', R', c', A', Ai'⟩ := s
  simp only [lohStepOK, picardOKO_eq, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hP⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hck
  exact hP

/-- **The run, conditional form.** A continuous `x` that follows the field wherever `P` holds,
where every a priori box of the certificate lies in `P`, follows the field on the whole run. -/
theorem lohRunV_follow (hn : fs.length = n) {p : ℕ} (hp : 0 < p) {hs : List ℚ}
    (P : (Fin n → ℝ) → Prop) :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI), lohRunV fs (hs.map (lohData fs p)) hs a X c A R cs = some (te, Xf) →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      ContinuousOn x (Icc (a : ℝ) te) →
      (∀ t ∈ Icc (a : ℝ) te, P (x t) → HasDerivAt x (odeField fs t (x t)) t) →
      (∀ s ∈ cs, ∀ y : Fin n → ℝ, InBox y s.2.1 → P y) → P (x a) →
      InBox (x a) X → AffIn (x a) c A R →
      ∀ t ∈ Icc (a : ℝ) te, HasDerivAt x (odeField fs t (x t)) t := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R te Xf hr _ _ _ _ hsol _ hPa _ _ t ht
    simp only [lohRunV, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have : t = a := le_antisymm ht.2 ht.1
    subst this
    exact hsol _ ht hPa
  | cons ks cs ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R te Xf hr hXw hXl hRw hcont hsol hPs _ hx0 haff
    simp only [lohRunV] at hr
    cases hc : (Nat.blt k hs.length && lohStepOK fs ((hs.map (lohData fs p)).getD k lohDefault)
        a (a + hs.getD k 0) X c A R s) with
    | false => rw [hc] at hr; simp at hr
    | true =>
      rw [hc] at hr
      simp only [Bool.cond_true] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨hk, hc⟩ := hc
      rw [lohDs_getD hk] at hc
      set h := hs.getD k 0 with hhd
      have hbte : ((a + h : ℚ) : ℝ) ≤ te := lohRunV_le cs _ _ _ _ _ te Xf hr
      have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
      have hPs0 : ∀ y : Fin n → ℝ, InBox y s.1 → P y := hPs (k, s) List.mem_cons_self
      have hB := picard_stay hn (lohStepOK_picard hc) (hcont.mono (Icc_subset_Icc_right hbte))
        (fun t ht hb => hsol t ⟨ht.1, ht.2.trans hbte⟩ (hPs0 _ hb)) hx0
      have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
        fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩ (hPs0 _ (hB t ht))
      obtain ⟨-, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
        lohStep_sound hn hp hh hc hsolab hXw hXl hRw hx0 haff
      have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
        obtain ⟨B, X', R', c', A', Ai'⟩ := s
        simp only [lohStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact_mod_cast hc.1.1.1.1.1.1.1.1.le
      have hrest := ih _ _ _ _ _ te Xf hr hX'w hX'l hR'w
        (hcont.mono (Icc_subset_Icc_left hab)) (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩)
        (fun s hs => hPs s (List.mem_cons_of_mem _ hs))
        (hPs0 _ (hB _ ⟨hab, le_rfl⟩)) hxb haff'
      intro t ht
      rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb | htb
      · exact hsolab t ⟨ht.1, htb⟩
      · exact hrest t ⟨htb.le, ht.2⟩

/-- **Follow the field.** If `lohCheckV` passes with a tube, a continuous `x` with `x(t₀)` in
`bs0` that follows the field wherever it is in the tube solves the ODE on all of `[t₀, t1]`. -/
theorem lohV_follow {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)}
    (hc : lohCheckV fs p t0 hs bs0 cs t1 goal tube = true) (hne : tube ≠ [])
    (hn : fs.length = n) (hcont : ContinuousOn x (Icc (t0 : ℝ) t1))
    (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube → HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t := by
  simp only [lohCheckV, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hlen, -⟩, hp⟩, htube⟩, hc⟩ := hc
  have hp' : 0 < p := by rwa [Nat.blt_eq] at hp
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at htube
  rcases htube with he | ⟨⟨htl, h0⟩, hall⟩
  · exact absurd (List.isEmpty_iff.1 he) hne
  have htl' : tube.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true htl
  split at hc
  · exact absurd hc (by simp)
  · rename_i te Xf hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, -⟩ := hc
    have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
    have hxb := inBox_boxes hbl hx0
    rw [hn] at hrun
    exact lohRunV_follow hn hp' (fun y => InRatBox y tube) cs t0 _ _ _ _ te Xf hrun
      (boxes_wf bs0) hl (boxes_wf _) hcont hsol
      (fun s hs y hy => allInRat_sound (hall s hs) htl' hy) (allInRat_sound h0 htl' hxb)
      hxb (lohInit hbl hx0)

/-! ### Uniqueness and existence -/

/-- **Uniqueness.** If `lohCheckV` passes with a tube and the Jacobian bound `lipOK` holds on
the tube, two solutions on `[t₀, t1]` with the same start in `bs0` agree on `[t₀, t1]`. -/
theorem lohV_unique {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : lohCheckV fs p t0 hs bs0 cs t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x y : ℝ → Fin n → ℝ)
    (hx : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hy : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t)
    (hx0 : InRatBox (x t0) bs0) (heq : x t0 = y t0) : EqOn x y (Icc (t0 : ℝ) t1) := by
  have hxt := (lohV_sound hc hn x hx hx0).2 hne
  have hyt := (lohV_sound hc hn y hy (heq ▸ hx0)).2 hne
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => {z | InRatBox z tube})
    (v := fun t => odeField fs t)
    (fun t ht => field_lipschitzOn hn hL (Ico_subset_Icc_self ht))
    (fun t ht => (hx t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hxt t (Ico_subset_Icc_self ht))
    (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hyt t (Ico_subset_Icc_self ht)) heq

/-- The field with time clamped to `[t0, t1]` and the state clamped to the tube. -/
def clampField (fs : List IExpr) (t0 t1 : ℚ) (tube : List (ℚ × ℚ)) (t : ℝ) (y : Fin n → ℝ) :
    Fin n → ℝ :=
  odeField fs (clampR t0 t1 t) (clampV tube y)

/-- **Existence.** If `lohCheckV` passes with a tube and `lipOK` holds on the tube, then for
every `x₀` in `bs0` there is a solution on `[t₀, t1]` with `x(t₀) = x₀`. -/
theorem lohV_exists {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : lohCheckV fs p t0 hs bs0 cs t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t := by
  obtain ⟨htl, ht01, hs⟩ := lipOK_spec hn hL
  -- `x0` is in the tube, so the tube is a nonempty box
  have hx0t : InRatBox x0 tube := by
    simp only [lohCheckV, Bool.and_eq_true, Bool.or_eq_true] at hc
    rcases hc.1.2 with he | ⟨⟨_, h0⟩, _⟩
    · exact absurd (List.isEmpty_iff.1 he) hne
    · have hbl : bs0.length = n := by
        rw [← hn]; exact Nat.eq_of_beq_eq_true hc.1.1.1.1
      exact allInRat_sound h0 htl (inBox_boxes hbl hx0)
  have hlh : ∀ i : Fin n, ((tube.getD i (0, 0)).1 : ℝ) ≤ (tube.getD i (0, 0)).2 :=
    fun i => (hx0t i).1.trans (hx0t i).2
  set g := clampField (n := n) fs t0 t1 tube with hg
  have hcT : ∀ t : ℝ, clampR t0 t1 t ∈ Icc (t0 : ℝ) t1 := fun t => clampR_mem ht01 t
  have hcV : ∀ y : Fin n → ℝ, InRatBox (clampV tube y) tube := fun y i => clampR_mem (hlh i) _
  have hcVd : ∀ y z : Fin n → ℝ, dist (clampV tube y) (clampV tube z) ≤ dist y z := by
    intro y z
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    rw [Real.dist_eq]
    exact (clampR_lip _ _ _ _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist y z i)
  set K := Real.toNNReal (n * M) with hK
  set Ln := Real.toNNReal L with hLn
  have hglip : ∀ t, LipschitzWith K (g t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 fun i => ?_
    rw [Real.dist_eq]
    have h1 := field_lip hn hL (hcT t) (hcV y) (hcV z) i
    calc |g t y i - g t z i| ≤ n * M * dist (clampV tube y) (clampV tube z) := h1
      _ ≤ K * dist (clampV tube y) (clampV tube z) :=
          mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
      _ ≤ K * dist y z := mul_le_mul_of_nonneg_left (hcVd y z) (NNReal.coe_nonneg _)
  have hgcont : ∀ y : Fin n → ℝ, Continuous fun t => g t y := by
    intro y
    refine continuous_pi fun i => continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨hw, hxs⟩ := tube_env htl (hcT t) (hcV y)
    have hd := hasDerivAt_box hw hxs (i := 0) (by simp) (hs i).1
      (by simpa using mem_ofRatIntervalK (hcT t).1 (hcT t).2)
    simp only [List.set_cons_zero] at hd
    have hF : ContinuousAt (fun s => (fs.getD i (.rat 0)).denote (s :: List.ofFn (clampV tube y)))
        (clampR t0 t1 t) := hd.continuousAt
    exact hF.comp (continuous_clampR _ _).continuousAt
  have hgle : ∀ t y, ‖g t y‖ ≤ Ln := by
    intro t y
    refine (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (field_le hn hL (hcT t) (hcV y) i).trans (Real.le_coe_toNNReal _)
  have hT : (t0 : ℝ) ∈ Icc ((t0 : ℝ) - 1) (t1 + 1) := ⟨by linarith, by linarith⟩
  set a : NNReal := Ln * ⟨(t1 : ℝ) - t0 + 1, by linarith⟩ with ha
  have hPL : IsPicardLindelof g (tmin := (t0 : ℝ) - 1) (tmax := (t1 : ℝ) + 1) ⟨t0, hT⟩ x0
      a 0 Ln K := by
    refine ⟨fun t _ => (hglip t).lipschitzOnWith, fun y _ => (hgcont y).continuousOn,
      fun t _ y _ => hgle t y, ?_⟩
    have hm : max ((t1 : ℝ) + 1 - t0) (t0 - (t0 - 1)) = t1 - t0 + 1 := by
      rw [max_eq_left (by linarith)]; ring
    simp only [ha, NNReal.coe_zero, sub_zero, hm]
    exact le_rfl
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hαd : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt α (g t (α t)) t := fun t ht =>
    (hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  refine ⟨α, hα0, ?_⟩
  refine lohV_follow hc hne hn (fun t ht => (hαd t ht).continuousAt.continuousWithinAt)
    (fun t ht hin => ?_) (by rw [show α t0 = x0 from hα0]; exact hx0)
  have e1 : clampR t0 t1 t = t := clampR_eq ht.1 ht.2
  have e2 : clampV tube (α t) = α t := funext fun i => clampR_eq (hin i).1 (hin i).2
  have := hαd t ht
  simp only [hg, clampField, e1, e2] at this
  exact this

/-- **Existence, uniqueness and enclosure.** If `lohCheckV` passes with a tube and `lipOK` holds
on the tube, then for every `x₀` in `bs0` there is a solution `x` of `x' = f(t, x)` on
`[t₀, t1]` with `x(t₀) = x₀`; it stays in the tube, `x(t1)` is in `goal`, and every solution on
`[t₀, t1]` with the same start equals `x` on `[t₀, t1]`. -/
theorem lohV_exists_unique {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : lohCheckV fs p t0 hs bs0 cs t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) := by
  obtain ⟨x, hx0', hx⟩ := lohV_exists hc hne hL hn x0 hx0
  have hxs : InRatBox (x t0) bs0 := by rw [hx0']; exact hx0
  obtain ⟨hg, ht⟩ := lohV_sound hc hn x hx hxs
  refine ⟨x, hx0', hx, hg, ht hne, fun y hy hy0 => ?_⟩
  exact lohV_unique hc hne hL hn y x hy hx (by rw [hy0]; exact hx0) (by rw [hy0, hx0'])

end exu

end RealFP
