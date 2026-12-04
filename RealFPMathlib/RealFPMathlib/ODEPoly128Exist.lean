/-
Existence and uniqueness for the double-double polynomial-field checker `lohCheckPD`, as
`ODEPolyExist.lean` does for `lohCheckP` (Picard–Lindelöf on the clamped field, `lipOK` for the
Lipschitz constant).
-/
import RealFPMathlib.ODEExist
import RealFPMathlib.ODEPoly128

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Set Metric

noncomputable section

namespace RealFP

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem]

section exuPD

variable {fs : List IExpr} {n : ℕ}

variable {x : ℝ → Fin n → ℝ}

omit [ExtSem] in
theorem lohStepOKPD_picard {D : LohDataPD} {a b : ℚ} {X R : List KI} {c : List ℚ}
    {A : List (List ℚ)} {s : LStep} (hck : lohStepOKPD fs D a b X c A R s = true) :
    picardOK fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X s.1 = true := by
  obtain ⟨B, X', R', c', A', Ai'⟩ := s
  simp only [lohStepOKPD, picardOKO_eq, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hP⟩, _⟩, _⟩, _⟩ := hck
  exact hP

/-- **The run, conditional form.** A continuous `x` that follows the field wherever `P` holds,
where every a priori box of the certificate lies in `P`, follows the field on the whole run. -/
theorem lohRunPD_follow (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p : ℕ} (hp : 0 < p) {hs : List ℚ}
    (P : (Fin n → ℝ) → Prop) :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI), lohRunPD fs (hs.map (lohDataPDL n (liePolys F p) p)) hs a X c A R cs = some (te, Xf) →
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
    simp only [lohRunPD, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have : t = a := le_antisymm ht.2 ht.1
    subst this
    exact hsol _ ht hPa
  | cons ks cs ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R te Xf hr hXw hXl hRw hcont hsol hPs _ hx0 haff
    simp only [lohRunPD] at hr
    cases hc : (Nat.blt k hs.length && lohStepOKPD fs
        ((hs.map (lohDataPDL n (liePolys F p) p)).getD k lohDefaultPD)
        a (a + hs.getD k 0) X c A R s) with
    | false => rw [hc] at hr; simp at hr
    | true =>
      rw [hc] at hr
      simp only [Bool.cond_true] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨hk, hc⟩ := hc
      rw [lohDsPD_getD hk] at hc
      set h := hs.getD k 0 with hhd
      have hbte : ((a + h : ℚ) : ℝ) ≤ te := lohRunPD_le cs _ _ _ _ _ te Xf hr
      have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
      have hPs0 : ∀ y : Fin n → ℝ, InBox y s.1 → P y := hPs (k, s) List.mem_cons_self
      have hB := picard_stay hn (lohStepOKPD_picard hc) (hcont.mono (Icc_subset_Icc_right hbte))
        (fun t ht hb => hsol t ⟨ht.1, ht.2.trans hbte⟩ (hPs0 _ hb)) hx0
      have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
        fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩ (hPs0 _ (hB t ht))
      obtain ⟨-, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
        lohStepPD_sound hn hF hp hh hc hsolab hXw hXl hRw hx0 haff
      have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
        obtain ⟨B, X', R', c', A', Ai'⟩ := s
        simp only [lohStepOKPD, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact_mod_cast hc.1.1.1.1.1.1.le
      have hrest := ih _ _ _ _ _ te Xf hr hX'w hX'l hR'w
        (hcont.mono (Icc_subset_Icc_left hab)) (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩)
        (fun s hs => hPs s (List.mem_cons_of_mem _ hs))
        (hPs0 _ (hB _ ⟨hab, le_rfl⟩)) hxb haff'
      intro t ht
      rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb | htb
      · exact hsolab t ⟨ht.1, htb⟩
      · exact hrest t ⟨htb.le, ht.2⟩

/-- **Follow the field.** If `lohCheckPD` passes with a tube, a continuous `x` with `x(t₀)` in
`bs0` that follows the field wherever it is in the tube solves the ODE on all of `[t₀, t1]`. -/
theorem lohPD_follow {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)}
    (hc : lohCheckPD fs p t0 hs bs0 cs t1 goal tube = true) (hne : tube ≠ [])
    (hn : fs.length = n) (hcont : ContinuousOn x (Icc (t0 : ℝ) t1))
    (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube → HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t := by
  simp only [lohCheckPD, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hlen, -⟩, hp⟩, htube⟩, hc⟩ := hc
  have hp' : 0 < p := by rwa [Nat.blt_eq] at hp
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at htube
  rcases htube with he | ⟨⟨htl, h0⟩, hall⟩
  · exact absurd (List.isEmpty_iff.1 he) hne
  have htl' : tube.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true htl
  split at hc
  · exact absurd hc (by simp)
  rename_i Ds hDs
  obtain ⟨F, hF, rfl⟩ := lohDatasPD_some hDs
  split at hc
  · exact absurd hc (by simp)
  · rename_i te Xf hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, -⟩ := hc
    have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
    have hxb := inBox_boxes hbl hx0
    rw [hn] at hrun
    exact lohRunPD_follow hn hF hp' (fun y => InRatBox y tube) cs t0 _ _ _ _ te Xf hrun
      (boxes_wf bs0) hl (boxes_wf _) hcont hsol
      (fun s hs y hy => allInRat_sound (hall s hs) htl' hy) (allInRat_sound h0 htl' hxb)
      hxb (lohInit hbl hx0)

/-! ### Uniqueness and existence -/

/-- **Uniqueness.** If `lohCheckPD` passes with a tube and the Jacobian bound `lipOK` holds on
the tube, two solutions on `[t₀, t1]` with the same start in `bs0` agree on `[t₀, t1]`. -/
theorem lohPD_unique {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : lohCheckPD fs p t0 hs bs0 cs t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x y : ℝ → Fin n → ℝ)
    (hx : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hy : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t)
    (hx0 : InRatBox (x t0) bs0) (heq : x t0 = y t0) : EqOn x y (Icc (t0 : ℝ) t1) := by
  have hxt := (lohPD_sound hn hc x hx hx0).2 hne
  have hyt := (lohPD_sound hn hc y hy (heq ▸ hx0)).2 hne
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => {z | InRatBox z tube})
    (v := fun t => odeField fs t)
    (fun t ht => field_lipschitzOn hn hL (Ico_subset_Icc_self ht))
    (fun t ht => (hx t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hxt t (Ico_subset_Icc_self ht))
    (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hyt t (Ico_subset_Icc_self ht)) heq

/-- **Existence.** If `lohCheckPD` passes with a tube and `lipOK` holds on the tube, then for
every `x₀` in `bs0` there is a solution on `[t₀, t1]` with `x(t₀) = x₀`. -/
theorem lohPD_exists {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : lohCheckPD fs p t0 hs bs0 cs t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t := by
  obtain ⟨htl, ht01, hs⟩ := lipOK_spec hn hL
  -- `x0` is in the tube, so the tube is a nonempty box
  have hx0t : InRatBox x0 tube := by
    simp only [lohCheckPD, Bool.and_eq_true, Bool.or_eq_true] at hc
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
  refine lohPD_follow hc hne hn (fun t ht => (hαd t ht).continuousAt.continuousWithinAt)
    (fun t ht hin => ?_) (by rw [show α t0 = x0 from hα0]; exact hx0)
  have e1 : clampR t0 t1 t = t := clampR_eq ht.1 ht.2
  have e2 : clampV tube (α t) = α t := funext fun i => clampR_eq (hin i).1 (hin i).2
  have := hαd t ht
  simp only [hg, clampField, e1, e2] at this
  exact this

/-- **Existence, uniqueness and enclosure.** If `lohCheckPD` passes with a tube and `lipOK` holds
on the tube, then for every `x₀` in `bs0` there is a solution `x` of `x' = f(t, x)` on
`[t₀, t1]` with `x(t₀) = x₀`; it stays in the tube, `x(t1)` is in `goal`, and every solution on
`[t₀, t1]` with the same start equals `x` on `[t₀, t1]`. -/
theorem lohPD_exists_unique {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : lohCheckPD fs p t0 hs bs0 cs t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) := by
  obtain ⟨x, hx0', hx⟩ := lohPD_exists hc hne hL hn x0 hx0
  have hxs : InRatBox (x t0) bs0 := by rw [hx0']; exact hx0
  obtain ⟨hg, ht⟩ := lohPD_sound hn hc x hx hxs
  refine ⟨x, hx0', hx, hg, ht hne, fun y hy hy0 => ?_⟩
  exact lohPD_unique hc hne hL hn y x hy hx (by rw [hy0]; exact hx0) (by rw [hy0, hx0'])


end exuPD

end RealFP
