/-
Soundness, existence and uniqueness for the double-double Taylor-model checkers
(`tmTreeCheckD`, `tmTreeSplitCheckD`, `tmCheckPD`, `tmSplitCheckD`) and the Lohner checker with a
double-double goal (`lohCheckPQ`, `lohSplitCheckPQ`), `Interval128/ODETM128.lean`. Same statements
as the binary64 versions (`tmTree_*`, `tmP_*`, `lohPD_*`), through `PieceOK`.
-/
import RealFPMathlib.ODETM128
import RealFPMathlib.ODETMCut
import RealFPMathlib.ODEPoly128Exist

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Interval128.Refl (I zeroD hull64 evalD)
open Set

noncomputable section

namespace RealFP

set_option linter.concreteInstances false

variable [ExtTbl] [ExtSem]

/-! ### Double-double goal tests -/

omit [ExtTbl] [ExtSem] in
theorem inGoalD_sound {g : ℚ × ℚ} {F : I} (h : inGoalD g F = true) {y : ℝ}
    (hy : y ∈ I128.toSet F) : (g.1 : ℝ) ≤ y ∧ y ≤ g.2 := by
  simp only [inGoalD, Bool.and_eq_true] at h
  exact ⟨I128.gGe_sound _ _ h.1 y hy, I128.gLe_sound _ _ h.2 y hy⟩

omit [ExtTbl] [ExtSem] in
theorem goalAllD {n : ℕ} {goal : List (ℚ × ℚ)} {X : List KI} {f : ℕ → I}
    (h : ((List.range n).all fun i =>
      inRat (X.getD i zeroK) (goal.getD i (0, 0)) || inGoalD (goal.getD i (0, 0)) (f i)) = true)
    {y : Fin n → ℝ} (hX : InBox y X) (hy : ∀ i : Fin n, y i ∈ I128.toSet (f i)) :
    InRatBox y goal := fun i => by
  have hi := List.all_eq_true.1 h i (List.mem_range.2 i.2)
  simp only [Bool.or_eq_true] at hi
  rcases hi with hi | hi
  · exact inRat_sound' hi (hX i)
  · exact inGoalD_sound hi (hy i)

omit [ExtTbl] [ExtSem] in
theorem qget_replicate0 (n k : ℕ) : (qget (List.replicate n (0 : ℚ)) k : ℝ) = 0 := by
  simp only [qget, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

/-- The double-double Taylor-model goal test: `T(u) + A·R ⊆ goal`. -/
theorem tmGoalD_sound {n : ℕ} {X : List KI} {T : List Poly} {A : List (List ℚ)} {R : List KI}
    {goal : List (ℚ × ℚ)} (h : tmGoalD n X T A R goal = true) {y : Fin n → ℝ}
    (hX : InBox y X) (hy : TmIn y T A R) : InRatBox y goal := by
  simp only [tmGoalD, Bool.and_eq_true] at h
  obtain ⟨hl, h⟩ := h
  have hRl : R.length = n := Nat.eq_of_beq_eq_true hl
  obtain ⟨u, hu, r, hr, hy⟩ := hy
  refine goalAllD h hX fun i => ?_
  have m1 := I128.evalD_sound (forall2_embed (forall2_ofFn hRl hr))
    (affE n (List.replicate n 0) A i)
  have e1 : (affE n (List.replicate n 0) A i).denote (List.ofFn r) =
      ∑ l : Fin n, (mget A i l : ℝ) * r l := by
    simp only [affE, IExpr.denote, denote_sumN, Finset.sum_range, getD_ofFn' _ _ (Fin.is_lt _),
      Fin.eta, qget_replicate0, zero_add]
  rw [e1] at m1
  rw [hy i]
  exact mem_dAdd (ipRangeD_mem hu (ipOfPolyD_has u _)) m1

/-- The double-double Lohner goal test: `c + A·R ⊆ goal`. -/
theorem affGoalD_sound {n : ℕ} {X : List KI} {c : List ℚ} {A : List (List ℚ)} {R : List KI}
    {goal : List (ℚ × ℚ)} (h : affGoalD n X c A R goal = true) {y : Fin n → ℝ}
    (hX : InBox y X) (hy : AffIn y c A R) : InRatBox y goal := by
  simp only [affGoalD, Bool.and_eq_true] at h
  obtain ⟨hl, h⟩ := h
  have hRl : R.length = n := Nat.eq_of_beq_eq_true hl
  obtain ⟨r, hr, hy⟩ := hy
  refine goalAllD h hX fun i => ?_
  have m1 := I128.evalD_sound (forall2_embed (forall2_ofFn hRl hr)) (affE n c A i)
  have e1 : (affE n c A i).denote (List.ofFn r) = y i := by
    rw [hy i]
    simp only [affE, IExpr.denote, denote_sumN, Finset.sum_range, getD_ofFn' _ _ (Fin.is_lt _),
      Fin.eta]
  rw [e1] at m1
  exact m1

omit [ExtSem] in
theorem tmStepOKD_picard {fs : List IExpr} {M N : ℕ} {D : LohDataT} {a b : ℚ} {X R : List KI}
    {T : List Poly} {A : List (List ℚ)} {s : TStep} (hck : tmStepOKD fs M N D a b X T A R s = true) :
    picardOK fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X s.1 = true := by
  obtain ⟨B, X', R', T', A', Ai'⟩ := s
  simp only [tmStepOKD, picardOKO_eq, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨_, _⟩, hP⟩, _⟩, _⟩, _⟩ := hck
  exact hP

/-! ### Taylor-model trees, double-double -/

section treeD

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

omit [ExtSem] in
theorem tmTreeGoD_le {M N : ℕ} {Ds : List LohDataT} {hs : List ℚ} {t1 : ℚ}
    {goal tube : List (ℚ × ℚ)} :
    ∀ (tr : TmTree) (a : ℚ) (X : List KI) (T : List Poly) (A : List (List ℚ)) (R : List KI),
      tmTreeGoD fs M N Ds hs t1 goal tube tr a X T A R = true → (a : ℝ) ≤ t1 := by
  intro tr
  induction tr with
  | done =>
    intro a X T A R h
    simp only [tmTreeGoD, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]
  | step ks nx ih =>
    obtain ⟨k, s⟩ := ks
    intro a X T A R h
    simp only [tmTreeGoD, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, hc⟩, _⟩, hnx⟩ := h
    have hlt : a < a + hs.getD k 0 := by
      obtain ⟨B, X', R', T', A', Ai'⟩ := s
      simp only [tmStepOKD, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.1.1.1.1
    have : (a : ℝ) < ((a + hs.getD k 0 : ℚ) : ℝ) := by exact_mod_cast hlt
    exact this.le.trans (ih _ _ _ _ _ hnx)
  | cut d l r ihl _ =>
    intro a X T A R h
    simp only [tmTreeGoD, parAnd_eq, Bool.and_eq_true] at h
    exact ihl _ _ _ _ _ h.1

/-- **The tree run** (Taylor models with domain splits): every solution from a state of the model
ends in `goal` and (with a tube) stays in the tube. -/
theorem tmTreeGoD_sound (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p M : ℕ}
    (hp : 0 < p) {hs : List ℚ} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hgl : goal.length = n)
    (htl : tube ≠ [] → tube.length = n) :
    ∀ (tr : TmTree) (a : ℚ) (X : List KI) (T : List Poly) (A : List (List ℚ)) (R : List KI),
      tmTreeGoD fs M (p + 2) (hs.map (lohDataTL n (liePolys F p) p)) hs t1 goal tube tr a X T A R
        = true →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      (∀ t ∈ Icc (a : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) →
      InBox (x a) X → TmIn (x a) T A R →
      InRatBox (x t1) goal ∧
        (tube ≠ [] → ∀ t ∈ Icc (a : ℝ) t1, t ≠ a → InRatBox (x t) tube) := by
  intro tr
  induction tr with
  | done =>
    intro a X T A R h _ _ _ _ hx0 htm
    simp only [tmTreeGoD, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hg | hg⟩ := h
    · exact ⟨allInRat_sound hg hgl hx0, fun _ t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
    · rw [hn] at hg
      exact ⟨tmGoalD_sound hg hx0 htm, fun _ t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
  | step ks nx ih =>
    obtain ⟨k, s⟩ := ks
    intro a X T A R h hXw hXl hRw hsol hx0 haff
    simp only [tmTreeGoD, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hk, hc⟩, htb⟩, hnx⟩ := h
    rw [lohDsT_getD hk] at hc
    set h := hs.getD k 0 with hhd
    have hbte : ((a + h : ℚ) : ℝ) ≤ t1 := tmTreeGoD_le nx _ _ _ _ _ hnx
    have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
    have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
      fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩
    obtain ⟨hB, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
      tmStepD_sound hn hF hp hh hc hsolab hXw hXl hRw hx0 haff
    have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
      obtain ⟨B, X', R', T', A', Ai'⟩ := s
      simp only [tmStepOKD, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact_mod_cast hc.1.1.1.1.1.le
    obtain ⟨hxe, htube⟩ := ih _ _ _ _ _ hnx hX'w hX'l hR'w
      (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩) hxb haff'
    refine ⟨hxe, fun hne t ht hta => ?_⟩
    rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb' | htb'
    · simp only [Bool.or_eq_true] at htb
      rcases htb with he | hin
      · exact absurd (List.isEmpty_iff.1 he) hne
      · exact allInRat_sound hin (htl hne) (hB t ⟨ht.1, htb'⟩)
    · exact htube hne t ⟨htb'.le, ht.2⟩ (ne_of_gt htb')
  | cut d l r ihl ihr =>
    intro a X T A R h hXw hXl hRw hsol hx0 haff
    simp only [tmTreeGoD, parAnd_eq, Bool.and_eq_true] at h
    rcases tmIn_cut haff d with hl | hr
    · exact ihl _ _ _ _ _ h.1 hXw hXl hRw hsol hx0 hl
    · exact ihr _ _ _ _ _ h.2 hXw hXl hRw hsol hx0 hr

/-- **The tree run, conditional form** (as `tmRun_follow`, with the tube as the region). -/
theorem tmTreeGoD_follow (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p M : ℕ}
    (hp : 0 < p) {hs : List ℚ} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hne : tube ≠ [])
    (htl : tube.length = n) :
    ∀ (tr : TmTree) (a : ℚ) (X : List KI) (T : List Poly) (A : List (List ℚ)) (R : List KI),
      tmTreeGoD fs M (p + 2) (hs.map (lohDataTL n (liePolys F p) p)) hs t1 goal tube tr a X T A R
        = true →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      ContinuousOn x (Icc (a : ℝ) t1) →
      (∀ t ∈ Icc (a : ℝ) t1, InRatBox (x t) tube → HasDerivAt x (odeField fs t (x t)) t) →
      InRatBox (x a) tube → InBox (x a) X → TmIn (x a) T A R →
      ∀ t ∈ Icc (a : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t := by
  intro tr
  induction tr with
  | done =>
    intro a X T A R h _ _ _ _ hsol hPa _ _ t ht
    simp only [tmTreeGoD, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, -⟩ := h
    have : t = a := le_antisymm ht.2 ht.1
    subst this
    exact hsol _ ht hPa
  | step ks nx ih =>
    obtain ⟨k, s⟩ := ks
    intro a X T A R h hXw hXl hRw hcont hsol _ hx0 haff
    simp only [tmTreeGoD, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hk, hc⟩, htb⟩, hnx⟩ := h
    rw [lohDsT_getD hk] at hc
    set h := hs.getD k 0 with hhd
    have hbte : ((a + h : ℚ) : ℝ) ≤ t1 := tmTreeGoD_le nx _ _ _ _ _ hnx
    have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
    have hPs0 : ∀ y : Fin n → ℝ, InBox y s.1 → InRatBox y tube := by
      simp only [Bool.or_eq_true] at htb
      rcases htb with he | hin
      · exact absurd (List.isEmpty_iff.1 he) hne
      · exact fun y hy => allInRat_sound hin htl hy
    have hB := picard_stay hn (tmStepOKD_picard hc) (hcont.mono (Icc_subset_Icc_right hbte))
      (fun t ht hb => hsol t ⟨ht.1, ht.2.trans hbte⟩ (hPs0 _ hb)) hx0
    have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
      fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩ (hPs0 _ (hB t ht))
    obtain ⟨-, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
      tmStepD_sound hn hF hp hh hc hsolab hXw hXl hRw hx0 haff
    have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
      obtain ⟨B, X', R', T', A', Ai'⟩ := s
      simp only [tmStepOKD, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact_mod_cast hc.1.1.1.1.1.le
    have hrest := ih _ _ _ _ _ hnx hX'w hX'l hR'w
      (hcont.mono (Icc_subset_Icc_left hab)) (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩)
      (hPs0 _ (hB _ ⟨hab, le_rfl⟩)) hxb haff'
    intro t ht
    rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb' | htb'
    · exact hsolab t ⟨ht.1, htb'⟩
    · exact hrest t ⟨htb'.le, ht.2⟩
  | cut d l r ihl ihr =>
    intro a X T A R h hXw hXl hRw hcont hsol hPa hx0 haff
    simp only [tmTreeGoD, parAnd_eq, Bool.and_eq_true] at h
    rcases tmIn_cut haff d with hl | hr
    · exact ihl _ _ _ _ _ h.1 hXw hXl hRw hcont hsol hPa hx0 hl
    · exact ihr _ _ _ _ _ h.2 hXw hXl hRw hcont hsol hPa hx0 hr

end treeD

section checkD

variable {fs : List IExpr} {n : ℕ}

/-- A checked `TmTree` is a `PieceOK` piece (enclosure, follow, initial box in the tube). -/
theorem tmTreeD_piece {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)} {tr : TmTree}
    {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmTreeCheckD fs p Md t0 hs bs0 tr t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal := by
  simp only [tmTreeCheckD, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hlen, hglen⟩, hp⟩, htube⟩, hc⟩ := hc
  have hp' : 0 < p := by rwa [Nat.blt_eq] at hp
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  have hgl : goal.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hglen
  simp only [Bool.or_eq_true, Bool.and_eq_true] at htube
  have htl : tube ≠ [] → tube.length = n ∧ allInRat (boxes bs0) tube = true := fun hne => by
    rcases htube with he | ⟨htl, h0⟩
    · exact absurd (List.isEmpty_iff.1 he) hne
    · exact ⟨by rw [← hn]; exact Nat.eq_of_beq_eq_true htl, h0⟩
  have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
  split at hc
  · exact absurd hc (by simp)
  rename_i Ds hDs
  obtain ⟨F, hF, rfl⟩ := lohDatasT_some hDs
  rw [hn] at hc
  refine ⟨fun x hsol hx0 => ?_, fun hne x hcont hsol hx0 => ?_, fun hne y hy => ?_⟩
  · have hxb := inBox_boxes hbl hx0
    obtain ⟨hg, ht⟩ := tmTreeGoD_sound hn hF hp' hgl (fun hne => (htl hne).1) tr t0 _ _ _ _ hc
      (boxes_wf bs0) hl (rep0_wf n) hsol hxb (tmInit_sound hbl hx0)
    refine ⟨hg, fun hne t ht' => ?_⟩
    rcases eq_or_ne t t0 with rfl | hne'
    · exact allInRat_sound (htl hne).2 (htl hne).1 hxb
    · exact ht hne t ht' hne'
  · have hxb := inBox_boxes hbl hx0
    exact tmTreeGoD_follow hn hF hp' hne (htl hne).1 tr t0 _ _ _ _ hc (boxes_wf bs0) hl (rep0_wf n)
      hcont hsol (allInRat_sound (htl hne).2 (htl hne).1 hxb) hxb (tmInit_sound hbl hx0)
  · exact allInRat_sound (htl hne).2 (htl hne).1 (inBox_boxes hbl hy)

/-- **Soundness of `tmTreeCheckD`**: every solution on `[t0, t1]` from `bs0` ends in `goal` and
stays in `tube` (when given). -/
theorem tmTreeD_sound {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)} {tr : TmTree}
    {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmTreeCheckD fs p Md t0 hs bs0 tr t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (tmTreeD_piece hn hc).encl x hsol hx0

/-- **Existence and uniqueness** for `tmTreeCheckD` (nonempty tube, `lipOK` on the tube). -/
theorem tmTreeD_exists_unique {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {tr : TmTree} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : tmTreeCheckD fs p Md t0 hs bs0 tr t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (tmTreeD_piece hn hc).exists_unique hne hL hn x0 hx0

theorem tmTreeSplitD_piece {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert TmTree} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmTreeSplitCheckD fs p Md t0 hs bs0 cert t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal :=
  splitCheck_piece (chk := fun a b c g tr => tmTreeCheckD fs p Md a hs b tr c g tube)
    (fun _ _ _ _ _ h => tmTreeD_piece hn h) cert t0 bs0 t1 goal
    (by unfold tmTreeSplitCheckD at hc; exact hc)

/-- **Soundness of `tmTreeSplitCheckD`** (initial-box splits with domain-split Taylor-model
leaves). -/
theorem tmTreeSplitD_sound {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert TmTree} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmTreeSplitCheckD fs p Md t0 hs bs0 cert t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (tmTreeSplitD_piece hn hc).encl x hsol hx0

theorem tmTreeSplitD_exists_unique {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert TmTree} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : tmTreeSplitCheckD fs p Md t0 hs bs0 cert t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (tmTreeSplitD_piece hn hc).exists_unique hne hL hn x0 hx0


/-- A checked `tmCheckPD` run is a `PieceOK` piece. -/
theorem tmPD_piece {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)} {cs : List TStepV}
    {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmCheckPD fs p Md t0 hs bs0 cs t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal :=
  tmTreeD_piece hn (by unfold tmCheckPD at hc; exact hc)

/-- **Soundness of `tmCheckPD`** (Taylor models, double-double; same statement as `tmP_sound`). -/
theorem tmPD_sound {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)} {cs : List TStepV}
    {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmCheckPD fs p Md t0 hs bs0 cs t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (tmPD_piece hn hc).encl x hsol hx0

/-- **Existence and uniqueness** for `tmCheckPD` (nonempty tube, `lipOK` on the tube). -/
theorem tmPD_exists_unique {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List TStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : tmCheckPD fs p Md t0 hs bs0 cs t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (tmPD_piece hn hc).exists_unique hne hL hn x0 hx0

theorem tmSplitD_piece {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert (List TStepV)} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmSplitCheckD fs p Md t0 hs bs0 cert t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal :=
  splitCheck_piece (chk := fun a b c g cs => tmCheckPD fs p Md a hs b cs c g tube)
    (fun _ _ _ _ _ h => tmPD_piece hn h) cert t0 bs0 t1 goal
    (by unfold tmSplitCheckD at hc; exact hc)

/-- **Soundness of `tmSplitCheckD`** (initial-box splits with `tmCheckPD` leaves). -/
theorem tmSplitD_sound {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert (List TStepV)} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmSplitCheckD fs p Md t0 hs bs0 cert t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (tmSplitD_piece hn hc).encl x hsol hx0

theorem tmSplitD_exists_unique {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert (List TStepV)} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : tmSplitCheckD fs p Md t0 hs bs0 cert t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (tmSplitD_piece hn hc).exists_unique hne hL hn x0 hx0

end checkD

/-! ### Lohner runs with a double-double goal -/

section lohPQ

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

omit [ExtSem] in
theorem lohGoPQ_le {Ds : List LohDataPD} {hs : List ℚ} {t1 : ℚ}
    {goal tube : List (ℚ × ℚ)} :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI),
      lohGoPQ fs Ds hs t1 goal tube cs a X c A R = true → (a : ℝ) ≤ t1 := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R h
    simp only [lohGoPQ, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]
  | cons ks nx ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R h
    simp only [lohGoPQ, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, hc⟩, _⟩, hnx⟩ := h
    have hlt : a < a + hs.getD k 0 := by
      obtain ⟨B, X', R', T', A', Ai'⟩ := s
      simp only [lohStepOKPD, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.1.1.1.1.1
    have : (a : ℝ) < ((a + hs.getD k 0 : ℚ) : ℝ) := by exact_mod_cast hlt
    exact this.le.trans (ih _ _ _ _ _ hnx)

/-- **The run** (`lohCheckPQ`): every solution from an affine state ends in `goal` and (with a
tube) stays in the tube. -/
theorem lohGoPQ_sound (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p : ℕ}
    (hp : 0 < p) {hs : List ℚ} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hgl : goal.length = n)
    (htl : tube ≠ [] → tube.length = n) :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI),
      lohGoPQ fs (hs.map (lohDataPDL n (liePolys F p) p)) hs t1 goal tube cs a X c A R
        = true →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      (∀ t ∈ Icc (a : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) →
      InBox (x a) X → AffIn (x a) c A R →
      InRatBox (x t1) goal ∧
        (tube ≠ [] → ∀ t ∈ Icc (a : ℝ) t1, t ≠ a → InRatBox (x t) tube) := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R h _ _ _ _ hx0 htm
    simp only [lohGoPQ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hg | hg⟩ := h
    · exact ⟨allInRat_sound hg hgl hx0, fun _ t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
    · rw [hn] at hg
      exact ⟨affGoalD_sound hg hx0 htm, fun _ t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
  | cons ks nx ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R h hXw hXl hRw hsol hx0 haff
    simp only [lohGoPQ, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hk, hc⟩, htb⟩, hnx⟩ := h
    rw [lohDsPD_getD hk] at hc
    set h := hs.getD k 0 with hhd
    have hbte : ((a + h : ℚ) : ℝ) ≤ t1 := lohGoPQ_le nx _ _ _ _ _ hnx
    have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
    have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
      fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩
    obtain ⟨hB, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
      lohStepPD_sound hn hF hp hh hc hsolab hXw hXl hRw hx0 haff
    have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
      obtain ⟨B, X', R', T', A', Ai'⟩ := s
      simp only [lohStepOKPD, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact_mod_cast hc.1.1.1.1.1.1.le
    obtain ⟨hxe, htube⟩ := ih _ _ _ _ _ hnx hX'w hX'l hR'w
      (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩) hxb haff'
    refine ⟨hxe, fun hne t ht hta => ?_⟩
    rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb' | htb'
    · simp only [Bool.or_eq_true] at htb
      rcases htb with he | hin
      · exact absurd (List.isEmpty_iff.1 he) hne
      · exact allInRat_sound hin (htl hne) (hB t ⟨ht.1, htb'⟩)
    · exact htube hne t ⟨htb'.le, ht.2⟩ (ne_of_gt htb')

/-- **The run, conditional form** (`lohCheckPQ`, with the tube as the region). -/
theorem lohGoPQ_follow (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p : ℕ}
    (hp : 0 < p) {hs : List ℚ} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hne : tube ≠ [])
    (htl : tube.length = n) :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI),
      lohGoPQ fs (hs.map (lohDataPDL n (liePolys F p) p)) hs t1 goal tube cs a X c A R
        = true →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      ContinuousOn x (Icc (a : ℝ) t1) →
      (∀ t ∈ Icc (a : ℝ) t1, InRatBox (x t) tube → HasDerivAt x (odeField fs t (x t)) t) →
      InRatBox (x a) tube → InBox (x a) X → AffIn (x a) c A R →
      ∀ t ∈ Icc (a : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R h _ _ _ _ hsol hPa _ _ t ht
    simp only [lohGoPQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, -⟩ := h
    have : t = a := le_antisymm ht.2 ht.1
    subst this
    exact hsol _ ht hPa
  | cons ks nx ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R h hXw hXl hRw hcont hsol _ hx0 haff
    simp only [lohGoPQ, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hk, hc⟩, htb⟩, hnx⟩ := h
    rw [lohDsPD_getD hk] at hc
    set h := hs.getD k 0 with hhd
    have hbte : ((a + h : ℚ) : ℝ) ≤ t1 := lohGoPQ_le nx _ _ _ _ _ hnx
    have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
    have hPs0 : ∀ y : Fin n → ℝ, InBox y s.1 → InRatBox y tube := by
      simp only [Bool.or_eq_true] at htb
      rcases htb with he | hin
      · exact absurd (List.isEmpty_iff.1 he) hne
      · exact fun y hy => allInRat_sound hin htl hy
    have hB := picard_stay hn (lohStepOKPD_picard hc) (hcont.mono (Icc_subset_Icc_right hbte))
      (fun t ht hb => hsol t ⟨ht.1, ht.2.trans hbte⟩ (hPs0 _ hb)) hx0
    have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
      fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩ (hPs0 _ (hB t ht))
    obtain ⟨-, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
      lohStepPD_sound hn hF hp hh hc hsolab hXw hXl hRw hx0 haff
    have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
      obtain ⟨B, X', R', T', A', Ai'⟩ := s
      simp only [lohStepOKPD, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact_mod_cast hc.1.1.1.1.1.1.le
    have hrest := ih _ _ _ _ _ hnx hX'w hX'l hR'w
      (hcont.mono (Icc_subset_Icc_left hab)) (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩)
      (hPs0 _ (hB _ ⟨hab, le_rfl⟩)) hxb haff'
    intro t ht
    rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb' | htb'
    · exact hsolab t ⟨ht.1, htb'⟩
    · exact hrest t ⟨htb'.le, ht.2⟩

end lohPQ

section checkPQ

variable {fs : List IExpr} {n : ℕ}

/-- A checked `lohCheckPQ` run is a `PieceOK` piece (enclosure, follow, initial box in the tube). -/
theorem lohPQ_piece {p : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)} {cs : List LStepV}
    {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : lohCheckPQ fs p t0 hs bs0 cs t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal := by
  simp only [lohCheckPQ, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hlen, hglen⟩, hp⟩, htube⟩, hc⟩ := hc
  have hp' : 0 < p := by rwa [Nat.blt_eq] at hp
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  have hgl : goal.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hglen
  simp only [Bool.or_eq_true, Bool.and_eq_true] at htube
  have htl : tube ≠ [] → tube.length = n ∧ allInRat (boxes bs0) tube = true := fun hne => by
    rcases htube with he | ⟨htl, h0⟩
    · exact absurd (List.isEmpty_iff.1 he) hne
    · exact ⟨by rw [← hn]; exact Nat.eq_of_beq_eq_true htl, h0⟩
  have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
  split at hc
  · exact absurd hc (by simp)
  rename_i Ds hDs
  obtain ⟨F, hF, rfl⟩ := lohDatasPD_some hDs
  rw [hn] at hc
  refine ⟨fun x hsol hx0 => ?_, fun hne x hcont hsol hx0 => ?_, fun hne y hy => ?_⟩
  · have hxb := inBox_boxes hbl hx0
    obtain ⟨hg, ht⟩ := lohGoPQ_sound hn hF hp' hgl (fun hne => (htl hne).1) cs t0 _ _ _ _ hc
      (boxes_wf bs0) hl (boxes_wf _) hsol hxb (lohInit hbl hx0)
    refine ⟨hg, fun hne t ht' => ?_⟩
    rcases eq_or_ne t t0 with rfl | hne'
    · exact allInRat_sound (htl hne).2 (htl hne).1 hxb
    · exact ht hne t ht' hne'
  · have hxb := inBox_boxes hbl hx0
    exact lohGoPQ_follow hn hF hp' hne (htl hne).1 cs t0 _ _ _ _ hc (boxes_wf bs0) hl (boxes_wf _)
      hcont hsol (allInRat_sound (htl hne).2 (htl hne).1 hxb) hxb (lohInit hbl hx0)
  · exact allInRat_sound (htl hne).2 (htl hne).1 (inBox_boxes hbl hy)

/-- **Soundness of `lohCheckPQ`**: every solution on `[t0, t1]` from `bs0` ends in `goal` and
stays in `tube` (when given). -/
theorem lohPQ_sound {p : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)} {cs : List LStepV}
    {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : lohCheckPQ fs p t0 hs bs0 cs t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (lohPQ_piece hn hc).encl x hsol hx0

/-- **Existence and uniqueness** for `lohCheckPQ` (nonempty tube, `lipOK` on the tube). -/
theorem lohPQ_exists_unique {p : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : lohCheckPQ fs p t0 hs bs0 cs t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (lohPQ_piece hn hc).exists_unique hne hL hn x0 hx0

theorem lohSplitPQ_piece {p : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert (List LStepV)} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : lohSplitCheckPQ fs p t0 hs bs0 cert t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal :=
  splitCheck_piece (chk := fun a b c g cs => lohCheckPQ fs p a hs b cs c g tube)
    (fun _ _ _ _ _ h => lohPQ_piece hn h) cert t0 bs0 t1 goal
    (by unfold lohSplitCheckPQ at hc; exact hc)

/-- **Soundness of `lohSplitCheckPQ`** (initial-box splits with `lohCheckPQ` leaves). -/
theorem lohSplitPQ_sound {p : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert (List LStepV)} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : lohSplitCheckPQ fs p t0 hs bs0 cert t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (lohSplitPQ_piece hn hc).encl x hsol hx0

theorem lohSplitPQ_exists_unique {p : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert (List LStepV)} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : lohSplitCheckPQ fs p t0 hs bs0 cert t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (lohSplitPQ_piece hn hc).exists_unique hne hL hn x0 hx0

end checkPQ
end RealFP
