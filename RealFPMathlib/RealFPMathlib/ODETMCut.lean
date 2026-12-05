/-
Soundness of Taylor-model domain splits (`Interval64.KF.tmTreeCheck`,
`Interval128/ODETMCut.lean`): the exact affine substitution `uᵈ = (vᵈ ± 1)/2` (`tmCutT`), the cover
of the `u`-domain by the two halves, and the tree run (enclosure, "follow the field", existence and
uniqueness through `PieceOK`).
-/
import RealFPMathlib.ODESplit
import Interval128.ODETMCut

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Set

noncomputable section

namespace RealFP

set_option linter.concreteInstances false

/-! ### Substitution `uᵈ := Q(v)` -/

/-- `xs` with entry `d` set to `y` (padded with zeros). -/
def lset : List ℝ → ℕ → ℝ → List ℝ
  | [], 0, y => [y]
  | [], d + 1, y => 0 :: lset [] d y
  | _ :: l, 0, y => y :: l
  | a :: l, d + 1, y => a :: lset l d y

theorem lset_zero (xs : List ℝ) (y : ℝ) : lset xs 0 y = y :: xs.tail := by
  cases xs <;> rfl

theorem lset_succ (xs : List ℝ) (d : ℕ) (y : ℝ) :
    lset xs (d + 1) y = xs.headD 0 :: lset xs.tail d y := by
  cases xs <;> rfl

theorem lset_getD : ∀ (xs : List ℝ) (d : ℕ) (y : ℝ), (lset xs d y).getD d 0 = y
  | xs, 0, y => by rw [lset_zero]; rfl
  | xs, d + 1, y => by rw [lset_succ]; simpa using lset_getD xs.tail d y

theorem unitL_tail {u : List ℝ} (hu : UnitL u) : UnitL u.tail := fun y hy =>
  hu y (List.mem_of_mem_tail hy)

theorem unitL_headD {u : List ℝ} (hu : UnitL u) : |u.headD 0| ≤ 1 := by
  cases u with
  | nil => simp
  | cons a l => exact hu a List.mem_cons_self

theorem unitL_getD : ∀ {u : List ℝ} (_ : UnitL u) (d : ℕ), |u.getD d 0| ≤ 1
  | u, hu, 0 => by rw [← headD_eq]; exact unitL_headD hu
  | u, hu, d + 1 => by rw [← tail_getD]; exact unitL_getD (unitL_tail hu) d

theorem unitL_lset : ∀ {u : List ℝ} (_ : UnitL u) (d : ℕ) {y : ℝ} (_ : |y| ≤ 1),
    UnitL (lset u d y)
  | u, hu, 0, y, hy => by
    rw [lset_zero]; intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hy
    · exact unitL_tail hu z hz
  | u, hu, d + 1, y, hy => by
    rw [lset_succ]; intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact unitL_headD hu
    · exact unitL_lset (unitL_tail hu) d hy z hz

theorem evalM_lset : ∀ (m : Mono) (d : ℕ) (xs : List ℝ) (y : ℝ),
    evalM m (lset xs d y) = evalM (m.set d 0) xs * y ^ (m.getD d 0)
  | [], d, xs, y => by simp [evalM]
  | e :: m, 0, xs, y => by
    rw [lset_zero]; simp [evalM]; ring
  | e :: m, d + 1, xs, y => by
    rw [lset_succ]
    simp only [evalM, List.set_cons_succ, List.getD_cons_succ, List.headD_cons, List.tail_cons]
    rw [evalM_lset m d xs.tail y]; ring

theorem evalM_split : ∀ (m : Mono) (d : ℕ) (xs : List ℝ),
    evalM m xs = evalM (m.set d 0) xs * xs.getD d 0 ^ (m.getD d 0)
  | [], d, xs => by simp [evalM]
  | e :: m, 0, xs => by cases xs <;> simp [evalM] <;> ring
  | e :: m, d + 1, xs => by
    simp only [evalM, List.set_cons_succ, List.getD_cons_succ]
    rw [evalM_split m d xs.tail, tail_getD]; ring

theorem getD_set_self : ∀ (m : Mono) (d : ℕ), (m.set d 0).getD d 0 = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: m, d + 1 => by simpa using getD_set_self m d

theorem evalP_pAffHalf (d : ℕ) (s : ℚ) (v : List ℝ) :
    evalP (pAffHalf d s) v = v.getD d 0 / 2 + (s : ℝ) / 2 := by
  simp [pAffHalf, evalM_var, evalM]; ring

theorem evalP_pSubstTerm (d : ℕ) (Q : Poly) (t : ℚ × Mono) (v : List ℝ) :
    evalP (pSubstTerm d Q t) v = t.1 * (evalM (t.2.set d 0) v * evalP Q v ^ (t.2.getD d 0)) := by
  simp [pSubstTerm, evalP_pScale, evalP_pMul, evalP_pPow]

/-- The substitution evaluates as the original polynomial at `u` when `Q(v) = uᵈ` and the other
coordinates agree. -/
theorem evalP_pSubst_fold {d : ℕ} {Q : Poly} {u v : List ℝ}
    (hM : ∀ m : Mono, evalM (m.set d 0) v = evalM (m.set d 0) u) (hQ : evalP Q v = u.getD d 0) :
    ∀ (P acc : Poly), evalP (P.foldl (fun acc t => pAdd acc (pSubstTerm d Q t)) acc) v =
      evalP acc v + evalP P u
  | [], acc => by simp
  | t :: P, acc => by
    simp only [List.foldl_cons]
    rw [evalP_pSubst_fold hM hQ P, evalP_pAdd, evalP_pSubstTerm, hM, hQ, evalP_cons,
      evalM_split t.2 d u]
    ring

theorem evalP_cut {d : ℕ} {s : ℚ} {u : List ℝ} (P : Poly) :
    evalP (pClean (pSubst d (pAffHalf d s) P)) (lset u d (2 * u.getD d 0 - s)) = evalP P u := by
  rw [evalP_pClean, pSubst, evalP_pSubst_fold (u := u) (fun m => ?_) ?_ P [], evalP_nil, zero_add]
  · rw [evalP_pAffHalf, lset_getD]; ring
  · rw [evalM_lset, List.set_set, getD_set_self, pow_zero, mul_one]

theorem tmCutT_getD (d : ℕ) (s : ℚ) (T : List Poly) (i : ℕ) :
    (tmCutT d s T).getD i [] = pClean (pSubst d (pAffHalf d s) (T.getD i [])) := by
  simp only [tmCutT, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[i]? <;> rfl

/-- **Cover.** A point of the Taylor model lies in one of the two halves `uᵈ ≤ 0`, `uᵈ ≥ 0`,
each reparametrised to `[-1, 1]` (`tmCutT d (-1)`, `tmCutT d 1`). -/
theorem tmIn_cut {n : ℕ} {y : Fin n → ℝ} {T : List Poly} {A : List (List ℚ)} {R : List KI}
    (h : TmIn y T A R) (d : ℕ) : TmIn y (tmCutT d (-1) T) A R ∨ TmIn y (tmCutT d 1 T) A R := by
  obtain ⟨u, hu, r, hr, hy⟩ := h
  have hb := abs_le.1 (unitL_getD hu d)
  have key : ∀ s : ℚ, |2 * u.getD d 0 - (s : ℝ)| ≤ 1 → TmIn y (tmCutT d s T) A R := by
    intro s hs
    refine ⟨_, unitL_lset hu d hs, r, hr, fun i => ?_⟩
    rw [tmCutT_getD, evalP_cut, hy i]
  rcases le_total (u.getD d 0) 0 with h0 | h0
  · left; apply key; push_cast; rw [abs_le]; constructor <;> linarith
  · right; apply key; push_cast; rw [abs_le]; constructor <;> linarith

/-! ### The tree run -/

variable [ExtTbl] [ExtSem]

section tree

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

omit [ExtSem] in
theorem tmTreeGo_le {M N : ℕ} {Ds : List LohDataT} {hs : List ℚ} {t1 : ℚ}
    {goal tube : List (ℚ × ℚ)} :
    ∀ (tr : TmTree) (a : ℚ) (X : List KI) (T : List Poly) (A : List (List ℚ)) (R : List KI),
      tmTreeGo fs M N Ds hs t1 goal tube tr a X T A R = true → (a : ℝ) ≤ t1 := by
  intro tr
  induction tr with
  | done =>
    intro a X T A R h
    simp only [tmTreeGo, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]
  | step ks nx ih =>
    obtain ⟨k, s⟩ := ks
    intro a X T A R h
    simp only [tmTreeGo, parAnd_eq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, hc⟩, _⟩, hnx⟩ := h
    have hlt : a < a + hs.getD k 0 := by
      obtain ⟨B, X', R', T', A', Ai'⟩ := s
      simp only [tmStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.1.1.1.1
    have : (a : ℝ) < ((a + hs.getD k 0 : ℚ) : ℝ) := by exact_mod_cast hlt
    exact this.le.trans (ih _ _ _ _ _ hnx)
  | cut d l r ihl _ =>
    intro a X T A R h
    simp only [tmTreeGo, parAnd_eq, Bool.and_eq_true] at h
    exact ihl _ _ _ _ _ h.1

/-- **The tree run** (Taylor models with domain splits): every solution from a state of the model
ends in `goal` and (with a tube) stays in the tube. -/
theorem tmTreeGo_sound (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p M : ℕ}
    (hp : 0 < p) {hs : List ℚ} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hgl : goal.length = n)
    (htl : tube ≠ [] → tube.length = n) :
    ∀ (tr : TmTree) (a : ℚ) (X : List KI) (T : List Poly) (A : List (List ℚ)) (R : List KI),
      tmTreeGo fs M (p + 2) (hs.map (lohDataTL n (liePolys F p) p)) hs t1 goal tube tr a X T A R
        = true →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      (∀ t ∈ Icc (a : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) →
      InBox (x a) X → TmIn (x a) T A R →
      InRatBox (x t1) goal ∧
        (tube ≠ [] → ∀ t ∈ Icc (a : ℝ) t1, t ≠ a → InRatBox (x t) tube) := by
  intro tr
  induction tr with
  | done =>
    intro a X T A R h _ _ _ _ hx0 _
    simp only [tmTreeGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hg⟩ := h
    exact ⟨allInRat_sound hg hgl hx0, fun _ t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
  | step ks nx ih =>
    obtain ⟨k, s⟩ := ks
    intro a X T A R h hXw hXl hRw hsol hx0 haff
    simp only [tmTreeGo, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hk, hc⟩, htb⟩, hnx⟩ := h
    rw [lohDsT_getD hk] at hc
    set h := hs.getD k 0 with hhd
    have hbte : ((a + h : ℚ) : ℝ) ≤ t1 := tmTreeGo_le nx _ _ _ _ _ hnx
    have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
    have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
      fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩
    obtain ⟨hB, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
      tmStep_sound hn hF hp hh hc hsolab hXw hXl hRw hx0 haff
    have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
      obtain ⟨B, X', R', T', A', Ai'⟩ := s
      simp only [tmStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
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
    simp only [tmTreeGo, parAnd_eq, Bool.and_eq_true] at h
    rcases tmIn_cut haff d with hl | hr
    · exact ihl _ _ _ _ _ h.1 hXw hXl hRw hsol hx0 hl
    · exact ihr _ _ _ _ _ h.2 hXw hXl hRw hsol hx0 hr

/-- **The tree run, conditional form** (as `tmRun_follow`, with the tube as the region). -/
theorem tmTreeGo_follow (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p M : ℕ}
    (hp : 0 < p) {hs : List ℚ} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hne : tube ≠ [])
    (htl : tube.length = n) :
    ∀ (tr : TmTree) (a : ℚ) (X : List KI) (T : List Poly) (A : List (List ℚ)) (R : List KI),
      tmTreeGo fs M (p + 2) (hs.map (lohDataTL n (liePolys F p) p)) hs t1 goal tube tr a X T A R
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
    simp only [tmTreeGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, -⟩ := h
    have : t = a := le_antisymm ht.2 ht.1
    subst this
    exact hsol _ ht hPa
  | step ks nx ih =>
    obtain ⟨k, s⟩ := ks
    intro a X T A R h hXw hXl hRw hcont hsol _ hx0 haff
    simp only [tmTreeGo, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hk, hc⟩, htb⟩, hnx⟩ := h
    rw [lohDsT_getD hk] at hc
    set h := hs.getD k 0 with hhd
    have hbte : ((a + h : ℚ) : ℝ) ≤ t1 := tmTreeGo_le nx _ _ _ _ _ hnx
    have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
    have hPs0 : ∀ y : Fin n → ℝ, InBox y s.1 → InRatBox y tube := by
      simp only [Bool.or_eq_true] at htb
      rcases htb with he | hin
      · exact absurd (List.isEmpty_iff.1 he) hne
      · exact fun y hy => allInRat_sound hin htl hy
    have hB := picard_stay hn (tmStepOK_picard hc) (hcont.mono (Icc_subset_Icc_right hbte))
      (fun t ht hb => hsol t ⟨ht.1, ht.2.trans hbte⟩ (hPs0 _ hb)) hx0
    have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
      fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩ (hPs0 _ (hB t ht))
    obtain ⟨-, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
      tmStep_sound hn hF hp hh hc hsolab hXw hXl hRw hx0 haff
    have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
      obtain ⟨B, X', R', T', A', Ai'⟩ := s
      simp only [tmStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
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
    simp only [tmTreeGo, parAnd_eq, Bool.and_eq_true] at h
    rcases tmIn_cut haff d with hl | hr
    · exact ihl _ _ _ _ _ h.1 hXw hXl hRw hcont hsol hPa hx0 hl
    · exact ihr _ _ _ _ _ h.2 hXw hXl hRw hcont hsol hPa hx0 hr

end tree

/-! ### The checker -/

section check

variable {fs : List IExpr} {n : ℕ}

/-- A checked `TmTree` is a `PieceOK` piece (enclosure, follow, initial box in the tube). -/
theorem tmTree_piece {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)} {tr : TmTree}
    {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmTreeCheck fs p Md t0 hs bs0 tr t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal := by
  simp only [tmTreeCheck, Bool.and_eq_true] at hc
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
    obtain ⟨hg, ht⟩ := tmTreeGo_sound hn hF hp' hgl (fun hne => (htl hne).1) tr t0 _ _ _ _ hc
      (boxes_wf bs0) hl (rep0_wf n) hsol hxb (tmInit_sound hbl hx0)
    refine ⟨hg, fun hne t ht' => ?_⟩
    rcases eq_or_ne t t0 with rfl | hne'
    · exact allInRat_sound (htl hne).2 (htl hne).1 hxb
    · exact ht hne t ht' hne'
  · have hxb := inBox_boxes hbl hx0
    exact tmTreeGo_follow hn hF hp' hne (htl hne).1 tr t0 _ _ _ _ hc (boxes_wf bs0) hl (rep0_wf n)
      hcont hsol (allInRat_sound (htl hne).2 (htl hne).1 hxb) hxb (tmInit_sound hbl hx0)
  · exact allInRat_sound (htl hne).2 (htl hne).1 (inBox_boxes hbl hy)

/-- **Soundness of `tmTreeCheck`**: every solution on `[t0, t1]` from `bs0` ends in `goal` and
stays in `tube` (when given). -/
theorem tmTree_sound {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)} {tr : TmTree}
    {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmTreeCheck fs p Md t0 hs bs0 tr t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (tmTree_piece hn hc).encl x hsol hx0

/-- **Existence and uniqueness** for `tmTreeCheck` (nonempty tube, `lipOK` on the tube). -/
theorem tmTree_exists_unique {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {tr : TmTree} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : tmTreeCheck fs p Md t0 hs bs0 tr t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (tmTree_piece hn hc).exists_unique hne hL hn x0 hx0

theorem tmTreeSplit_piece {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert TmTree} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmTreeSplitCheck fs p Md t0 hs bs0 cert t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal :=
  splitCheck_piece (chk := fun a b c g tr => tmTreeCheck fs p Md a hs b tr c g tube)
    (fun _ _ _ _ _ h => tmTree_piece hn h) cert t0 bs0 t1 goal
    (by unfold tmTreeSplitCheck at hc; exact hc)

/-- **Soundness of `tmTreeSplitCheck`** (initial-box splits with domain-split Taylor-model
leaves). -/
theorem tmTreeSplit_sound {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert TmTree} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmTreeSplitCheck fs p Md t0 hs bs0 cert t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (tmTreeSplit_piece hn hc).encl x hsol hx0

theorem tmTreeSplit_exists_unique {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cert : SplitCert TmTree} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {M L : ℚ}
    (hc : tmTreeSplitCheck fs p Md t0 hs bs0 cert t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (tmTreeSplit_piece hn hc).exists_unique hne hL hn x0 hx0

end check

end RealFP
