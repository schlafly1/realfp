/-
Soundness of split certificates (`Interval64.KF.splitCheck`, `Interval128/ODESplit.lean`): a tree of
box bisections (`split`) and time cuts (`seq`) whose leaves are `lohCheckP`, `lohCheckPD` or
`tmCheckP` certificates. `PieceOK` collects what a checked piece gives (enclosure, "follow the
field", initial box in the tube); it is preserved by both kinds of nodes, and it gives existence and
uniqueness as for a single run.
-/
import RealFPMathlib.ODEPolyExist
import RealFPMathlib.ODEPoly128Exist
import RealFPMathlib.ODETMExist
import Interval128.ODESplit

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Set Metric

noncomputable section

namespace RealFP

set_option linter.concreteInstances false

section split

variable {fs : List IExpr} {n : ℕ}

/-! ### Cutting a box -/

theorem boxSetHi_getD (bs : List (ℚ × ℚ)) (d : ℕ) (m : ℚ) (i : ℕ) :
    (boxSetHi bs d m).getD i (0, 0) =
      if i = d ∧ i < bs.length then ((bs.getD i (0, 0)).1, m) else bs.getD i (0, 0) := by
  simp only [boxSetHi, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases hi : i < bs.length
  · rw [List.getElem?_eq_getElem hi]
    by_cases hd : i = d
    · subst hd; simp [Nat.not_le.mpr hi]
    · simp [hd]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hi]

theorem boxSetLo_getD (bs : List (ℚ × ℚ)) (d : ℕ) (m : ℚ) (i : ℕ) :
    (boxSetLo bs d m).getD i (0, 0) =
      if i = d ∧ i < bs.length then (m, (bs.getD i (0, 0)).2) else bs.getD i (0, 0) := by
  simp only [boxSetLo, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases hi : i < bs.length
  · rw [List.getElem?_eq_getElem hi]
    by_cases hd : i = d
    · subst hd; simp [Nat.not_le.mpr hi]
    · simp [hd]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hi]

theorem inRatBox_setHi {y : Fin n → ℝ} {bs : List (ℚ × ℚ)} {d : ℕ} {m : ℚ}
    (hb : InRatBox y bs) (hm : ∀ i : Fin n, (i : ℕ) = d → y i ≤ m) :
    InRatBox y (boxSetHi bs d m) := by
  intro i
  rw [boxSetHi_getD]
  split_ifs with h
  · exact ⟨(hb i).1, hm i h.1⟩
  · exact hb i

theorem inRatBox_setLo {y : Fin n → ℝ} {bs : List (ℚ × ℚ)} {d : ℕ} {m : ℚ}
    (hb : InRatBox y bs) (hm : ∀ i : Fin n, (i : ℕ) = d → (m : ℝ) ≤ y i) :
    InRatBox y (boxSetLo bs d m) := by
  intro i
  rw [boxSetLo_getD]
  split_ifs with h
  · exact ⟨hm i h.1, (hb i).2⟩
  · exact hb i

/-- **Cover.** The two halves of a cut box cover it. -/
theorem inRatBox_cut {y : Fin n → ℝ} {bs : List (ℚ × ℚ)} (d : ℕ) (m : ℚ) (hb : InRatBox y bs) :
    InRatBox y (boxSetHi bs d m) ∨ InRatBox y (boxSetLo bs d m) := by
  by_cases h : ∀ i : Fin n, (i : ℕ) = d → y i ≤ m
  · exact Or.inl (inRatBox_setHi hb h)
  · right
    push Not at h
    obtain ⟨i, hi, hlt⟩ := h
    refine inRatBox_setLo hb fun j hj => ?_
    have : j = i := Fin.ext (hj.trans hi.symm)
    subst this
    exact hlt.le

/-! ### Checked pieces -/

variable [ExtTbl] [ExtSem]

/-- What a checked piece from the box `b` at `t0` to `goal` at `t1` gives: every solution from
`b` ends in `goal` (and stays in the tube if there is one); with a tube, a continuous curve from
`b` that follows the field while it is in the tube solves the ODE; and `b` lies in the tube. -/
structure PieceOK (fs : List IExpr) (n : ℕ) (tube : List (ℚ × ℚ)) (t0 : ℚ) (b : List (ℚ × ℚ))
    (t1 : ℚ) (goal : List (ℚ × ℚ)) : Prop where
  encl : ∀ x : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) →
    InRatBox (x t0) b →
      InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube)
  follow : tube ≠ [] → ∀ x : ℝ → Fin n → ℝ, ContinuousOn x (Icc (t0 : ℝ) t1) →
    (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube → HasDerivAt x (odeField fs t (x t)) t) →
    InRatBox (x t0) b → ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t
  init : tube ≠ [] → ∀ y : Fin n → ℝ, InRatBox y b → InRatBox y tube

variable {tube : List (ℚ × ℚ)}

/-- A box cut: both halves checked gives the whole box. -/
theorem PieceOK.cut {t0 t1 : ℚ} {b goal : List (ℚ × ℚ)} {d : ℕ} {m : ℚ}
    (hl : PieceOK fs n tube t0 (boxSetHi b d m) t1 goal)
    (hr : PieceOK fs n tube t0 (boxSetLo b d m) t1 goal) : PieceOK fs n tube t0 b t1 goal where
  encl x hsol hx0 := (inRatBox_cut d m hx0).elim (hl.encl x hsol) (hr.encl x hsol)
  follow hne x hcont hsol hx0 :=
    (inRatBox_cut d m hx0).elim (hl.follow hne x hcont hsol) (hr.follow hne x hcont hsol)
  init hne y hy := (inRatBox_cut d m hy).elim (hl.init hne y) (hr.init hne y)

/-- A time cut at `tm`: from `b` to `X` on `[t0, tm]`, then from `X` to `goal` on `[tm, t1]`. -/
theorem PieceOK.seq {t0 tm t1 : ℚ} {b X goal : List (ℚ × ℚ)} (h1 : (t0 : ℝ) ≤ tm)
    (h2 : (tm : ℝ) ≤ t1) (ha : PieceOK fs n tube t0 b tm X)
    (hb : PieceOK fs n tube tm X t1 goal) : PieceOK fs n tube t0 b t1 goal where
  encl x hsol hx0 := by
    obtain ⟨hX, ht1⟩ := ha.encl x (fun t ht => hsol t ⟨ht.1, ht.2.trans h2⟩) hx0
    obtain ⟨hg, ht2⟩ := hb.encl x (fun t ht => hsol t ⟨h1.trans ht.1, ht.2⟩) hX
    refine ⟨hg, fun hne t ht => ?_⟩
    rcases le_total t tm with h | h
    · exact ht1 hne t ⟨ht.1, h⟩
    · exact ht2 hne t ⟨h, ht.2⟩
  follow hne x hcont hsol hx0 := by
    have s1 := ha.follow hne x (hcont.mono (Icc_subset_Icc le_rfl h2))
      (fun t ht hin => hsol t ⟨ht.1, ht.2.trans h2⟩ hin) hx0
    have hX := (ha.encl x s1 hx0).1
    have s2 := hb.follow hne x (hcont.mono (Icc_subset_Icc h1 le_rfl))
      (fun t ht hin => hsol t ⟨h1.trans ht.1, ht.2⟩ hin) hX
    intro t ht
    rcases le_total t tm with h | h
    · exact s1 t ⟨ht.1, h⟩
    · exact s2 t ⟨h, ht.2⟩
  init := ha.init

omit [ExtTbl] [ExtSem] in
/-- `parAnd` is `&&` (the task is only an evaluation strategy). -/
theorem parAnd_eq (a b : Unit → Bool) : parAnd a b = (a () && b ()) := rfl

/-- **Split certificates.** If every accepted leaf is a checked piece, so is every accepted tree. -/
theorem splitCheck_piece {C : Type}
    {chk : ℚ → List (ℚ × ℚ) → ℚ → List (ℚ × ℚ) → C → Bool}
    (hleaf : ∀ t0 b t1 goal c, chk t0 b t1 goal c = true → PieceOK fs n tube t0 b t1 goal) :
    ∀ (cert : SplitCert C) (t0 : ℚ) (b : List (ℚ × ℚ)) (t1 : ℚ) (goal : List (ℚ × ℚ)),
      splitCheck chk t0 b t1 goal cert = true → PieceOK fs n tube t0 b t1 goal := by
  intro cert
  induction cert with
  | leaf c => exact fun t0 b t1 goal h => hleaf t0 b t1 goal c h
  | split d m l r ihl ihr =>
    intro t0 b t1 goal h
    simp only [splitCheck, parAnd_eq, Bool.and_eq_true] at h
    exact PieceOK.cut (ihl _ _ _ _ h.1) (ihr _ _ _ _ h.2)
  | seq tm X a c iha ihc =>
    intro t0 b t1 goal h
    simp only [splitCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, ha⟩, hc⟩ := h
    exact PieceOK.seq (by exact_mod_cast h1) (by exact_mod_cast h2) (iha _ _ _ _ ha)
      (ihc _ _ _ _ hc)

/-! ### Existence and uniqueness for a checked piece -/

theorem PieceOK.unique {t0 t1 : ℚ} {b goal : List (ℚ × ℚ)} {M L : ℚ}
    (hP : PieceOK fs n tube t0 b t1 goal) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x y : ℝ → Fin n → ℝ)
    (hx : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hy : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t)
    (hx0 : InRatBox (x t0) b) (heq : x t0 = y t0) : EqOn x y (Icc (t0 : ℝ) t1) := by
  have hxt := (hP.encl x hx hx0).2 hne
  have hyt := (hP.encl y hy (heq ▸ hx0)).2 hne
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => {z | InRatBox z tube})
    (v := fun t => odeField fs t)
    (fun t ht => field_lipschitzOn hn hL (Ico_subset_Icc_self ht))
    (fun t ht => (hx t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hxt t (Ico_subset_Icc_self ht))
    (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hyt t (Ico_subset_Icc_self ht)) heq

theorem PieceOK.exists {t0 t1 : ℚ} {b goal : List (ℚ × ℚ)} {M L : ℚ}
    (hP : PieceOK fs n tube t0 b t1 goal) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 b) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t := by
  obtain ⟨htl, ht01, hs⟩ := lipOK_spec hn hL
  have hx0t : InRatBox x0 tube := hP.init hne x0 hx0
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
  refine hP.follow hne α (fun t ht => (hαd t ht).continuousAt.continuousWithinAt)
    (fun t ht hin => ?_) (by rw [show α t0 = x0 from hα0]; exact hx0)
  have e1 : clampR t0 t1 t = t := clampR_eq ht.1 ht.2
  have e2 : clampV tube (α t) = α t := funext fun i => clampR_eq (hin i).1 (hin i).2
  have := hαd t ht
  simp only [hg, clampField, e1, e2] at this
  exact this

/-- **Existence, uniqueness and enclosure** for a checked piece (as `lohV_exists_unique`). -/
theorem PieceOK.exists_unique {t0 t1 : ℚ} {b goal : List (ℚ × ℚ)} {M L : ℚ}
    (hP : PieceOK fs n tube t0 b t1 goal) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 b) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) := by
  obtain ⟨x, hx0', hx⟩ := hP.exists hne hL hn x0 hx0
  have hxs : InRatBox (x t0) b := by rw [hx0']; exact hx0
  obtain ⟨hg, ht⟩ := hP.encl x hx hxs
  refine ⟨x, hx0', hx, hg, ht hne, fun y hy hy0 => ?_⟩
  exact hP.unique hne hL hn y x hy hx (by rw [hy0]; exact hx0) (by rw [hy0, hx0'])

/-! ### Leaves -/

theorem tmP_piece {p Md : ℕ} {t0 : ℚ} {hs : List ℚ} {b : List (ℚ × ℚ)}
    {cs : List TStepV} {t1 : ℚ} {goal : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : tmCheckP fs p Md t0 hs b cs t1 goal tube = true) : PieceOK fs n tube t0 b t1 goal where
  encl x hsol hx0 := tmP_sound hn hc x hsol hx0
  follow hne x hcont hsol hx0 := tmP_follow hc hne hn hcont hsol hx0
  init hne y hy := by
    simp only [tmCheckP, Bool.and_eq_true, Bool.or_eq_true] at hc
    rcases hc.1.2 with he | ⟨⟨htl, h0⟩, _⟩
    · exact absurd (List.isEmpty_iff.1 he) hne
    · have hbl : b.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hc.1.1.1.1
      have htl' : tube.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true htl
      exact allInRat_sound h0 htl' (inBox_boxes hbl hy)

theorem lohP_piece {p : ℕ} {t0 : ℚ} {hs : List ℚ} {b : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : lohCheckP fs p t0 hs b cs t1 goal tube = true) : PieceOK fs n tube t0 b t1 goal where
  encl x hsol hx0 := lohP_sound hn hc x hsol hx0
  follow hne x hcont hsol hx0 := lohP_follow hc hne hn hcont hsol hx0
  init hne y hy := by
    simp only [lohCheckP, Bool.and_eq_true, Bool.or_eq_true] at hc
    rcases hc.1.2 with he | ⟨⟨htl, h0⟩, _⟩
    · exact absurd (List.isEmpty_iff.1 he) hne
    · have hbl : b.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hc.1.1.1.1
      have htl' : tube.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true htl
      exact allInRat_sound h0 htl' (inBox_boxes hbl hy)

theorem lohPD_piece {p : ℕ} {t0 : ℚ} {hs : List ℚ} {b : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal : List (ℚ × ℚ)} (hn : fs.length = n)
    (hc : lohCheckPD fs p t0 hs b cs t1 goal tube = true) : PieceOK fs n tube t0 b t1 goal where
  encl x hsol hx0 := lohPD_sound hn hc x hsol hx0
  follow hne x hcont hsol hx0 := lohPD_follow hc hne hn hcont hsol hx0
  init hne y hy := by
    simp only [lohCheckPD, Bool.and_eq_true, Bool.or_eq_true] at hc
    rcases hc.1.2 with he | ⟨⟨htl, h0⟩, _⟩
    · exact absurd (List.isEmpty_iff.1 he) hne
    · have hbl : b.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hc.1.1.1.1
      have htl' : tube.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true htl
      exact allInRat_sound h0 htl' (inBox_boxes hbl hy)

/-! ### Split checkers -/

theorem tmSplit_piece {p Md : ℕ} {t0 : ℚ} {hs : List ℚ}
    {bs0 : List (ℚ × ℚ)} {cert : SplitCert (List TStepV)} {t1 : ℚ} {goal : List (ℚ × ℚ)}
    (hn : fs.length = n) (hc : tmSplitCheck fs p Md t0 hs bs0 cert t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal :=
  splitCheck_piece (chk := fun a b c g cs => tmCheckP fs p Md a hs b cs c g tube)
    (fun _ _ _ _ _ h => tmP_piece hn h) cert t0 bs0 t1 goal
    (by unfold tmSplitCheck at hc; exact hc)

theorem lohSplitP_piece {p : ℕ} {t0 : ℚ} {hs : List ℚ}
    {bs0 : List (ℚ × ℚ)} {cert : SplitCert (List LStepV)} {t1 : ℚ} {goal : List (ℚ × ℚ)}
    (hn : fs.length = n) (hc : lohSplitCheckP fs p t0 hs bs0 cert t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal :=
  splitCheck_piece (chk := fun a b c g cs => lohCheckP fs p a hs b cs c g tube)
    (fun _ _ _ _ _ h => lohP_piece hn h) cert t0 bs0 t1 goal
    (by unfold lohSplitCheckP at hc; exact hc)

theorem lohSplitPD_piece {p : ℕ} {t0 : ℚ} {hs : List ℚ}
    {bs0 : List (ℚ × ℚ)} {cert : SplitCert (List LStepV)} {t1 : ℚ} {goal : List (ℚ × ℚ)}
    (hn : fs.length = n) (hc : lohSplitCheckPD fs p t0 hs bs0 cert t1 goal tube = true) :
    PieceOK fs n tube t0 bs0 t1 goal :=
  splitCheck_piece (chk := fun a b c g cs => lohCheckPD fs p a hs b cs c g tube)
    (fun _ _ _ _ _ h => lohPD_piece hn h) cert t0 bs0 t1 goal
    (by unfold lohSplitCheckPD at hc; exact hc)

/-- **Soundness of split Taylor-model certificates.** Every solution starting in `bs0` ends in
`goal` and, with a tube, stays in it. -/
theorem tmSplit_sound {p Md : ℕ} {t0 : ℚ} {hs : List ℚ}
    {bs0 : List (ℚ × ℚ)} {cert : SplitCert (List TStepV)} {t1 : ℚ} {goal : List (ℚ × ℚ)}
    (hn : fs.length = n) (hc : tmSplitCheck fs p Md t0 hs bs0 cert t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (tmSplit_piece hn hc).encl x hsol hx0

theorem lohSplitP_sound {p : ℕ} {t0 : ℚ} {hs : List ℚ}
    {bs0 : List (ℚ × ℚ)} {cert : SplitCert (List LStepV)} {t1 : ℚ} {goal : List (ℚ × ℚ)}
    (hn : fs.length = n) (hc : lohSplitCheckP fs p t0 hs bs0 cert t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (lohSplitP_piece hn hc).encl x hsol hx0

theorem lohSplitPD_sound {p : ℕ} {t0 : ℚ} {hs : List ℚ}
    {bs0 : List (ℚ × ℚ)} {cert : SplitCert (List LStepV)} {t1 : ℚ} {goal : List (ℚ × ℚ)}
    (hn : fs.length = n) (hc : lohSplitCheckPD fs p t0 hs bs0 cert t1 goal tube = true)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : InRatBox (x t0) bs0) :
    InRatBox (x t1) goal ∧ (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) :=
  (lohSplitPD_piece hn hc).encl x hsol hx0

/-- **Existence, uniqueness and enclosure** for split Taylor-model certificates: for every `x₀`
in `bs0` there is a unique solution on `[t₀, t1]` from `x₀`; it stays in the tube and ends in
`goal`. -/
theorem tmSplit_exists_unique {p Md : ℕ} {t0 : ℚ} {hs : List ℚ}
    {bs0 : List (ℚ × ℚ)} {cert : SplitCert (List TStepV)} {t1 : ℚ} {goal : List (ℚ × ℚ)}
    {M L : ℚ} (hc : tmSplitCheck fs p Md t0 hs bs0 cert t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (tmSplit_piece hn hc).exists_unique hne hL hn x0 hx0

theorem lohSplitP_exists_unique {p : ℕ} {t0 : ℚ} {hs : List ℚ}
    {bs0 : List (ℚ × ℚ)} {cert : SplitCert (List LStepV)} {t1 : ℚ} {goal : List (ℚ × ℚ)}
    {M L : ℚ} (hc : lohSplitCheckP fs p t0 hs bs0 cert t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (lohSplitP_piece hn hc).exists_unique hne hL hn x0 hx0

theorem lohSplitPD_exists_unique {p : ℕ} {t0 : ℚ} {hs : List ℚ}
    {bs0 : List (ℚ × ℚ)} {cert : SplitCert (List LStepV)} {t1 : ℚ} {goal : List (ℚ × ℚ)}
    {M L : ℚ} (hc : lohSplitCheckPD fs p t0 hs bs0 cert t1 goal tube = true) (hne : tube ≠ [])
    (hL : lipOK fs t0 t1 tube M L = true) (hn : fs.length = n) (x0 : Fin n → ℝ)
    (hx0 : InRatBox x0 bs0) :
    ∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
      (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
      InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
      ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
        y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1) :=
  (lohSplitPD_piece hn hc).exists_unique hne hL hn x0 hx0

end split

end RealFP
