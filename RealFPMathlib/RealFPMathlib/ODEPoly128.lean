/-
Soundness over `ℝ` of `Interval64.KF.lohCheckPD` (`Interval128/ODEPoly.lean`): the polynomial-field
Lohner checker with the centre Taylor map and the affine combinations in double-double
(Interval128) arithmetic. Same statements as `lohStepP_sound` / `lohP_sound`.
-/
import RealFPMathlib.ODEPoly
import RealFPMathlib.I128Sound
import Interval128.ODEPoly

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Interval128.Refl (I zeroD hull64 evalD)
open Set

noncomputable section

namespace RealFP

set_option linter.concreteInstances false

/-! ### Double-double helpers -/

theorem mem_embedK {K : KI} {x : ℝ} (hx : x ∈ (toI K).toSet) : x ∈ I128.toSet (embedK K) :=
  I128.mem_ofInterval64 (J := toIv K) hx

theorem forall2_embed {xs : List ℝ} {Ks : List KI}
    (h : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs Ks) :
    List.Forall₂ (fun x X => x ∈ I128.toSet X) xs (Ks.map embedK) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih => exact List.Forall₂.cons (mem_embedK hx) ih

theorem forall2_ofFn_mapI {N : ℕ} {g : Fin N → ℝ} {G : ℕ → I}
    (h : ∀ i : Fin N, g i ∈ I128.toSet (G i)) :
    List.Forall₂ (fun x X => x ∈ I128.toSet X) (List.ofFn g) ((List.range N).map G) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  have := h ⟨i, by simpa using h1⟩
  simpa using this

theorem forall2_qmapD (P : Poly) :
    List.Forall₂ (fun x X => x ∈ I128.toSet X) (P.map fun t => ((t.1 : ℚ) : ℝ))
      (P.map fun t => Interval128.ofRat t.1) := by
  induction P with
  | nil => exact List.Forall₂.nil
  | cons t P ih => exact List.Forall₂.cons (I128.mem_ofRat _) ih

theorem forall2_qmapD' (c : List ℚ) :
    List.Forall₂ (fun x X => x ∈ I128.toSet X) (c.map (Rat.cast : ℚ → ℝ))
      (c.map Interval128.ofRat) := by
  induction c with
  | nil => exact List.Forall₂.nil
  | cons q c ih => exact List.Forall₂.cons (I128.mem_ofRat _) ih

theorem subDK_sound {X : I} {K : KI} (h : subDK X K = true) {y : ℝ} (hy : y ∈ I128.toSet X) :
    WF K ∧ y ∈ (toI K).toSet := by
  unfold subDK at h
  split at h
  · rename_i K' hK'
    have := subK_sound h
    exact ⟨this.2.1, this.2.2 _ (I128.hull64_mem hK' hy).1⟩
  · exact absurd h (by simp)

theorem meetDK_mem {X : I} {K : KI} {y : ℝ} (hX : y ∈ I128.toSet X) (hK : y ∈ (toI K).toSet)
    (hw : WF K) : y ∈ (toI (meetDK X K)).toSet ∧ WF (meetDK X K) := by
  unfold meetDK
  split
  · rename_i K' hK'
    have := I128.hull64_mem hK' hX
    exact meet_mem this.2 hw this.1 hK
  · exact ⟨hK, hw⟩

theorem allSubD_sound {Xs : List I} {Ks : List KI} (h : allSubD Xs Ks = true) {n : ℕ}
    (hl : Xs.length = n) {y : Fin n → ℝ} (hy : ∀ i : Fin n, y i ∈ I128.toSet (Xs.getD i zeroD)) :
    Ks.length = n ∧ (∀ K ∈ Ks, WF K) ∧ InBox y Ks := by
  simp only [allSubD, Bool.and_eq_true, List.all_eq_true, id] at h
  obtain ⟨hlen, hall⟩ := h
  have hKl : Ks.length = n := by rw [← hl]; exact (Nat.eq_of_beq_eq_true hlen).symm
  have hsub : ∀ i < n, subDK (Xs.getD i zeroD) (Ks.getD i zeroK) = true := by
    intro i hi
    have hz : i < (List.zipWith subDK Xs Ks).length := by simp; omega
    have hr := hall _ (List.getElem_mem hz)
    rw [List.getElem_zipWith] at hr
    simpa [List.getD_eq_getElem?_getD, show i < Xs.length by omega,
      show i < Ks.length by omega] using hr
  refine ⟨hKl, all_wf_of_getD fun i hi => ?_, fun i => (subDK_sound (hsub i i.2) (hy i)).2⟩
  have hi' : i < n := by omega
  exact (subDK_sound (hsub i hi') (hy ⟨i, hi'⟩)).1

variable [ExtTbl] [ExtSem]

/-- **Enclosure of a polynomial** by `cevalD` (double-double constants). -/
theorem ced_mem {env : List I} {xs : List ℝ}
    (hx : List.Forall₂ (fun x X => x ∈ I128.toSet X) xs env) (P : Poly) :
    evalP P xs ∈ I128.toSet (cevalD env (toCED P)) := by
  have := I128.evalD_sound (List.rel_append (forall2_qmapD P) hx) (toCED P).1
  have hd : (toCED P).1.denote (P.map (fun t => ((t.1 : ℚ) : ℝ)) ++ xs) = evalP P xs :=
    toCE_denote P xs
  rw [hd] at this
  exact this

omit [ExtTbl] [ExtSem] in
theorem lohDataPDL_base {n : ℕ} {Ls : List (List Poly)} {p : ℕ} {h : ℚ} :
    (lohDataPDL n Ls p h).base = lohDataPL n Ls p h := rfl

section pstep

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

set_option maxHeartbeats 1600000 in
/-- **Step soundness**, double-double centre (same conclusion as `lohStepP_sound`). -/
theorem lohStepPD_sound (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p : ℕ}
    (hp : 0 < p) {a b h : ℚ}
    (hh : ((h : ℚ) : ℝ) = (b : ℝ) - a) {X R : List KI} {c : List ℚ} {A : List (List ℚ)}
    {s : LStep} (hck : lohStepOKPD fs (lohDataPDL n (liePolys F p) p h) a b X c A R s = true)
    (hsol : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t)
    (hXw : ∀ K ∈ X, WF K) (hXl : X.length = n) (_hRw : ∀ K ∈ R, WF K)
    (hx0 : InBox (x a) X) (haff : AffIn (x a) c A R) :
    (∀ t ∈ Icc (a : ℝ) b, InBox (x t) s.1) ∧ (∀ K ∈ s.2.1, WF K) ∧ s.2.1.length = n ∧
      InBox (x b) s.2.1 ∧ (∀ K ∈ s.2.2.1, WF K) ∧
      AffIn (x b) s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 := by
  obtain ⟨B, X', R', c', A', Ai'⟩ := s
  simp only [lohStepOKPD, picardOKO_eq, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨habq, hcl⟩, hRl⟩, hP⟩, hRs⟩, hXs⟩, hid⟩ := hck
  have hFl : F.length = n := by rw [(polyFs_spec fs F hF).1, hn]
  set Ls := liePolys F p with hLs
  have hab : (a : ℝ) < b := by exact_mod_cast habq
  have hcl' : c.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hcl
  have hRl' : R.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hRl
  obtain ⟨hBw, hBl, hB⟩ := picard_sound hn hP hsol hx0
  obtain ⟨r, hrR, hxa⟩ := haff
  set D := lohDataPDL n Ls p h with hD
  set T0 := KI.ofRat a with hT0
  set C := c.map KI.ofRat with hC
  set envT := KI.ofRatInterval a b :: B with henvT
  set XH := hullL X C with hXH
  set envM := T0 :: XH with henvM
  have hCl : C.length = n := by rw [hC, List.length_map, hcl']
  obtain ⟨hXHw, hXHl, hXH1, hXH2⟩ := hullL_spec hXw (cmap_wf c) hXl hCl
  set cR : Fin n → ℝ := fun i => (qget c i : ℝ) with hcR
  have hcin : InBox cR C := fun i => by
    have := forall2_cmap (n := n) hcl'
    have h2 := forall2_getD this (i := i) (by simp [hcl'])
    rwa [getD_ofFn' _ _ i.2] at h2
  have hT0w : WF T0 := (ofRat_toI _).2
  have hTw : ∀ K ∈ envT, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact (ofRatInterval_toI _ _).2
    · exact hBw K hK
  have hMw : ∀ K ∈ envM, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0w
    · exact hXHw K hK
  have hT : ∀ k : Fin n, ∃ ξ ∈ Ioo (a : ℝ) b, x b k =
      evalP (phiL Ls p h k) ((a : ℝ) :: List.ofFn (x a)) +
        evalP (remL Ls p h k) (ξ :: List.ofFn (x ξ)) := by
    intro k
    obtain ⟨ξ, hξ, e⟩ := poly_taylor hn hF hab hsol hp k
    refine ⟨ξ, hξ, ?_⟩
    rw [e, evalP_phiL (by rw [hFl]; exact k.2), evalP_remL (by rw [hFl]; exact k.2), hh]
  choose ξ hξ hTk using hT
  have hM : ∀ k : Fin n, ∃ d : Fin n → ℝ,
      (∀ j : Fin n, d j ∈ (toI (ceval envM (toCE (pDeriv (phiL Ls p h k) (j + 1))))).toSet) ∧
      evalP (phiL Ls p h k) ((a : ℝ) :: List.ofFn (x a)) -
        evalP (phiL Ls p h k) ((a : ℝ) :: List.ofFn cR) = ∑ j : Fin n, d j * (x a j - cR j) :=
    fun k => poly_mvt_shift hXHw hXHl hT0w _ (mem_ofRatK a) (hXH2 _ hcin) (hXH1 _ hx0)
  choose d hd hmv using hM
  set PR : Fin n → ℝ := fun k => evalP (phiL Ls p h k) ((a : ℝ) :: List.ofFn cR) with hPR
  set eR : Fin n → ℝ := fun k => evalP (remL Ls p h k) (ξ k :: List.ofFn (x (ξ k))) with heR
  have hxb : ∀ k : Fin n, x b k = PR k + ∑ j : Fin n, d k j * ∑ l : Fin n, (mget A j l : ℝ) * r l + eR k := by
    intro k
    rw [hTk k]
    have := hmv k
    have e2 : ∀ j, x a j - cR j = ∑ l : Fin n, (mget A j l : ℝ) * r l := fun j => by
      rw [hxa j]; simp [hcR]
    simp only [e2] at this
    simp only [hPR, heR]; linarith
  set AiR : Fin n → Fin n → ℝ := fun i k => (mget Ai' i k : ℝ) with hAiR
  set r' : Fin n → ℝ := fun i => ∑ k, AiR i k * (x b k - (qget c' k : ℝ)) with hr'
  have hn0 : ∀ q : Fin (n * n), 0 < n := fun q => by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact absurd q.2 (by simp [h0])
    · exact h0
  set dq : Fin (n * n) → ℝ := fun q =>
    d ⟨q / n, Nat.div_lt_of_lt_mul (by simp)⟩
      ⟨q % n, Nat.mod_lt _ (hn0 q)⟩ with hdq
  set envRl := List.ofFn PR ++ List.ofFn eR ++ List.ofFn r ++ List.ofFn dq with henvRl
  obtain ⟨g1, g2, g3, g4⟩ := loh_getD_app4 (z := List.ofFn dq) (List.length_ofFn (f := PR))
    (List.length_ofFn (f := eR)) (List.length_ofFn (f := r))
  have hkn : ∀ (k j : Fin n), (k : ℕ) * n + j < n * n := fun k j => by
    have := k.2; have := j.2; nlinarith
  have hdqk : ∀ k j : Fin n, (List.ofFn dq).getD (k * n + j) 0 = d k j := by
    intro k j
    rw [getD_ofFn' _ _ (hkn k j)]
    have hn' : 0 < n := Fin.pos k
    simp only [hdq]
    congr 1 <;> ext <;> simp only
    · rw [show (k : ℕ) * n + j = j + n * k by ring, Nat.add_mul_div_left _ _ hn',
        Nat.div_eq_of_lt j.2, zero_add]
    · rw [show (k : ℕ) * n + j = j + n * k by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt j.2]
  have hrexp : ∀ i : Fin n, (rexpE n A Ai' c' i).denote envRl = r' i := by
    intro i
    have f1 : ∀ k : Fin n, envRl.getD k 0 = PR k := fun k => by
      rw [g1 _ k.2, getD_ofFn' _ _ k.2]
    have f2 : ∀ k : Fin n, envRl.getD (n + k) 0 = eR k := fun k => by
      rw [g2 _ k.2, getD_ofFn' _ _ k.2]
    have f3 : ∀ k : Fin n, envRl.getD (2 * n + k) 0 = r k := fun k => by
      rw [g3 _ k.2, getD_ofFn' _ _ k.2]
    have f4 : ∀ k j : Fin n, envRl.getD (3 * n + (k * n + j)) 0 = d k j := fun k j => by
      rw [g4, hdqk]
    simp only [rexpE, IExpr.denote, denote_sumN]
    simp only [Finset.sum_range, f1, f2, f3, f4]
    simp only [hr', hAiR, hxb]
    have alg : ∀ l : Fin n, (∑ k : Fin n, ∑ j : Fin n, (mget Ai' i k : ℝ) * d k j *
        (mget A j l : ℝ)) * r l = ∑ k : Fin n, ∑ j : Fin n,
          (mget Ai' i k : ℝ) * (d k j * ((mget A j l : ℝ) * r l)) := by
      intro l; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    simp only [alg]
    rw [Finset.sum_comm]
    have e3 : ∀ k : Fin n, (∑ y : Fin n, ∑ j : Fin n, (mget Ai' i k : ℝ) *
        (d k j * ((mget A j y : ℝ) * r y))) =
        (mget Ai' i k : ℝ) * ∑ j : Fin n, d k j * ∑ l : Fin n, (mget A j l : ℝ) * r l := by
      intro k
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    simp only [e3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  -- interval environment (double-double)
  set E := D.base.rem.map (ceval envT) with hE
  set envDc : List I := Interval128.ofRat a :: c.map Interval128.ofRat with henvDc
  set envK : List I := D.phiD.map (cevalD envDc) ++ E.map embedK ++ R.map embedK ++
    (D.base.dphi.map (ceval envM)).map embedK with henvK
  have hfaD : List.Forall₂ (fun x X => x ∈ I128.toSet X) ((a : ℝ) :: List.ofFn cR) envDc := by
    refine List.Forall₂.cons (I128.mem_ofRat a) ?_
    have e : List.ofFn cR = c.map (Rat.cast : ℚ → ℝ) := by
      apply List.ext_getElem (by simp [hcl'])
      intro i h1 h2
      have hi : i < c.length := by simpa using h2
      simp only [List.getElem_ofFn, List.getElem_map, hcR, qget, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
    rw [e]; exact forall2_qmapD' c
  have hξenv : ∀ k : Fin n, List.Forall₂ (fun x X => x ∈ (toI X).toSet)
      (ξ k :: List.ofFn (x (ξ k))) envT := fun k =>
    List.Forall₂.cons (mem_ofRatIntervalK (hξ k).1.le (hξ k).2.le)
      (forall2_ofFn hBl (hB _ (Ioo_subset_Icc_self (hξ k))))
  have hF : List.Forall₂ (fun x X => x ∈ I128.toSet X) envRl envK := by
    refine List.rel_append (List.rel_append (List.rel_append ?_ ?_)
      (forall2_embed (forall2_ofFn hRl' hrR))) ?_
    · rw [hD]; simp only [lohDataPDL, List.map_map]
      exact forall2_ofFn_mapI (G := fun k => cevalD envDc (toCED (phiL Ls p h k)))
        fun k => ced_mem hfaD _
    · refine forall2_embed ?_
      rw [hE, hD]; simp only [lohDataPDL, lohDataPL, List.map_map]
      exact forall2_ofFn_map (G := fun k => ceval envT (toCE (remL Ls p h k)))
        fun k => (ce_mem hTw (hξenv k) _).1
    · rw [hD]; simp only [lohDataPDL]
      refine forall2_embed ?_
      simp only [lohDataPL, List.map_map]
      refine forall2_ofFn_map (G := fun q => ceval envM
        (toCE (pDeriv (((List.range n).map (phiL Ls p h)).getD (q / n) []) (q % n + 1)))) fun q => ?_
      have hq : (q : ℕ) / n < n := Nat.div_lt_of_lt_mul (by simp)
      rw [getD_map_range _ _ hq]
      exact hd ⟨q / n, hq⟩ ⟨q % n, Nat.mod_lt _ (hn0 q)⟩
  have hRc : ∀ i : Fin n, (lohBoxesPD fs.length D a b X c A R B R' c' A' Ai').1.getD i zeroD =
      evalD envK (rexpE n A Ai' c' i) := fun i => by
    simp only [lohBoxesPD]; rw [hn, getD_map_range _ _ i.2]
  have hRcl : (lohBoxesPD fs.length D a b X c A R B R' c' A' Ai').1.length = n := by
    simp [lohBoxesPD, hn]
  obtain ⟨hR'l, hR'w, hr'R'⟩ := allSubD_sound hRs hRcl (y := r') fun i => by
    rw [hRc i, ← hrexp i]; exact I128.evalD_sound hF _
  -- the identity `x(b) = c' + A'·r'`
  rw [hn] at hid
  have hxb' : ∀ i : Fin n, x b i = (qget c' i : ℝ) + ∑ l : Fin n, (mget A' i l : ℝ) * r' l := by
    intro i
    have := matvec_id (A := fun i l => (mget A' i l : ℝ)) (B := AiR) (matIdOK_sound hid)
      (fun k => x b k - (qget c' k : ℝ)) i
    simp only [hr']; rw [this]; ring
  -- the end box
  have hE_getD : ∀ i : Fin n, E.getD i zeroK = ceval envT (toCE (remL Ls p h i)) := fun i => by
    rw [hE, hD]; simp only [lohDataPDL, lohDataPL, List.map_map]; rw [getD_map_range _ _ i.2]; rfl
  have hXc : ∀ i : Fin n, (lohBoxesPD fs.length D a b X c A R B R' c' A' Ai').2.getD i zeroK =
      meetDK (evalD (R'.map embedK) (affE n c' A' i))
        (evalK [ceval (T0 :: X) (toCE (phiL Ls p h i)), E.getD i zeroK] (.add (.var 0) (.var 1))) :=
    fun i => by
      simp only [lohBoxesPD, evalKO_eq]
      rw [hn, getD_map_range _ _ i.2, hD, lohDataPDL_base, lohDataPL_phi_getD i.2]
      rfl
  have hXcl : (lohBoxesPD fs.length D a b X c A R B R' c' A' Ai').2.length = n := by
    simp [lohBoxesPD, hn]
  have hTXw : ∀ K ∈ T0 :: X, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0w
    · exact hXw K hK
  have hxbin : InBox (x b) (lohBoxesPD fs.length D a b X c A R B R' c' A' Ai').2 := fun i => by
    rw [hXc i]
    have m1 := I128.evalD_sound (forall2_embed (forall2_ofFn hR'l hr'R')) (affE n c' A' i)
    have e1 : (affE n c' A' i).denote (List.ofFn r') = x b i := by
      rw [hxb' i]
      simp only [affE, IExpr.denote, denote_sumN, Finset.sum_range, getD_ofFn' _ _ (Fin.is_lt _),
        Fin.eta]
    rw [e1] at m1
    have mP := ce_mem hTXw (List.Forall₂.cons (mem_ofRatK a) (forall2_ofFn hXl hx0)) (phiL Ls p h i)
    have mE := ce_mem hTw (hξenv i) (remL Ls p h i)
    rw [← hE_getD i] at mE
    have hw2 : ∀ K ∈ [ceval (T0 :: X) (toCE (phiL Ls p h i)), E.getD i zeroK], WF K := by
      intro K hK
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl
      · exact mP.2
      · exact mE.2
    have m2 := memK hw2 (List.Forall₂.cons mP.1 (List.Forall₂.cons mE.1 List.Forall₂.nil))
      (.add (.var 0) (.var 1))
    have e2 : (IExpr.add (.var 0) (.var 1)).denote
        [evalP (phiL Ls p h i) ((a : ℝ) :: List.ofFn (x a)),
          evalP (remL Ls p h i) (ξ i :: List.ofFn (x (ξ i)))] = x b i := by
      rw [hTk i]; simp [IExpr.denote]
    rw [e2] at m2
    exact (meetDK_mem m1 m2.1 m2.2).1
  obtain ⟨hX'l, hX'w, hX'in⟩ := allSub_sound hXs hXcl hxbin
  exact ⟨hB, hX'w, hX'l, hX'in, hR'w, r', hr'R', hxb'⟩

omit [ExtSem] in
theorem lohRunPD_le {Ds : List LohDataPD} {hs : List ℚ} :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI), lohRunPD fs Ds hs a X c A R cs = some (te, Xf) → (a : ℝ) ≤ te := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R te Xf hr
    simp only [lohRunPD, Option.some.injEq, Prod.mk.injEq] at hr
    rw [hr.1]
  | cons ks cs ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R te Xf hr
    simp only [lohRunPD] at hr
    cases hc : (Nat.blt k hs.length &&
        lohStepOKPD fs (Ds.getD k lohDefaultPD) a (a + hs.getD k 0) X c A R s) with
    | false => rw [hc] at hr; simp at hr
    | true =>
      rw [hc] at hr
      simp only [Bool.cond_true] at hr
      have hlt : a < a + hs.getD k 0 := by
        obtain ⟨B, X', R', c', A', Ai'⟩ := s
        simp only [lohStepOKPD, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.2.1.1.1.1.1.1
      have : (a : ℝ) < ((a + hs.getD k 0 : ℚ) : ℝ) := by exact_mod_cast hlt
      exact this.le.trans (ih _ _ _ _ _ te Xf hr)

omit [ExtTbl] [ExtSem] in
theorem lohDsPD_getD {Ls : List (List Poly)} {p : ℕ} {hs : List ℚ} {k : ℕ} (hk : k < hs.length) :
    (hs.map (lohDataPDL n Ls p)).getD k lohDefaultPD = lohDataPDL n Ls p (hs.getD k 0) := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- **The run** (polynomial fields, variable steps). -/
theorem lohRunPD_sound (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p : ℕ}
    (hp : 0 < p) {hs : List ℚ} :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI),
      lohRunPD fs (hs.map (lohDataPDL n (liePolys F p) p)) hs a X c A R cs = some (te, Xf) →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      (∀ t ∈ Icc (a : ℝ) te, HasDerivAt x (odeField fs t (x t)) t) →
      InBox (x a) X → AffIn (x a) c A R →
      InBox (x te) Xf ∧ ∀ t ∈ Icc (a : ℝ) te, t ≠ a → ∃ s ∈ cs, InBox (x t) s.2.1 := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R te Xf hr _ _ _ _ hx0 _
    simp only [lohRunPD, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hx0, fun t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
  | cons ks cs ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R te Xf hr hXw hXl hRw hsol hx0 haff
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
      have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
        fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩
      obtain ⟨hB, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
        lohStepPD_sound hn hF hp hh hc hsolab hXw hXl hRw hx0 haff
      have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
        obtain ⟨B, X', R', c', A', Ai'⟩ := s
        simp only [lohStepOKPD, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact_mod_cast hc.1.1.1.1.1.1.le
      obtain ⟨hxe, htube⟩ := ih _ _ _ _ _ te Xf hr hX'w hX'l hR'w
        (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩) hxb haff'
      refine ⟨hxe, fun t ht _ => ?_⟩
      rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb | htb
      · exact ⟨(k, s), List.mem_cons_self .., hB t ⟨ht.1, htb⟩⟩
      · obtain ⟨c, hc, hct⟩ := htube t ⟨htb.le, ht.2⟩ (ne_of_gt htb)
        exact ⟨c, List.mem_cons_of_mem _ hc, hct⟩

end pstep


omit [ExtTbl] [ExtSem] in
theorem lohDatasPD_some {fs : List IExpr} {p : ℕ} {hs : List ℚ} {Ds : List LohDataPD}
    (h : lohDatasPD fs p hs = some Ds) :
    ∃ F, polyFs fs = some F ∧ Ds = hs.map (lohDataPDL fs.length (liePolys F p) p) := by
  unfold lohDatasPD at h
  split at h
  · simp at h
  · rename_i F hF
    exact ⟨F, hF, (Option.some.inj h).symm⟩

/-- **Soundness of `lohCheckPD`** (polynomial fields): every solution on `[t0, t1]` starting in
`bs0` ends in `goal`, and stays in `tube` when one is given. -/
theorem lohPD_sound {fs : List IExpr} {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {n : ℕ} (hn : fs.length = n)
    (hc : lohCheckPD fs p t0 hs bs0 cs t1 goal tube = true)
    (x : ℝ → Fin n → ℝ)
    (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : ∀ i : Fin n, ((bs0.getD i (0, 0)).1 : ℝ) ≤ x t0 i ∧ x t0 i ≤ (bs0.getD i (0, 0)).2) :
    (∀ i : Fin n, ((goal.getD i (0, 0)).1 : ℝ) ≤ x t1 i ∧ x t1 i ≤ (goal.getD i (0, 0)).2) ∧
    (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, ∀ i : Fin n,
      ((tube.getD i (0, 0)).1 : ℝ) ≤ x t i ∧ x t i ≤ (tube.getD i (0, 0)).2) := by
  simp only [lohCheckPD, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hlen, hglen⟩, hp⟩, htube⟩, hc⟩ := hc
  have hp' : 0 < p := by rwa [Nat.blt_eq] at hp
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  have hgl : goal.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hglen
  split at hc
  · exact absurd hc (by simp)
  · rename_i Ds hDs
    obtain ⟨F, hF, rfl⟩ := lohDatasPD_some hDs
    split at hc
    · exact absurd hc (by simp)
    · rename_i te Xf hrun
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨rfl, hgoal⟩ := hc
      have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
      have hxb := inBox_boxes hbl hx0
      rw [hn] at hrun
      obtain ⟨hxe, htb⟩ := lohRunPD_sound hn hF hp' cs t0 _ _ _ _ te Xf hrun (boxes_wf bs0) hl
        (boxes_wf _) hsol hxb (lohInit hbl hx0)
      refine ⟨allInRat_sound hgoal hgl hxe, fun hne t ht => ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at htube
      rcases htube with he | ⟨⟨htl, h0⟩, hall⟩
      · exact absurd (List.isEmpty_iff.1 he) hne
      · have htl' : tube.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true htl
        rcases eq_or_ne t t0 with rfl | hne'
        · exact allInRat_sound h0 htl' hxb
        · obtain ⟨c, hc, hct⟩ := htb t ht hne'
          exact allInRat_sound (hall c hc) htl' hct


end RealFP
