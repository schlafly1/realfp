/-
Soundness over `ℝ` of the Taylor-model checker `Interval64.KF.tmCheckP`
(`Interval64/Kernel/ODETM.lean`): interval-coefficient polynomials (`IPHas`), their arithmetic
and truncation on `[-1, 1]ⁿ`, the composition `φ(a, T(u))`, and the step / run / check theorems.
-/
import RealFPMathlib.ODEPoly
import RealFPMathlib.ODEExist
import Interval64.Kernel.ODETM

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Set

noncomputable section

namespace RealFP

set_option linter.concreteInstances false

/-! ### Interval-coefficient polynomials -/

/-- `v` is a value at `u` of the interval polynomial `P`: `v = Σ cᵢ·u^mᵢ` with `cᵢ ∈ Cᵢ`. -/
def IPHas : ℝ → IvPoly → List ℝ → Prop
  | v, [], _ => v = 0
  | v, t :: P, u => ∃ c ∈ t.1.toSet, IPHas (v - c * evalM t.2 u) P u

/-- `u ∈ [-1, 1]ⁿ`. -/
def UnitL (u : List ℝ) : Prop := ∀ y ∈ u, |y| ≤ 1

theorem ipHas_nil (u : List ℝ) : IPHas 0 [] u := rfl

theorem ipInsert_has {C : Interval64} {m : Mono} {c v : ℝ} {u : List ℝ} (hc : c ∈ C.toSet) :
    ∀ {P : IvPoly}, IPHas v P u → IPHas (v + c * evalM m u) (ipInsert (C, m) P) u
  | [], h => by
    simp only [IPHas] at h; subst h
    exact ⟨c, hc, by simp [IPHas]⟩
  | s :: P, h => by
    obtain ⟨c1, hc1, h1⟩ := h
    simp only [ipInsert]
    split
    · rename_i he
      have he' : s.2 = m := by simpa using he
      refine ⟨c1 + c, add_mem_toSet hc1 hc, ?_⟩
      have : v + c * evalM m u - (c1 + c) * evalM s.2 u = v - c1 * evalM s.2 u := by
        rw [he']; ring
      rw [this]; exact h1
    · refine ⟨c1, hc1, ?_⟩
      have := ipInsert_has (m := m) hc h1
      have e : v + c * evalM m u - c1 * evalM s.2 u = v - c1 * evalM s.2 u + c * evalM m u := by
        ring
      rw [e]; exact this

theorem ipAdd_has {u : List ℝ} : ∀ (Q P : IvPoly) {v w : ℝ}, IPHas v P u → IPHas w Q u →
    IPHas (v + w) (ipAdd P Q) u
  | [], P, v, w, hP, hQ => by
    simp only [IPHas] at hQ; subst hQ
    simpa [ipAdd] using hP
  | t :: Q, P, v, w, hP, hQ => by
    obtain ⟨c, hc, h1⟩ := hQ
    have h2 := ipInsert_has (m := t.2) hc hP
    have h3 := ipAdd_has Q _ h2 h1
    have e : v + c * evalM t.2 u + (w - c * evalM t.2 u) = v + w := by ring
    rw [e] at h3
    simpa [ipAdd] using h3

theorem evalM_le_one {u : List ℝ} (hu : UnitL u) : ∀ m : Mono, |evalM m u| ≤ 1 := by
  intro m
  induction m generalizing u with
  | nil => simp [evalM]
  | cons e m ih =>
    simp only [evalM, abs_mul, abs_pow]
    have h1 : |u.headD 0| ≤ 1 := by
      cases u with
      | nil => simp
      | cons y u => exact hu y (by simp)
    have h2 : UnitL u.tail := fun y hy => hu y (List.mem_of_mem_tail hy)
    calc |u.headD 0| ^ e * |evalM m u.tail| ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (abs_nonneg _) h1) (ih h2) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem evalM_zeros (u : List ℝ) : ∀ m : Mono, (∀ e ∈ m, e = 0) → evalM m u = 1 := by
  intro m
  induction m generalizing u with
  | nil => simp [evalM]
  | cons e m ih =>
    intro h
    simp only [evalM, h e (by simp), pow_zero, one_mul]
    exact ih _ fun e he => h e (by simp [he])

theorem monoRange_mem {u : List ℝ} (hu : UnitL u) (m : Mono) :
    evalM m u ∈ (monoRange m).toSet := by
  unfold monoRange
  split
  · rename_i h
    rw [evalM_zeros u m (by simpa using h)]
    have := mem_toSet_ofRat (1 : ℚ)
    simpa using this
  · have hb := abs_le.1 (evalM_le_one hu m)
    exact mem_toSet_ofRatInterval (by push_cast; linarith [hb.1]) (by push_cast; linarith [hb.2])

theorem ipMulTerm_has {M : ℕ} {C : Interval64} {m : Mono} {c : ℝ} {u : List ℝ} (hu : UnitL u)
    (hc : c ∈ C.toSet) : ∀ (Q acc : IvPoly) {v w : ℝ}, IPHas w Q u → IPHas v acc u →
      IPHas (v + c * evalM m u * w) (ipMulTerm M (C, m) Q acc) u
  | [], acc, v, w, hQ, hacc => by
    simp only [IPHas] at hQ; subst hQ
    simpa [ipMulTerm] using hacc
  | s :: Q, acc, v, w, hQ, hacc => by
    obtain ⟨d, hd, h1⟩ := hQ
    have hcd : c * d ∈ (kMul C s.1).toSet := mem_toSet_mul hc hd
    have hstep : IPHas (v + c * evalM m u * (d * evalM s.2 u))
        (if monoDeg (monoAdd m s.2) ≤ M then ipInsert (kMul C s.1, monoAdd m s.2) acc
          else ipInsert (kMul (kMul C s.1) (monoRange (monoAdd m s.2)), []) acc) u := by
      split
      · have := ipInsert_has (m := monoAdd m s.2) hcd hacc
        rw [evalM_monoAdd] at this
        convert this using 1; ring
      · have hr : c * d * evalM (monoAdd m s.2) u ∈
            (kMul (kMul C s.1) (monoRange (monoAdd m s.2))).toSet :=
          mem_toSet_mul hcd (monoRange_mem hu (monoAdd m s.2))
        have := ipInsert_has (m := []) hr hacc
        rw [evalM_monoAdd] at this
        simp only [evalM, mul_one] at this
        convert this using 1; ring
    have h3 := ipMulTerm_has (M := M) (m := m) hu hc Q _ h1 hstep
    have e : v + c * evalM m u * (d * evalM s.2 u) + c * evalM m u * (w - d * evalM s.2 u) =
        v + c * evalM m u * w := by ring
    rw [e] at h3
    unfold ipMulTerm at h3 ⊢
    rw [List.foldl_cons]
    exact h3

theorem ipMul_fold_has {M : ℕ} {u : List ℝ} (hu : UnitL u) {Q : IvPoly} {w : ℝ}
    (hQ : IPHas w Q u) : ∀ (P acc : IvPoly) {a v : ℝ}, IPHas a acc u → IPHas v P u →
      IPHas (a + v * w) (P.foldl (fun acc t => ipMulTerm M t Q acc) acc) u
  | [], acc, a, v, hacc, hP => by
    simp only [IPHas] at hP; subst hP
    simpa using hacc
  | t :: P, acc, a, v, hacc, hP => by
    obtain ⟨c, hc, h1⟩ := hP
    have h2 := ipMulTerm_has (M := M) (m := t.2) hu hc Q acc hQ hacc
    have h3 := ipMul_fold_has (M := M) hu hQ P _ h2 h1
    have e : a + c * evalM t.2 u * w + (v - c * evalM t.2 u) * w = a + v * w := by ring
    rw [e] at h3
    simpa using h3

theorem ipMul_has {M : ℕ} {u : List ℝ} (hu : UnitL u) {P Q : IvPoly} {v w : ℝ}
    (hP : IPHas v P u) (hQ : IPHas w Q u) : IPHas (v * w) (ipMul M P Q) u := by
  have := ipMul_fold_has (M := M) hu hQ P [] (ipHas_nil u) hP
  simpa [ipMul] using this

theorem ipOne_has (u : List ℝ) : IPHas 1 ipOne u := by
  refine ⟨1, by simpa using mem_toSet_ofRat (1 : ℚ), ?_⟩
  simp [IPHas, evalM]

theorem ipOfPoly_has (u : List ℝ) : ∀ T : Poly, IPHas (evalP T u) (ipOfPoly T) u
  | [] => by simp [IPHas, ipOfPoly]
  | t :: T => by
    refine ⟨(t.1 : ℝ), mem_toSet_ofRat t.1, ?_⟩
    have := ipOfPoly_has u T
    simpa [ipOfPoly] using this

theorem ipScale_has (q : ℚ) {u : List ℝ} : ∀ (P : IvPoly) {v : ℝ}, IPHas v P u →
    IPHas (q * v) (ipScale q P) u
  | [], v, h => by
    simp only [IPHas] at h; subst h
    simp [IPHas, ipScale]
  | t :: P, v, h => by
    obtain ⟨c, hc, h1⟩ := h
    refine ⟨q * c, mem_toSet_mul (mem_toSet_ofRat q) hc, ?_⟩
    have := ipScale_has q P h1
    have e : (q : ℝ) * v - q * c * evalM t.2 u = q * (v - c * evalM t.2 u) := by ring
    rw [e]
    simpa [ipScale] using this

theorem ipRange_fold {u : List ℝ} (hu : UnitL u) : ∀ (P : IvPoly) (acc : Interval64) {a v : ℝ},
    a ∈ acc.toSet → IPHas v P u →
      a + v ∈ (P.foldl (fun acc t => kAdd acc (kMul t.1 (monoRange t.2))) acc).toSet
  | [], acc, a, v, ha, hP => by
    simp only [IPHas] at hP; subst hP
    simpa using ha
  | t :: P, acc, a, v, ha, hP => by
    obtain ⟨c, hc, h1⟩ := hP
    have h2 : a + c * evalM t.2 u ∈ (kAdd acc (kMul t.1 (monoRange t.2))).toSet :=
      add_mem_toSet ha (mem_toSet_mul hc (monoRange_mem hu t.2))
    have h3 := ipRange_fold hu P _ h2 h1
    have e : a + c * evalM t.2 u + (v - c * evalM t.2 u) = a + v := by ring
    rw [e] at h3
    simpa using h3

theorem ipRange_mem {u : List ℝ} (hu : UnitL u) {P : IvPoly} {v : ℝ} (h : IPHas v P u) :
    v ∈ (ipRange P).toSet := by
  have := ipRange_fold hu P (Interval64.ofRat 0) (a := 0) (by simpa using mem_toSet_ofRat (0 : ℚ)) h
  simpa [ipRange] using this

theorem kOfI_wf (J : Interval64) : WF (kOfI J) := by
  unfold kOfI
  cases h : (J.lo.isNaN || J.hi.isNaN)
  · simp only [Bool.cond_false]; exact ofI_wf _
  · simp only [Bool.cond_true]; exact wf_whole

theorem kOfI_mem {J : Interval64} {x : ℝ} (hx : x ∈ J.toSet) : x ∈ (toI (kOfI J)).toSet := by
  unfold kOfI
  cases h : (J.lo.isNaN || J.hi.isNaN)
  · simp only [Bool.cond_false]
    simp only [Bool.or_eq_false_iff] at h
    have hset : (toI (ofI J)).toSet = J.toSet := by
      simp only [Interval64.toSet, toI, ofI, toBits_toF_toBits h.1, toBits_toF_toBits h.2]
    rw [hset]; exact hx
  · simp only [Bool.cond_true]; rw [toI_whole]; exact mem_toSet_whole _

theorem ipRangeK_mem {u : List ℝ} (hu : UnitL u) {P : IvPoly} {v : ℝ} (h : IPHas v P u) :
    v ∈ (toI (ipRangeK P)).toSet := kOfI_mem (ipRange_mem hu h)

/-! ### Powers, monomials, polynomials of interval polynomials -/

theorem ipIter_has {M : ℕ} {u : List ℝ} (hu : UnitL u) {b : IvPoly} {x : ℝ} (hb : IPHas x b u) :
    ∀ (k : ℕ) (P : IvPoly) {v : ℝ}, IPHas v P u → IPHas (v * x ^ k) (ipIter M b k P) u
  | 0, P, v, h => by simpa [ipIter] using h
  | k + 1, P, v, h => by
    have := ipIter_has (M := M) hu hb k _ (ipMul_has (M := M) hu h hb)
    rw [show v * x * x ^ k = v * x ^ (k + 1) by ring] at this
    simpa [ipIter] using this

theorem powTabGo_getD {M : ℕ} {b : IvPoly} : ∀ (N e : ℕ) (P : IvPoly),
    (powTabGo M b N P).getD e (ipIter M b e P) = ipIter M b e P
  | 0, e, P => by simp [powTabGo]
  | N + 1, 0, P => by simp [powTabGo, ipIter]
  | N + 1, e + 1, P => by
    simp only [powTabGo, List.getD_cons_succ, ipIter]
    exact powTabGo_getD N e _

theorem tab_entry {M N : ℕ} (bs : List IvPoly) (e : ℕ) :
    ((bs.map (powTab M N)).headD []).getD e (ipIter M (bs.headD []) e ipOne) =
      ipIter M (bs.headD []) e ipOne := by
  cases bs with
  | nil => simp
  | cons b bs => simpa [powTab] using powTabGo_getD (M := M) (b := b) N e ipOne

theorem tabGet_eq (M : ℕ) (b : IvPoly) (tab : List IvPoly) (e : ℕ) :
    tabGet M b tab e = tab.getD e (ipIter M b e ipOne) := by
  unfold tabGet
  cases h : tab[e]? <;> simp [List.getD_eq_getElem?_getD, h]

theorem headD_has {u : List ℝ} {vals : List ℝ} {bs : List IvPoly}
    (h : List.Forall₂ (fun x b => IPHas x b u) vals bs) : IPHas (vals.headD 0) (bs.headD []) u := by
  cases h with
  | nil => exact ipHas_nil u
  | cons h1 _ => exact h1

theorem tail_has {u : List ℝ} {vals : List ℝ} {bs : List IvPoly}
    (h : List.Forall₂ (fun x b => IPHas x b u) vals bs) :
    List.Forall₂ (fun x b => IPHas x b u) vals.tail bs.tail := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons _ h2 => exact h2

theorem monoIP_has {M N : ℕ} {u : List ℝ} (hu : UnitL u) : ∀ (m : Mono) (vals : List ℝ)
    (bs : List IvPoly), List.Forall₂ (fun x b => IPHas x b u) vals bs →
      IPHas (evalM m vals) (monoIP M bs (bs.map (powTab M N)) m) u
  | [], vals, bs, _ => by simpa [monoIP, evalM] using ipOne_has u
  | 0 :: m, vals, bs, h => by
    have := monoIP_has (M := M) (N := N) hu m vals.tail bs.tail (tail_has h)
    simp only [monoIP, evalM, pow_zero, one_mul, ← List.map_tail]
    exact this
  | (e + 1) :: m, vals, bs, h => by
    have h1 := ipIter_has (M := M) hu (headD_has h) (e + 1) ipOne (ipOne_has u)
    rw [one_mul] at h1
    have h2 := monoIP_has (M := M) (N := N) hu m vals.tail bs.tail (tail_has h)
    have := ipMul_has (M := M) hu h1 h2
    simp only [monoIP, tabGet_eq, ← List.map_tail]
    rw [tab_entry]
    simpa [evalM] using this

theorem ipEvalPoly_fold {M N : ℕ} {u : List ℝ} (hu : UnitL u) {vals : List ℝ} {bs : List IvPoly}
    (h : List.Forall₂ (fun x b => IPHas x b u) vals bs) : ∀ (Φ : Poly) (acc : IvPoly) {a : ℝ},
      IPHas a acc u → IPHas (a + evalP Φ vals)
        (Φ.foldl (fun acc t => ipAdd acc (ipScale t.1 (monoIP M bs (bs.map (powTab M N)) t.2)))
          acc) u
  | [], acc, a, ha => by simpa using ha
  | t :: Φ, acc, a, ha => by
    have h1 := ipAdd_has _ acc ha (ipScale_has t.1 _ (monoIP_has (M := M) (N := N) hu t.2 vals bs h))
    have h2 := ipEvalPoly_fold (M := M) (N := N) hu h Φ _ h1
    rw [show a + t.1 * evalM t.2 vals + evalP Φ vals = a + evalP (t :: Φ) vals by
      simp; ring] at h2
    simpa using h2

theorem ipEvalPoly_has {M N : ℕ} {u : List ℝ} (hu : UnitL u) {vals : List ℝ} {bs : List IvPoly}
    (h : List.Forall₂ (fun x b => IPHas x b u) vals bs) (Φ : Poly) :
    IPHas (evalP Φ vals) (ipEvalPoly M bs (bs.map (powTab M N)) Φ) u := by
  have := ipEvalPoly_fold (M := M) (N := N) hu h Φ [] (ipHas_nil u)
  simpa [ipEvalPoly] using this

theorem forall2_ofFn_mapIP {N : ℕ} {u : List ℝ} {g : Fin N → ℝ} {G : ℕ → IvPoly}
    (h : ∀ i : Fin N, IPHas (g i) (G i) u) :
    List.Forall₂ (fun x b => IPHas x b u) (List.ofFn g) ((List.range N).map G) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  have := h ⟨i, by simpa using h1⟩
  simpa using this

/-- `y = T(u) + A·r` for some `u ∈ [-1, 1]ⁿ` and `r ∈ R`. -/
def TmIn {n : ℕ} (y : Fin n → ℝ) (T : List Poly) (A : List (List ℚ)) (R : List KI) : Prop :=
  ∃ u : List ℝ, UnitL u ∧ ∃ r : Fin n → ℝ, InBox r R ∧
    ∀ i : Fin n, y i = evalP (T.getD i []) u + ∑ l : Fin n, (mget A i l : ℝ) * r l

variable [ExtTbl] [ExtSem]

section tstep

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

set_option maxHeartbeats 1600000 in
/-- **Step soundness** (Taylor models). If the step check passes, every solution with
`x(a) ∈ X` and `x(a) = T(u) + A·r` stays in `B` on `[a, b]`, ends in `X'` and satisfies
`x(b) = T'(u) + A'·r'` with `r' ∈ R'` (same `u`). -/
theorem tmStep_sound (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p M N : ℕ}
    (hp : 0 < p) {a b h : ℚ}
    (hh : ((h : ℚ) : ℝ) = (b : ℝ) - a) {X R : List KI} {T : List Poly} {A : List (List ℚ)}
    {s : TStep} (hck : tmStepOK fs M N (lohDataTL n (liePolys F p) p h) a b X T A R s = true)
    (hsol : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t)
    (hXw : ∀ K ∈ X, WF K) (hXl : X.length = n) (hRw : ∀ K ∈ R, WF K)
    (hx0 : InBox (x a) X) (htm : TmIn (x a) T A R) :
    (∀ t ∈ Icc (a : ℝ) b, InBox (x t) s.1) ∧ (∀ K ∈ s.2.1, WF K) ∧ s.2.1.length = n ∧
      InBox (x b) s.2.1 ∧ (∀ K ∈ s.2.2.1, WF K) ∧
      TmIn (x b) s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 := by
  obtain ⟨B, X', R', T', A', Ai'⟩ := s
  simp only [tmStepOK, picardOKO_eq, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨⟨habq, hRl⟩, hP⟩, hRs⟩, hXs⟩, hid⟩ := hck
  have hFl : F.length = n := by rw [(polyFs_spec fs F hF).1, hn]
  set Ls := liePolys F p with hLs
  have hab : (a : ℝ) < b := by exact_mod_cast habq
  have hRl' : R.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hRl
  obtain ⟨hBw, hBl, hB⟩ := picard_sound hn hP hsol hx0
  obtain ⟨u, hu, r, hrR, hxa⟩ := htm
  set D := lohDataTL n Ls p h with hD
  set T0 := KI.ofRat a with hT0
  set cR : Fin n → ℝ := fun i => evalP (T.getD i []) u with hcR
  set TB := (List.range n).map fun i => ipRangeK (ipOfPoly (T.getD i [])) with hTB
  have hTBl : TB.length = n := by simp [hTB]
  have hTBw : ∀ K ∈ TB, WF K := by
    intro K hK
    simp only [hTB, List.mem_map] at hK
    obtain ⟨i, -, rfl⟩ := hK
    exact kOfI_wf _
  have hcin : InBox cR TB := fun i => by
    rw [hTB, getD_map_range _ _ i.2]; exact ipRangeK_mem hu (ipOfPoly_has u _)
  set envT := KI.ofRatInterval a b :: B with henvT
  set XH := hullL X TB with hXH
  set envM := T0 :: XH with henvM
  obtain ⟨hXHw, hXHl, hXH1, hXH2⟩ := hullL_spec hXw hTBw hXl hTBl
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
  set PR : Fin n → ℝ := fun k => evalP (phiL Ls p h k) ((a : ℝ) :: List.ofFn cR) -
    evalP (T'.getD k []) u with hPR
  set eR : Fin n → ℝ := fun k => evalP (remL Ls p h k) (ξ k :: List.ofFn (x (ξ k))) with heR
  set yb : Fin n → ℝ := fun k => x b k - evalP (T'.getD k []) u with hyb
  have hxb : ∀ k : Fin n, yb k = PR k + ∑ j : Fin n, d k j * ∑ l : Fin n, (mget A j l : ℝ) * r l + eR k := by
    intro k
    simp only [hyb]
    rw [hTk k]
    have := hmv k
    have e2 : ∀ j, x a j - cR j = ∑ l : Fin n, (mget A j l : ℝ) * r l := fun j => by
      rw [hxa j]; simp [hcR]
    simp only [e2] at this
    simp only [hPR, heR]; linarith
  set z := List.replicate n (0 : ℚ) with hz
  have hz0 : ∀ k : ℕ, (qget z k : ℝ) = 0 := fun k => by
    simp only [qget, hz, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp
  set AiR : Fin n → Fin n → ℝ := fun i k => (mget Ai' i k : ℝ) with hAiR
  set r' : Fin n → ℝ := fun i => ∑ k, AiR i k * (yb k - (qget z k : ℝ)) with hr'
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
  have hrexp : ∀ i : Fin n, (rexpE n A Ai' z i).denote envRl = r' i := by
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
  -- the Taylor-model part
  set bs : List IvPoly := [(Interval64.ofRat a, [])] ::
    (List.range n).map fun i => ipOfPoly (T.getD i []) with hbs
  have hvals : List.Forall₂ (fun x b => IPHas x b u) ((a : ℝ) :: List.ofFn cR) bs := by
    refine List.Forall₂.cons ⟨(a : ℝ), mem_toSet_ofRat a, by simp [IPHas, evalM]⟩ ?_
    exact forall2_ofFn_mapIP fun i => ipOfPoly_has u _
  have hphi : ∀ k : Fin n, D.phiP.getD k [] = phiL Ls p h k := fun k => by
    rw [hD]; simp only [lohDataTL]; rw [getD_map_range _ _ k.2]
  have hDel : ∀ k : Fin n, PR k ∈ (toI (ipRangeK (ipAdd
      (ipEvalPoly M bs (bs.map (powTab M (tmTabN N D))) (D.phiP.getD k []))
      (ipOfPoly (pScale (-1) (T'.getD k [])))))).toSet := fun k => by
    refine ipRangeK_mem hu ?_
    have h1 := ipEvalPoly_has (M := M) (N := tmTabN N D) hu hvals (D.phiP.getD k [])
    have h2 := ipAdd_has _ _ h1 (ipOfPoly_has u (pScale (-1) (T'.getD k [])))
    rw [evalP_pScale, hphi k] at h2
    have e : evalP (phiL Ls p h ↑k) (↑a :: List.ofFn cR) + ((-1 : ℚ) : ℝ) * evalP (T'.getD ↑k []) u
        = PR k := by simp only [hPR]; push_cast; ring
    rw [e, ← hphi k] at h2
    exact h2
  set Dl := (tmDelta M N n D a T T').map ipRangeK with hDl
  have hDlr : Dl = (List.range n).map fun k => ipRangeK (ipAdd
      (ipEvalPoly M bs (bs.map (powTab M (tmTabN N D))) (D.phiP.getD k []))
      (ipOfPoly (pScale (-1) (T'.getD k [])))) := by
    simp only [hDl, tmDelta, List.map_map]; rfl
  set E := D.base.rem.map (ceval envT) with hE
  set envK := Dl ++ E ++ R ++ D.base.dphi.map (ceval envM) with henvK
  have hξenv : ∀ k : Fin n, List.Forall₂ (fun x X => x ∈ (toI X).toSet)
      (ξ k :: List.ofFn (x (ξ k))) envT := fun k =>
    List.Forall₂.cons (mem_ofRatIntervalK (hξ k).1.le (hξ k).2.le)
      (forall2_ofFn hBl (hB _ (Ioo_subset_Icc_self (hξ k))))
  have hF : List.Forall₂ (fun x X => x ∈ (toI X).toSet) envRl envK := by
    refine List.rel_append (List.rel_append (List.rel_append ?_ ?_) (forall2_ofFn hRl' hrR)) ?_
    · rw [hDlr]; exact forall2_ofFn_map fun k => hDel k
    · rw [hE, hD]; simp only [lohDataTL, lohDataPL, List.map_map]
      exact forall2_ofFn_map (G := fun k => ceval envT (toCE (remL Ls p h k)))
        fun k => (ce_mem hTw (hξenv k) _).1
    · rw [hD]; simp only [lohDataTL, lohDataPL, List.map_map]
      refine forall2_ofFn_map (G := fun q => ceval envM
        (toCE (pDeriv (((List.range n).map (phiL Ls p h)).getD (q / n) []) (q % n + 1)))) fun q => ?_
      have hq : (q : ℕ) / n < n := Nat.div_lt_of_lt_mul (by simp)
      rw [getD_map_range _ _ hq]
      exact hd ⟨q / n, hq⟩ ⟨q % n, Nat.mod_lt _ (hn0 q)⟩
  have hKw : ∀ K ∈ envK, WF K := by
    intro K hK
    simp only [henvK, List.mem_append] at hK
    rcases hK with ((hK | hK) | hK) | hK
    · simp only [hDl, List.mem_map] at hK
      obtain ⟨_, -, rfl⟩ := hK
      exact kOfI_wf _
    · simp only [hE, hD, lohDataTL, lohDataPL, List.map_map, List.mem_map, List.mem_range,
        Function.comp_apply] at hK
      obtain ⟨k, hk, rfl⟩ := hK
      exact (ce_mem hTw (hξenv ⟨k, hk⟩) _).2
    · exact hRw K hK
    · simp only [hD, lohDataTL, lohDataPL, List.map_map, List.mem_map, List.mem_range,
        Function.comp_apply] at hK
      obtain ⟨q, -, rfl⟩ := hK
      exact (ce_mem hMw (List.Forall₂.cons (mem_ofRatK a) (forall2_ofFn hXHl (hXH1 _ hx0))) _).2
  have hRc : ∀ i : Fin n, (tmBoxes M N fs.length D a b X T A R B R' T' A' Ai').1.getD i zeroK =
      evalK envK (rexpE n A Ai' z i) := fun i => by
    simp only [tmBoxes, evalKO_eq]; rw [hn, getD_map_range _ _ i.2]
  have hRcl : (tmBoxes M N fs.length D a b X T A R B R' T' A' Ai').1.length = n := by
    simp [tmBoxes, hn]
  have hr'in : InBox r' (tmBoxes M N fs.length D a b X T A R B R' T' A' Ai').1 := fun i => by
    rw [hRc i, ← hrexp i]; exact (memK hKw hF _).1
  obtain ⟨hR'l, hR'w, hr'R'⟩ := allSub_sound hRs hRcl hr'in
  rw [hn] at hid
  have hxb' : ∀ i : Fin n, x b i = evalP (T'.getD i []) u + ∑ l : Fin n, (mget A' i l : ℝ) * r' l := by
    intro i
    have := matvec_id (A := fun i l => (mget A' i l : ℝ)) (B := AiR) (matIdOK_sound hid)
      (fun k => yb k - (qget z k : ℝ)) i
    simp only [hr']; rw [this, hz0, hyb]; ring
  have hE_getD : ∀ i : Fin n, E.getD i zeroK = ceval envT (toCE (remL Ls p h i)) := fun i => by
    rw [hE, hD]; simp only [lohDataTL, lohDataPL, List.map_map]; rw [getD_map_range _ _ i.2]; rfl
  have hXc : ∀ i : Fin n, (tmBoxes M N fs.length D a b X T A R B R' T' A' Ai').2.getD i zeroK =
      KI.meet (evalK [ipRangeK (ipOfPoly (T'.getD i [])), evalK R' (affE n z A' i)]
          (.add (.var 0) (.var 1)))
        (evalK [ceval (T0 :: X) (toCE (phiL Ls p h i)), E.getD i zeroK] (.add (.var 0) (.var 1))) :=
    fun i => by
      simp only [tmBoxes, evalKO_eq]
      rw [hn, getD_map_range _ _ i.2, hD]
      simp only [lohDataTL, lohDataPL_phi_getD i.2]
      rfl
  have hXcl : (tmBoxes M N fs.length D a b X T A R B R' T' A' Ai').2.length = n := by
    simp [tmBoxes, hn]
  have hTXw : ∀ K ∈ T0 :: X, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0w
    · exact hXw K hK
  have hxbin : InBox (x b) (tmBoxes M N fs.length D a b X T A R B R' T' A' Ai').2 := fun i => by
    rw [hXc i]
    have m1 := memK hR'w (forall2_ofFn hR'l hr'R') (affE n z A' i)
    have e1 : (affE n z A' i).denote (List.ofFn r') = ∑ l : Fin n, (mget A' i l : ℝ) * r' l := by
      simp only [affE, IExpr.denote, denote_sumN, Finset.sum_range, getD_ofFn' _ _ (Fin.is_lt _),
        Fin.eta, hz0, zero_add]
    rw [e1] at m1
    have m0 := ipRangeK_mem hu (ipOfPoly_has u (T'.getD i []))
    have hw1 : ∀ K ∈ [ipRangeK (ipOfPoly (T'.getD i [])), evalK R' (affE n z A' i)], WF K := by
      intro K hK
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl
      · exact kOfI_wf _
      · exact m1.2
    have m1' := memK hw1 (List.Forall₂.cons m0 (List.Forall₂.cons m1.1 List.Forall₂.nil))
      (.add (.var 0) (.var 1))
    have e1' : (IExpr.add (.var 0) (.var 1)).denote
        [evalP (T'.getD i []) u, ∑ l : Fin n, (mget A' i l : ℝ) * r' l] = x b i := by
      rw [hxb' i]; simp [IExpr.denote]
    rw [e1'] at m1'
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
    exact (meet_mem m1'.2 m2.2 m1'.1 m2.1).1
  obtain ⟨hX'l, hX'w, hX'in⟩ := allSub_sound hXs hXcl hxbin
  exact ⟨hB, hX'w, hX'l, hX'in, hR'w, u, hu, r', hr'R', hxb'⟩

omit [ExtSem] in
theorem tmRun_le {M N : ℕ} {Ds : List LohDataT} {hs : List ℚ} :
    ∀ (cs : List TStepV) (a : ℚ) (X : List KI) (T : List Poly) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI), tmRun fs M N Ds hs a X T A R cs = some (te, Xf) → (a : ℝ) ≤ te := by
  intro cs
  induction cs with
  | nil =>
    intro a X T A R te Xf hr
    simp only [tmRun, Option.some.injEq, Prod.mk.injEq] at hr
    rw [hr.1]
  | cons ks cs ih =>
    obtain ⟨k, s⟩ := ks
    intro a X T A R te Xf hr
    simp only [tmRun] at hr
    cases hc : (Nat.blt k hs.length &&
        tmStepOK fs M N (Ds.getD k lohDefaultT) a (a + hs.getD k 0) X T A R s) with
    | false => rw [hc] at hr; simp at hr
    | true =>
      rw [hc] at hr
      simp only [Bool.cond_true] at hr
      have hlt : a < a + hs.getD k 0 := by
        obtain ⟨B, X', R', T', A', Ai'⟩ := s
        simp only [tmStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.2.1.1.1.1.1
      have : (a : ℝ) < ((a + hs.getD k 0 : ℚ) : ℝ) := by exact_mod_cast hlt
      exact this.le.trans (ih _ _ _ _ _ te Xf hr)

omit [ExtTbl] [ExtSem] in
theorem lohDsT_getD {Ls : List (List Poly)} {p : ℕ} {hs : List ℚ} {k : ℕ} (hk : k < hs.length) :
    (hs.map (lohDataTL n Ls p)).getD k lohDefaultT = lohDataTL n Ls p (hs.getD k 0) := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- **The run** (Taylor models). -/
theorem tmRun_sound (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p M : ℕ}
    (hp : 0 < p) {hs : List ℚ} :
    ∀ (cs : List TStepV) (a : ℚ) (X : List KI) (T : List Poly) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI),
      tmRun fs M (p + 2) (hs.map (lohDataTL n (liePolys F p) p)) hs a X T A R cs = some (te, Xf) →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      (∀ t ∈ Icc (a : ℝ) te, HasDerivAt x (odeField fs t (x t)) t) →
      InBox (x a) X → TmIn (x a) T A R →
      InBox (x te) Xf ∧ ∀ t ∈ Icc (a : ℝ) te, t ≠ a → ∃ s ∈ cs, InBox (x t) s.2.1 := by
  intro cs
  induction cs with
  | nil =>
    intro a X T A R te Xf hr _ _ _ _ hx0 _
    simp only [tmRun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hx0, fun t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
  | cons ks cs ih =>
    obtain ⟨k, s⟩ := ks
    intro a X T A R te Xf hr hXw hXl hRw hsol hx0 haff
    simp only [tmRun] at hr
    cases hc : (Nat.blt k hs.length && tmStepOK fs M (p + 2)
        ((hs.map (lohDataTL n (liePolys F p) p)).getD k lohDefaultT)
        a (a + hs.getD k 0) X T A R s) with
    | false => rw [hc] at hr; simp at hr
    | true =>
      rw [hc] at hr
      simp only [Bool.cond_true] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨hk, hc⟩ := hc
      rw [lohDsT_getD hk] at hc
      set h := hs.getD k 0 with hhd
      have hbte : ((a + h : ℚ) : ℝ) ≤ te := tmRun_le cs _ _ _ _ _ te Xf hr
      have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
      have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
        fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩
      obtain ⟨hB, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
        tmStep_sound hn hF hp hh hc hsolab hXw hXl hRw hx0 haff
      have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
        obtain ⟨B, X', R', T', A', Ai'⟩ := s
        simp only [tmStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact_mod_cast hc.1.1.1.1.1.le
      obtain ⟨hxe, htube⟩ := ih _ _ _ _ _ te Xf hr hX'w hX'l hR'w
        (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩) hxb haff'
      refine ⟨hxe, fun t ht _ => ?_⟩
      rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb | htb
      · exact ⟨(k, s), List.mem_cons_self .., hB t ⟨ht.1, htb⟩⟩
      · obtain ⟨c, hc, hct⟩ := htube t ⟨htb.le, ht.2⟩ (ne_of_gt htb)
        exact ⟨c, List.mem_cons_of_mem _ hc, hct⟩


end tstep

omit [ExtTbl] [ExtSem] in
theorem rep0_wf (n : ℕ) : ∀ K ∈ List.replicate n (KI.ofRat 0), WF K := by
  intro K hK
  rw [List.eq_of_mem_replicate hK]
  exact (ofRat_toI _).2

omit [ExtTbl] [ExtSem] in
/-- The initial model `Tᵢ(u) = midᵢ + radᵢ·uᵢ`, `r = 0`. -/
theorem tmInit_sound {n : ℕ} {bs0 : List (ℚ × ℚ)} (hbl : bs0.length = n) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, ((bs0.getD i (0, 0)).1 : ℝ) ≤ y i ∧ y i ≤ (bs0.getD i (0, 0)).2) :
    TmIn y (tmInit bs0) (idM n) (List.replicate n (KI.ofRat 0)) := by
  set mid : Fin n → ℝ := fun i => (((bs0.getD i (0, 0)).1 + (bs0.getD i (0, 0)).2) / 2 : ℚ)
  set rad : Fin n → ℝ := fun i => (((bs0.getD i (0, 0)).2 - (bs0.getD i (0, 0)).1) / 2 : ℚ)
  set w : Fin n → ℝ := fun i => if rad i = 0 then 0 else (y i - mid i) / rad i with hw
  have hbnd : ∀ i : Fin n, |y i - mid i| ≤ rad i := fun i => by
    have := hy i; simp only [mid, rad]; push_cast
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hwy : ∀ i : Fin n, mid i + rad i * w i = y i := fun i => by
    simp only [hw]
    split
    · rename_i h0
      have := hbnd i; rw [h0] at this
      have := abs_nonpos_iff.1 this; linarith
    · rename_i h0; field_simp; ring
  refine ⟨List.ofFn w, ?_, fun _ => 0, fun i => ?_, fun i => ?_⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    simp only [hw]
    split
    · simp
    · rename_i h0
      have hr : 0 < rad i := lt_of_le_of_ne ((abs_nonneg _).trans (hbnd i)) (Ne.symm h0)
      rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hbnd i
  · have : (List.replicate n (KI.ofRat 0)).getD i zeroK = KI.ofRat 0 := by
      simp [List.getD_eq_getElem?_getD, i.2]
    rw [this]; simpa using mem_ofRatK 0
  · have hT : (tmInit bs0).getD i [] = [(((bs0.getD i (0, 0)).1 + (bs0.getD i (0, 0)).2) / 2, []),
        (((bs0.getD i (0, 0)).2 - (bs0.getD i (0, 0)).1) / 2, List.replicate i 0 ++ [1])] := by
      simp only [tmInit]; rw [getD_map_range _ _ (by omega)]
    rw [hT]
    simp only [evalP_cons, evalP_nil, evalM, evalM_var, getD_ofFn' _ _ i.2, mul_zero,
      Finset.sum_const_zero, add_zero, mul_one]
    rw [← hwy i]

omit [ExtTbl] [ExtSem] in
theorem lohDatasT_some {fs : List IExpr} {p : ℕ} {hs : List ℚ} {Ds : List LohDataT}
    (h : lohDatasT fs p hs = some Ds) :
    ∃ F, polyFs fs = some F ∧ Ds = hs.map (lohDataTL fs.length (liePolys F p) p) := by
  unfold lohDatasT at h
  split at h
  · simp at h
  · rename_i F hF
    exact ⟨F, hF, (Option.some.inj h).symm⟩

/-- **Soundness of `tmCheckP`** (Taylor models, polynomial fields): every solution on `[t0, t1]` starting in
`bs0` ends in `goal`, and stays in `tube` when one is given. -/
theorem tmP_sound {fs : List IExpr} {p M : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List TStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {n : ℕ} (hn : fs.length = n)
    (hc : tmCheckP fs p M t0 hs bs0 cs t1 goal tube = true)
    (x : ℝ → Fin n → ℝ)
    (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : ∀ i : Fin n, ((bs0.getD i (0, 0)).1 : ℝ) ≤ x t0 i ∧ x t0 i ≤ (bs0.getD i (0, 0)).2) :
    (∀ i : Fin n, ((goal.getD i (0, 0)).1 : ℝ) ≤ x t1 i ∧ x t1 i ≤ (goal.getD i (0, 0)).2) ∧
    (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, ∀ i : Fin n,
      ((tube.getD i (0, 0)).1 : ℝ) ≤ x t i ∧ x t i ≤ (tube.getD i (0, 0)).2) := by
  simp only [tmCheckP, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hlen, hglen⟩, hp⟩, htube⟩, hc⟩ := hc
  have hp' : 0 < p := by rwa [Nat.blt_eq] at hp
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  have hgl : goal.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hglen
  split at hc
  · exact absurd hc (by simp)
  · rename_i Ds hDs
    obtain ⟨F, hF, rfl⟩ := lohDatasT_some hDs
    split at hc
    · exact absurd hc (by simp)
    · rename_i te Xf hrun
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨rfl, hgoal⟩ := hc
      have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
      have hxb := inBox_boxes hbl hx0
      rw [hn] at hrun
      obtain ⟨hxe, htb⟩ := tmRun_sound hn hF hp' cs t0 _ _ _ _ te Xf hrun (boxes_wf bs0) hl
        (rep0_wf n) hsol hxb (tmInit_sound hbl hx0)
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
