/-
Soundness over `ℝ` of the double-double Taylor-model checkers (`Interval128/ODETM128.lean`):
interval polynomials with double-double coefficients (`IPHasD`), the step theorem
`tmStepD_sound` (same conclusion as `tmStep_sound`) and the double-double goal tests.
-/
import RealFPMathlib.ODETM
import RealFPMathlib.ODEPoly128
import Interval128.ODETM128

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Interval128.Refl (I zeroD hull64 evalD)
open Set

noncomputable section

namespace RealFP

set_option linter.concreteInstances false

/-! ### Interval polynomials with double-double coefficients -/

theorem mem_dAdd {X Y : I} {x y : ℝ} (hx : x ∈ I128.toSet X) (hy : y ∈ I128.toSet Y) :
    x + y ∈ I128.toSet (dAdd X Y) := I128.mem_add hx hy

theorem mem_dMul {X Y : I} {x y : ℝ} (hx : x ∈ I128.toSet X) (hy : y ∈ I128.toSet Y) :
    x * y ∈ I128.toSet (dMul X Y) := I128.mem_mul hx hy

theorem monoRangeD_mem {u : List ℝ} (hu : UnitL u) (m : Mono) :
    evalM m u ∈ I128.toSet (monoRangeD m) := I128.mem_ofInterval64 (monoRange_mem hu m)

/-- `v` is a value at `u` of the double-double interval polynomial `P`. -/
def IPHasD : ℝ → IvPolyD → List ℝ → Prop
  | v, [], _ => v = 0
  | v, t :: P, u => ∃ c ∈ I128.toSet t.1, IPHasD (v - c * evalM t.2 u) P u

/-- `u ∈ [-1, 1]ⁿ`. -/

theorem ipHasD_nil (u : List ℝ) : IPHasD 0 [] u := rfl

theorem ipInsertD_has {C : I} {m : Mono} {c v : ℝ} {u : List ℝ} (hc : c ∈ I128.toSet C) :
    ∀ {P : IvPolyD}, IPHasD v P u → IPHasD (v + c * evalM m u) (ipInsertD (C, m) P) u
  | [], h => by
    simp only [IPHasD] at h; subst h
    exact ⟨c, hc, by simp [IPHasD]⟩
  | s :: P, h => by
    obtain ⟨c1, hc1, h1⟩ := h
    simp only [ipInsertD]
    split
    · rename_i he
      have he' : s.2 = m := by simpa using he
      refine ⟨c1 + c, mem_dAdd hc1 hc, ?_⟩
      have : v + c * evalM m u - (c1 + c) * evalM s.2 u = v - c1 * evalM s.2 u := by
        rw [he']; ring
      rw [this]; exact h1
    · refine ⟨c1, hc1, ?_⟩
      have := ipInsertD_has (m := m) hc h1
      have e : v + c * evalM m u - c1 * evalM s.2 u = v - c1 * evalM s.2 u + c * evalM m u := by
        ring
      rw [e]; exact this

theorem ipAddD_has {u : List ℝ} : ∀ (Q P : IvPolyD) {v w : ℝ}, IPHasD v P u → IPHasD w Q u →
    IPHasD (v + w) (ipAddD P Q) u
  | [], P, v, w, hP, hQ => by
    simp only [IPHasD] at hQ; subst hQ
    simpa [ipAddD] using hP
  | t :: Q, P, v, w, hP, hQ => by
    obtain ⟨c, hc, h1⟩ := hQ
    have h2 := ipInsertD_has (m := t.2) hc hP
    have h3 := ipAddD_has Q _ h2 h1
    have e : v + c * evalM t.2 u + (w - c * evalM t.2 u) = v + w := by ring
    rw [e] at h3
    simpa [ipAddD] using h3

theorem ipMulTermD_has {M : ℕ} {C : I} {m : Mono} {c : ℝ} {u : List ℝ} (hu : UnitL u)
    (hc : c ∈ I128.toSet C) : ∀ (Q acc : IvPolyD) {v w : ℝ}, IPHasD w Q u → IPHasD v acc u →
      IPHasD (v + c * evalM m u * w) (ipMulTermD M (C, m) Q acc) u
  | [], acc, v, w, hQ, hacc => by
    simp only [IPHasD] at hQ; subst hQ
    simpa [ipMulTermD] using hacc
  | s :: Q, acc, v, w, hQ, hacc => by
    obtain ⟨d, hd, h1⟩ := hQ
    have hcd : c * d ∈ I128.toSet (dMul C s.1) := mem_dMul hc hd
    have hstep : IPHasD (v + c * evalM m u * (d * evalM s.2 u))
        (if monoDeg (monoAdd m s.2) ≤ M then ipInsertD (dMul C s.1, monoAdd m s.2) acc
          else ipInsertD (dMul (dMul C s.1) (monoRangeD (monoAdd m s.2)), []) acc) u := by
      split
      · have := ipInsertD_has (m := monoAdd m s.2) hcd hacc
        rw [evalM_monoAdd] at this
        convert this using 1; ring
      · have hr : c * d * evalM (monoAdd m s.2) u ∈
            I128.toSet (dMul (dMul C s.1) (monoRangeD (monoAdd m s.2))) :=
          mem_dMul hcd (monoRangeD_mem hu (monoAdd m s.2))
        have := ipInsertD_has (m := []) hr hacc
        rw [evalM_monoAdd] at this
        simp only [evalM, mul_one] at this
        convert this using 1; ring
    have h3 := ipMulTermD_has (M := M) (m := m) hu hc Q _ h1 hstep
    have e : v + c * evalM m u * (d * evalM s.2 u) + c * evalM m u * (w - d * evalM s.2 u) =
        v + c * evalM m u * w := by ring
    rw [e] at h3
    unfold ipMulTermD at h3 ⊢
    rw [List.foldl_cons]
    exact h3

theorem ipMulD_fold_has {M : ℕ} {u : List ℝ} (hu : UnitL u) {Q : IvPolyD} {w : ℝ}
    (hQ : IPHasD w Q u) : ∀ (P acc : IvPolyD) {a v : ℝ}, IPHasD a acc u → IPHasD v P u →
      IPHasD (a + v * w) (P.foldl (fun acc t => ipMulTermD M t Q acc) acc) u
  | [], acc, a, v, hacc, hP => by
    simp only [IPHasD] at hP; subst hP
    simpa using hacc
  | t :: P, acc, a, v, hacc, hP => by
    obtain ⟨c, hc, h1⟩ := hP
    have h2 := ipMulTermD_has (M := M) (m := t.2) hu hc Q acc hQ hacc
    have h3 := ipMulD_fold_has (M := M) hu hQ P _ h2 h1
    have e : a + c * evalM t.2 u * w + (v - c * evalM t.2 u) * w = a + v * w := by ring
    rw [e] at h3
    simpa using h3

theorem ipMulD_has {M : ℕ} {u : List ℝ} (hu : UnitL u) {P Q : IvPolyD} {v w : ℝ}
    (hP : IPHasD v P u) (hQ : IPHasD w Q u) : IPHasD (v * w) (ipMulD M P Q) u := by
  have := ipMulD_fold_has (M := M) hu hQ P [] (ipHasD_nil u) hP
  simpa [ipMulD] using this

theorem ipOneD_has (u : List ℝ) : IPHasD 1 ipOneD u := by
  refine ⟨1, by simpa using I128.mem_ofRat (1 : ℚ), ?_⟩
  simp [IPHasD, evalM]

theorem ipOfPolyD_has (u : List ℝ) : ∀ T : Poly, IPHasD (evalP T u) (ipOfPolyD T) u
  | [] => by simp [IPHasD, ipOfPolyD]
  | t :: T => by
    refine ⟨(t.1 : ℝ), I128.mem_ofRat t.1, ?_⟩
    have := ipOfPolyD_has u T
    simpa [ipOfPolyD] using this

theorem ipScaleD_has (q : ℚ) {u : List ℝ} : ∀ (P : IvPolyD) {v : ℝ}, IPHasD v P u →
    IPHasD (q * v) (ipScaleD q P) u
  | [], v, h => by
    simp only [IPHasD] at h; subst h
    simp [IPHasD, ipScaleD]
  | t :: P, v, h => by
    obtain ⟨c, hc, h1⟩ := h
    refine ⟨q * c, mem_dMul (I128.mem_ofRat q) hc, ?_⟩
    have := ipScaleD_has q P h1
    have e : (q : ℝ) * v - q * c * evalM t.2 u = q * (v - c * evalM t.2 u) := by ring
    rw [e]
    simpa [ipScaleD] using this

theorem ipRangeD_fold {u : List ℝ} (hu : UnitL u) : ∀ (P : IvPolyD) (acc : I) {a v : ℝ},
    a ∈ I128.toSet acc → IPHasD v P u →
      a + v ∈ I128.toSet (P.foldl (fun acc t => dAdd acc (dMul t.1 (monoRangeD t.2))) acc)
  | [], acc, a, v, ha, hP => by
    simp only [IPHasD] at hP; subst hP
    simpa using ha
  | t :: P, acc, a, v, ha, hP => by
    obtain ⟨c, hc, h1⟩ := hP
    have h2 : a + c * evalM t.2 u ∈ I128.toSet (dAdd acc (dMul t.1 (monoRangeD t.2))) :=
      mem_dAdd ha (mem_dMul hc (monoRangeD_mem hu t.2))
    have h3 := ipRangeD_fold hu P _ h2 h1
    have e : a + c * evalM t.2 u + (v - c * evalM t.2 u) = a + v := by ring
    rw [e] at h3
    simpa using h3

theorem ipRangeD_mem {u : List ℝ} (hu : UnitL u) {P : IvPolyD} {v : ℝ} (h : IPHasD v P u) :
    v ∈ I128.toSet (ipRangeD P) := by
  have := ipRangeD_fold hu P (Interval128.ofRat 0) (a := 0) (by simpa using I128.mem_ofRat (0 : ℚ)) h
  simpa [ipRangeD] using this

theorem ipIterD_has {M : ℕ} {u : List ℝ} (hu : UnitL u) {b : IvPolyD} {x : ℝ} (hb : IPHasD x b u) :
    ∀ (k : ℕ) (P : IvPolyD) {v : ℝ}, IPHasD v P u → IPHasD (v * x ^ k) (ipIterD M b k P) u
  | 0, P, v, h => by simpa [ipIterD] using h
  | k + 1, P, v, h => by
    have := ipIterD_has (M := M) hu hb k _ (ipMulD_has (M := M) hu h hb)
    rw [show v * x * x ^ k = v * x ^ (k + 1) by ring] at this
    simpa [ipIterD] using this

theorem powTabGoD_getD {M : ℕ} {b : IvPolyD} : ∀ (N e : ℕ) (P : IvPolyD),
    (powTabGoD M b N P).getD e (ipIterD M b e P) = ipIterD M b e P
  | 0, e, P => by simp [powTabGoD]
  | N + 1, 0, P => by simp [powTabGoD, ipIterD]
  | N + 1, e + 1, P => by
    simp only [powTabGoD, List.getD_cons_succ, ipIterD]
    exact powTabGoD_getD N e _

theorem tabD_entry {M N : ℕ} (bs : List IvPolyD) (e : ℕ) :
    ((bs.map (powTabD M N)).headD []).getD e (ipIterD M (bs.headD []) e ipOneD) =
      ipIterD M (bs.headD []) e ipOneD := by
  cases bs with
  | nil => simp
  | cons b bs => simpa [powTabD] using powTabGoD_getD (M := M) (b := b) N e ipOneD

theorem tabGetD_eq (M : ℕ) (b : IvPolyD) (tab : List IvPolyD) (e : ℕ) :
    tabGetD M b tab e = tab.getD e (ipIterD M b e ipOneD) := by
  unfold tabGetD
  cases h : tab[e]? <;> simp [List.getD_eq_getElem?_getD, h]

theorem headD_hasD {u : List ℝ} {vals : List ℝ} {bs : List IvPolyD}
    (h : List.Forall₂ (fun x b => IPHasD x b u) vals bs) : IPHasD (vals.headD 0) (bs.headD []) u := by
  cases h with
  | nil => exact ipHasD_nil u
  | cons h1 _ => exact h1

theorem tail_hasD {u : List ℝ} {vals : List ℝ} {bs : List IvPolyD}
    (h : List.Forall₂ (fun x b => IPHasD x b u) vals bs) :
    List.Forall₂ (fun x b => IPHasD x b u) vals.tail bs.tail := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons _ h2 => exact h2

theorem monoIPD_has {M N : ℕ} {u : List ℝ} (hu : UnitL u) : ∀ (m : Mono) (vals : List ℝ)
    (bs : List IvPolyD), List.Forall₂ (fun x b => IPHasD x b u) vals bs →
      IPHasD (evalM m vals) (monoIPD M bs (bs.map (powTabD M N)) m) u
  | [], vals, bs, _ => by simpa [monoIPD, evalM] using ipOneD_has u
  | 0 :: m, vals, bs, h => by
    have := monoIPD_has (M := M) (N := N) hu m vals.tail bs.tail (tail_hasD h)
    simp only [monoIPD, evalM, pow_zero, one_mul, ← List.map_tail]
    exact this
  | (e + 1) :: m, vals, bs, h => by
    have h1 := ipIterD_has (M := M) hu (headD_hasD h) (e + 1) ipOneD (ipOneD_has u)
    rw [one_mul] at h1
    have h2 := monoIPD_has (M := M) (N := N) hu m vals.tail bs.tail (tail_hasD h)
    have := ipMulD_has (M := M) hu h1 h2
    simp only [monoIPD, tabGetD_eq, ← List.map_tail]
    rw [tabD_entry]
    simpa [evalM] using this

theorem ipEvalPolyD_fold {M N : ℕ} {u : List ℝ} (hu : UnitL u) {vals : List ℝ} {bs : List IvPolyD}
    (h : List.Forall₂ (fun x b => IPHasD x b u) vals bs) : ∀ (Φ : Poly) (acc : IvPolyD) {a : ℝ},
      IPHasD a acc u → IPHasD (a + evalP Φ vals)
        (Φ.foldl (fun acc t => ipAddD acc (ipScaleD t.1 (monoIPD M bs (bs.map (powTabD M N)) t.2)))
          acc) u
  | [], acc, a, ha => by simpa using ha
  | t :: Φ, acc, a, ha => by
    have h1 := ipAddD_has _ acc ha (ipScaleD_has t.1 _ (monoIPD_has (M := M) (N := N) hu t.2 vals bs h))
    have h2 := ipEvalPolyD_fold (M := M) (N := N) hu h Φ _ h1
    rw [show a + t.1 * evalM t.2 vals + evalP Φ vals = a + evalP (t :: Φ) vals by
      simp; ring] at h2
    simpa using h2

theorem ipEvalPolyD_has {M N : ℕ} {u : List ℝ} (hu : UnitL u) {vals : List ℝ} {bs : List IvPolyD}
    (h : List.Forall₂ (fun x b => IPHasD x b u) vals bs) (Φ : Poly) :
    IPHasD (evalP Φ vals) (ipEvalPolyD M bs (bs.map (powTabD M N)) Φ) u := by
  have := ipEvalPolyD_fold (M := M) (N := N) hu h Φ [] (ipHasD_nil u)
  simpa [ipEvalPolyD] using this

theorem forall2_ofFn_mapIPD {N : ℕ} {u : List ℝ} {g : Fin N → ℝ} {G : ℕ → IvPolyD}
    (h : ∀ i : Fin N, IPHasD (g i) (G i) u) :
    List.Forall₂ (fun x b => IPHasD x b u) (List.ofFn g) ((List.range N).map G) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  have := h ⟨i, by simpa using h1⟩
  simpa using this

variable [ExtTbl] [ExtSem]

section tstepD

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

set_option maxHeartbeats 1600000 in
/-- **Step soundness** (Taylor models, double-double remainder; same conclusion as `tmStep_sound`). If the step check passes, every solution with
`x(a) ∈ X` and `x(a) = T(u) + A·r` stays in `B` on `[a, b]`, ends in `X'` and satisfies
`x(b) = T'(u) + A'·r'` with `r' ∈ R'` (same `u`). -/
theorem tmStepD_sound (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p M N : ℕ}
    (hp : 0 < p) {a b h : ℚ}
    (hh : ((h : ℚ) : ℝ) = (b : ℝ) - a) {X R : List KI} {T : List Poly} {A : List (List ℚ)}
    {s : TStep} (hck : tmStepOKD fs M N (lohDataTL n (liePolys F p) p h) a b X T A R s = true)
    (hsol : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t)
    (hXw : ∀ K ∈ X, WF K) (hXl : X.length = n) (_hRw : ∀ K ∈ R, WF K)
    (hx0 : InBox (x a) X) (htm : TmIn (x a) T A R) :
    (∀ t ∈ Icc (a : ℝ) b, InBox (x t) s.1) ∧ (∀ K ∈ s.2.1, WF K) ∧ s.2.1.length = n ∧
      InBox (x b) s.2.1 ∧ (∀ K ∈ s.2.2.1, WF K) ∧
      TmIn (x b) s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 := by
  obtain ⟨B, X', R', T', A', Ai'⟩ := s
  simp only [tmStepOKD, picardOKO_eq, Bool.and_eq_true, decide_eq_true_eq] at hck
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
  set bs : List IvPolyD := [(Interval128.ofRat a, [])] ::
    (List.range n).map fun i => ipOfPolyD (T.getD i []) with hbs
  have hvals : List.Forall₂ (fun x b => IPHasD x b u) ((a : ℝ) :: List.ofFn cR) bs := by
    refine List.Forall₂.cons ⟨(a : ℝ), I128.mem_ofRat a, by simp [IPHasD, evalM]⟩ ?_
    exact forall2_ofFn_mapIPD fun i => ipOfPolyD_has u _
  have hphi : ∀ k : Fin n, D.phiP.getD k [] = phiL Ls p h k := fun k => by
    rw [hD]; simp only [lohDataTL]; rw [getD_map_range _ _ k.2]
  have hDel : ∀ k : Fin n, PR k ∈ I128.toSet (ipRangeD (ipAddD
      (ipEvalPolyD M bs (bs.map (powTabD M (tmTabN N D))) (D.phiP.getD k []))
      (ipOfPolyD (pScale (-1) (T'.getD k []))))) := fun k => by
    refine ipRangeD_mem hu ?_
    have h1 := ipEvalPolyD_has (M := M) (N := tmTabN N D) hu hvals (D.phiP.getD k [])
    have h2 := ipAddD_has _ _ h1 (ipOfPolyD_has u (pScale (-1) (T'.getD k [])))
    rw [evalP_pScale, hphi k] at h2
    have e : evalP (phiL Ls p h ↑k) (↑a :: List.ofFn cR) + ((-1 : ℚ) : ℝ) * evalP (T'.getD ↑k []) u
        = PR k := by simp only [hPR]; push_cast; ring
    rw [e, ← hphi k] at h2
    exact h2
  set Dl := (tmDeltaD M N n D a T T').map ipRangeD with hDl
  have hDlr : Dl = (List.range n).map fun k => ipRangeD (ipAddD
      (ipEvalPolyD M bs (bs.map (powTabD M (tmTabN N D))) (D.phiP.getD k []))
      (ipOfPolyD (pScale (-1) (T'.getD k [])))) := by
    simp only [hDl, tmDeltaD, List.map_map]; rfl
  set E := D.base.rem.map (ceval envT) with hE
  set envK : List I := Dl ++ E.map embedK ++ R.map embedK ++
    (D.base.dphi.map (ceval envM)).map embedK with henvK
  have hξenv : ∀ k : Fin n, List.Forall₂ (fun x X => x ∈ (toI X).toSet)
      (ξ k :: List.ofFn (x (ξ k))) envT := fun k =>
    List.Forall₂.cons (mem_ofRatIntervalK (hξ k).1.le (hξ k).2.le)
      (forall2_ofFn hBl (hB _ (Ioo_subset_Icc_self (hξ k))))
  have hF : List.Forall₂ (fun x X => x ∈ I128.toSet X) envRl envK := by
    refine List.rel_append (List.rel_append (List.rel_append ?_ ?_)
      (forall2_embed (forall2_ofFn hRl' hrR))) ?_
    · rw [hDlr]; exact forall2_ofFn_mapI fun k => hDel k
    · refine forall2_embed ?_
      rw [hE, hD]; simp only [lohDataTL, lohDataPL, List.map_map]
      exact forall2_ofFn_map (G := fun k => ceval envT (toCE (remL Ls p h k)))
        fun k => (ce_mem hTw (hξenv k) _).1
    · refine forall2_embed ?_
      rw [hD]; simp only [lohDataTL, lohDataPL, List.map_map]
      refine forall2_ofFn_map (G := fun q => ceval envM
        (toCE (pDeriv (((List.range n).map (phiL Ls p h)).getD (q / n) []) (q % n + 1)))) fun q => ?_
      have hq : (q : ℕ) / n < n := Nat.div_lt_of_lt_mul (by simp)
      rw [getD_map_range _ _ hq]
      exact hd ⟨q / n, hq⟩ ⟨q % n, Nat.mod_lt _ (hn0 q)⟩
  have hRc : ∀ i : Fin n, (tmBoxesD M N fs.length D a b X T A R B R' T' A' Ai').1.getD i zeroD =
      evalD envK (rexpE n A Ai' z i) := fun i => by
    simp only [tmBoxesD]; rw [hn, getD_map_range _ _ i.2]
  have hRcl : (tmBoxesD M N fs.length D a b X T A R B R' T' A' Ai').1.length = n := by
    simp [tmBoxesD, hn]
  obtain ⟨hR'l, hR'w, hr'R'⟩ := allSubD_sound hRs hRcl (y := r') fun i => by
    rw [hRc i, ← hrexp i]; exact I128.evalD_sound hF _
  rw [hn] at hid
  have hxb' : ∀ i : Fin n, x b i = evalP (T'.getD i []) u + ∑ l : Fin n, (mget A' i l : ℝ) * r' l := by
    intro i
    have := matvec_id (A := fun i l => (mget A' i l : ℝ)) (B := AiR) (matIdOK_sound hid)
      (fun k => yb k - (qget z k : ℝ)) i
    simp only [hr']; rw [this, hz0, hyb]; ring
  have hE_getD : ∀ i : Fin n, E.getD i zeroK = ceval envT (toCE (remL Ls p h i)) := fun i => by
    rw [hE, hD]; simp only [lohDataTL, lohDataPL, List.map_map]; rw [getD_map_range _ _ i.2]; rfl
  have hXc : ∀ i : Fin n, (tmBoxesD M N fs.length D a b X T A R B R' T' A' Ai').2.getD i zeroK =
      KI.meet (evalK [ipRangeK (ipOfPoly (T'.getD i [])), evalK R' (affE n z A' i)]
          (.add (.var 0) (.var 1)))
        (evalK [ceval (T0 :: X) (toCE (phiL Ls p h i)), E.getD i zeroK] (.add (.var 0) (.var 1))) :=
    fun i => by
      simp only [tmBoxesD, evalKO_eq]
      rw [hn, getD_map_range _ _ i.2, hD]
      simp only [lohDataTL, lohDataPL_phi_getD i.2]
      rfl
  have hXcl : (tmBoxesD M N fs.length D a b X T A R B R' T' A' Ai').2.length = n := by
    simp [tmBoxesD, hn]
  have hTXw : ∀ K ∈ T0 :: X, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0w
    · exact hXw K hK
  have hxbin : InBox (x b) (tmBoxesD M N fs.length D a b X T A R B R' T' A' Ai').2 := fun i => by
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

end tstepD

end RealFP
