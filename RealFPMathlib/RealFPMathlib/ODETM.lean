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
    simp only [monoIP, ← List.map_tail]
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

end RealFP
