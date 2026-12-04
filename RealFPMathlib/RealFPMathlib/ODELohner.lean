/-
Lohner-style (affine) ODE enclosures with Taylor steps of any order: soundness over `ℝ` of
`Interval64.KF.lohCheck` (`Interval64/Kernel/ODELohner.lean`).
-/
import RealFPMathlib.ODE
import Interval64.Kernel.ODELohner
import Interval64.Kernel.ODELohnerCert

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Set

noncomputable section

namespace RealFP

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem]

/-! ### Multivariate mean value theorem by coordinate telescoping -/

omit [ExtTbl] [ExtSem] in
theorem forall2_length {xs : List ℝ} {env : List KI}
    (h : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) : xs.length = env.length :=
  h.length_eq

omit [ExtTbl] [ExtSem] in
theorem forall2_getD {xs : List ℝ} {env : List KI}
    (h : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) {i : Nat} (hi : i < env.length) :
    xs.getD i 0 ∈ (toI (env.getD i zeroK)).toSet := by
  rw [List.forall₂_iff_get] at h
  have hx : i < xs.length := by rw [h.1]; exact hi
  have := h.2 i hx hi
  simpa [List.getD_eq_getElem?_getD, hx, hi] using this

omit [ExtTbl] [ExtSem] in
theorem loh_forall2_of_getD {xs : List ℝ} {env : List KI} (hl : xs.length = env.length)
    (h : ∀ i < env.length, xs.getD i 0 ∈ (toI (env.getD i zeroK)).toSet) :
    List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env := by
  rw [List.forall₂_iff_get]
  refine ⟨hl, fun i h1 h2 => ?_⟩
  have := h i h2
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

/-- The list taking `ys` on the first `k` coordinates and `xs` on the rest. -/
def loh_mixL (xs ys : List ℝ) (L k : Nat) : List ℝ :=
  (List.range L).map fun i => if i < k then ys.getD i 0 else xs.getD i 0

omit [ExtTbl] [ExtSem] in
theorem loh_mixL_getD (xs ys : List ℝ) (L k i : Nat) :
    (loh_mixL xs ys L k).getD i 0 = if i < L then (if i < k then ys.getD i 0 else xs.getD i 0) else 0 := by
  unfold loh_mixL
  by_cases hi : i < L
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, hi]

omit [ExtTbl] [ExtSem] in
theorem list_ext_getD {u v : List ℝ} (hl : u.length = v.length)
    (h : ∀ i < u.length, u.getD i 0 = v.getD i 0) : u = v := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

/-- **Mean value theorem on a box**, one coordinate at a time:
`e(ys) - e(xs) = Σᵢ dᵢ·(ysᵢ - xsᵢ)` with each `dᵢ` in the interval of `∂ᵢe` over the box. -/
theorem loh_mvt_box {env : List KI} (hw : ∀ X ∈ env, WF X) {e : IExpr} (hd : domOK env e = true)
    {xs ys : List ℝ} (hx : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (hy : List.Forall₂ (fun x X => x ∈ (toI X).toSet) ys env) :
    ∃ d : ℕ → ℝ, (∀ i < env.length, d i ∈ (toI (evalK env (e.deriv i))).toSet) ∧
      e.denote ys - e.denote xs =
        ∑ i ∈ Finset.range env.length, d i * (ys.getD i 0 - xs.getD i 0) := by
  set L := env.length with hL
  have hxl : xs.length = L := forall2_length hx
  have hyl : ys.length = L := forall2_length hy
  have hmixl : ∀ k, (loh_mixL xs ys L k).length = L := fun k => by simp [loh_mixL]
  have hmixin : ∀ k, List.Forall₂ (fun x X => x ∈ (toI X).toSet) (loh_mixL xs ys L k) env := by
    intro k
    refine loh_forall2_of_getD (hmixl k) fun i hi => ?_
    rw [loh_mixL_getD, ite_eq_left hi]
    split_ifs
    · exact forall2_getD hy hi
    · exact forall2_getD hx hi
  have hmix0 : loh_mixL xs ys L 0 = xs :=
    list_ext_getD (by rw [hmixl, hxl]) fun i hi => by
      rw [hmixl] at hi; rw [loh_mixL_getD, ite_eq_left hi]; simp
  have hmixL : loh_mixL xs ys L L = ys :=
    list_ext_getD (by rw [hmixl, hyl]) fun i hi => by
      rw [hmixl] at hi; rw [loh_mixL_getD, ite_eq_left hi, ite_eq_left hi]
  have hstep : ∀ k < L, loh_mixL xs ys L (k + 1) = (loh_mixL xs ys L k).set k (ys.getD k 0) := by
    intro k hk
    refine list_ext_getD (by simp [hmixl]) fun i hi => ?_
    rw [hmixl] at hi
    rw [loh_mixL_getD, ite_eq_left hi]
    by_cases hik : i = k
    · subst hik; rw [getD_set_same (by rw [hmixl]; exact hk)]; simp
    · have hs : ((loh_mixL xs ys L k).set k (ys.getD k 0)).getD i 0 = (loh_mixL xs ys L k).getD i 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hik, ite_false]
      rw [hs, loh_mixL_getD]
      by_cases h1 : i < k
      · simp [hi, h1, show i < k + 1 by omega]
      · simp [hi, h1, show ¬ i < k + 1 by omega]
  have key : ∀ k ≤ L, ∃ d : ℕ → ℝ, (∀ i < k, d i ∈ (toI (evalK env (e.deriv i))).toSet) ∧
      e.denote (loh_mixL xs ys L k) - e.denote xs =
        ∑ i ∈ Finset.range k, d i * (ys.getD i 0 - xs.getD i 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), by simp [hmix0]⟩
    | succ k ih =>
      intro hk
      obtain ⟨d, hd1, hd2⟩ := ih (by omega)
      have hkL : k < L := by omega
      have hxk := forall2_getD hx hkL
      have hyk := forall2_getD hy hkL
      have hmk : (loh_mixL xs ys L k).getD k 0 = xs.getD k 0 := by
        rw [loh_mixL_getD, ite_eq_left hkL, ite_eq_right (lt_irrefl k)]
      have hlen : k < (loh_mixL xs ys L k).length := by rw [hmixl]; exact hkL
      obtain ⟨dk, hdk, hmv⟩ := mvt_uIcc (φ := fun s => e.denote ((loh_mixL xs ys L k).set k s))
        (S := fun d => d ∈ (toI (evalK env (e.deriv k))).toSet) (a := xs.getD k 0)
        (b := ys.getD k 0) fun t ht => by
          have htI := seg_mem hxk hyk ht
          refine ⟨_, ?_, hasDerivAt_box hw (hmixin k) hlen hd htI⟩
          exact (memK hw (forall2_setx (hmixin k) k htI) _).1
      have hset0 : (loh_mixL xs ys L k).set k (xs.getD k 0) = loh_mixL xs ys L k :=
        list_ext_getD (by simp) fun i _ => by
          by_cases hik : i = k
          · subst hik; rw [getD_set_same hlen, hmk]
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hik, ite_false]
      rw [hset0, ← hstep k hkL] at hmv
      refine ⟨fun i => if i = k then dk else d i, fun i hi => ?_, ?_⟩
      · by_cases hik : i = k
        · subst hik; simpa using hdk
        · simp only [hik, ite_false]; exact hd1 i (by omega)
      · rw [Finset.sum_range_succ]; dsimp only; rw [ite_eq_left rfl]
        have : ∑ i ∈ Finset.range k, (if i = k then dk else d i) * (ys.getD i 0 - xs.getD i 0) =
            ∑ i ∈ Finset.range k, d i * (ys.getD i 0 - xs.getD i 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [ite_eq_right (by simp at hi; omega)]
        rw [this, ← hd2]; linarith
  obtain ⟨d, hd1, hd2⟩ := key L le_rfl
  exact ⟨d, hd1, by rw [← hd2, hmixL]⟩

/-! ### Taylor–Lagrange of any order -/

omit [ExtTbl] [ExtSem] in
theorem taylor_partial_deriv {g : ℕ → ℝ → ℝ} {b t : ℝ} :
    ∀ m : ℕ, (∀ j ≤ m, HasDerivAt (g j) (g (j + 1) t) t) →
      HasDerivAt (fun s => ∑ q ∈ Finset.range (m + 1), (b - s) ^ q / q.factorial * g q s)
        ((b - t) ^ m / m.factorial * g (m + 1) t) t := by
  intro m
  induction m with
  | zero =>
    intro h
    simpa using h 0 le_rfl
  | succ m ih =>
    intro h
    have h1 := ih fun j hj => h j (by omega)
    have h2 : HasDerivAt (fun s => (b - s) ^ (m + 1) / ((m + 1).factorial : ℝ) * g (m + 1) s)
        ((-( (m + 1 : ℕ) : ℝ) * (b - t) ^ m) / ((m + 1).factorial : ℝ) * g (m + 1) t +
          (b - t) ^ (m + 1) / ((m + 1).factorial : ℝ) * g (m + 1 + 1) t) t := by
      have hb : HasDerivAt (fun s => (b - s) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (b - t) ^ m * (-1)) t := by
        have := ((hasDerivAt_id' t).const_sub b).pow (m + 1)
        convert this using 1; simp
      have := (hb.div_const ((m + 1).factorial : ℝ)).mul (h (m + 1) le_rfl)
      convert this using 1; ring
    have h3 := h1.add h2
    have e : (fun s => ∑ q ∈ Finset.range (m + 1 + 1), (b - s) ^ q / q.factorial * g q s) =
        fun s => (∑ q ∈ Finset.range (m + 1), (b - s) ^ q / q.factorial * g q s) +
          (b - s) ^ (m + 1) / ((m + 1).factorial : ℝ) * g (m + 1) s := by
      funext s; rw [Finset.sum_range_succ]
    rw [e]
    convert h3 using 1
    rw [Nat.factorial_succ]; push_cast
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp; ring

omit [ExtTbl] [ExtSem] in
/-- **Taylor–Lagrange** of order `m + 1`, from derivatives along `[a, b]`. -/
theorem taylor_exists {g : ℕ → ℝ → ℝ} {a b : ℝ} (hab : a < b) (m : ℕ)
    (hg : ∀ j ≤ m, ∀ t ∈ Icc a b, HasDerivAt (g j) (g (j + 1) t) t) :
    ∃ ξ ∈ Ioo a b, g 0 b = ∑ q ∈ Finset.range (m + 1), (b - a) ^ q / q.factorial * g q a +
      (b - a) ^ (m + 1) / ((m + 1).factorial : ℝ) * g (m + 1) ξ := by
  set F := fun s => ∑ q ∈ Finset.range (m + 1), (b - s) ^ q / q.factorial * g q s with hF
  have hD : ∀ t ∈ Icc a b, HasDerivAt F ((b - t) ^ m / m.factorial * g (m + 1) t) t :=
    fun t ht => taylor_partial_deriv m fun j hj => hg j hj t ht
  have hE : ∀ t, HasDerivAt (fun s => (b - s) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (b - t) ^ m * (-1)) t := by
    intro t
    have := ((hasDerivAt_id' t).const_sub b).pow (m + 1)
    convert this using 1; simp
  obtain ⟨ξ, hξ, h1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F
    (fun t => (b - t) ^ m / m.factorial * g (m + 1) t) hab
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
    (fun s => (b - s) ^ (m + 1)) (fun t => ((m + 1 : ℕ) : ℝ) * (b - t) ^ m * (-1))
    (fun t _ => (hE t).continuousAt.continuousWithinAt) (fun t _ => hE t)
  refine ⟨ξ, hξ, ?_⟩
  have hFb : F b = g 0 b := by
    simp only [hF, sub_self]
    rw [Finset.sum_range_succ']
    simp
  rw [hFb] at h1
  have hpos : (b - ξ) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (ne_of_gt hξ.2))
  have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
  simp only [sub_self, zero_pow (Nat.succ_ne_zero m)] at h1
  set u := (b - ξ) ^ m with hu
  set G := g (m + 1) ξ with hG
  have h2 : (g 0 b - F a) * (((m : ℝ) + 1) * u) - (b - a) ^ (m + 1) * u * G / m.factorial = 0 := by
    push_cast at h1; linear_combination h1
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hv : (m.factorial : ℝ) * (m.factorial : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hfac
  have h3 : g 0 b - F a = (b - a) ^ (m + 1) * G / (((m : ℝ) + 1) * m.factorial) := by
    rw [eq_div_iff (mul_ne_zero hm1 hfac)]
    apply mul_right_cancel₀ hpos
    linear_combination (m.factorial : ℝ) * h2 + ((b - a) ^ (m + 1) * G * u) * hv
  rw [Nat.factorial_succ]; push_cast
  rw [mul_comm ((b - a) ^ (m + 1) / _) G, mul_div_assoc'] at *
  linarith [h3, show F a = ∑ q ∈ Finset.range (m + 1), (b - a) ^ q / q.factorial * g q a from rfl,
    show (b - a) ^ (m + 1) * G / (((m : ℝ) + 1) * m.factorial) =
      G * (b - a) ^ (m + 1) / (((m : ℝ) + 1) * m.factorial) by ring]

/-! ### The fast evaluation is `evalK` -/

omit [ExtSem] in
/-- The compiled fast path `evalKFast` (hardware `Interval64` operations) returns exactly the bit
patterns of `evalK`. -/
theorem evalKFast_eq (env : List KI) (e : IExpr) : evalKFast env e = evalK env e := by
  unfold evalKFast
  cases hw : env.all wfK
  · rfl
  · simp only [Bool.cond_true]
    have hW : ∀ X ∈ env, WF X := fun X hX => wfK_wf (List.all_eq_true.1 hw X hX)
    obtain ⟨h1, h2⟩ := evalK_toI hW e
    have hm : env.map toIv = env.map toI := rfl
    rw [hm, ← h1]
    cases hn : ((toI (evalK env e)).lo.isNaN || (toI (evalK env e)).hi.isNaN)
    · simp only [Bool.cond_false]
      simp only [Bool.or_eq_false_iff, toI] at hn
      rw [isNaN_toF h2.1] at hn
      rw [isNaN_toF h2.2] at hn
      cases hK : evalK env e with
      | mk lo hi =>
        rw [hK] at h2 hn
        simp only [ofI, toI, toBits_toF_of_not_nan h2.1 hn.1, toBits_toF_of_not_nan h2.2 hn.2,
          UInt64.toNat_ofNat_of_lt' h2.1, UInt64.toNat_ofNat_of_lt' h2.2]
    · rfl

/-! ### Builders -/

theorem denote_sumN (xs : List ℝ) :
    ∀ (k : Nat) (f : Nat → IExpr), (sumN k f).denote xs = ∑ i ∈ Finset.range k, (f i).denote xs
  | 0, f => by simp [sumN, IExpr.denote]
  | k + 1, f => by simp [sumN, IExpr.denote, Finset.sum_range_succ, denote_sumN xs k]

omit [ExtTbl] [ExtSem] in
theorem qsum_cast : ∀ (k : Nat) (f : Nat → ℚ), ((qsum k f : ℚ) : ℝ) = ∑ i ∈ Finset.range k, (f i : ℝ)
  | 0, f => by simp [qsum]
  | k + 1, f => by simp [qsum, Finset.sum_range_succ, qsum_cast k]

omit [ExtTbl] [ExtSem] in
theorem loh_factN_eq : ∀ k, factN k = k.factorial
  | 0 => rfl
  | k + 1 => by simp [factN, Nat.factorial, loh_factN_eq k]

omit [ExtTbl] [ExtSem] in
/-- `A·B = I` over `ℝ`. -/
theorem matIdOK_sound {n : ℕ} {A B : List (List ℚ)} (h : matIdOK n A B = true) (i j : Fin n) :
    ∑ k : Fin n, (mget A i k : ℝ) * mget B k j = if i = j then 1 else 0 := by
  simp only [matIdOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have h1 := congrArg (fun q : ℚ => (q : ℝ)) (h i i.2 j j.2)
  simp only [qsum_cast] at h1
  push_cast at h1
  rw [← Finset.sum_range (fun k => (mget A i k : ℝ) * (mget B k j : ℝ)), h1]
  by_cases hij : i = j
  · simp [hij]
  · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp [hij, this]

omit [ExtTbl] [ExtSem] in
theorem matvec_id {n : ℕ} {A B : Fin n → Fin n → ℝ}
    (hid : ∀ i j, ∑ k, A i k * B k j = if i = j then 1 else 0) (v : Fin n → ℝ) (i : Fin n) :
    ∑ l, A i l * ∑ k, B l k * v k = v i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hid]
  simp

omit [ExtTbl] [ExtSem] in
theorem getD_ofFn' {N : ℕ} (g : Fin N → ℝ) (i : ℕ) (hi : i < N) :
    (List.ofFn g).getD i 0 = g ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

omit [ExtTbl] [ExtSem] in
theorem forall2_ofFn_map {N : ℕ} {g : Fin N → ℝ} {G : ℕ → KI}
    (h : ∀ i : Fin N, g i ∈ (toI (G i)).toSet) :
    List.Forall₂ (fun x X => x ∈ (toI X).toSet) (List.ofFn g) ((List.range N).map G) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  have := h ⟨i, by simpa using h1⟩
  simpa using this

omit [ExtTbl] [ExtSem] in
theorem forall2_cmap {n : ℕ} {c : List ℚ} (hc : c.length = n) :
    List.Forall₂ (fun x X => x ∈ (toI X).toSet) (List.ofFn fun i : Fin n => (qget c i : ℝ))
      (c.map KI.ofRat) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hc], fun i h1 h2 => ?_⟩
  have hi : i < c.length := by simpa using h2
  simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map, qget,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact mem_ofRatK _

omit [ExtTbl] [ExtSem] in
theorem cmap_wf (c : List ℚ) : ∀ K ∈ c.map KI.ofRat, WF K := by
  intro K hK
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hK
  exact (ofRat_toI _).2

/-! ### Taylor along a solution -/

section lstep

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

theorem lie_deriv_along (hn : fs.length = n) {a b : ℚ}
    (hsol : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t) {B : List KI}
    (hBl : B.length = n) (hBw : ∀ K ∈ B, WF K) (hB : ∀ t ∈ Icc (a : ℝ) b, InBox (x t) B)
    {e : IExpr} (hd : domOK (KI.ofRatInterval a b :: B) e = true) {t : ℝ}
    (ht : t ∈ Icc (a : ℝ) b) :
    HasDerivAt (fun s => e.denote (s :: List.ofFn (x s)))
      ((lieDeriv fs e).denote (t :: List.ofFn (x t))) t := by
  have hTw : ∀ K ∈ KI.ofRatInterval a b :: B, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact (ofRatInterval_toI _ _).2
    · exact hBw K hK
  have henv : List.Forall₂ (fun x X => x ∈ (toI X).toSet) (t :: List.ofFn (x t))
      (KI.ofRatInterval a b :: B) :=
    List.Forall₂.cons (mem_ofRatIntervalK ht.1 ht.2) (forall2_ofFn hBl (hB t ht))
  have hdom : Dom (t :: List.ofFn (x t)) e := domOK_sound hTw henv e hd
  have := hasDerivAt_tdiff (u := fun s => s :: List.ofFn (x s)) (vel := .rat 1 :: fs)
    (t0 := t) (vel_deriv hn hsol ht) e hdom
  rw [lieDeriv, denote_dsimp]; exact this

/-- Taylor–Lagrange of order `p` for coordinate `k` of a solution. -/
theorem lie_taylor (hn : fs.length = n) {a b h : ℚ} (hab : (a : ℝ) < b)
    (hh : ((h : ℚ) : ℝ) = (b : ℝ) - a)
    (hsol : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t) {B : List KI}
    (hBl : B.length = n) (hBw : ∀ K ∈ B, WF K) (hB : ∀ t ∈ Icc (a : ℝ) b, InBox (x t) B)
    {p : ℕ} (hp : 0 < p) (k : Fin n)
    (hd : ∀ q < p, domOK (KI.ofRatInterval a b :: B) (iterL fs q (.var (k + 1))) = true) :
    ∃ ξ ∈ Ioo (a : ℝ) b, x b k = (phiE fs p h k).denote ((a : ℝ) :: List.ofFn (x a)) +
      (remE fs p h k).denote (ξ :: List.ofFn (x ξ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  set g : ℕ → ℝ → ℝ := fun j t => (iterL fs j (.var (k + 1))).denote (t :: List.ofFn (x t))
    with hg
  have hgd : ∀ j ≤ m, ∀ t ∈ Icc (a : ℝ) b, HasDerivAt (g j) (g (j + 1) t) t :=
    fun j hj t ht => lie_deriv_along hn hsol hBl hBw hB (hd j (by omega)) ht
  obtain ⟨ξ, hξ, hT⟩ := taylor_exists hab m hgd
  refine ⟨ξ, hξ, ?_⟩
  have g0 : g 0 b = x b k := by
    simp only [hg, iterL, IExpr.denote]; exact getD_ofFn_succ _ _ k
  rw [← g0, hT]
  simp only [phiE, remE, denote_sumN, IExpr.denote, loh_factN_eq]
  push_cast
  rw [hh]

/-- Mean value theorem for `e(t, ·)` between two points of a box `E`. -/
theorem mvt_shift {E : List KI} (hEw : ∀ K ∈ E, WF K) (hEl : E.length = n) {T0 : KI}
    (hT0 : WF T0) {e : IExpr} (hd : domOK (T0 :: E) e = true) {t : ℝ}
    (ht : t ∈ (toI T0).toSet) {u v : Fin n → ℝ} (hu : InBox u E) (hv : InBox v E) :
    ∃ d : Fin n → ℝ, (∀ j : Fin n, d j ∈ (toI (evalK (T0 :: E) (e.deriv (j + 1)))).toSet) ∧
      e.denote (t :: List.ofFn v) - e.denote (t :: List.ofFn u) = ∑ j : Fin n, d j * (v j - u j) := by
  have hw : ∀ K ∈ T0 :: E, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0
    · exact hEw K hK
  obtain ⟨D, hD1, hD2⟩ := loh_mvt_box hw hd (List.Forall₂.cons ht (forall2_ofFn hEl hu))
    (List.Forall₂.cons ht (forall2_ofFn hEl hv))
  refine ⟨fun j => D (j + 1), fun j => hD1 _ (by simp [hEl]), ?_⟩
  rw [hD2]
  simp only [List.length_cons, hEl]
  rw [Finset.sum_range_succ', Finset.sum_range (fun i => D (i + 1) *
    ((t :: List.ofFn v).getD (i + 1) 0 - (t :: List.ofFn u).getD (i + 1) 0))]
  simp only [List.getD_cons_zero, sub_self, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_ofFn_succ, getD_ofFn_succ]

omit [ExtTbl] [ExtSem] in
theorem loh_getD_app4 {u v w z : List ℝ} (hu : u.length = n) (hv : v.length = n)
    (hw : w.length = n) :
    (∀ k < n, (u ++ v ++ w ++ z).getD k 0 = u.getD k 0) ∧
    (∀ k < n, (u ++ v ++ w ++ z).getD (n + k) 0 = v.getD k 0) ∧
    (∀ k < n, (u ++ v ++ w ++ z).getD (2 * n + k) 0 = w.getD k 0) ∧
    (∀ q, (u ++ v ++ w ++ z).getD (3 * n + q) 0 = z.getD q 0) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun q => ?_⟩
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by omega)]
    congr 1; omega
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_append]; congr 1; omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_append]; congr 1; omega

omit [ExtTbl] [ExtSem] in
theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {i N : ℕ} (hi : i < N) :
    ((List.range N).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The affine invariant `x = c + A·r` with `r ∈ R`. -/
def AffIn (y : Fin n → ℝ) (c : List ℚ) (A : List (List ℚ)) (R : List KI) : Prop :=
  ∃ r : Fin n → ℝ, InBox r R ∧ ∀ i : Fin n, y i = (qget c i : ℝ) + ∑ l : Fin n, (mget A i l : ℝ) * r l

omit [ExtTbl] [ExtSem] in
theorem lohData_phi_getD {p : ℕ} {h : ℚ} {k : ℕ} (hk : k < fs.length) :
    (lohData fs p h).phi.getD k (.rat 0) = phiE fs p h k := by
  simp [lohData, List.getD_eq_getElem?_getD, hk]

set_option maxHeartbeats 1000000 in
/-- **Step soundness.** If the step check passes, every solution through `x(a) ∈ X` with
`x(a) = c + A·r`, `r ∈ R`, stays in `B` on `[a, b]`, ends in `X'` and satisfies
`x(b) = c' + A'·r'` with `r' ∈ R'`. -/
theorem lohStep_sound (hn : fs.length = n) {p : ℕ} (hp : 0 < p) {a b h : ℚ}
    (hh : ((h : ℚ) : ℝ) = (b : ℝ) - a) {X R : List KI} {c : List ℚ} {A : List (List ℚ)}
    {s : LStep} (hck : lohStepOK fs (lohData fs p h) a b X c A R s = true)
    (hsol : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t)
    (hXw : ∀ K ∈ X, WF K) (hXl : X.length = n) (hRw : ∀ K ∈ R, WF K)
    (hx0 : InBox (x a) X) (haff : AffIn (x a) c A R) :
    (∀ t ∈ Icc (a : ℝ) b, InBox (x t) s.1) ∧ (∀ K ∈ s.2.1, WF K) ∧ s.2.1.length = n ∧
      InBox (x b) s.2.1 ∧ (∀ K ∈ s.2.2.1, WF K) ∧
      AffIn (x b) s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 := by
  obtain ⟨B, X', R', c', A', Ai'⟩ := s
  simp only [lohStepOK, picardOKO_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨habq, hcl⟩, hRl⟩, hP⟩, hlies⟩, hphis⟩, hRs⟩, hXs⟩, hid⟩ := hck
  have hab : (a : ℝ) < b := by exact_mod_cast habq
  have hcl' : c.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hcl
  have hRl' : R.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hRl
  obtain ⟨hBw, hBl, hB⟩ := picard_sound hn hP hsol hx0
  obtain ⟨r, hrR, hxa⟩ := haff
  set D := lohData fs p h with hD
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
  -- Taylor for every coordinate
  have hT : ∀ k : Fin n, ∃ ξ ∈ Ioo (a : ℝ) b, x b k =
      (phiE fs p h k).denote ((a : ℝ) :: List.ofFn (x a)) +
        (remE fs p h k).denote (ξ :: List.ofFn (x ξ)) := by
    intro k
    refine lie_taylor hn hab hh hsol hBl hBw hB hp k fun q hq => hlies _ ?_
    simp only [hD, lohData, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨k, by omega, q, hq, rfl⟩
  choose ξ hξ hTk using hT
  -- mean value theorem for every coordinate
  have hM : ∀ k : Fin n, ∃ d : Fin n → ℝ,
      (∀ j : Fin n, d j ∈ (toI (evalK envM ((phiE fs p h k).deriv (j + 1)))).toSet) ∧
      (phiE fs p h k).denote ((a : ℝ) :: List.ofFn (x a)) -
        (phiE fs p h k).denote ((a : ℝ) :: List.ofFn cR) = ∑ j : Fin n, d j * (x a j - cR j) := by
    intro k
    refine mvt_shift hXHw hXHl hT0w (hphis _ ?_) (mem_ofRatK a) (hXH2 _ hcin) (hXH1 _ hx0)
    simp only [hD, lohData, List.mem_map, List.mem_range]
    exact ⟨k, by omega, rfl⟩
  choose d hd hmv using hM
  set PR : Fin n → ℝ := fun k => (phiE fs p h k).denote ((a : ℝ) :: List.ofFn cR) with hPR
  set eR : Fin n → ℝ := fun k => (remE fs p h k).denote (ξ k :: List.ofFn (x (ξ k))) with heR
  have hxb : ∀ k : Fin n, x b k = PR k + ∑ j : Fin n, d k j * ∑ l : Fin n, (mget A j l : ℝ) * r l + eR k := by
    intro k
    rw [hTk k]
    have := hmv k
    have e2 : ∀ j, x a j - cR j = ∑ l : Fin n, (mget A j l : ℝ) * r l := fun j => by
      rw [hxa j]; simp [hcR]
    simp only [e2] at this
    simp only [hPR, heR]; linarith
  -- the new coordinates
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
  -- interval environment
  set E := D.rem.map (evalK envT) with hE
  set envK := D.phi.map (evalK (T0 :: C)) ++ E ++ R ++ D.dphi.map (evalK envM) with henvK
  have hfa : List.Forall₂ (fun x X => x ∈ (toI X).toSet) ((a : ℝ) :: List.ofFn cR)
      (T0 :: C) := List.Forall₂.cons (mem_ofRatK a) (forall2_ofFn hCl hcin)
  have hTCw : ∀ K ∈ T0 :: C, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0w
    · exact cmap_wf c K hK
  have hξenv : ∀ k : Fin n, List.Forall₂ (fun x X => x ∈ (toI X).toSet)
      (ξ k :: List.ofFn (x (ξ k))) envT := fun k =>
    List.Forall₂.cons (mem_ofRatIntervalK (hξ k).1.le (hξ k).2.le)
      (forall2_ofFn hBl (hB _ (Ioo_subset_Icc_self (hξ k))))
  have hF : List.Forall₂ (fun x X => x ∈ (toI X).toSet) envRl envK := by
    refine List.rel_append (List.rel_append (List.rel_append ?_ ?_) (forall2_ofFn hRl' hrR)) ?_
    · rw [hD]; simp only [lohData, List.map_map, hn]
      exact forall2_ofFn_map (G := fun k => evalK (T0 :: C) (phiE fs p h k))
        fun k => (memK hTCw hfa _).1
    · rw [hE, hD]; simp only [lohData, List.map_map, hn]
      exact forall2_ofFn_map (G := fun k => evalK envT (remE fs p h k))
        fun k => (memK hTw (hξenv k) _).1
    · rw [hD]; simp only [lohData, List.map_map, hn]
      exact forall2_ofFn_map (G := fun q => evalK envM ((phiE fs p h (q / n)).deriv (q % n + 1)))
        fun q => hd ⟨q / n, Nat.div_lt_of_lt_mul (by simp)⟩ ⟨q % n, Nat.mod_lt _ (hn0 q)⟩
  have hKw : ∀ K ∈ envK, WF K := by
    intro K hK
    simp only [henvK, List.mem_append, hE, List.mem_map] at hK
    rcases hK with ((⟨e, -, rfl⟩ | ⟨e, he, rfl⟩) | hK) | ⟨e, -, rfl⟩
    · exact (memK hTCw hfa e).2
    · rw [hD] at he; simp only [lohData, List.mem_map, List.mem_range] at he
      obtain ⟨k, hk, -⟩ := he
      exact (memK hTw (hξenv ⟨k, by omega⟩) e).2
    · exact hRw K hK
    · exact (memK hMw (List.Forall₂.cons (mem_ofRatK a) (forall2_ofFn hXHl (hXH1 _ hx0))) e).2
  have hRc : ∀ i : Fin n, (lohBoxes fs.length D a b X c A R B R' c' A' Ai').1.getD i zeroK =
      evalK envK (rexpE n A Ai' c' i) := fun i => by
    simp only [lohBoxes, evalKO_eq]; rw [hn, getD_map_range _ _ i.2]
  have hRcl : (lohBoxes fs.length D a b X c A R B R' c' A' Ai').1.length = n := by
    simp [lohBoxes, hn]
  have hr'in : InBox r' (lohBoxes fs.length D a b X c A R B R' c' A' Ai').1 := fun i => by
    rw [hRc i, ← hrexp i]; exact (memK hKw hF _).1
  obtain ⟨hR'l, hR'w, hr'R'⟩ := allSub_sound hRs hRcl hr'in
  -- the identity `x(b) = c' + A'·r'`
  rw [hn] at hid
  have hxb' : ∀ i : Fin n, x b i = (qget c' i : ℝ) + ∑ l : Fin n, (mget A' i l : ℝ) * r' l := by
    intro i
    have := matvec_id (A := fun i l => (mget A' i l : ℝ)) (B := AiR) (matIdOK_sound hid)
      (fun k => x b k - (qget c' k : ℝ)) i
    simp only [hr']; rw [this]; ring
  -- the end box
  have hE_getD : ∀ i : Fin n, E.getD i zeroK = evalK envT (remE fs p h i) := fun i => by
    rw [hE, hD]; simp only [lohData, List.map_map]; rw [hn, getD_map_range _ _ i.2]; rfl
  have hXc : ∀ i : Fin n, (lohBoxes fs.length D a b X c A R B R' c' A' Ai').2.getD i zeroK =
      KI.meet (evalK R' (affE n c' A' i))
        (evalK [evalK (T0 :: X) (phiE fs p h i), E.getD i zeroK] (.add (.var 0) (.var 1))) :=
    fun i => by
      simp only [lohBoxes, evalKO_eq]; rw [hn, getD_map_range _ _ i.2, hD,
        lohData_phi_getD (by rw [hn]; exact i.2)]
  have hXcl : (lohBoxes fs.length D a b X c A R B R' c' A' Ai').2.length = n := by
    simp [lohBoxes, hn]
  have hTXw : ∀ K ∈ T0 :: X, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0w
    · exact hXw K hK
  have hxbin : InBox (x b) (lohBoxes fs.length D a b X c A R B R' c' A' Ai').2 := fun i => by
    rw [hXc i]
    have m1 := memK hR'w (forall2_ofFn hR'l hr'R') (affE n c' A' i)
    have e1 : (affE n c' A' i).denote (List.ofFn r') = x b i := by
      rw [hxb' i]
      simp only [affE, IExpr.denote, denote_sumN, Finset.sum_range, getD_ofFn' _ _ (Fin.is_lt _),
        Fin.eta]
    rw [e1] at m1
    have mP := memK hTXw (List.Forall₂.cons (mem_ofRatK a) (forall2_ofFn hXl hx0)) (phiE fs p h i)
    have mE := memK hTw (hξenv i) (remE fs p h i)
    rw [← hE_getD i] at mE
    have hw2 : ∀ K ∈ [evalK (T0 :: X) (phiE fs p h i), E.getD i zeroK], WF K := by
      intro K hK
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl
      · exact mP.2
      · exact mE.2
    have m2 := memK hw2 (List.Forall₂.cons mP.1 (List.Forall₂.cons mE.1 List.Forall₂.nil))
      (.add (.var 0) (.var 1))
    have e2 : (IExpr.add (.var 0) (.var 1)).denote
        [(phiE fs p h i).denote ((a : ℝ) :: List.ofFn (x a)),
          (remE fs p h i).denote (ξ i :: List.ofFn (x (ξ i)))] = x b i := by
      rw [hTk i]; simp [IExpr.denote]
    rw [e2] at m2
    exact (meet_mem m1.2 m2.2 m1.1 m2.1).1
  obtain ⟨hX'l, hX'w, hX'in⟩ := allSub_sound hXs hXcl hxbin
  exact ⟨hB, hX'w, hX'l, hX'in, hR'w, r', hr'R', hxb'⟩

omit [ExtSem] in
theorem lohRun_le {D : LohData} {h : ℚ} :
    ∀ (cs : List LStep) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI), lohRun fs D h a X c A R cs = some (te, Xf) → (a : ℝ) ≤ te := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R te Xf hr
    simp only [lohRun, Option.some.injEq, Prod.mk.injEq] at hr
    rw [hr.1]
  | cons s cs ih =>
    intro a X c A R te Xf hr
    simp only [lohRun] at hr
    cases hc : lohStepOK fs D a (a + h) X c A R s with
    | false => rw [hc] at hr; simp at hr
    | true =>
      rw [hc] at hr
      simp only [Bool.cond_true] at hr
      have hlt : a < a + h := by
        obtain ⟨B, X', R', c', A', Ai'⟩ := s
        simp only [lohStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1.1.1.1.1.1.1.1
      have : (a : ℝ) < ((a + h : ℚ) : ℝ) := by exact_mod_cast hlt
      exact this.le.trans (ih _ _ _ _ _ te Xf hr)

/-- **The run.** -/
theorem lohRun_sound (hn : fs.length = n) {p : ℕ} (hp : 0 < p) {h : ℚ} :
    ∀ (cs : List LStep) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI), lohRun fs (lohData fs p h) h a X c A R cs = some (te, Xf) →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      (∀ t ∈ Icc (a : ℝ) te, HasDerivAt x (odeField fs t (x t)) t) →
      InBox (x a) X → AffIn (x a) c A R →
      InBox (x te) Xf ∧ ∀ t ∈ Icc (a : ℝ) te, t ≠ a → ∃ s ∈ cs, InBox (x t) s.1 := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R te Xf hr _ _ _ _ hx0 _
    simp only [lohRun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hx0, fun t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
  | cons s cs ih =>
    intro a X c A R te Xf hr hXw hXl hRw hsol hx0 haff
    have hr0 := hr
    simp only [lohRun] at hr
    cases hc : lohStepOK fs (lohData fs p h) a (a + h) X c A R s with
    | false => rw [hc] at hr; simp at hr
    | true =>
      rw [hc] at hr
      simp only [Bool.cond_true] at hr
      have hbte : ((a + h : ℚ) : ℝ) ≤ te := lohRun_le cs _ _ _ _ _ te Xf hr
      have hate : (a : ℝ) ≤ te := lohRun_le (s :: cs) a X c A R te Xf hr0
      have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
      have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
        fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩
      obtain ⟨hB, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
        lohStep_sound hn hp hh hc hsolab hXw hXl hRw hx0 haff
      have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
        obtain ⟨B, X', R', c', A', Ai'⟩ := s
        simp only [lohStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact_mod_cast hc.1.1.1.1.1.1.1.1.le
      obtain ⟨hxe, htube⟩ := ih _ _ _ _ _ te Xf hr hX'w hX'l hR'w
        (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩) hxb haff'
      refine ⟨hxe, fun t ht _ => ?_⟩
      rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb | htb
      · exact ⟨s, List.mem_cons_self .., hB t ⟨ht.1, htb⟩⟩
      · obtain ⟨c, hc, hct⟩ := htube t ⟨htb.le, ht.2⟩ (ne_of_gt htb)
        exact ⟨c, List.mem_cons_of_mem _ hc, hct⟩

omit [ExtSem] in
theorem lohRunV_le {Ds : List LohData} {hs : List ℚ} :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI), lohRunV fs Ds hs a X c A R cs = some (te, Xf) → (a : ℝ) ≤ te := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R te Xf hr
    simp only [lohRunV, Option.some.injEq, Prod.mk.injEq] at hr
    rw [hr.1]
  | cons ks cs ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R te Xf hr
    simp only [lohRunV] at hr
    cases hc : (Nat.blt k hs.length &&
        lohStepOK fs (Ds.getD k lohDefault) a (a + hs.getD k 0) X c A R s) with
    | false => rw [hc] at hr; simp at hr
    | true =>
      rw [hc] at hr
      simp only [Bool.cond_true] at hr
      have hlt : a < a + hs.getD k 0 := by
        obtain ⟨B, X', R', c', A', Ai'⟩ := s
        simp only [lohStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.2.1.1.1.1.1.1.1.1
      have : (a : ℝ) < ((a + hs.getD k 0 : ℚ) : ℝ) := by exact_mod_cast hlt
      exact this.le.trans (ih _ _ _ _ _ te Xf hr)

omit [ExtTbl] [ExtSem] in
theorem lohDs_getD {p : ℕ} {hs : List ℚ} {k : ℕ} (hk : k < hs.length) :
    (hs.map (lohData fs p)).getD k lohDefault = lohData fs p (hs.getD k 0) := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- **The run with variable steps.** -/
theorem lohRunV_sound (hn : fs.length = n) {p : ℕ} (hp : 0 < p) {hs : List ℚ} :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI), lohRunV fs (hs.map (lohData fs p)) hs a X c A R cs = some (te, Xf) →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      (∀ t ∈ Icc (a : ℝ) te, HasDerivAt x (odeField fs t (x t)) t) →
      InBox (x a) X → AffIn (x a) c A R →
      InBox (x te) Xf ∧ ∀ t ∈ Icc (a : ℝ) te, t ≠ a → ∃ s ∈ cs, InBox (x t) s.2.1 := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R te Xf hr _ _ _ _ hx0 _
    simp only [lohRunV, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hx0, fun t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
  | cons ks cs ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R te Xf hr hXw hXl hRw hsol hx0 haff
    have hr0 := hr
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
      have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
        fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩
      obtain ⟨hB, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
        lohStep_sound hn hp hh hc hsolab hXw hXl hRw hx0 haff
      have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
        obtain ⟨B, X', R', c', A', Ai'⟩ := s
        simp only [lohStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact_mod_cast hc.1.1.1.1.1.1.1.1.le
      obtain ⟨hxe, htube⟩ := ih _ _ _ _ _ te Xf hr hX'w hX'l hR'w
        (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩) hxb haff'
      refine ⟨hxe, fun t ht _ => ?_⟩
      rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb | htb
      · exact ⟨(k, s), List.mem_cons_self .., hB t ⟨ht.1, htb⟩⟩
      · obtain ⟨c, hc, hct⟩ := htube t ⟨htb.le, ht.2⟩ (ne_of_gt htb)
        exact ⟨c, List.mem_cons_of_mem _ hc, hct⟩

end lstep

omit [ExtTbl] [ExtSem] in
theorem lohInit {n : ℕ} {bs0 : List (ℚ × ℚ)} (hbl : bs0.length = n) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, ((bs0.getD i (0, 0)).1 : ℝ) ≤ y i ∧ y i ≤ (bs0.getD i (0, 0)).2) :
    AffIn y (midQ bs0) (idM n) (lohR0 bs0) := by
  set m : Fin n → ℝ := fun i => (((bs0.getD i (0, 0)).1 + (bs0.getD i (0, 0)).2) / 2 : ℚ) with hm
  have hq : ∀ i : Fin n, (qget (midQ bs0) i : ℝ) = m i := fun i => by
    simp only [qget, midQ, hm]
    have := List.getD_map (l := bs0) (n := i) (d := ((0 : ℚ), (0 : ℚ)))
      (fun b : ℚ × ℚ => (b.1 + b.2) / 2)
    simp only [add_zero, zero_div] at this
    rw [this]
  refine ⟨fun i => y i - m i, ?_, fun i => ?_⟩
  · have hl : (bs0.map fun b => (b.1 - (b.1 + b.2) / 2, b.2 - (b.1 + b.2) / 2)).length = n := by
      simp [hbl]
    refine inBox_boxes hl fun i => ?_
    have := List.getD_map (l := bs0) (n := i) (d := ((0 : ℚ), (0 : ℚ)))
      (fun b : ℚ × ℚ => (b.1 - (b.1 + b.2) / 2, b.2 - (b.1 + b.2) / 2))
    simp only [add_zero, zero_div, sub_zero] at this
    rw [this]
    simp only [hm]
    push_cast
    constructor <;> linarith [(hy i).1, (hy i).2]
  · rw [hq i]
    have hI : ∀ l : Fin n, (mget (idM n) i l : ℝ) = if i = l then 1 else 0 := fun l => by
      simp only [mget, idM]
      rw [getD_map_range _ _ i.2, getD_map_range _ _ l.2]
      by_cases hil : i = l
      · simp [hil]
      · have : (i : ℕ) ≠ l := fun h => hil (Fin.ext h)
        simp [hil, this]
    simp only [hI, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

/-- **Soundness of `lohCheck`** (Lohner/affine steps, Taylor order `p`): for every solution of
`x' = f(t, x)` on `[t₀, t1]` with `x(t₀)` in `bs0`, `x(t1)` lies in `goal`, and (if `tube ≠ []`)
`x(t)` lies in `tube` for all `t ∈ [t₀, t1]`. -/
theorem loh_sound {fs : List IExpr} {p : Nat} {t0 h : ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStep} {t1 : ℚ} {goal tube : List (ℚ × ℚ)}
    (hc : lohCheck fs p t0 h bs0 cs t1 goal tube = true) {n : ℕ} (hn : fs.length = n)
    (x : ℝ → Fin n → ℝ)
    (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : ∀ i : Fin n, ((bs0.getD i (0, 0)).1 : ℝ) ≤ x t0 i ∧ x t0 i ≤ (bs0.getD i (0, 0)).2) :
    (∀ i : Fin n, ((goal.getD i (0, 0)).1 : ℝ) ≤ x t1 i ∧ x t1 i ≤ (goal.getD i (0, 0)).2) ∧
    (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, ∀ i : Fin n,
      ((tube.getD i (0, 0)).1 : ℝ) ≤ x t i ∧ x t i ≤ (tube.getD i (0, 0)).2) := by
  simp only [lohCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hlen, hglen⟩, hp⟩, htube⟩, hc⟩ := hc
  have hp' : 0 < p := by rwa [Nat.blt_eq] at hp
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  have hgl : goal.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hglen
  split at hc
  · exact absurd hc (by simp)
  · rename_i te Xf hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, hgoal⟩ := hc
    have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
    have hxb := inBox_boxes hbl hx0
    rw [hn] at hrun
    obtain ⟨hxe, htb⟩ := lohRun_sound hn hp' cs t0 _ _ _ _ te Xf hrun (boxes_wf bs0) hl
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

/-- **Soundness of `lohCheckV`** (variable steps; step `i` has size `hs[kᵢ]`): the same
conclusion as `loh_sound`. -/
theorem lohV_sound {fs : List IExpr} {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)}
    (hc : lohCheckV fs p t0 hs bs0 cs t1 goal tube = true) {n : ℕ} (hn : fs.length = n)
    (x : ℝ → Fin n → ℝ)
    (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : ∀ i : Fin n, ((bs0.getD i (0, 0)).1 : ℝ) ≤ x t0 i ∧ x t0 i ≤ (bs0.getD i (0, 0)).2) :
    (∀ i : Fin n, ((goal.getD i (0, 0)).1 : ℝ) ≤ x t1 i ∧ x t1 i ≤ (goal.getD i (0, 0)).2) ∧
    (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, ∀ i : Fin n,
      ((tube.getD i (0, 0)).1 : ℝ) ≤ x t i ∧ x t i ≤ (tube.getD i (0, 0)).2) := by
  simp only [lohCheckV, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hlen, hglen⟩, hp⟩, htube⟩, hc⟩ := hc
  have hp' : 0 < p := by rwa [Nat.blt_eq] at hp
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  have hgl : goal.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hglen
  split at hc
  · exact absurd hc (by simp)
  · rename_i te Xf hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, hgoal⟩ := hc
    have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
    have hxb := inBox_boxes hbl hx0
    rw [hn] at hrun
    obtain ⟨hxe, htb⟩ := lohRunV_sound hn hp' cs t0 _ _ _ _ te Xf hrun (boxes_wf bs0) hl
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
