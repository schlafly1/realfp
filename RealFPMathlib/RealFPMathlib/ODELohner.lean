/-
Lohner-style (affine) ODE enclosures with Taylor steps of any order: soundness over `ℝ` of
`Interval64.KF.lohCheck` (`Interval64/Kernel/ODELohner.lean`).
-/
import RealFPMathlib.ODE
import Interval64.Kernel.ODELohner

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
theorem forall2_of_getD {xs : List ℝ} {env : List KI} (hl : xs.length = env.length)
    (h : ∀ i < env.length, xs.getD i 0 ∈ (toI (env.getD i zeroK)).toSet) :
    List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env := by
  rw [List.forall₂_iff_get]
  refine ⟨hl, fun i h1 h2 => ?_⟩
  have := h i h2
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

/-- The list taking `ys` on the first `k` coordinates and `xs` on the rest. -/
def mixL (xs ys : List ℝ) (L k : Nat) : List ℝ :=
  (List.range L).map fun i => if i < k then ys.getD i 0 else xs.getD i 0

omit [ExtTbl] [ExtSem] in
theorem mixL_getD (xs ys : List ℝ) (L k i : Nat) :
    (mixL xs ys L k).getD i 0 = if i < L then (if i < k then ys.getD i 0 else xs.getD i 0) else 0 := by
  unfold mixL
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
theorem mvt_box {env : List KI} (hw : ∀ X ∈ env, WF X) {e : IExpr} (hd : domOK env e = true)
    {xs ys : List ℝ} (hx : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (hy : List.Forall₂ (fun x X => x ∈ (toI X).toSet) ys env) :
    ∃ d : ℕ → ℝ, (∀ i < env.length, d i ∈ (toI (evalK env (e.deriv i))).toSet) ∧
      e.denote ys - e.denote xs =
        ∑ i ∈ Finset.range env.length, d i * (ys.getD i 0 - xs.getD i 0) := by
  set L := env.length with hL
  have hxl : xs.length = L := forall2_length hx
  have hyl : ys.length = L := forall2_length hy
  have hmixl : ∀ k, (mixL xs ys L k).length = L := fun k => by simp [mixL]
  have hmixin : ∀ k, List.Forall₂ (fun x X => x ∈ (toI X).toSet) (mixL xs ys L k) env := by
    intro k
    refine forall2_of_getD (hmixl k) fun i hi => ?_
    rw [mixL_getD, if_pos hi]
    split_ifs
    · exact forall2_getD hy hi
    · exact forall2_getD hx hi
  have hmix0 : mixL xs ys L 0 = xs :=
    list_ext_getD (by rw [hmixl, hxl]) fun i hi => by
      rw [hmixl] at hi; rw [mixL_getD, if_pos hi]; simp
  have hmixL : mixL xs ys L L = ys :=
    list_ext_getD (by rw [hmixl, hyl]) fun i hi => by
      rw [hmixl] at hi; rw [mixL_getD, if_pos hi, if_pos hi]
  have hstep : ∀ k < L, mixL xs ys L (k + 1) = (mixL xs ys L k).set k (ys.getD k 0) := by
    intro k hk
    refine list_ext_getD (by simp [hmixl]) fun i hi => ?_
    rw [hmixl] at hi
    rw [mixL_getD, if_pos hi]
    by_cases hik : i = k
    · subst hik; rw [getD_set_same (by rw [hmixl]; exact hk)]; simp
    · have hs : ((mixL xs ys L k).set k (ys.getD k 0)).getD i 0 = (mixL xs ys L k).getD i 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hik, if_false]
      rw [hs, mixL_getD]
      by_cases h1 : i < k
      · simp [hi, h1, show i < k + 1 by omega]
      · simp [hi, h1, show ¬ i < k + 1 by omega]
  have key : ∀ k ≤ L, ∃ d : ℕ → ℝ, (∀ i < k, d i ∈ (toI (evalK env (e.deriv i))).toSet) ∧
      e.denote (mixL xs ys L k) - e.denote xs =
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
      have hmk : (mixL xs ys L k).getD k 0 = xs.getD k 0 := by
        rw [mixL_getD, if_pos hkL, if_neg (lt_irrefl k)]
      have hlen : k < (mixL xs ys L k).length := by rw [hmixl]; exact hkL
      obtain ⟨dk, hdk, hmv⟩ := mvt_uIcc (φ := fun s => e.denote ((mixL xs ys L k).set k s))
        (S := fun d => d ∈ (toI (evalK env (e.deriv k))).toSet) (a := xs.getD k 0)
        (b := ys.getD k 0) fun t ht => by
          have htI := seg_mem hxk hyk ht
          refine ⟨_, ?_, hasDerivAt_box hw (hmixin k) hlen hd htI⟩
          exact (memK hw (forall2_setx (hmixin k) k htI) _).1
      have hset0 : (mixL xs ys L k).set k (xs.getD k 0) = mixL xs ys L k :=
        list_ext_getD (by simp) fun i _ => by
          by_cases hik : i = k
          · subst hik; rw [getD_set_same hlen, hmk]
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hik, if_false]
      rw [hset0, ← hstep k hkL] at hmv
      refine ⟨fun i => if i = k then dk else d i, fun i hi => ?_, ?_⟩
      · by_cases hik : i = k
        · subst hik; simpa using hdk
        · simp only [hik, if_false]; exact hd1 i (by omega)
      · rw [Finset.sum_range_succ]; dsimp only; rw [if_pos rfl]
        have : ∑ i ∈ Finset.range k, (if i = k then dk else d i) * (ys.getD i 0 - xs.getD i 0) =
            ∑ i ∈ Finset.range k, d i * (ys.getD i 0 - xs.getD i 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [if_neg (by simp at hi; omega)]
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
theorem factN_eq : ∀ k, factN k = k.factorial
  | 0 => rfl
  | k + 1 => by simp [factN, Nat.factorial, factN_eq k]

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
  simp only [phiE, remE, denote_sumN, IExpr.denote, factN_eq]
  push_cast
  rw [hh]

/-- Mean value theorem for `e(t, ·)` between two points of a box `E`. -/
theorem mvt_shift {E : List KI} (hEw : ∀ K ∈ E, WF K) (hEl : E.length = n) {T0 : KI}
    (hT0 : WF T0) {e : IExpr} (hd : domOK (T0 :: E) e = true) {t : ℝ}
    (ht : t ∈ (toI T0).toSet) {u v : Fin n → ℝ} (hu : InBox u E) (hv : InBox v E) :
    ∃ d : Fin n → ℝ, (∀ j : Fin n, d j ∈ (toI (evalK (T0 :: E) (e.deriv (j + 1)))).toSet) ∧
      e.denote (t :: List.ofFn v) - e.denote (t :: List.ofFn u) = ∑ j, d j * (v j - u j) := by
  have hw : ∀ K ∈ T0 :: E, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0
    · exact hEw K hK
  obtain ⟨D, hD1, hD2⟩ := mvt_box hw hd (List.Forall₂.cons ht (forall2_ofFn hEl hu))
    (List.Forall₂.cons ht (forall2_ofFn hEl hv))
  refine ⟨fun j => D (j + 1), fun j => hD1 _ (by simp [hEl]), ?_⟩
  rw [hD2]
  simp only [List.length_cons, hEl]
  rw [Finset.sum_range_succ', Finset.sum_range (fun i => D (i + 1) *
    ((t :: List.ofFn v).getD (i + 1) 0 - (t :: List.ofFn u).getD (i + 1) 0))]
  simp only [List.getD_cons_zero, sub_self, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_ofFn_succ, getD_ofFn_succ]

end lstep

end RealFP
