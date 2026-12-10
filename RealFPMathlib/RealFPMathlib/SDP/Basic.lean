/-
Soundness of the SDP weak-duality certificates (`RealFPSDPFloat`, `docs/SDP.md`, phase 3).

For `X ⪰ 0` with `⟨Aᵢ, X⟩ ≤ bᵢ` (or `= bᵢ`), multipliers `y` (`≥ 0` on `≤` rows) and
`Z = Σ yᵢ Aᵢ − C` with `Z − s I ⪰ 0`:

  `⟨C, X⟩ = Σ yᵢ ⟨Aᵢ, X⟩ − ⟨Z, X⟩ ≤ Σ yᵢ bᵢ − s · tr X`        (`objVal_le_core`)

since `⟨Z − s I, X⟩ ≥ 0` for two PSD matrices (spectral theorem, `frob_nonneg`). For `s < 0`, `tr X` is
bounded by weights `μ` with `Σ μᵢ Aᵢ = I` (`trace_le_of_muOk`). Two checkers:

* float (`checkF`, `native_decide`): `Z` enclosed by intervals from the binary64 `y`, and
  `Z − s I ≻ 0` by `Interval64.Mat.lamMinGt` (interval Cholesky / Gershgorin,
  `RealFP.Mat.posDef_sub_of_lamMinGt`). Theorems `le_of_checkF`, `lt_of_checkFLt`, `ge_of_checkFGe`,
  `false_of_checkFInf`.
* exact (`checkQ`, `decide +kernel`): rational `y`, `s`, the matrix `Z` and an `LDLᵀ`
  congruence `X` for `Z − s I` (`RealFP.PDQ.congrCheckQ`). Theorems `le_of_checkQ`,
  `lt_of_checkQLt`, `ge_of_checkQGe`, `false_of_checkQInf`.

Standard axioms only.
-/
import RealFPSDPFloat
import RealFPMathlib.LP.Float
import RealFPMathlib.Matrix
import RealFPMathlib.PosDefQ
import Mathlib.Analysis.Matrix.PosDef

namespace RealFP.SDP

open Matrix Finset
open RealFP.LP.F
open Interval64 (fget IMat)
open Interval64.Spec Interval64Proofs.Value

/-! ## Real semantics -/

/-- Entry `(p, q)` of `X` (`0` out of range). -/
noncomputable def xe {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (p q : ℕ) : ℝ :=
  if h : p < n ∧ q < n then X ⟨p, h.1⟩ ⟨q, h.2⟩ else 0

/-- `⟨M, X⟩` for the symmetric `M` given by the entries `(p, q, v)` (`M p q = M q p = v`). -/
noncomputable def inner {n : ℕ} (l : Entries) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (l.map fun e => (e.2.2 : ℝ) *
    (if e.1 = e.2.1 then xe X e.1 e.1 else xe X e.1 e.2.1 + xe X e.2.1 e.1)).sum

/-- The matrices of an SDP (`n × n` real). -/
abbrev RatSDP.Mat (D : RatSDP) : Type := Matrix (Fin D.n) (Fin D.n) ℝ

/-- `X` satisfies every constraint `⟨Aᵢ, X⟩ ≤ bᵢ` / `= bᵢ`. -/
@[irreducible] def RatSDP.feasible (D : RatSDP) (X : Matrix (Fin D.n) (Fin D.n) ℝ) : Prop :=
  ∀ i < D.m, if D.eq i then inner (D.row i) X = (D.b i : ℝ) else inner (D.row i) X ≤ (D.b i : ℝ)

/-- The objective `⟨C, X⟩`. -/
@[irreducible] noncomputable def RatSDP.objVal (D : RatSDP) (X : Matrix (Fin D.n) (Fin D.n) ℝ) : ℝ :=
  inner D.obj X

/-- `vec X` (index `p * n + q`). -/
noncomputable def vx {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ := xe X (k / n) (k % n)

/-! ## Index arithmetic -/

theorem div_of {n p q : ℕ} (hq : q < n) : (p * n + q) / n = p := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hq
  rw [show p * n + q = q + n * p by ring, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hq, zero_add]

theorem mod_of {n p q : ℕ} (hq : q < n) : (p * n + q) % n = q := by
  rw [show p * n + q = q + n * p by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

theorem idx_lt {n p q : ℕ} (hp : p < n) (hq : q < n) : p * n + q < n * n := by
  have : (p + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hp
  nlinarith

theorem idx_inj {n a b c d : ℕ} (hb : b < n) (hd : d < n) :
    a * n + b = c * n + d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 := div_of (p := a) hb; have h2 := div_of (p := c) hd
    have h3 := mod_of (p := a) hb; have h4 := mod_of (p := c) hd
    rw [h] at h1 h3
    exact ⟨h1.symm.trans h2, h3.symm.trans h4⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem vx_idx {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) {p q : ℕ} (hq : q < n) :
    vx X (p * n + q) = xe X p q := by
  simp only [vx, div_of hq, mod_of hq]

theorem coef_eq_cf : ∀ (l : List (ℕ × ℚ)) (k : ℕ), coef l k = cf l k
  | [], _ => rfl
  | p :: l, k => by simp only [coef, cf, coef_eq_cf l k]

theorem cf_append (a b : List (ℕ × ℚ)) (k : ℕ) : cf (a ++ b) k = cf a k + cf b k := by
  induction a with
  | nil => simp [cf]
  | cons p a ih => simp only [List.cons_append, cf, ih]; ring

theorem lin_append (a b : List (ℕ × ℚ)) (x : ℕ → ℝ) : lin (a ++ b) x = lin a x + lin b x := by
  simp [lin, List.map_append, List.sum_append]

theorem entOk_cons {n : ℕ} {e : ℕ × ℕ × ℚ} {l : Entries} (h : entOk n (e :: l) = true) :
    e.1 < n ∧ e.2.1 < n ∧ entOk n l = true := by
  simp only [entOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, by simpa [entOk] using h.2⟩

theorem flat_cons (n : ℕ) (e : ℕ × ℕ × ℚ) (l : Entries) :
    flat n (e :: l) = (if e.1 = e.2.1 then [(e.1 * n + e.2.1, e.2.2)]
      else [(e.1 * n + e.2.1, e.2.2), (e.2.1 * n + e.1, e.2.2)]) ++ flat n l := by
  simp [flat, List.flatMap_cons]

theorem flat_lt {n : ℕ} : ∀ {l : Entries}, entOk n l = true → ∀ p ∈ flat n l, p.1 < n * n
  | [], _, p, hp => by simp [flat] at hp
  | e :: l, h, p, hp => by
    obtain ⟨h1, h2, h3⟩ := entOk_cons h
    rw [flat_cons, List.mem_append] at hp
    rcases hp with hp | hp
    · split_ifs at hp
      · simp only [List.mem_singleton] at hp; subst hp; exact idx_lt h1 h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact idx_lt h1 h2
        · exact idx_lt h2 h1
    · exact flat_lt h3 p hp

theorem lin_flat {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ∀ {l : Entries}, entOk n l = true → lin (flat n l) (vx X) = inner l X
  | [], _ => by simp [flat, lin, inner]
  | e :: l, h => by
    obtain ⟨h1, h2, h3⟩ := entOk_cons h
    rw [flat_cons, lin_append, lin_flat X h3]
    simp only [inner, List.map_cons, List.sum_cons]
    congr 1
    split_ifs with he
    · simp [lin, vx_idx X h2, he]
    · simp [lin, vx_idx X h2, vx_idx X h1]; ring

/-- The flattened coefficients are symmetric. -/
theorem cf_flat_symm {n : ℕ} {i j : ℕ} (hi : i < n) (hj : j < n) :
    ∀ {l : Entries}, entOk n l = true → cf (flat n l) (i * n + j) = cf (flat n l) (j * n + i)
  | [], _ => by simp [flat, cf]
  | e :: l, h => by
    obtain ⟨h1, h2, h3⟩ := entOk_cons h
    rw [flat_cons, cf_append, cf_append, cf_flat_symm hi hj h3]
    congr 1
    split_ifs with he
    · simp only [cf, add_zero, idx_inj h2 hj, idx_inj h2 hi, he]
      simp only [@and_comm (e.2.1 = j) (e.2.1 = i)]
    · simp only [cf, add_zero, idx_inj h2 hj, idx_inj h2 hi, idx_inj h1 hj, idx_inj h1 hi]
      simp only [@and_comm (e.1 = j) (e.2.1 = i), @and_comm (e.2.1 = j) (e.1 = i)]
      ring

/-! ## Sums -/

theorem sum_range_mul (n : ℕ) (f : ℕ → ℝ) :
    ∀ a, ∑ k ∈ range (a * n), f k = ∑ i ∈ range a, ∑ j ∈ range n, f (i * n + j)
  | 0 => by simp
  | a + 1 => by
    rw [show (a + 1) * n = a * n + n by ring, Finset.sum_range_add, sum_range_mul n f a,
      Finset.sum_range_succ]

theorem sum_vec (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (n * n), f k = ∑ i : Fin n, ∑ j : Fin n, f (i * n + j) := by
  rw [sum_range_mul n f n, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (i * n + j))]

theorem xe_fin {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : xe X i j = X i j := by
  simp [xe, i.2, j.2]

theorem frob_aux {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (hl : ∀ k, 0 ≤ lam k) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i j, B i j = ∑ k, U i k * lam k * U j k) : 0 ≤ ∑ i, ∑ j, A i j * B i j := by
  have e : ∑ i, ∑ j, A i j * B i j = ∑ k, lam k * (star (fun i => U i k) ⬝ᵥ (A *ᵥ fun i => U i k)) := by
    calc ∑ i, ∑ j, A i j * B i j = ∑ i, ∑ j, ∑ k, A i j * (U i k * lam k * U j k) := by
          simp only [hB, mul_sum]
      _ = ∑ i, ∑ k, ∑ j, A i j * (U i k * lam k * U j k) := sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i, ∑ j, A i j * (U i k * lam k * U j k) := sum_comm
      _ = _ := by
          simp only [dotProduct, mulVec, mul_sum, star_trivial]
          refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  exact sum_nonneg fun k _ => mul_nonneg (hl k) (hA.dotProduct_mulVec_nonneg _)
/-- `⟨A, B⟩ = Σ Aᵢⱼ Bᵢⱼ ≥ 0` for PSD `A`, `B` (spectral theorem for `B`). -/
theorem frob_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ ∑ i, ∑ j, A i j * B i j := by
  have hs := hB.1.spectral_theorem
  refine frob_aux hA (hB.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) hB.1.eigenvalues hB.eigenvalues_nonneg B fun i j => ?_
  conv_lhs => rw [hs]
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, sum_eq_single k]
  · simp [star_apply]
  · intro b _ hb; simp [hb]
  · simp

theorem lsum_cast {α : Type*} (L : List α) (g : α → ℚ) :
    (((L.map g).sum : ℚ) : ℝ) = (L.map fun a => (g a : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-! ## The weak-duality core -/

theorem idx_of {D : RatSDP} (h : idxOk D = true) :
    (∀ t, entOk D.n (D.row t) = true) ∧ entOk D.n D.obj = true := by
  simp only [idxOk, Bool.and_eq_true, Array.all_eq_true] at h
  refine ⟨fun t => ?_, h.2⟩
  unfold RatSDP.row
  rw [Array.getD_eq_getD_getElem?]
  by_cases ht : t < D.rows.size
  · rw [Array.getElem?_eq_getElem ht, Option.getD_some]; exact h.1 t ht
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt ht)]; simp [entOk]

/-- `⟨C, X⟩ ≤ Σ wᵢ bᵢ − s · tr X` when `Z = Σ wᵢ Aᵢ − C` and `Z − s I ⪰ 0`. -/
theorem objVal_le_core {D : RatSDP} (hidx : idxOk D = true) (w : ℕ → ℝ)
    (hw : ∀ i < D.m, D.eq i = false → 0 ≤ w i) {s : ℝ} {Z : Matrix (Fin D.n) (Fin D.n) ℝ}
    (hZ : ∀ i j : Fin D.n, Z i j = ((List.range D.m).map fun t =>
      w t * (cf (flat D.n (D.row t)) (i * D.n + j) : ℝ)).sum - cf (flat D.n D.obj) (i * D.n + j))
    (hP : (Z - s • (1 : Matrix (Fin D.n) (Fin D.n) ℝ)).PosSemidef)
    {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef) (hf : D.feasible X) :
    D.objVal X ≤ ((List.range D.m).map fun t => w t * (D.b t : ℝ)).sum - s * X.trace := by
  obtain ⟨hrow, hobj⟩ := idx_of hidx
  have hfr := frob_nonneg hP hX
  have hsI : ∑ i : Fin D.n, ∑ j : Fin D.n, (Z - s • (1 : Matrix (Fin D.n) (Fin D.n) ℝ)) i j * X i j =
      (∑ i, ∑ j, Z i j * X i j) - s * X.trace := by
    have e : ∀ i j, (Z - s • (1 : Matrix (Fin D.n) (Fin D.n) ℝ)) i j * X i j =
        Z i j * X i j - (if i = j then s * X i j else 0) := by
      intro i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    simp only [e, sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace,
      Matrix.diag, Finset.mul_sum]
  rw [hsI] at hfr
  -- `vec` forms
  have hlin : ∀ l : Entries, entOk D.n l = true →
      inner l X = ∑ k ∈ range (D.n * D.n), (cf (flat D.n l) k : ℝ) * vx X k := fun l hl => by
    rw [← lin_flat X hl, lin_eq_sum (vx X) _ (flat_lt hl)]
  have hZX : ∑ i : Fin D.n, ∑ j : Fin D.n, Z i j * X i j =
      ∑ k ∈ range (D.n * D.n), (((List.range D.m).map fun t => w t * (cf (flat D.n (D.row t)) k : ℝ)).sum -
        cf (flat D.n D.obj) k) * vx X k := by
    rw [sum_vec]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hZ, vx_idx X j.2, xe_fin]
  have hobjv : D.objVal X = ∑ k ∈ range (D.n * D.n), (cf (flat D.n D.obj) k : ℝ) * vx X k := by
    unfold RatSDP.objVal; exact hlin _ hobj
  have hrows : ∑ k ∈ range (D.n * D.n), ((List.range D.m).map fun t =>
      w t * (cf (flat D.n (D.row t)) k : ℝ)).sum * vx X k =
      ((List.range D.m).map fun t => w t * inner (D.row t) X).sum := by
    simp only [list_sum_range, hlin _ (hrow _), sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => by ring
  have hid : D.objVal X = ((List.range D.m).map fun t => w t * inner (D.row t) X).sum -
      ∑ i : Fin D.n, ∑ j : Fin D.n, Z i j * X i j := by
    rw [hZX, hobjv, ← hrows, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => by ring
  have hyb : ((List.range D.m).map fun t => w t * inner (D.row t) X).sum ≤
      ((List.range D.m).map fun t => w t * (D.b t : ℝ)).sum := by
    rw [list_sum_range, list_sum_range]
    refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.1 ht
    have hft := by unfold RatSDP.feasible at hf; exact hf t ht'
    by_cases he : D.eq t = true
    · simp only [he, ↓reduceIte] at hft; rw [hft]
    · simp only [he, ↓reduceIte, Bool.false_eq_true] at hft
      exact mul_le_mul_of_nonneg_left hft (hw t ht' (by simpa using he))
  rw [hid]; linarith

/-- The trace bound from `μ`. -/
theorem trace_le_of_muOk {D : RatSDP} (hidx : idxOk D = true) {mu : Array ℚ} (h : muOk D mu = true)
    {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hf : D.feasible X) : X.trace ≤ (traceB D mu : ℝ) := by
  obtain ⟨hrow, -⟩ := idx_of hidx
  simp only [muOk, signOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hsg, hid⟩ := h
  have hlin : ∀ t, inner (D.row t) X = ∑ k ∈ range (D.n * D.n), (cf (flat D.n (D.row t)) k : ℝ) * vx X k :=
    fun t => by rw [← lin_flat X (hrow t), lin_eq_sum (vx X) _ (flat_lt (hrow t))]
  have hw : ∀ k, (wsum D (mu.getD · 0) k : ℝ) =
      ((List.range D.m).map fun t => (mu.getD t 0 : ℝ) * cf (flat D.n (D.row t)) k).sum := by
    intro k
    rw [wsum, lsum_cast]
    congr 1; refine List.map_congr_left fun t _ => ?_
    split_ifs with h0 <;> simp [h0, coef_eq_cf]
  have htr : X.trace = ((List.range D.m).map fun t => (mu.getD t 0 : ℝ) * inner (D.row t) X).sum := by
    have e1 : X.trace = ∑ k ∈ range (D.n * D.n), ((if k / D.n = k % D.n then 1 else 0 : ℚ) : ℝ) * vx X k := by
      rw [sum_vec]
      simp only [trace, Matrix.diag, div_of (Fin.isLt _), mod_of (Fin.isLt _), vx_idx X (Fin.isLt _), xe_fin]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e).symm; simp [this]
      · simp
    rw [e1]
    have e2 : ∀ k ∈ range (D.n * D.n), ((if k / D.n = k % D.n then 1 else 0 : ℚ) : ℝ) * vx X k =
        ((List.range D.m).map fun t => (mu.getD t 0 : ℝ) * cf (flat D.n (D.row t)) k).sum * vx X k := by
      intro k hk; rw [← hw, hid k (mem_range.1 hk)]
    rw [sum_congr rfl e2]
    simp only [list_sum_range, hlin, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => by ring
  rw [htr, traceB, lsum_cast, list_sum_range, list_sum_range]
  refine sum_le_sum fun t ht => ?_
  have ht' := mem_range.1 ht
  have hft := by unfold RatSDP.feasible at hf; exact hf t ht'
  push_cast
  by_cases he : D.eq t = true
  · simp only [he, ↓reduceIte] at hft; rw [hft]
  · simp only [he, ↓reduceIte, Bool.false_eq_true] at hft
    have h0 : (0 : ℚ) ≤ mu.getD t 0 := by
      rcases hsg t ht' with h | h
      · exact absurd h he
      · exact h
    exact mul_le_mul_of_nonneg_left hft (Rat.cast_nonneg.2 h0)

/-- Final step shared by both paths. -/
theorem bound_step {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) {o yb s tb : ℝ}
    (h : o ≤ yb - s * X.trace) (htr : s < 0 → X.trace ≤ tb) :
    o ≤ yb + (if s < 0 then -s * tb else 0) := by
  split_ifs with hs
  · have := htr hs; nlinarith
  · have := hX.trace_nonneg; push Not at hs; nlinarith

/-! ## Float path -/

theorem lp_row (D : RatSDP) (t : ℕ) : D.lp.row t = flat D.n (D.row t) := by
  simp only [RatLP.row, RatSDP.lp, RatSDP.row, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases D.rows[t]? <;> rfl

theorem lp_b (D : RatSDP) (t : ℕ) : D.lp.b t = D.b t := rfl
theorem lp_eq (D : RatSDP) (t : ℕ) : D.lp.eq t = D.eq t := rfl
theorem lp_m (D : RatSDP) : D.lp.m = D.m := by simp [RatLP.m, RatSDP.lp, RatSDP.m]

theorem core_of {D : RatSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {sq : ℚ}
    (h : coreF D y s mu = some sq) :
    fRat? s = some sq ∧ idxOk D = true ∧ yOk D.lp y = true ∧
      Interval64.Mat.lamMinGt (zMat D y) s = true ∧ (sq < 0 → muOk D mu = true) := by
  unfold coreF at h
  split at h
  · exact absurd h (by simp)
  · rename_i q hq
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      refine ⟨hq, h1, h2, h3, fun hs => ?_⟩
      rcases h4 with h4 | h4
      · exact absurd hs h4
      · exact h4
    · exact absurd h (by simp)

/-- The float check gives the core inequality with an enclosed right side. -/
theorem objVal_le_memF {D : RatSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {sq : ℚ}
    (h : coreF D y s mu = some sq) {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef)
    (hf : D.feasible X) : ∃ τ, τ ∈ (boundF D y sq mu).toSet ∧ D.objVal X ≤ τ := by
  obtain ⟨hs, hidx, hy, hlam, hmu⟩ := core_of h
  obtain ⟨hrow, hobj⟩ := idx_of hidx
  have hrowL : ∀ t, ∀ p ∈ D.lp.row t, p.1 < D.lp.n := fun t p hp => by
    rw [lp_row] at hp; exact flat_lt (hrow t) p hp
  have hobjL : ∀ p ∈ D.lp.obj, p.1 < D.lp.n := flat_lt hobj
  simp only [yOk, List.all_eq_true, List.mem_range] at hy
  have hfin : Fin' y (List.range D.lp.m) := by
    intro i hi'
    have := hy i (List.mem_range.1 hi')
    unfold yOk1 at this
    split at this
    · exact ⟨_, by assumption⟩
    · exact absurd this (by simp)
  let r : ℕ → ℝ := fun k => (cf D.lp.obj k : ℝ) -
    ((List.range D.lp.m).map fun i => yr y i * cf (D.lp.row i) k).sum
  have hR0 := inv_addObj D.lp.obj _ _ (inv_replicate D.lp.n) hobjL
  have hR := inv_subRows hrowL (List.range D.lp.m) _ _ hfin hR0
  have hR' : Inv D.lp.n (resid D.lp y) r := by
    have e : (fun j => (fun j => (0 : ℝ) + (cf D.lp.obj j : ℝ)) j -
        ((List.range D.lp.m).map fun i => yr y i * cf (D.lp.row i) j).sum) = r := by
      funext j; simp [r]
    rw [e] at hR; exact hR
  let Z : Matrix (Fin D.n) (Fin D.n) ℝ := fun i j => -r (i * D.n + j)
  have hZ : ∀ i j : Fin D.n, Z i j = ((List.range D.m).map fun t =>
      yr y t * (cf (flat D.n (D.row t)) (i * D.n + j) : ℝ)).sum - cf (flat D.n D.obj) (i * D.n + j) := by
    intro i j; simp only [Z, r, lp_m, lp_row]
    show -((cf (flat D.n D.obj) _ : ℝ) - _) = _
    ring
  have hsym : Zᵀ = Z := by
    ext i j
    simp only [transpose_apply, hZ, cf_flat_symm i.2 j.2 (hrow _), cf_flat_symm i.2 j.2 hobj]
  have hmem : (zMat D y).Mem Z := by
    intro i j
    have hk : i * D.n + j < D.n * D.n := idx_lt i.2 j.2
    have hin := hR'.2 _ hk
    have hneg := mem_neg (show r (i * D.n + j) ∈ (resid D.lp y).getD (i * D.n + j) zI from hin)
    have hget : (zMat D y).get i j = -((resid D.lp y).getD (i * D.n + j) zI) :=
      RealFP.Mat.get_ofFn i.2 j.2
    show Z i j ∈ (zMat D y).get i j
    rw [hget]; exact hneg
  have hPD := RealFP.Mat.posDef_sub_of_lamMinGt hlam hsym hmem
  rw [show s.toReal = (sq : ℝ) from toReal_of_bitsToRat? hs] at hPD
  have hw : ∀ i < D.m, D.eq i = false → 0 ≤ yr y i := by
    intro i hi he
    have := hy i (by rw [lp_m]; exact hi)
    unfold yOk1 at this
    split at this
    · rename_i q hq
      unfold yr; rw [toReal_of_bitsToRat? hq]
      have : (0 : ℚ) ≤ q := by simpa [lp_eq, he] using this
      exact Rat.cast_nonneg.2 this
    · exact absurd this (by simp)
  have hcore := objVal_le_core hidx (yr y) hw hZ hPD.posSemidef hX hf
  have hstep := bound_step hX hcore (tb := (traceB D mu : ℝ))
    (fun hs' => trace_le_of_muOk hidx (hmu (by exact_mod_cast hs')) hf)
  have hT1 := mem_sumYB (D := D.lp) (List.range D.lp.m) zI 0 hfin zero_mem_zI
  rw [zero_add, lp_m] at hT1
  have hb : ((List.range D.m).map fun i => yr y i * (D.lp.b i : ℝ)) =
      ((List.range D.m).map fun i => yr y i * (D.b i : ℝ)) := rfl
  rw [hb] at hT1
  unfold boundF
  by_cases hq : sq < 0
  · have hq' : (sq : ℝ) < 0 := by exact_mod_cast hq
    simp only [hq', ↓reduceIte] at hstep
    simp only [hq, ↓reduceIte]
    refine ⟨_, add_mem_toSet hT1 (mem_civ (-sq * traceB D mu)), ?_⟩
    push_cast; exact hstep
  · have hq' : ¬ (sq : ℝ) < 0 := by exact_mod_cast hq
    simp only [hq', ↓reduceIte, add_zero] at hstep
    simp only [hq, ↓reduceIte]
    exact ⟨_, hT1, hstep⟩

/-- **Upper bound** (float certificate): `⟨C, X⟩ ≤ v` for every feasible `X ⪰ 0`. -/
theorem le_of_checkF {D : RatSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {v : ℚ}
    (h : checkF D y s mu v = true) {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef)
    (hf : D.feasible X) : D.objVal X ≤ v := by
  unfold checkF at h
  split at h
  · rename_i sq hc
    obtain ⟨τ, hτ, hle⟩ := objVal_le_memF hc hX hf
    exact hle.trans (le_of_mem_hiLe hτ h)
  · exact absurd h (by simp)

/-- **Strict upper bound** (float certificate). -/
theorem lt_of_checkFLt {D : RatSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {v : ℚ}
    (h : checkFLt D y s mu v = true) {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef)
    (hf : D.feasible X) : D.objVal X < v := by
  unfold checkFLt at h
  split at h
  · rename_i sq hc
    obtain ⟨τ, hτ, hle⟩ := objVal_le_memF hc hX hf
    exact hle.trans_lt (lt_of_mem_hiLt hτ h)
  · exact absurd h (by simp)

theorem inner_neg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ∀ l : Entries, inner (l.map fun e => (e.1, e.2.1, -e.2.2)) X = - inner l X
  | [] => by simp [inner]
  | e :: l => by
    have := inner_neg X l
    simp only [inner, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; push_cast; ring

/-- **Lower bound** (float certificate): `v ≤ ⟨C, X⟩`. -/
theorem ge_of_checkFGe {D : RatSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {v : ℚ}
    (h : checkFGe D y s mu v = true) {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef)
    (hf : D.feasible X) : (v : ℝ) ≤ D.objVal X := by
  have := le_of_checkF (D := D.negObj) h (X := X) hX (by unfold RatSDP.feasible at hf ⊢; exact hf)
  unfold RatSDP.objVal at this ⊢
  simp only [RatSDP.negObj, inner_neg, Rat.cast_neg] at this
  linarith

/-- **Infeasibility** (float certificate): no `X ⪰ 0` satisfies the constraints. -/
theorem false_of_checkFInf {D : RatSDP} {y : FloatArray} {s : Float} {mu : Array ℚ}
    (h : checkFInf D y s mu = true) {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef)
    (hf : D.feasible X) : False := by
  have := lt_of_checkFLt (D := D.zeroObj) h (X := X) hX (by unfold RatSDP.feasible at hf ⊢; exact hf)
  unfold RatSDP.objVal at this
  simp [RatSDP.zeroObj, inner] at this

theorem not_exists_of_checkFInf {D : RatSDP} {y : FloatArray} {s : Float} {mu : Array ℚ}
    (h : checkFInf D y s mu = true) :
    ¬ ∃ X : Matrix (Fin D.n) (Fin D.n) ℝ, X.PosSemidef ∧ D.feasible X :=
  fun ⟨_, hX, hf⟩ => false_of_checkFInf h hX hf

/-! ## Exact path (`decide +kernel`) -/

/-- `L` is the matrix `Z = Σ yᵢ Aᵢ − C`, exactly. -/
def zOk (D : RatSDP) (y : Array ℚ) (L : List (List ℚ)) : Bool :=
  (List.range D.n).all fun i => (List.range D.n).all fun j =>
    RealFP.PDQ.qg L i j == wsum D (y.getD · 0) (i * D.n + j) - coef (flat D.n D.obj) (i * D.n + j)

/-- `Σ yᵢ bᵢ + max(0, −s) T`. -/
def boundQ (D : RatSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) : ℚ :=
  ((List.range D.m).map fun i => y.getD i 0 * D.b i).sum + if s < 0 then -s * traceB D mu else 0

/-- Indices, signs, `L = Z`, `Z − s I ≻ 0` by the congruence `XC` (`X (Z − sI) Xᵀ` strictly
    diagonally dominant), and the trace weights when `s < 0`. -/
def coreQ (D : RatSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) (L XC : List (List ℚ)) : Bool :=
  idxOk D && signOk D (y.getD · 0) && zOk D y L &&
    RealFP.PDQ.congrCheckQ D.n (fun i j => RealFP.PDQ.qg L i j - if i = j then s else 0)
      (RealFP.PDQ.qg XC) &&
    (!decide (s < 0) || muOk D mu)

def checkQ (D : RatSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) (L XC : List (List ℚ)) (v : ℚ) : Bool :=
  coreQ D y s mu L XC && decide (boundQ D y s mu ≤ v)

def checkQLt (D : RatSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) (L XC : List (List ℚ)) (v : ℚ) : Bool :=
  coreQ D y s mu L XC && decide (boundQ D y s mu < v)

def checkQGe (D : RatSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) (L XC : List (List ℚ)) (v : ℚ) : Bool :=
  checkQ D.negObj y s mu L XC (-v)

def checkQInf (D : RatSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) (L XC : List (List ℚ)) : Bool :=
  checkQLt D.zeroObj y s mu L XC 0

theorem wsum_eq (D : RatSDP) (w : ℕ → ℚ) (k : ℕ) :
    wsum D w k = ((List.range D.m).map fun t => w t * cf (flat D.n (D.row t)) k).sum := by
  rw [wsum]; congr 1; refine List.map_congr_left fun t _ => ?_
  split_ifs with h0 <;> simp [h0, coef_eq_cf]

theorem wsum_symm {D : RatSDP} (hidx : idxOk D = true) (w : ℕ → ℚ) {i j : ℕ} (hi : i < D.n)
    (hj : j < D.n) : wsum D w (i * D.n + j) = wsum D w (j * D.n + i) := by
  obtain ⟨hrow, -⟩ := idx_of hidx
  simp only [wsum_eq, cf_flat_symm hi hj (hrow _)]

/-- The exact check gives the core inequality with the rational bound. -/
theorem objVal_le_boundQ {D : RatSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ} {L XC : List (List ℚ)}
    (h : coreQ D y s mu L XC = true) {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef)
    (hf : D.feasible X) : D.objVal X ≤ (boundQ D y s mu : ℝ) := by
  simp only [coreQ, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨hidx, hsg⟩, hz⟩, hc⟩, hmu⟩ := h
  obtain ⟨-, hobj⟩ := idx_of hidx
  simp only [zOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hz
  simp only [signOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hsg
  have hs : ∀ i j, i < D.n → j < D.n →
      (fun i j => RealFP.PDQ.qg L i j - if i = j then s else 0) i j =
      (fun i j => RealFP.PDQ.qg L i j - if i = j then s else 0) j i := by
    intro i j hi hj
    simp only [hz i hi j hj, hz j hj i hi, wsum_symm hidx _ hi hj, coef_eq_cf,
      cf_flat_symm hi hj hobj, eq_comm (a := i)]
  have hPD := RealFP.PDQ.posDef_of_congrQ hc hs
  let Z : Matrix (Fin D.n) (Fin D.n) ℝ := Matrix.of fun i j => ((RealFP.PDQ.qg L i j : ℚ) : ℝ)
  have he : (Matrix.of fun i j : Fin D.n =>
      (((fun i j => RealFP.PDQ.qg L i j - if i = j then s else 0) i j : ℚ) : ℝ)) =
      Z - (s : ℝ) • (1 : Matrix (Fin D.n) (Fin D.n) ℝ) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Z,
      smul_eq_mul, Fin.val_eq_val]
    split_ifs <;> push_cast <;> ring
  rw [he] at hPD
  have hZ : ∀ i j : Fin D.n, Z i j = ((List.range D.m).map fun t =>
      ((y.getD t 0 : ℚ) : ℝ) * (cf (flat D.n (D.row t)) (i * D.n + j) : ℝ)).sum -
      cf (flat D.n D.obj) (i * D.n + j) := by
    intro i j
    simp only [Z, Matrix.of_apply, hz i i.2 j j.2, wsum_eq, coef_eq_cf, Rat.cast_sub, lsum_cast,
      Rat.cast_mul]
  have hw : ∀ i < D.m, D.eq i = false → 0 ≤ ((y.getD i 0 : ℚ) : ℝ) := by
    intro i hi he'
    rcases hsg i hi with h | h
    · simp [he'] at h
    · exact Rat.cast_nonneg.2 h
  have hcore := objVal_le_core hidx _ hw hZ hPD.posSemidef hX hf
  have hstep := bound_step hX hcore (tb := (traceB D mu : ℝ))
    (fun hs' => trace_le_of_muOk hidx (hmu.resolve_left (not_not.2 (by exact_mod_cast hs'))) hf)
  refine hstep.trans (le_of_eq ?_)
  rw [boundQ]
  by_cases h1 : s < 0
  · have h1' : (s : ℝ) < 0 := by exact_mod_cast h1
    rw [ite_eq_left h1, ite_eq_left h1']
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_neg, lsum_cast]
  · have h1' : ¬ (s : ℝ) < 0 := by exact_mod_cast h1
    rw [ite_eq_right h1, ite_eq_right h1']
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_zero, lsum_cast]

/-- **Upper bound** (exact certificate). -/
theorem le_of_checkQ {D : RatSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ} {L XC : List (List ℚ)} {v : ℚ}
    (h : checkQ D y s mu L XC v = true) {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef)
    (hf : D.feasible X) : D.objVal X ≤ v := by
  simp only [checkQ, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (objVal_le_boundQ h.1 hX hf).trans (by exact_mod_cast h.2)

/-- **Strict upper bound** (exact certificate). -/
theorem lt_of_checkQLt {D : RatSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ} {L XC : List (List ℚ)} {v : ℚ}
    (h : checkQLt D y s mu L XC v = true) {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef)
    (hf : D.feasible X) : D.objVal X < v := by
  simp only [checkQLt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (objVal_le_boundQ h.1 hX hf).trans_lt (by exact_mod_cast h.2)

/-- **Lower bound** (exact certificate). -/
theorem ge_of_checkQGe {D : RatSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ} {L XC : List (List ℚ)} {v : ℚ}
    (h : checkQGe D y s mu L XC v = true) {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef)
    (hf : D.feasible X) : (v : ℝ) ≤ D.objVal X := by
  have := le_of_checkQ (D := D.negObj) h (X := X) hX (by unfold RatSDP.feasible at hf ⊢; exact hf)
  unfold RatSDP.objVal at this ⊢
  simp only [RatSDP.negObj, inner_neg, Rat.cast_neg] at this
  linarith

/-- **Infeasibility** (exact certificate). -/
theorem false_of_checkQInf {D : RatSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ} {L XC : List (List ℚ)}
    (h : checkQInf D y s mu L XC = true) {X : Matrix (Fin D.n) (Fin D.n) ℝ} (hX : X.PosSemidef)
    (hf : D.feasible X) : False := by
  have := lt_of_checkQLt (D := D.zeroObj) h (X := X) hX (by unfold RatSDP.feasible at hf ⊢; exact hf)
  unfold RatSDP.objVal at this
  simp [RatSDP.zeroObj, inner] at this

theorem not_exists_of_checkQInf {D : RatSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ}
    {L XC : List (List ℚ)} (h : checkQInf D y s mu L XC = true) :
    ¬ ∃ X : Matrix (Fin D.n) (Fin D.n) ℝ, X.PosSemidef ∧ D.feasible X :=
  fun ⟨_, hX, hf⟩ => false_of_checkQInf h hX hf

end RealFP.SDP
