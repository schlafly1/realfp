/-
Soundness of the convex QP / SOCP certificates (`RealFPQP`, `docs/Optimization.md`).

* `RealFP.QP.ge_of_checkQP` : `checkQP P C v = true` → `v ≤ f(x)` for every feasible `x` in the box;
* `RealFP.QP.infeasible_of_checkInfQP` : no feasible point;
* `RealFP.QP.exists_of_checkPointQP` : an exactly feasible point with `f(x) ≤ v`;
* `RealFP.QP.minVal_mem` : the minimum lies in `[lo, hi]`.

Weak duality: for `y ≥ 0` on the inequality rows and `‖u_k‖ ≤ t_k` (Cauchy–Schwarz),
`L(x) = f(x) + Σ y_i (a_i·x - b_i) - Σ_k (t_k ρ_k + u_k·w_k) ≤ f(x)` on the feasible set, and
`L(x) = q(x+z) - q(z) - Σ r_j x_j + κ` with `q(x+z) ≥ s Σ_{j ∈ sup} (x_j+z_j)²` (interval
Cholesky of the matrix of `q` on its support). Each `r_j x_j - s (x_j+z_j)²` is bounded by the
box (`term_le`, as in LP) or, for `s > 0`, by `r_j (r_j / (4 s) - z_j)`.
Standard axioms only; applications close the Boolean check by `native_decide`.
-/
import RealFPQP
import RealFPMathlib.LP.Float
import RealFPMathlib.LP.Point
import RealFPMathlib.Matrix
import Mathlib.Analysis.Matrix.PosDef

namespace RealFP.QP

open RealFP.LP.F
open Interval64 (fget IMat)
open Interval64.Spec Interval64Proofs.Value
open Finset

/-! ## Real semantics -/

/-- `Σ v x_i x_j`. -/
noncomputable def qv (l : List (ℕ × ℕ × ℚ)) (x : ℕ → ℝ) : ℝ :=
  (l.map fun e => (e.2.2 : ℝ) * x e.1 * x e.2.1).sum

/-- Right side `ρ(x) = c·x + d` of a cone. -/
noncomputable def SOC.rho (S : SOC) (x : ℕ → ℝ) : ℝ := RealFP.LP.F.lin S.lin x + (S.d : ℝ)

/-- Component `i` of the left side. -/
noncomputable def SOC.w (S : SOC) (x : ℕ → ℝ) (i : ℕ) : ℝ := RealFP.LP.F.lin (S.row i) x + (S.b i : ℝ)

/-- `‖w(x)‖₂ ≤ ρ(x)`, squared. -/
def SOC.sat (S : SOC) (x : ℕ → ℝ) : Prop :=
  0 ≤ S.rho x ∧ ∑ i ∈ range S.m, S.w x i ^ 2 ≤ S.rho x ^ 2

/-- The rows and the cones hold (the box is `P.lp.inBox`). -/
@[irreducible] def RatQP.feasible (P : RatQP) (x : ℕ → ℝ) : Prop :=
  P.lp.feasible x ∧ ∀ k < P.socs.size, (P.soc k).sat x

/-- `f(x) = c·x + Σ v x_i x_j`. -/
@[irreducible] noncomputable def RatQP.objVal (P : RatQP) (x : ℕ → ℝ) : ℝ :=
  lin P.lp.obj x + qv P.quad x

def RatQP.feasSet (P : RatQP) : Set (ℕ → ℝ) := {x | P.lp.inBox x ∧ P.feasible x}

/-- The minimum (`sInf` of the objective over the feasible set). -/
noncomputable def RatQP.minVal (P : RatQP) : ℝ := sInf (P.objVal '' P.feasSet)

/-! ## Linear functionals carried by the residual array -/

/-- `R` encloses a vector `base` with `Σ_{j<n} base_j x_j = φ`. -/
def LI (n : ℕ) (R : Array Interval64) (x : ℕ → ℝ) (φ : ℝ) : Prop :=
  ∃ base, Inv n R base ∧ ∑ j ∈ range n, base j * x j = φ

theorem inv_addRow {n : ℕ} {Y : Interval64} {s : ℝ} (hY : s ∈ Y.toSet) :
    ∀ (l : List (ℕ × ℚ)) (R : Array Interval64) (base : ℕ → ℝ),
    Inv n R base → (∀ p ∈ l, p.1 < n) → Inv n (addRow Y R l) (fun j => base j + s * cf l j)
  | [], R, base, h, _ => by simpa [addRow, cf] using h
  | p :: l, R, base, ⟨hs, hR⟩, hl => by
    have hstep : Inv n (R.modify p.1 (· + Y * civ p.2))
        (fun j => base j + s * ((if p.1 = j then p.2 else 0 : ℚ) : ℝ)) := by
      refine ⟨by simp [hs], fun j hj => ?_⟩
      rw [getD_modify (hs ▸ hj)]
      by_cases he : p.1 = j
      · simp only [he, ↓reduceIte]; exact add_mem_toSet (hR j hj) (mem_toSet_mul hY (mem_civ p.2))
      · simp only [he, ↓reduceIte, Rat.cast_zero, mul_zero, add_zero]; exact hR j hj
    have := inv_addRow hY l _ _ hstep (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have he : (fun j => base j + s * ((if p.1 = j then p.2 else 0 : ℚ) : ℝ) + s * (cf l j : ℝ)) =
        (fun j => base j + s * (cf (p :: l) j : ℝ)) := by
      funext j; simp only [cf, Rat.cast_add]; ring
    rw [he] at this
    simpa [addRow] using this

theorem li_addRow {n : ℕ} {Y : Interval64} {s : ℝ} (hY : s ∈ Y.toSet) {l : List (ℕ × ℚ)}
    (hl : ∀ p ∈ l, p.1 < n) {R : Array Interval64} {x : ℕ → ℝ} {φ : ℝ} (h : LI n R x φ) :
    LI n (addRow Y R l) x (φ + s * lin l x) := by
  obtain ⟨base, hb, hs⟩ := h
  refine ⟨_, inv_addRow hY l R base hb hl, ?_⟩
  rw [lin_eq_sum x l hl, ← hs, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem li_addObj {n : ℕ} {l : List (ℕ × ℚ)} (hl : ∀ p ∈ l, p.1 < n) {R : Array Interval64}
    {x : ℕ → ℝ} {φ : ℝ} (h : LI n R x φ) : LI n (addObj R l) x (φ + lin l x) := by
  obtain ⟨base, hb, hs⟩ := h
  refine ⟨_, inv_addObj l R base hb hl, ?_⟩
  rw [lin_eq_sum x l hl, ← hs, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem li_subRows {D : RatLP} {y : FloatArray} (hrow : ∀ i, ∀ p ∈ D.row i, p.1 < D.n)
    {x : ℕ → ℝ} : ∀ (L : List ℕ) (R : Array Interval64) (φ : ℝ), Fin' y L → LI D.n R x φ →
    LI D.n (subRows D y R L) x (φ - (L.map fun i => yr y i * lin (D.row i) x).sum)
  | [], R, φ, _, h => by simpa [subRows] using h
  | i :: L, R, φ, hy, ⟨base, hb, hs⟩ => by
    obtain ⟨q, hq⟩ := hy i List.mem_cons_self
    have h1 : LI D.n (subRow (pt (fget y i)) R (D.row i)) x (φ - yr y i * lin (D.row i) x) := by
      refine ⟨_, inv_subRow (mem_pt hq) (D.row i) R base hb (hrow i), ?_⟩
      rw [lin_eq_sum x _ (hrow i), ← hs, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [yr]; ring
    have := li_subRows hrow L _ _ (fun k hk => hy k (List.mem_cons_of_mem _ hk)) h1
    have he : φ - yr y i * lin (D.row i) x - (L.map fun i => yr y i * lin (D.row i) x).sum =
        φ - ((i :: L).map fun i => yr y i * lin (D.row i) x).sum := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [he] at this
    simpa [subRows] using this

/-! ## Interval sums -/

theorem mem_foldl {α : Type*} (f : Interval64 → α → Interval64) (val : α → ℝ) :
    ∀ (L : List α), (∀ a ∈ L, ∀ T t, t ∈ T.toSet → t + val a ∈ (f T a).toSet) →
    ∀ T t, t ∈ T.toSet → t + (L.map val).sum ∈ (L.foldl f T).toSet
  | [], _, T, t, h => by simpa using h
  | a :: L, hf, T, t, h => by
    have h1 := hf a List.mem_cons_self T t h
    have := mem_foldl f val L (fun b hb => hf b (List.mem_cons_of_mem _ hb)) _ _ h1
    simpa [add_assoc] using this

/-! ## Finite floats -/

theorem fin_of_finF {f : Float} (h : finF f = true) : ∃ q, bitsToRat? f.toBits = some q := by
  unfold finF at h
  exact Option.isSome_iff_exists.1 h

theorem toReal_ratF {f : Float} (h : finF f = true) : Float.toReal f = (ratF f : ℝ) := by
  obtain ⟨q, hq⟩ := fin_of_finF h
  rw [toReal_of_bitsToRat? hq]; simp [ratF, hq]

theorem mem_pt' {f : Float} (h : finF f = true) : Float.toReal f ∈ (pt f).toSet := by
  obtain ⟨q, hq⟩ := fin_of_finF h
  exact mem_pt hq


/-! ## The residual folds -/

/-- Real values of the certificate floats. -/
noncomputable def tr (C : QCert) (k : ℕ) : ℝ := Float.toReal (fget C.t k)
noncomputable def ur (C : QCert) (k i : ℕ) : ℝ := Float.toReal (fget (C.uk k) i)
noncomputable def zr (C : QCert) (j : ℕ) : ℝ := Float.toReal (fget C.z j)

theorem soc_lt {P : RatQP} (h : socIdx P = true) {k : ℕ} (hk : k < P.socs.size) :
    (∀ p ∈ (P.soc k).lin, p.1 < P.n) ∧ ∀ i, ∀ p ∈ (P.soc k).row i, p.1 < P.n := by
  unfold socIdx at h
  rw [Array.all_eq_true] at h
  have h1 := h k hk
  simp only [Bool.and_eq_true, List.all_eq_true, Array.all_eq_true, decide_eq_true_eq] at h1
  have hs : P.soc k = P.socs[k] := by
    simp [RatQP.soc, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk]
  rw [hs]
  refine ⟨fun p hp => h1.1 p hp, fun i p hp => ?_⟩
  unfold SOC.row at hp
  rw [Array.getD_eq_getD_getElem?] at hp
  by_cases hi : i < P.socs[k].rows.size
  · rw [Array.getElem?_eq_getElem hi, Option.getD_some] at hp
    exact h1.2 i hi p hp
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at hp
    simp at hp

theorem li_rowsFold {n : ℕ} {u : FloatArray} {rows : ℕ → List (ℕ × ℚ)} {x : ℕ → ℝ} :
    ∀ (L : List ℕ) (R : Array Interval64) (φ : ℝ), (∀ i ∈ L, finF (fget u i) = true) →
    (∀ i ∈ L, ∀ p ∈ rows i, p.1 < n) → LI n R x φ →
    LI n (L.foldl (fun R i => addRow (pt (fget u i)) R (rows i)) R) x
      (φ + (L.map fun i => Float.toReal (fget u i) * lin (rows i) x).sum)
  | [], R, φ, _, _, h => by simpa using h
  | i :: L, R, φ, hu, hr, h => by
    have h1 := li_addRow (mem_pt' (hu i List.mem_cons_self)) (hr i List.mem_cons_self) h
    have := li_rowsFold L _ _ (fun k hk => hu k (List.mem_cons_of_mem _ hk))
      (fun k hk => hr k (List.mem_cons_of_mem _ hk)) h1
    simpa [add_assoc] using this

/-- The linear part contributed by cone `k`. -/
noncomputable def coneLin (P : RatQP) (C : QCert) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  tr C k * lin (P.soc k).lin x +
    ((List.range (P.soc k).m).map fun i => ur C k i * lin ((P.soc k).row i) x).sum

theorem coneOk1_iff {P : RatQP} {C : QCert} {k : ℕ} (h : coneOk1 P C k = true) :
    finF (fget C.t k) = true ∧ (∀ i < (P.soc k).m, finF (fget (C.uk k) i) = true) ∧
    0 ≤ ratF (fget C.t k) ∧
    ((List.range (P.soc k).m).map fun i => ratF (fget (C.uk k) i) * ratF (fget (C.uk k) i)).sum ≤
      ratF (fget C.t k) * ratF (fget C.t k) := by
  simp only [coneOk1, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem li_coneRow {P : RatQP} {C : QCert} {k : ℕ} (hk : k < P.socs.size) (hs : socIdx P = true)
    (hc : coneOk1 P C k = true) {R : Array Interval64} {x : ℕ → ℝ} {φ : ℝ} (h : LI P.n R x φ) :
    LI P.n (coneRow P C R k) x (φ + coneLin P C x k) := by
  obtain ⟨ht, hu, -, -⟩ := coneOk1_iff hc
  obtain ⟨hl, hr⟩ := soc_lt hs hk
  have h1 := li_addRow (mem_pt' ht) hl h
  have := li_rowsFold (u := C.uk k) (rows := (P.soc k).row) (List.range (P.soc k).m) _ _
    (fun i hi => hu i (List.mem_range.1 hi)) (fun i _ => hr i) h1
  unfold coneRow coneLin
  simpa [add_assoc, tr, ur] using this

theorem li_cones {P : RatQP} {C : QCert} (hs : socIdx P = true) {x : ℕ → ℝ} :
    ∀ (K : List ℕ) (R : Array Interval64) (φ : ℝ), (∀ k ∈ K, k < P.socs.size) →
    (∀ k ∈ K, coneOk1 P C k = true) → LI P.n R x φ →
    LI P.n (K.foldl (coneRow P C) R) x (φ + (K.map (coneLin P C x)).sum)
  | [], R, φ, _, _, h => by simpa using h
  | k :: K, R, φ, hK, hc, h => by
    have h1 := li_coneRow (hK k List.mem_cons_self) hs (hc k List.mem_cons_self) h
    have := li_cones hs K _ _ (fun k hk => hK k (List.mem_cons_of_mem _ hk))
      (fun k hk => hc k (List.mem_cons_of_mem _ hk)) h1
    simpa [add_assoc] using this

/-- The cross terms `Σ v (z_j x_i + z_i x_j)`. -/
noncomputable def cross (C : QCert) (l : List (ℕ × ℕ × ℚ)) (x : ℕ → ℝ) : ℝ :=
  (l.map fun e => (e.2.2 : ℝ) * (zr C e.2.1 * x e.1 + zr C e.1 * x e.2.1)).sum

theorem li_quad {C : QCert} {n : ℕ} (hz : ∀ j < n, finF (fget C.z j) = true) {x : ℕ → ℝ} :
    ∀ (l : List (ℕ × ℕ × ℚ)) (R : Array Interval64) (φ : ℝ), (∀ e ∈ l, e.1 < n ∧ e.2.1 < n) →
    LI n R x φ → LI n (l.foldl (quadRow C.z) R) x (φ + cross C l x)
  | [], R, φ, _, h => by simpa [cross] using h
  | e :: l, R, φ, hl, h => by
    obtain ⟨hi, hj⟩ := hl e List.mem_cons_self
    have h1 := li_addRow (mem_pt' (hz _ hj)) (l := [(e.1, e.2.2)])
      (by simp [hi]) h
    have h2 := li_addRow (mem_pt' (hz _ hi)) (l := [(e.2.1, e.2.2)]) (by simp [hj]) h1
    have := li_quad hz l _ _ (fun f hf => hl f (List.mem_cons_of_mem _ hf)) h2
    have he : φ + Float.toReal (fget C.z e.2.1) * lin [(e.1, e.2.2)] x +
        Float.toReal (fget C.z e.1) * lin [(e.2.1, e.2.2)] x + cross C l x =
        φ + cross C (e :: l) x := by
      simp only [cross, List.map_cons, List.sum_cons, lin_cons, lin_nil, zr]; ring
    rw [he] at this
    simpa [quadRow] using this


/-! ## The quadratic form on its support -/

/-- Entry `(a, b)` of `(Q + Qᵀ)/2` on the support `S` (positions in `S`). -/
def qs (S : List ℕ) (l : List (ℕ × ℕ × ℚ)) (a b : ℕ) : ℚ :=
  (l.map fun e => (if S.idxOf e.1 = a ∧ S.idxOf e.2.1 = b then e.2.2 / 2 else 0) +
    (if S.idxOf e.2.1 = a ∧ S.idxOf e.1 = b then e.2.2 / 2 else 0)).sum

theorem qs_symm (S : List ℕ) (l : List (ℕ × ℕ × ℚ)) (a b : ℕ) : qs S l a b = qs S l b a := by
  unfold qs; congr 1; apply List.map_congr_left; intro e _
  rw [add_comm]
  congr 1 <;> exact if_congr and_comm rfl rfl

theorem idx_eq_iff {m a b c d : ℕ} (hb : b < m) (hd : d < m) :
    a * m + b = c * m + d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 := congrArg (· / m) h
    have h2 := congrArg (· % m) h
    simp only [RealFP.Mat.idx_div hb, RealFP.Mat.idx_div hd] at h1
    simp only [RealFP.Mat.idx_mod hb, RealFP.Mat.idx_mod hd] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem getD_modify_rat {A : Array ℚ} {i j : ℕ} {f : ℚ → ℚ} (hj : j < A.size) :
    (A.modify i f).getD j 0 = if i = j then f (A.getD j 0) else A.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hj]
  split <;> rfl

theorem dense_spec (S : List ℕ) :
    ∀ (l : List (ℕ × ℕ × ℚ)) (A : Array ℚ) (base : ℕ → ℕ → ℚ),
    A.size = S.length * S.length →
    (∀ a < S.length, ∀ b < S.length, A.getD (a * S.length + b) 0 = base a b) →
    (∀ e ∈ l, e.1 ∈ S ∧ e.2.1 ∈ S) →
    ∀ a < S.length, ∀ b < S.length,
      (l.foldl (denseStep S) A).getD (a * S.length + b) 0 = base a b + qs S l a b
  | [], A, base, _, hA, _, a, ha, b, hb => by simp [hA a ha b hb, qs]
  | e :: l, A, base, hs, hA, hl, a, ha, b, hb => by
    obtain ⟨h1, h2⟩ := hl e List.mem_cons_self
    have hi := List.idxOf_lt_length_of_mem h1
    have hj := List.idxOf_lt_length_of_mem h2
    have hsz : (denseStep S A e).size = S.length * S.length := by simp [denseStep, hs]
    have hstep : ∀ a < S.length, ∀ b < S.length, (denseStep S A e).getD (a * S.length + b) 0 =
        base a b + ((if S.idxOf e.1 = a ∧ S.idxOf e.2.1 = b then e.2.2 / 2 else 0) +
          (if S.idxOf e.2.1 = a ∧ S.idxOf e.1 = b then e.2.2 / 2 else 0)) := by
      intro a ha b hb
      have hk : a * S.length + b < S.length * S.length := RealFP.Mat.idx_lt ha hb
      unfold denseStep
      dsimp only
      rw [getD_modify_rat (by simp [hs]; exact hk), getD_modify_rat (by rw [hs]; exact hk),
        hA a ha b hb]
      simp only [idx_eq_iff hj hb, idx_eq_iff hi hb]
      split_ifs <;> ring
    have := dense_spec S l _ _ hsz hstep (fun f hf => hl f (List.mem_cons_of_mem _ hf)) a ha b hb
    rw [List.foldl_cons, this]
    simp only [qs, List.map_cons, List.sum_cons]; ring

theorem qDense_spec {P : RatQP} {S : List ℕ} (hl : ∀ e ∈ P.quad, e.1 ∈ S ∧ e.2.1 ∈ S)
    {a b : ℕ} (ha : a < S.length) (hb : b < S.length) :
    (qDense P S).getD (a * S.length + b) 0 = qs S P.quad a b := by
  have := dense_spec S P.quad (Array.replicate (S.length * S.length) 0) (fun _ _ => 0)
    (by simp) (fun a ha b hb => by
      simp [Array.getD_eq_getD_getElem?, RealFP.Mat.idx_lt ha hb])
    hl a ha b hb
  simpa [qDense] using this

/-- One entry's part of the double sum. -/
theorem double_sum_single {m i j : ℕ} (hi : i < m) (hj : j < m) (f : ℕ → ℝ) (c : ℝ) :
    ∑ a ∈ range m, f a * ∑ b ∈ range m, ((if i = a ∧ j = b then c else 0) * f b) =
      f i * c * f j := by
  have : ∀ a, (∑ b ∈ range m, ((if i = a ∧ j = b then c else 0) * f b)) =
      if i = a then c * f j else 0 := by
    intro a
    by_cases ha : i = a
    · simp only [ha, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb])
        (fun h => absurd (mem_range.2 hj) h)]
      simp
    · simp [ha]
  simp only [this, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq (range m) i]
  simp only [mem_range.2 hi, ↓reduceIte]
  ring

/-- `Σ_a Σ_b w'_a qs_ab w'_b = q(w)` with `w'_a = w (S a)`. -/
theorem quad_identity {S : List ℕ} (w : ℕ → ℝ) :
    ∀ l : List (ℕ × ℕ × ℚ), (∀ e ∈ l, e.1 ∈ S ∧ e.2.1 ∈ S) →
    ∑ a ∈ range S.length, w (S.getD a 0) *
      ∑ b ∈ range S.length, (qs S l a b : ℝ) * w (S.getD b 0) = qv l w
  | [], _ => by simp [qs, qv]
  | e :: l, hl => by
    obtain ⟨h1, h2⟩ := hl e List.mem_cons_self
    have ih := quad_identity w l (fun f hf => hl f (List.mem_cons_of_mem _ hf))
    have hi := List.idxOf_lt_length_of_mem h1
    have hj := List.idxOf_lt_length_of_mem h2
    have g1 : S.getD (S.idxOf e.1) 0 = e.1 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_idxOf hi
    have g2 : S.getD (S.idxOf e.2.1) 0 = e.2.1 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_idxOf hj
    have hsplit : ∀ a b, (qs S (e :: l) a b : ℝ) =
        (if S.idxOf e.1 = a ∧ S.idxOf e.2.1 = b then (e.2.2 / 2 : ℝ) else 0) +
        (if S.idxOf e.2.1 = a ∧ S.idxOf e.1 = b then (e.2.2 / 2 : ℝ) else 0) + (qs S l a b : ℝ) := by
      intro a b
      simp only [qs, List.map_cons, List.sum_cons, Rat.cast_add]
      congr 1; congr 1 <;> split_ifs <;> simp
    simp only [hsplit, add_mul, sum_add_distrib, mul_add]
    rw [double_sum_single hi hj, double_sum_single hj hi, ih, g1, g2]
    simp only [qv, List.map_cons, List.sum_cons]; ring

/-- `Σ_a w(S a)² = Σ_{j<n, j ∈ S} w_j²` for a duplicate-free `S ⊆ [0, n)`. -/
theorem norm_identity {S : List ℕ} {n : ℕ} (hS : ∀ j ∈ S, j < n) (hd : S.Nodup) (f : ℕ → ℝ) :
    ∑ a ∈ range S.length, f (S.getD a 0) = ∑ j ∈ range n, if j ∈ S then f j else 0 := by
  rw [← Finset.sum_filter]
  have hf : (range n).filter (· ∈ S) = S.toFinset := by
    ext j; simp only [mem_filter, mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hS j h, h⟩⟩
  rw [hf, List.sum_toFinset f hd]
  clear hS hd hf
  induction S with
  | nil => simp
  | cons x S ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

theorem supOk_iff {P : RatQP} {C : QCert} (h : supOk P C = true) :
    (∀ j ∈ C.sup.toList, j < P.n) ∧ C.sup.toList.Nodup ∧
      ∀ e ∈ P.quad, e.1 ∈ C.sup.toList ∧ e.2.1 ∈ C.sup.toList := by
  simp only [supOk, Bool.and_eq_true, Array.all_eq_true, List.all_eq_true, decide_eq_true_eq,
    QCert.inS] at h
  refine ⟨fun j hj => ?_, h.1.2, fun e he => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    exact h.1.1 i (by simpa using hi)
  · have := h.2 e he
    exact ⟨Array.mem_toList_iff.2 (Array.contains_iff_mem.1 this.1),
      Array.mem_toList_iff.2 (Array.contains_iff_mem.1 this.2)⟩

theorem inS_iff {C : QCert} {j : ℕ} : C.inS j = true ↔ j ∈ C.sup.toList := by
  simp [QCert.inS]

/-- **Curvature**: `s Σ_{j ∈ sup} w_j² ≤ q(w)`. -/
theorem quad_ge {P : RatQP} {C : QCert} (hsup : supOk P C = true) (hpsd : psdOk P C = true)
    (hs : finF C.s = true) (w : ℕ → ℝ) :
    (ratF C.s : ℝ) * ∑ j ∈ range P.n, (if C.inS j = true then w j ^ 2 else 0) ≤ qv P.quad w := by
  obtain ⟨hS, hd, hl⟩ := supOk_iff hsup
  have hnn : 0 ≤ ∑ j ∈ range P.n, (if C.inS j = true then w j ^ 2 else 0) :=
    sum_nonneg fun j _ => by split_ifs <;> positivity
  unfold psdOk at hpsd
  rcases Bool.or_eq_true_iff.1 hpsd with h | hlam
  · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    rw [h.1]
    simp only [qv, List.map_nil, List.sum_nil]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.2) hnn
  · set S := C.sup.toList with hSdef
    let M := qMat P C
    have hMn : M.n = S.length := rfl
    let A : Matrix (Fin M.n) (Fin M.n) ℝ := fun a b => (qs S P.quad a b : ℝ)
    have hsym : A.transpose = A := by
      ext a b; show (qs S P.quad b a : ℝ) = qs S P.quad a b; rw [qs_symm]
    have hmem : M.Mem A := by
      intro a b
      have ha : (a : ℕ) < S.length := a.2
      have hb : (b : ℕ) < S.length := b.2
      show (qs S P.quad a b : ℝ) ∈ (IMat.ofFn S.length _).get a b
      rw [RealFP.Mat.get_ofFn ha hb, qDense_spec hl ha hb]
      exact mem_civ _
    have hPD := RealFP.Mat.posDef_sub_of_lamMinGt hlam hsym hmem
    let v : Fin M.n → ℝ := fun a => w (S.getD a 0)
    have h0 := hPD.posSemidef.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h0
    have e1 : dotProduct v (A.mulVec v) = qv P.quad w := by
      rw [← quad_identity w P.quad hl]
      simp only [dotProduct, Matrix.mulVec, A, v]
      rw [← Fin.sum_univ_eq_sum_range (fun a => w (S.getD a 0) *
        ∑ b ∈ range S.length, (qs S P.quad a b : ℝ) * w (S.getD b 0)) S.length]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun b => (qs S P.quad a b : ℝ) * w (S.getD b 0)) S.length]
      rfl
    have e2 : dotProduct v v = ∑ j ∈ range P.n, (if C.inS j = true then w j ^ 2 else 0) := by
      have := norm_identity hS hd (fun j => w j ^ 2)
      simp only [inS_iff, ← hSdef]
      rw [← this]
      simp only [dotProduct, v]
      rw [← Fin.sum_univ_eq_sum_range (fun a => w (S.getD a 0) ^ 2) S.length]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e1, e2, toReal_ratF hs] at h0
    exact h0


/-! ## The per-variable terms -/

theorem gTerm_le {P : RatQP} {C : QCert} {R : Array Interval64} {j : ℕ} {r : ℝ} {x : ℕ → ℝ}
    (hj : j < P.n) (hr : r ∈ (R.getD j zI).toSet) (hc : colQ P C R j = true)
    (hb : P.lp.inBox x) (hz : finF (fget C.z j) = true) :
    ∃ g ∈ (gTerm P C R j).toSet,
      r * x j - (ratF C.s : ℝ) * (if C.inS j = true then (x j + zr C j) ^ 2 else 0) ≤ g := by
  unfold colQ at hc
  unfold gTerm
  by_cases hq : C.sq j = true
  · simp only [hq, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
    obtain ⟨hin, hpos⟩ := hc
    refine ⟨_, mem_toSet_mul hr (sub_mem_toSet (mem_toSet_mul hr (mem_civ (1 / (4 * ratF C.s))))
      (mem_pt' hz)), ?_⟩
    simp only [hin, ↓reduceIte]
    have hs0 : (0 : ℝ) < (ratF C.s : ℝ) := by exact_mod_cast hpos
    set sR : ℝ := (ratF C.s : ℝ)
    have e : ((1 / (4 * ratF C.s) : ℚ) : ℝ) = 1 / (4 * sR) := by push_cast; rfl
    rw [e]
    have key : r * (x j + zr C j) - sR * (x j + zr C j) ^ 2 ≤ r ^ 2 / (4 * sR) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r - 2 * sR * (x j + zr C j))]
    have e2 : r * (r * (1 / (4 * sR)) - Float.toReal (fget C.z j)) = r ^ 2 / (4 * sR) - r * zr C j := by
      simp only [zr]; field_simp
    rw [e2]; linarith
  · simp only [hq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hc ⊢
    obtain ⟨hcol, hc2⟩ := hc
    have ht := term_le hb hj hr hcol
    have hzm := mem_zIv hb hj
    by_cases hneg : C.inS j = true ∧ ratF C.s < 0
    · have hbd : P.lp.hasLo j = true ∧ P.lp.hasHi j = true := by
        rcases hc2 with (h | h) | h
        · rw [hneg.1] at h; exact absurd h (by decide)
        · exact absurd hneg.2 (not_lt.2 h)
        · exact h
      have hbx := hb
      unfold RatLP.inBox at hbx
      have hx := mem_boxIv (D := P.lp) ((hbx j hj).1 hbd.1) ((hbx j hj).2 hbd.2)
      have hw := add_mem_toSet hx (mem_pt' hz)
      simp only [show (C.inS j = true ∧ ratF C.s < 0) = True from eq_true hneg, ↓reduceIte]
      simp only [hneg.1, ↓reduceIte]
      refine ⟨_, add_mem_toSet (mem_toSet_mul hr hzm)
        (mem_toSet_mul (mem_civ (-ratF C.s)) (mem_toSet_mul hw hw)), ?_⟩
      have e : ((-ratF C.s : ℚ) : ℝ) = -(ratF C.s : ℝ) := by push_cast; ring
      have e2 : zr C j = Float.toReal (fget C.z j) := rfl
      rw [e, e2]
      have e3 : (x j + Float.toReal (fget C.z j)) ^ 2 =
          (x j + Float.toReal (fget C.z j)) * (x j + Float.toReal (fget C.z j)) := sq _
      rw [e3]
      linarith
    · simp only [show (C.inS j = true ∧ ratF C.s < 0) = False from eq_false hneg, ↓reduceIte]
      refine ⟨_, add_mem_toSet (mem_toSet_mul hr hzm) zero_mem_zI, ?_⟩
      have : 0 ≤ (ratF C.s : ℝ) * (if C.inS j = true then (x j + zr C j) ^ 2 else 0) := by
        by_cases h : C.inS j = true
        · have : 0 ≤ ratF C.s := not_lt.1 fun h' => hneg ⟨h, h'⟩
          simp only [h, ↓reduceIte]; exact mul_nonneg (by exact_mod_cast this) (sq_nonneg _)
        · simp [h]
      linarith

/-! ## Cones -/

theorem cone_nonneg {P : RatQP} {C : QCert} {k : ℕ} (hc : coneOk1 P C k = true) {x : ℕ → ℝ}
    (hsat : (P.soc k).sat x) :
    0 ≤ tr C k * (P.soc k).rho x +
      ∑ i ∈ range (P.soc k).m, ur C k i * (P.soc k).w x i := by
  obtain ⟨ht, hu, ht0, hsum⟩ := coneOk1_iff hc
  obtain ⟨hρ, hw⟩ := hsat
  set S := P.soc k
  have htr : tr C k = (ratF (fget C.t k) : ℝ) := toReal_ratF ht
  have hur : ∀ i ∈ range S.m, ur C k i = (ratF (fget (C.uk k) i) : ℝ) :=
    fun i hi => toReal_ratF (hu i (mem_range.1 hi))
  have hu2 : ∑ i ∈ range S.m, ur C k i ^ 2 ≤ tr C k ^ 2 := by
    rw [sum_congr rfl fun i hi => by rw [hur i hi], htr]
    have : ((((List.range S.m).map fun i => ratF (fget (C.uk k) i) * ratF (fget (C.uk k) i)).sum : ℚ) : ℝ)
        ≤ ((ratF (fget C.t k) * ratF (fget C.t k) : ℚ) : ℝ) := by exact_mod_cast hsum
    rw [list_sum_range] at this
    push_cast at this
    simpa [sq] using this
  have ht0' : 0 ≤ tr C k := by rw [htr]; exact_mod_cast ht0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range S.m) (ur C k) (S.w x)
  have h2 : (∑ i ∈ range S.m, ur C k i * S.w x i) ^ 2 ≤ (tr C k * S.rho x) ^ 2 := by
    refine hcs.trans ?_
    rw [mul_pow]
    exact mul_le_mul hu2 hw (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
  have := (abs_le_of_sq_le_sq' h2 (mul_nonneg ht0' hρ)).1
  linarith

/-- The constant contributed by cone `k`. -/
noncomputable def coneConst (P : RatQP) (C : QCert) (k : ℕ) : ℝ :=
  tr C k * ((P.soc k).d : ℝ) +
    ((List.range (P.soc k).m).map fun i => ur C k i * ((P.soc k).b i : ℝ)).sum

theorem mem_coneK {P : RatQP} {C : QCert} {k : ℕ} (hc : coneOk1 P C k = true) {T : Interval64}
    {t : ℝ} (h : t ∈ T.toSet) : t + coneConst P C k ∈ (coneK P C T k).toSet := by
  obtain ⟨ht, hu, -, -⟩ := coneOk1_iff hc
  have h1 := add_mem_toSet h (mem_toSet_mul (mem_pt' ht) (mem_civ (P.soc k).d))
  have := mem_foldl (fun T i => T + pt (fget (C.uk k) i) * civ ((P.soc k).b i))
    (fun i => ur C k i * ((P.soc k).b i : ℝ)) (List.range (P.soc k).m)
    (fun i hi T t ht' => add_mem_toSet ht' (mem_toSet_mul (mem_pt' (hu i (List.mem_range.1 hi)))
      (mem_civ _))) _ _ h1
  unfold coneK coneConst
  simpa [add_assoc, tr] using this

/-! ## Weak duality -/

theorem qv_add (l : List (ℕ × ℕ × ℚ)) (C : QCert) (x : ℕ → ℝ) :
    qv l (fun j => x j + zr C j) = qv l x + cross C l x + qv l (zr C) := by
  induction l with
  | nil => simp [qv, cross]
  | cons e l ih =>
    simp only [qv, cross, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem rows_le {D : RatLP} {y : FloatArray} (hy : yOk D y = true) {x : ℕ → ℝ}
    (hf : D.feasible x) :
    ((List.range D.m).map fun i => yr y i * lin (D.row i) x).sum ≤
      ((List.range D.m).map fun i => yr y i * (D.b i : ℝ)).sum := by
  rw [list_sum_range, list_sum_range]
  unfold RatLP.feasible at hf
  simp only [yOk, List.all_eq_true, List.mem_range] at hy
  refine sum_le_sum fun i hi' => ?_
  have hyi := hy i (mem_range.1 hi')
  have hfi := hf i (mem_range.1 hi')
  unfold yOk1 at hyi
  split at hyi
  · rename_i q hq
    unfold yr; rw [toReal_of_bitsToRat? hq]
    by_cases he : D.eq i = true
    · simp only [he, ↓reduceIte] at hfi; exact le_of_eq (by rw [hfi])
    · simp only [he, ↓reduceIte, Bool.false_eq_true] at hfi
      have : (0 : ℚ) ≤ q := by simpa [he] using hyi
      exact mul_le_mul_of_nonneg_left hfi (Rat.cast_nonneg.2 this)
  · exact absurd hyi (by simp)

theorem fin_of_yOk {D : RatLP} {y : FloatArray} (hy : yOk D y = true) : Fin' y (List.range D.m) := by
  simp only [yOk, List.all_eq_true] at hy
  intro i hi'
  have := hy i hi'
  unfold yOk1 at this
  split at this
  · exact ⟨_, by assumption⟩
  · exact absurd this (by simp)

theorem preOk_iff {P : RatQP} {C : QCert} (h : preOk P C = true) :
    idxOk P.lp = true ∧ quadIdx P = true ∧ socIdx P = true ∧ yOk P.lp C.y = true ∧
    (∀ j < P.n, finF (fget C.z j) = true) ∧ conesOk P C = true ∧ finF C.s = true ∧
    supOk P C = true ∧ psdOk P C = true ∧ ∀ j < P.n, colQ P C (qresid P C) j = true := by
  simp only [preOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Lower bound**: `checkQP P C v` gives `v ≤ f(x)` for every feasible `x` in the box. -/
theorem ge_of_checkQP {P : RatQP} {C : QCert} {v : ℚ} (h : checkQP P C v = true)
    {x : ℕ → ℝ} (hb : P.lp.inBox x) (hf : P.feasible x) : (v : ℝ) ≤ P.objVal x := by
  unfold checkQP at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hidx, hquad, hsoc, hy, hz, hcones, hs, hsup, hpsd, hcol⟩ := preOk_iff h.1
  unfold RatQP.feasible at hf
  obtain ⟨hfl, hfc⟩ := hf
  have hrow := rows_lt hidx
  have hobj := obj_lt hidx
  have hfin := fin_of_yOk hy
  have hcone : ∀ k ∈ List.range P.socs.size, coneOk1 P C k = true := by
    unfold conesOk at hcones; rw [List.all_eq_true] at hcones; exact hcones
  have hql : ∀ e ∈ P.quad, e.1 < P.n ∧ e.2.1 < P.n := by
    unfold quadIdx at hquad
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hquad
    exact hquad
  -- the residual
  have L0 : LI P.n (Array.replicate P.n zI) x 0 := ⟨_, inv_replicate P.n, by simp⟩
  have hobj' : ∀ p ∈ P.lp.negObj.obj, p.1 < P.lp.negObj.n := by
    intro p hp
    simp only [RatLP.negObj, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hobj q hq
  have L1 := li_addObj (n := P.lp.negObj.n) hobj' L0
  have L2 := li_subRows (D := P.lp.negObj) (y := C.y) hrow (List.range P.lp.m) _ _ hfin L1
  have L3 := li_cones (C := C) hsoc (List.range P.socs.size) _ _
    (fun k hk => List.mem_range.1 hk) hcone L2
  have L4 := li_quad (C := C) hz P.quad _ _ hql L3
  obtain ⟨r, hR, hsumR⟩ := L4
  have hRq : qresid P C = P.quad.foldl (quadRow C.z)
      ((List.range P.socs.size).foldl (coneRow P C)
        (subRows P.lp.negObj C.y (addObj (Array.replicate P.n zI) P.lp.negObj.obj)
          (List.range P.lp.m))) := rfl
  rw [← hRq] at hR
  -- the per-variable terms
  have hg : ∀ j, ∃ g : ℝ, j < P.n → g ∈ (gTerm P C (qresid P C) j).toSet ∧
      r j * x j - (ratF C.s : ℝ) * (if C.inS j = true then (x j + zr C j) ^ 2 else 0) ≤ g := by
    intro j
    by_cases hj : j < P.n
    · obtain ⟨g, hgm, hgl⟩ := gTerm_le hj (hR.2 j hj) (hcol j hj) hb (hz j hj)
      exact ⟨g, fun _ => ⟨hgm, hgl⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose g hg using hg
  -- the interval sum
  have T1 := mem_sumYB (D := P.lp) (y := C.y) (List.range P.lp.m) zI 0 hfin zero_mem_zI
  have T2 := mem_foldl (coneK P C) (coneConst P C) (List.range P.socs.size)
    (fun k hk T t ht => mem_coneK (hcone k hk) ht) _ _ T1
  have T3 := mem_foldl (quadK C.z) (fun e => (e.2.2 : ℝ) * (zr C e.1 * zr C e.2.1)) P.quad
    (fun e he T t ht => add_mem_toSet ht (mem_toSet_mul (mem_civ _)
      (mem_toSet_mul (mem_pt' (hz _ (hql e he).1)) (mem_pt' (hz _ (hql e he).2))))) _ _ T2
  have T4 := mem_foldl (fun T j => T + gTerm P C (qresid P C) j) g (List.range P.n)
    (fun j hj T t ht => add_mem_toSet ht (hg j (List.mem_range.1 hj)).1) _ _ T3
  have hτ := le_of_mem_hiLe (X := boundQP P C) T4 h.2
  -- the inequalities
  have hG : ∑ j ∈ range P.n, (r j * x j - (ratF C.s : ℝ) *
      (if C.inS j = true then (x j + zr C j) ^ 2 else 0)) ≤ ∑ j ∈ range P.n, g j :=
    sum_le_sum fun j hj => (hg j (mem_range.1 hj)).2
  rw [sum_sub_distrib, ← mul_sum] at hG
  have hQ := quad_ge hsup hpsd hs (fun j => x j + zr C j)
  rw [qv_add] at hQ
  have hrl := rows_le hy hfl
  have hcn : 0 ≤ ((List.range P.socs.size).map (coneLin P C x)).sum +
      ((List.range P.socs.size).map (coneConst P C)).sum := by
    rw [list_sum_range, list_sum_range, ← sum_add_distrib]
    refine sum_nonneg fun k hk => ?_
    have := cone_nonneg (hcone k (List.mem_range.2 (mem_range.1 hk))) (hfc k (mem_range.1 hk))
    unfold coneLin coneConst
    rw [list_sum_range, list_sum_range]
    unfold SOC.rho SOC.w at this
    simp only [mul_add, sum_add_distrib] at this
    linarith
  have hqz : (P.quad.map fun e => (e.2.2 : ℝ) * (zr C e.1 * zr C e.2.1)).sum = qv P.quad (zr C) := by
    unfold qv; congr 1; apply List.map_congr_left; intro e _; ring
  have hneg : lin P.lp.negObj.obj x = - lin P.lp.obj x := lin_neg x _
  rw [list_sum_range g P.n] at hτ
  simp only [zero_add, hqz] at hτ
  have hro : P.lp.negObj.row = P.lp.row := rfl
  rw [hro] at hsumR
  have hm : P.lp.negObj.m = P.lp.m := rfl
  unfold RatQP.objVal
  push_cast at hτ
  rw [hneg] at hsumR
  linarith


/-- **Infeasibility**: `checkInfQP P C v` shows that no point of the box is feasible. -/
theorem infeasible_of_checkInfQP {P : RatQP} {C : QCert} {v : ℚ} (h : checkInfQP P C v = true)
    {x : ℕ → ℝ} (hb : P.lp.inBox x) : ¬ P.feasible x := by
  intro hf
  unfold checkInfQP at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hf' : P.zeroObj.feasible x := by
    unfold RatQP.feasible at hf ⊢
    refine ⟨?_, hf.2⟩
    have := hf.1
    unfold RatLP.feasible at this ⊢
    exact this
  have hb' : P.zeroObj.lp.inBox x := by
    unfold RatLP.inBox at hb ⊢; exact hb
  have := ge_of_checkQP h.2 hb' hf'
  have h0 : P.zeroObj.objVal x = 0 := by
    unfold RatQP.objVal; simp [RatQP.zeroObj, RatLP.zeroObj, lin, qv]
  rw [h0] at this
  have : (0 : ℝ) < v := by exact_mod_cast h.1
  linarith

theorem not_exists_of_checkInfQP {P : RatQP} {C : QCert} {v : ℚ} (h : checkInfQP P C v = true) :
    ¬ ∃ x, P.lp.inBox x ∧ P.feasible x := fun ⟨_, hb, hf⟩ => infeasible_of_checkInfQP h hb hf

/-! ## Exact points -/

theorem qv_ptR (x : Array ℚ) : ∀ l : List (ℕ × ℕ × ℚ), qv l (ptR x) = (quadQ l x : ℝ)
  | [] => by simp [qv, quadQ]
  | e :: l => by
    have := qv_ptR x l
    simp only [qv, quadQ, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; push_cast; simp [ptR]

theorem objVal_ptR' (P : RatQP) (x : Array ℚ) : P.objVal (ptR x) = (objQ P x : ℝ) := by
  unfold RatQP.objVal objQ; rw [lin_ptR, qv_ptR]; push_cast; ring

theorem sat_of_socQ {S : SOC} {x : Array ℚ} (h : socQ S x = true) : S.sat (ptR x) := by
  unfold socQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold SOC.sat SOC.rho SOC.w
  simp only [lin_ptR]
  refine ⟨by exact_mod_cast h.1, ?_⟩
  have := h.2
  have h2 : ((((List.range S.m).map fun i =>
      (linQ (S.row i) x + S.b i) * (linQ (S.row i) x + S.b i)).sum : ℚ) : ℝ) ≤
      (((linQ S.lin x + S.d) * (linQ S.lin x + S.d) : ℚ) : ℝ) := by exact_mod_cast this
  rw [list_sum_range] at h2
  push_cast at h2
  simpa [sq] using h2

theorem feasible_of_feasQP {P : RatQP} {x : Array ℚ} (h : feasQP P x = true) :
    P.lp.inBox (ptR x) ∧ P.feasible (ptR x) := by
  unfold feasQP at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hb, hc⟩ := h
  simp only [checkFeas, Bool.and_eq_true] at hb
  refine ⟨inBox_of_boxQ hb.1, ?_⟩
  unfold RatQP.feasible
  exact ⟨feasible_of_feasQ hb.2, fun k hk => sat_of_socQ (hc k hk)⟩

/-- **Feasible point**: `checkPointQP P x v` gives a feasible point with `f(x) ≤ v`. -/
theorem exists_of_checkPointQP {P : RatQP} {x : Array ℚ} {v : ℚ} (h : checkPointQP P x v = true) :
    ∃ x, P.lp.inBox x ∧ P.feasible x ∧ P.objVal x ≤ (v : ℝ) := by
  unfold checkPointQP at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, hf⟩ := feasible_of_feasQP h.1
  exact ⟨_, hb, hf, by rw [objVal_ptR']; exact_mod_cast h.2⟩

/-- **Enclosure of the minimum**. -/
theorem minVal_mem {P : RatQP} {a b : ℚ}
    (h1 : ∃ x, P.lp.inBox x ∧ P.feasible x ∧ P.objVal x ≤ (b : ℝ))
    (h2 : ∀ x, P.lp.inBox x → P.feasible x → (a : ℝ) ≤ P.objVal x) :
    P.minVal ∈ Set.Icc (a : ℝ) b := by
  obtain ⟨z, hz, hfz, hbz⟩ := h1
  have hne : (P.objVal '' P.feasSet).Nonempty := ⟨_, z, ⟨hz, hfz⟩, rfl⟩
  have hbdd : BddBelow (P.objVal '' P.feasSet) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨w, ⟨hw, hfw⟩, rfl⟩
    exact h2 w hw hfw
  refine ⟨le_csInf hne ?_, (csInf_le hbdd ⟨z, ⟨hz, hfz⟩, rfl⟩).trans hbz⟩
  rintro _ ⟨w, ⟨hw, hfw⟩, rfl⟩
  exact h2 w hw hfw

theorem minVal_mem_of_check {P : RatQP} {C : QCert} {x : Array ℚ} {a b : ℚ}
    (h1 : checkQP P C a = true) (h2 : checkPointQP P x b = true) :
    P.minVal ∈ Set.Icc (a : ℝ) b :=
  minVal_mem (exists_of_checkPointQP h2) fun _ hb hf => ge_of_checkQP h1 hb hf

end RealFP.QP
