/-
Soundness of block-diagonal SDP certificates (`RatBSDP`, `docs/SDP.md`, "Multi-block SDPs").

A block SDP has matrix variables `X₀, …, X_{B-1}`, each `⪰ 0`; `⟨M, X⟩ = Σₖ ⟨Mₖ, Xₖ⟩`
(`binner`). The certificate is that of one block (`y`, one `λ`, `μ`), and the slack
`Zₖ = Σ yᵢ (Aᵢ)ₖ − Cₖ` is checked block by block: `Zₖ − λ I ≻ 0` for every `k`. Then

  `⟨C, X⟩ = Σₖ ⟨Cₖ, Xₖ⟩ = Σ yᵢ ⟨Aᵢ, X⟩ − Σₖ ⟨Zₖ, Xₖ⟩ ≤ Σ yᵢ bᵢ − λ Σₖ tr Xₖ`

(`bobjVal_le`), and with `λ < 0`, `Σ μᵢ Aᵢ = I` (every block) gives `Σₖ tr Xₖ ≤ Σ μᵢ bᵢ`
(`btrace_le`). The per-block facts come from the single-block checkers: `coreF` (float,
interval Cholesky, `native_decide`) and `coreQ` (exact `LDLᵀ` congruence, `decide +kernel`).

Theorems: `le_of_checkBF`, `lt_of_checkBFLt`, `ge_of_checkBFGe`, `not_exists_of_checkBFInf`
(float) and `le_of_checkBQ`, `lt_of_checkBQLt`, `ge_of_checkBQGe`, `not_exists_of_checkBQInf`
(exact). Standard axioms only.
-/
import RealFPMathlib.SDP.Basic

namespace RealFP.SDP

open Matrix Finset
open RealFP.LP.F
open Interval64 (fget IMat)
open Interval64.Spec Interval64Proofs.Value

/-! ## Single-block lemmas without feasibility -/

/-- `⟨C, X⟩ = Σ wᵢ ⟨Aᵢ, X⟩ − ⟨Z, X⟩` for `Z = Σ wᵢ Aᵢ − C` (any `X`). -/
theorem inner_eq_core {D : RatSDP} (hidx : idxOk D = true) (w : ℕ → ℝ)
    {Z : Matrix (Fin D.n) (Fin D.n) ℝ}
    (hZ : ∀ i j : Fin D.n, Z i j = ((List.range D.m).map fun t =>
      w t * (cf (flat D.n (D.row t)) (i * D.n + j) : ℝ)).sum - cf (flat D.n D.obj) (i * D.n + j))
    (X : Matrix (Fin D.n) (Fin D.n) ℝ) :
    inner D.obj X = ((List.range D.m).map fun t => w t * inner (D.row t) X).sum -
      ∑ i : Fin D.n, ∑ j : Fin D.n, Z i j * X i j := by
  obtain ⟨hrow, hobj⟩ := idx_of hidx
  have hlin : ∀ l : Entries, entOk D.n l = true →
      inner l X = ∑ k ∈ range (D.n * D.n), (cf (flat D.n l) k : ℝ) * vx X k := fun l hl => by
    rw [← lin_flat X hl, lin_eq_sum (vx X) _ (flat_lt hl)]
  have hZX : ∑ i : Fin D.n, ∑ j : Fin D.n, Z i j * X i j =
      ∑ k ∈ range (D.n * D.n), (((List.range D.m).map fun t => w t * (cf (flat D.n (D.row t)) k : ℝ)).sum -
        cf (flat D.n D.obj) k) * vx X k := by
    rw [sum_vec]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hZ, vx_idx X j.2, xe_fin]
  have hrows : ∑ k ∈ range (D.n * D.n), ((List.range D.m).map fun t =>
      w t * (cf (flat D.n (D.row t)) k : ℝ)).sum * vx X k =
      ((List.range D.m).map fun t => w t * inner (D.row t) X).sum := by
    simp only [list_sum_range, hlin _ (hrow _), sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => by ring
  rw [hZX, hlin _ hobj, ← hrows, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => by ring

/-- `s · tr X ≤ ⟨Z, X⟩` when `Z − s I ⪰ 0` and `X ⪰ 0`. -/
theorem frob_shift {n : ℕ} {Z X : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hP : (Z - s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (hX : X.PosSemidef) :
    s * X.trace ≤ ∑ i, ∑ j, Z i j * X i j := by
  have hfr := frob_nonneg hP hX
  have hsI : ∑ i : Fin n, ∑ j : Fin n, (Z - s • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * X i j =
      (∑ i, ∑ j, Z i j * X i j) - s * X.trace := by
    have e : ∀ i j, (Z - s • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * X i j =
        Z i j * X i j - (if i = j then s * X i j else 0) := by
      intro i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    simp only [e, sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace,
      Matrix.diag, Finset.mul_sum]
  rw [hsI] at hfr; linarith

/-- `tr X = Σ μᵢ ⟨Aᵢ, X⟩` when `Σ μᵢ Aᵢ = I` (any `X`). -/
theorem trace_eq_of_muOk {D : RatSDP} (hidx : idxOk D = true) {mu : Array ℚ}
    (h : muOk D mu = true) (X : Matrix (Fin D.n) (Fin D.n) ℝ) :
    X.trace = ((List.range D.m).map fun t => (mu.getD t 0 : ℝ) * inner (D.row t) X).sum := by
  obtain ⟨hrow, -⟩ := idx_of hidx
  simp only [muOk, signOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨-, hid⟩ := h
  have hlin : ∀ t, inner (D.row t) X = ∑ k ∈ range (D.n * D.n), (cf (flat D.n (D.row t)) k : ℝ) * vx X k :=
    fun t => by rw [← lin_flat X (hrow t), lin_eq_sum (vx X) _ (flat_lt (hrow t))]
  have hw : ∀ k, (wsum D (mu.getD · 0) k : ℝ) =
      ((List.range D.m).map fun t => (mu.getD t 0 : ℝ) * cf (flat D.n (D.row t)) k).sum := by
    intro k
    rw [wsum, lsum_cast]
    congr 1; refine List.map_congr_left fun t _ => ?_
    split_ifs with h0 <;> simp [h0, coef_eq_cf]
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

theorem mu_nonneg_of_muOk {D : RatSDP} {mu : Array ℚ} (h : muOk D mu = true) :
    ∀ t < D.m, D.eq t = false → (0 : ℝ) ≤ (mu.getD t 0 : ℝ) := by
  simp only [muOk, signOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  intro t ht he
  rcases h.1 t ht with h' | h'
  · simp [he] at h'
  · exact Rat.cast_nonneg.2 h'

/-- What `coreF` certifies about one block: indices, the trace weights, and the shifted slack. -/
theorem zpsd_of_coreF {D : RatSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {sq : ℚ}
    (h : coreF D y s mu = some sq) : idxOk D = true ∧ (sq < 0 → muOk D mu = true) ∧
    ∃ Z : Matrix (Fin D.n) (Fin D.n) ℝ, (∀ i j : Fin D.n, Z i j = ((List.range D.m).map fun t =>
      yr y t * (cf (flat D.n (D.row t)) (i * D.n + j) : ℝ)).sum - cf (flat D.n D.obj) (i * D.n + j)) ∧
      (Z - (sq : ℝ) • (1 : Matrix (Fin D.n) (Fin D.n) ℝ)).PosSemidef := by
  obtain ⟨hs, hidx, hy, hlam, hmu⟩ := core_of h
  refine ⟨hidx, hmu, ?_⟩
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
  exact ⟨Z, hZ, hPD.posSemidef⟩

/-- Signs and finiteness of the float multipliers. -/
theorem yOk_facts {D : RatSDP} {y : FloatArray} (hy : yOk D.lp y = true) :
    Fin' y (List.range D.lp.m) ∧ ∀ i < D.m, D.eq i = false → 0 ≤ yr y i := by
  simp only [yOk, List.all_eq_true, List.mem_range] at hy
  refine ⟨fun i hi' => ?_, fun i hi he => ?_⟩
  · have := hy i (List.mem_range.1 hi')
    unfold yOk1 at this
    split at this
    · exact ⟨_, by assumption⟩
    · exact absurd this (by simp)
  · have := hy i (by rw [lp_m]; exact hi)
    unfold yOk1 at this
    split at this
    · rename_i q hq
      unfold yr; rw [toReal_of_bitsToRat? hq]
      have : (0 : ℚ) ≤ q := by simpa [lp_eq, he] using this
      exact Rat.cast_nonneg.2 this
    · exact absurd this (by simp)

/-- What `coreQ` certifies about one block. -/
theorem zpsd_of_coreQ {D : RatSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ} {L XC : List (List ℚ)}
    (h : coreQ D y s mu L XC = true) : idxOk D = true ∧ (s < 0 → muOk D mu = true) ∧
    (∀ i < D.m, D.eq i = false → 0 ≤ ((y.getD i 0 : ℚ) : ℝ)) ∧
    ∃ Z : Matrix (Fin D.n) (Fin D.n) ℝ, (∀ i j : Fin D.n, Z i j = ((List.range D.m).map fun t =>
      ((y.getD t 0 : ℚ) : ℝ) * (cf (flat D.n (D.row t)) (i * D.n + j) : ℝ)).sum -
      cf (flat D.n D.obj) (i * D.n + j)) ∧
      (Z - (s : ℝ) • (1 : Matrix (Fin D.n) (Fin D.n) ℝ)).PosSemidef := by
  simp only [coreQ, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨hidx, hsg⟩, hz⟩, hc⟩, hmu⟩ := h
  refine ⟨hidx, fun hs => hmu.resolve_left (not_not.2 hs), ?_, ?_⟩
  · simp only [signOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hsg
    intro i hi he'
    rcases hsg i hi with h | h
    · simp [he'] at h
    · exact Rat.cast_nonneg.2 h
  obtain ⟨-, hobj⟩ := idx_of hidx
  simp only [zOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hz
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
  refine ⟨Z, fun i j => ?_, hPD.posSemidef⟩
  simp only [Z, Matrix.of_apply, hz i i.2 j j.2, wsum_eq, coef_eq_cf, Rat.cast_sub, lsum_cast,
    Rat.cast_mul]

/-! ## Block semantics -/

/-- The variables of a block SDP: one real `nₖ × nₖ` matrix per block. -/
abbrev RatBSDP.Mat (D : RatBSDP) : Type := (k : Fin D.nb) → Matrix (Fin (D.sz k)) (Fin (D.sz k)) ℝ

/-- `⟨M, X⟩ = Σₖ ⟨Mₖ, Xₖ⟩` for the block-diagonal `M` given by entries `(k, p, q, v)`. -/
noncomputable def binner (D : RatBSDP) (l : BEntries) (X : D.Mat) : ℝ :=
  ∑ k : Fin D.nb, inner (bproj k l) (X k)

/-- `X` satisfies every constraint `⟨Aᵢ, X⟩ ≤ bᵢ` / `= bᵢ`. -/
@[irreducible] def RatBSDP.feasible (D : RatBSDP) (X : D.Mat) : Prop :=
  ∀ i < D.m, if D.eq i then binner D (D.row i) X = (D.b i : ℝ) else binner D (D.row i) X ≤ (D.b i : ℝ)

/-- The objective `⟨C, X⟩ = Σₖ ⟨Cₖ, Xₖ⟩`. -/
@[irreducible] noncomputable def RatBSDP.objVal (D : RatBSDP) (X : D.Mat) : ℝ := binner D D.obj X

theorem blk_m (D : RatBSDP) (k : ℕ) : (D.blk k).m = D.m := by
  simp [RatSDP.m, RatBSDP.blk, RatBSDP.m]

theorem blk_row (D : RatBSDP) (k t : ℕ) : (D.blk k).row t = bproj k (D.row t) := by
  simp only [RatSDP.row, RatBSDP.blk, RatBSDP.row, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases D.rows[t]? <;> rfl

theorem blk_b (D : RatBSDP) (k t : ℕ) : (D.blk k).b t = D.b t := rfl
theorem blk_eq (D : RatBSDP) (k t : ℕ) : (D.blk k).eq t = D.eq t := rfl

/-- Weak duality for a block SDP from per-block slack facts. -/
theorem bobjVal_le {D : RatBSDP} (w : ℕ → ℝ) (hw : ∀ i < D.m, D.eq i = false → 0 ≤ w i) {s : ℝ}
    (hblk : ∀ k : Fin D.nb, idxOk (D.blk k) = true ∧
      ∃ Z : Matrix (Fin (D.blk k).n) (Fin (D.blk k).n) ℝ,
      (∀ i j : Fin (D.blk k).n, Z i j = ((List.range (D.blk k).m).map fun t =>
        w t * (cf (flat (D.blk k).n ((D.blk k).row t)) (i * (D.blk k).n + j) : ℝ)).sum -
        cf (flat (D.blk k).n (D.blk k).obj) (i * (D.blk k).n + j)) ∧
      (Z - s • (1 : Matrix (Fin (D.blk k).n) (Fin (D.blk k).n) ℝ)).PosSemidef)
    {X : D.Mat} (hX : ∀ k, (X k).PosSemidef) (hf : D.feasible X) :
    D.objVal X ≤ ((List.range D.m).map fun t => w t * (D.b t : ℝ)).sum - s * ∑ k, (X k).trace := by
  have hk : ∀ k : Fin D.nb, inner (bproj k D.obj) (X k) ≤
      ((List.range D.m).map fun t => w t * inner (bproj k (D.row t)) (X k)).sum - s * (X k).trace := by
    intro k
    obtain ⟨hidx, Z, hZ, hP⟩ := hblk k
    have e := inner_eq_core hidx w hZ (X k)
    have f : s * (X k).trace ≤ ∑ i : Fin (D.sz k), ∑ j : Fin (D.sz k), Z i j * X k i j :=
      frob_shift hP (hX k)
    simp only [blk_m, blk_row] at e
    have e' : inner (bproj k D.obj) (X k) =
        ((List.range D.m).map fun t => w t * inner (bproj k (D.row t)) (X k)).sum -
        ∑ i : Fin (D.sz k), ∑ j : Fin (D.sz k), Z i j * X k i j := e
    rw [e']; linarith
  have hsum : D.objVal X ≤ ∑ k : Fin D.nb, (((List.range D.m).map fun t =>
      w t * inner (bproj k (D.row t)) (X k)).sum - s * (X k).trace) := by
    unfold RatBSDP.objVal binner
    exact sum_le_sum fun k _ => hk k
  have hswap : ∑ k : Fin D.nb, (((List.range D.m).map fun t =>
      w t * inner (bproj k (D.row t)) (X k)).sum - s * (X k).trace) =
      ((List.range D.m).map fun t => w t * binner D (D.row t) X).sum - s * ∑ k, (X k).trace := by
    rw [sum_sub_distrib, ← mul_sum]
    congr 1
    simp only [list_sum_range, binner, mul_sum]
    exact sum_comm
  have hyb : ((List.range D.m).map fun t => w t * binner D (D.row t) X).sum ≤
      ((List.range D.m).map fun t => w t * (D.b t : ℝ)).sum := by
    rw [list_sum_range, list_sum_range]
    refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.1 ht
    have hft := by unfold RatBSDP.feasible at hf; exact hf t ht'
    by_cases he : D.eq t = true
    · simp only [he, ↓reduceIte] at hft; rw [hft]
    · simp only [he, ↓reduceIte, Bool.false_eq_true] at hft
      exact mul_le_mul_of_nonneg_left hft (hw t ht' (by simpa using he))
  rw [hswap] at hsum; linarith

/-- The trace bound for a block SDP: `Σ μᵢ Aᵢ = I` in every block. -/
theorem btrace_le {D : RatBSDP} {mu : Array ℚ} (h0 : 0 < D.nb)
    (hmu : ∀ k : Fin D.nb, idxOk (D.blk k) = true ∧ muOk (D.blk k) mu = true)
    {X : D.Mat} (hf : D.feasible X) : ∑ k, (X k).trace ≤ (traceB (D.blk 0) mu : ℝ) := by
  have htr : ∀ k : Fin D.nb, (X k).trace =
      ((List.range D.m).map fun t => (mu.getD t 0 : ℝ) * inner (bproj k (D.row t)) (X k)).sum := by
    intro k
    have e := trace_eq_of_muOk (hmu k).1 (hmu k).2 (X k)
    simp only [blk_m, blk_row] at e
    exact e
  have hsg := mu_nonneg_of_muOk (hmu ⟨0, h0⟩).2
  rw [sum_congr rfl fun k _ => htr k]
  have hswap : ∑ k : Fin D.nb, ((List.range D.m).map fun t =>
      (mu.getD t 0 : ℝ) * inner (bproj k (D.row t)) (X k)).sum =
      ((List.range D.m).map fun t => (mu.getD t 0 : ℝ) * binner D (D.row t) X).sum := by
    simp only [list_sum_range, binner, mul_sum]
    exact sum_comm
  rw [hswap, traceB, lsum_cast, blk_m, list_sum_range, list_sum_range]
  refine sum_le_sum fun t ht => ?_
  have ht' := mem_range.1 ht
  have hft := by unfold RatBSDP.feasible at hf; exact hf t ht'
  push_cast
  rw [blk_b]
  by_cases he : D.eq t = true
  · simp only [he, ↓reduceIte] at hft; rw [hft]
  · simp only [he, ↓reduceIte, Bool.false_eq_true] at hft
    exact mul_le_mul_of_nonneg_left hft (hsg t (by rw [blk_m]; exact ht') (by rw [blk_eq]; simpa using he))

theorem btrace_nonneg {D : RatBSDP} {X : D.Mat} (hX : ∀ k, (X k).PosSemidef) :
    0 ≤ ∑ k, (X k).trace := sum_nonneg fun k _ => (hX k).trace_nonneg

theorem bbound_step {o yb s tr tb : ℝ} (h0 : 0 ≤ tr) (h : o ≤ yb - s * tr) (htr : s < 0 → tr ≤ tb) :
    o ≤ yb + (if s < 0 then -s * tb else 0) := by
  split_ifs with hs
  · have := htr hs; nlinarith
  · push Not at hs; nlinarith

/-! ## Float path -/

theorem coreBF_facts {D : RatBSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {sq : ℚ}
    (h : coreBF D y s mu = some sq) :
    0 < D.nb ∧ yOk (D.blk 0).lp y = true ∧ ∀ k : Fin D.nb, coreF (D.blk k) y s mu = some sq := by
  unfold coreBF at h
  split at h
  · exact absurd h (by simp)
  · rename_i q hq
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
      obtain ⟨⟨⟨h1, -⟩, h3⟩, h4⟩ := hc
      refine ⟨h1, h3, fun k => ?_⟩
      have := h4 k k.2
      rcases hk : coreF (D.blk k) y s mu with _ | q'
      · simp [hk] at this
      · obtain ⟨hs', -⟩ := core_of hk
        rw [hq] at hs'; cases hs'; rfl
    · exact absurd h (by simp)

/-- The float block check gives the core inequality with an enclosed right side. -/
theorem bobjVal_le_memF {D : RatBSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {sq : ℚ}
    (h : coreBF D y s mu = some sq) {X : D.Mat} (hX : ∀ k, (X k).PosSemidef)
    (hf : D.feasible X) : ∃ τ, τ ∈ (boundBF D y sq mu).toSet ∧ D.objVal X ≤ τ := by
  obtain ⟨h0, hy, hk⟩ := coreBF_facts h
  obtain ⟨hfin, hw0⟩ := yOk_facts hy
  have hw : ∀ i < D.m, D.eq i = false → 0 ≤ yr y i := fun i hi he =>
    hw0 i (by rw [blk_m]; exact hi) (by rw [blk_eq]; exact he)
  have hcore := bobjVal_le (yr y) hw (s := (sq : ℝ)) (fun k => by
    obtain ⟨hidx, -, Z, hZ, hP⟩ := zpsd_of_coreF (hk k)
    exact ⟨hidx, Z, hZ, hP⟩) hX hf
  have hstep := bbound_step (btrace_nonneg hX) hcore (tb := (traceB (D.blk 0) mu : ℝ))
    (fun hs' => btrace_le h0 (fun k => by
      obtain ⟨hidx, hmu, -⟩ := zpsd_of_coreF (hk k)
      exact ⟨hidx, hmu (by exact_mod_cast hs')⟩) hf)
  have hT1 := mem_sumYB (D := (D.blk 0).lp) (List.range (D.blk 0).lp.m) zI 0 hfin zero_mem_zI
  rw [zero_add, lp_m, blk_m] at hT1
  have hb : ((List.range D.m).map fun i => yr y i * ((D.blk 0).lp.b i : ℝ)) =
      ((List.range D.m).map fun i => yr y i * (D.b i : ℝ)) := rfl
  rw [hb] at hT1
  unfold boundBF boundF
  rw [blk_m]
  by_cases hq : sq < 0
  · have hq' : (sq : ℝ) < 0 := by exact_mod_cast hq
    simp only [hq', ↓reduceIte] at hstep
    simp only [hq, ↓reduceIte]
    refine ⟨_, add_mem_toSet hT1 (mem_civ (-sq * traceB (D.blk 0) mu)), ?_⟩
    push_cast; exact hstep
  · have hq' : ¬ (sq : ℝ) < 0 := by exact_mod_cast hq
    simp only [hq', ↓reduceIte, add_zero] at hstep
    simp only [hq, ↓reduceIte]
    exact ⟨_, hT1, hstep⟩

/-- **Upper bound** (float certificate, block SDP): `⟨C, X⟩ ≤ v` for every feasible `X`
    with all blocks `⪰ 0`. -/
theorem le_of_checkBF {D : RatBSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {v : ℚ}
    (h : checkBF D y s mu v = true) {X : D.Mat} (hX : ∀ k, (X k).PosSemidef)
    (hf : D.feasible X) : D.objVal X ≤ v := by
  unfold checkBF at h
  split at h
  · rename_i sq hc
    obtain ⟨τ, hτ, hle⟩ := bobjVal_le_memF hc hX hf
    exact hle.trans (le_of_mem_hiLe hτ h)
  · exact absurd h (by simp)

/-- **Strict upper bound** (float certificate, block SDP). -/
theorem lt_of_checkBFLt {D : RatBSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {v : ℚ}
    (h : checkBFLt D y s mu v = true) {X : D.Mat} (hX : ∀ k, (X k).PosSemidef)
    (hf : D.feasible X) : D.objVal X < v := by
  unfold checkBFLt at h
  split at h
  · rename_i sq hc
    obtain ⟨τ, hτ, hle⟩ := bobjVal_le_memF hc hX hf
    exact hle.trans_lt (lt_of_mem_hiLt hτ h)
  · exact absurd h (by simp)

theorem bproj_neg (k : ℕ) (l : BEntries) :
    bproj k (l.map fun e => (e.1, e.2.1, e.2.2.1, -e.2.2.2)) =
      (bproj k l).map fun e => (e.1, e.2.1, -e.2.2) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [bproj, List.map_cons, List.filterMap_cons] at ih ⊢
    split_ifs <;> simp [ih]

theorem binner_neg (D : RatBSDP) (X : D.Mat) (l : BEntries) :
    binner D (l.map fun e => (e.1, e.2.1, e.2.2.1, -e.2.2.2)) X = - binner D l X := by
  simp only [binner, bproj_neg, inner_neg, sum_neg_distrib]

/-- **Lower bound** (float certificate, block SDP). -/
theorem ge_of_checkBFGe {D : RatBSDP} {y : FloatArray} {s : Float} {mu : Array ℚ} {v : ℚ}
    (h : checkBFGe D y s mu v = true) {X : D.Mat} (hX : ∀ k, (X k).PosSemidef)
    (hf : D.feasible X) : (v : ℝ) ≤ D.objVal X := by
  have := le_of_checkBF (D := D.negObj) h (X := X) hX (by unfold RatBSDP.feasible at hf ⊢; exact hf)
  unfold RatBSDP.objVal at this ⊢
  have e : binner D.negObj D.negObj.obj X = - binner D D.obj X := binner_neg D X D.obj
  rw [e] at this
  push_cast at this
  linarith

/-- **Infeasibility** (float certificate, block SDP). -/
theorem false_of_checkBFInf {D : RatBSDP} {y : FloatArray} {s : Float} {mu : Array ℚ}
    (h : checkBFInf D y s mu = true) {X : D.Mat} (hX : ∀ k, (X k).PosSemidef)
    (hf : D.feasible X) : False := by
  have := lt_of_checkBFLt (D := D.zeroObj) h (X := X) hX (by unfold RatBSDP.feasible at hf ⊢; exact hf)
  unfold RatBSDP.objVal at this
  simp [RatBSDP.zeroObj, binner, bproj, inner] at this

theorem not_exists_of_checkBFInf {D : RatBSDP} {y : FloatArray} {s : Float} {mu : Array ℚ}
    (h : checkBFInf D y s mu = true) :
    ¬ ∃ X : D.Mat, (∀ k, (X k).PosSemidef) ∧ D.feasible X :=
  fun ⟨_, hX, hf⟩ => false_of_checkBFInf h hX hf

/-! ## Exact path (`decide +kernel`) -/

/-- Exact block check: at least one block, block indices, and `coreQ` for every block with its
    own `Lₖ = Zₖ` and congruence `XCₖ`. -/
def coreBQ (D : RatBSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) (Ls XCs : List (List (List ℚ))) : Bool :=
  decide (0 < D.nb) && D.blkOk &&
    (List.range D.nb).all fun k => coreQ (D.blk k) y s mu (Ls.getD k []) (XCs.getD k [])

def boundBQ (D : RatBSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) : ℚ := boundQ (D.blk 0) y s mu

def checkBQ (D : RatBSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) (Ls XCs : List (List (List ℚ)))
    (v : ℚ) : Bool :=
  coreBQ D y s mu Ls XCs && decide (boundBQ D y s mu ≤ v)

def checkBQLt (D : RatBSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) (Ls XCs : List (List (List ℚ)))
    (v : ℚ) : Bool :=
  coreBQ D y s mu Ls XCs && decide (boundBQ D y s mu < v)

def checkBQGe (D : RatBSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) (Ls XCs : List (List (List ℚ)))
    (v : ℚ) : Bool :=
  checkBQ D.negObj y s mu Ls XCs (-v)

def checkBQInf (D : RatBSDP) (y : Array ℚ) (s : ℚ) (mu : Array ℚ) (Ls XCs : List (List (List ℚ))) : Bool :=
  checkBQLt D.zeroObj y s mu Ls XCs 0

theorem bobjVal_le_boundQ {D : RatBSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ}
    {Ls XCs : List (List (List ℚ))} (h : coreBQ D y s mu Ls XCs = true) {X : D.Mat}
    (hX : ∀ k, (X k).PosSemidef) (hf : D.feasible X) : D.objVal X ≤ (boundBQ D y s mu : ℝ) := by
  simp only [coreBQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h0, -⟩, hk⟩ := h
  have hk' : ∀ k : Fin D.nb, coreQ (D.blk k) y s mu (Ls.getD k []) (XCs.getD k []) = true :=
    fun k => hk k k.2
  obtain ⟨-, -, hw0, -⟩ := zpsd_of_coreQ (hk' ⟨0, h0⟩)
  have hw : ∀ i < D.m, D.eq i = false → 0 ≤ ((y.getD i 0 : ℚ) : ℝ) := fun i hi he =>
    hw0 i (by rw [blk_m]; exact hi) (by rw [blk_eq]; exact he)
  have hcore := bobjVal_le (fun t => ((y.getD t 0 : ℚ) : ℝ)) hw (s := (s : ℝ)) (fun k => by
    obtain ⟨hidx, -, -, Z, hZ, hP⟩ := zpsd_of_coreQ (hk' k)
    exact ⟨hidx, Z, hZ, hP⟩) hX hf
  have hstep := bbound_step (btrace_nonneg hX) hcore (tb := (traceB (D.blk 0) mu : ℝ))
    (fun hs' => btrace_le h0 (fun k => by
      obtain ⟨hidx, hmu, -⟩ := zpsd_of_coreQ (hk' k)
      exact ⟨hidx, hmu (by exact_mod_cast hs')⟩) hf)
  refine hstep.trans (le_of_eq ?_)
  rw [boundBQ, boundQ, blk_m]
  by_cases h1 : s < 0
  · have h1' : (s : ℝ) < 0 := by exact_mod_cast h1
    rw [ite_eq_left h1, ite_eq_left h1']
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_neg, lsum_cast, blk_b]
  · have h1' : ¬ (s : ℝ) < 0 := by exact_mod_cast h1
    rw [ite_eq_right h1, ite_eq_right h1']
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_zero, lsum_cast, blk_b]

/-- **Upper bound** (exact certificate, block SDP). -/
theorem le_of_checkBQ {D : RatBSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ}
    {Ls XCs : List (List (List ℚ))} {v : ℚ} (h : checkBQ D y s mu Ls XCs v = true) {X : D.Mat}
    (hX : ∀ k, (X k).PosSemidef) (hf : D.feasible X) : D.objVal X ≤ v := by
  simp only [checkBQ, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (bobjVal_le_boundQ h.1 hX hf).trans (by exact_mod_cast h.2)

/-- **Strict upper bound** (exact certificate, block SDP). -/
theorem lt_of_checkBQLt {D : RatBSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ}
    {Ls XCs : List (List (List ℚ))} {v : ℚ} (h : checkBQLt D y s mu Ls XCs v = true) {X : D.Mat}
    (hX : ∀ k, (X k).PosSemidef) (hf : D.feasible X) : D.objVal X < v := by
  simp only [checkBQLt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (bobjVal_le_boundQ h.1 hX hf).trans_lt (by exact_mod_cast h.2)

/-- **Lower bound** (exact certificate, block SDP). -/
theorem ge_of_checkBQGe {D : RatBSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ}
    {Ls XCs : List (List (List ℚ))} {v : ℚ} (h : checkBQGe D y s mu Ls XCs v = true) {X : D.Mat}
    (hX : ∀ k, (X k).PosSemidef) (hf : D.feasible X) : (v : ℝ) ≤ D.objVal X := by
  have := le_of_checkBQ (D := D.negObj) h (X := X) hX (by unfold RatBSDP.feasible at hf ⊢; exact hf)
  unfold RatBSDP.objVal at this ⊢
  have e : binner D.negObj D.negObj.obj X = - binner D D.obj X := binner_neg D X D.obj
  rw [e] at this
  push_cast at this
  linarith

/-- **Infeasibility** (exact certificate, block SDP). -/
theorem false_of_checkBQInf {D : RatBSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ}
    {Ls XCs : List (List (List ℚ))} (h : checkBQInf D y s mu Ls XCs = true) {X : D.Mat}
    (hX : ∀ k, (X k).PosSemidef) (hf : D.feasible X) : False := by
  have := lt_of_checkBQLt (D := D.zeroObj) h (X := X) hX (by unfold RatBSDP.feasible at hf ⊢; exact hf)
  unfold RatBSDP.objVal at this
  simp [RatBSDP.zeroObj, binner, bproj, inner] at this

theorem not_exists_of_checkBQInf {D : RatBSDP} {y : Array ℚ} {s : ℚ} {mu : Array ℚ}
    {Ls XCs : List (List (List ℚ))} (h : checkBQInf D y s mu Ls XCs = true) :
    ¬ ∃ X : D.Mat, (∀ k, (X k).PosSemidef) ∧ D.feasible X :=
  fun ⟨_, hX, hf⟩ => false_of_checkBQInf h hX hf

end RealFP.SDP
