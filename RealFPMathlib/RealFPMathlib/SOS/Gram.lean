/-
Soundness of the Gram-matrix SOS certificates `realfp-sos-gram 1` (`RealFPSOSGram`,
`docs/SOS.md`): a Gram block with `Q` exactly symmetric and its interval enclosure positive
definite (`GramBlock.psdF`, interval Cholesky) evaluates to `bᵀ Q b ≥ 0`, so a checked `GCert`
gives `p ≥ 0` (and `p > 0` when `eps > 0`) wherever the constraints hold.
-/
import RealFPSOSGram
import RealFPMathlib.SOS.Basic
import RealFPMathlib.Matrix
import RealFPMathlib.LP.Float

namespace RealFP.SOS

open Finset

theorem eval_foldr_add (env : ℕ → ℝ) (L : List ℕ) (f : ℕ → Poly → Poly) (h : ℕ → ℝ)
    (hf : ∀ k acc, (f k acc).eval env = h k + acc.eval env) (acc : Poly) :
    (L.foldr f acc).eval env = (L.map h).sum + acc.eval env := by
  induction L with
  | nil => simp
  | cons k L ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, hf, ih]; ring

theorem list_sum_range (r : ℕ) (h : ℕ → ℝ) :
    ((List.range r).map h).sum = ∑ i : Fin r, h i := by
  rw [Fin.sum_univ_eq_sum_range h r]
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

namespace GramBlock

/-- Value of basis element `i`. -/
noncomputable def bval (b : GramBlock) (env : ℕ → ℝ) (i : ℕ) : ℝ := (b.basis.getD i []).eval env

theorem eval_poly (b : GramBlock) (env : ℕ → ℝ) :
    b.poly.eval env = ∑ i : Fin b.r, ∑ j : Fin b.r,
      (qget b.Q i j : ℝ) * b.bval env i * b.bval env j := by
  unfold poly
  rw [eval_foldr_add env _ _ (fun i => ∑ j : Fin b.r, (qget b.Q i j : ℝ) * b.bval env i * b.bval env j)]
  · rw [list_sum_range]; simp [Poly.eval]
  · intro i acc
    rw [eval_foldr_add env _ _ (fun j => (qget b.Q i j : ℝ) * b.bval env i * b.bval env j)]
    · rw [list_sum_range]
    · intro j acc'
      dsimp only
      by_cases hq : qget b.Q i j = 0
      · simp [hq]
      · simp only [hq, ↓reduceIte]
        rw [Poly.eval_add, Poly.eval_scale, Poly.eval_mul, Poly.eval_norm, Poly.eval_norm]
        simp [Mon.eval, Mon.evalFrom, bval]; ring

/-- The real Gram matrix. -/
noncomputable def mat (b : GramBlock) : Matrix (Fin b.r) (Fin b.r) ℝ := fun i j => (qget b.Q i j : ℝ)

theorem posDef_of_psdF (b : GramBlock) (h : b.psdF = true) : b.mat.PosDef := by
  simp only [psdF, Bool.and_eq_true] at h
  obtain ⟨hs, hpd⟩ := h
  have hsym : b.mat.transpose = b.mat := by
    ext i j
    simp only [symOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hs
    simp [mat, Matrix.transpose_apply, hs j j.isLt i i.isLt]
  have hM : b.imat.Mem b.mat := by
    intro i j
    have hi : (i : ℕ) < b.r := i.isLt
    have hj : (j : ℕ) < b.r := j.isLt
    show (qget b.Q i j : ℝ) ∈ (b.imat).get i j
    have := RealFP.Mat.get_ofFn (f := fun i j => RealFP.LP.F.civ (qget b.Q i j)) hi hj
    simp only [imat]
    rw [this]
    exact RealFP.LP.F.mem_civ _
  exact RealFP.Mat.posDef_of_isPD hpd hsym hM

theorem eval_nonneg (b : GramBlock) (h : b.psdF = true) (env : ℕ → ℝ) : 0 ≤ b.poly.eval env := by
  have hpd := (b.posDef_of_psdF h).posSemidef
  have := hpd.dotProduct_mulVec_nonneg (fun i => b.bval env i)
  rw [eval_poly]
  simp only [dotProduct, Matrix.mulVec, star_trivial, mat, mul_sum] at this
  refine this.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  ring

end GramBlock

theorem grams_ge (env : ℕ → ℝ) (gs : List Poly) (hg : ∀ g ∈ gs, 0 ≤ g.eval env)
    (base : Poly) : ∀ G : List GramBlock, G.all GramBlock.psdF = true →
    base.eval env ≤ (G.foldr (fun b acc => Poly.add (Poly.mul (gprod gs b.K) b.poly) acc)
      base).eval env
  | [], _ => le_refl _
  | b :: G, hG => by
    simp only [List.all_cons, Bool.and_eq_true] at hG
    simp only [List.foldr_cons]
    rw [Poly.eval_add, Poly.eval_mul]
    have := mul_nonneg (gprod_nonneg env gs hg b.K) (b.eval_nonneg hG.1 env)
    linarith [grams_ge env gs hg base G hG.2]

/-- Common facts from a checked Gram certificate: `q · p = rhs ≥ eps`, `q ≥ 0`, and the
sign conditions. -/
theorem GCert.facts (c : GCert) (p : Poly) (gs : List Poly) (h : c.checkPoly p gs = true)
    (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) :
    (c.base.qpoly gs).eval env * p.eval env = (c.rhs gs).eval env ∧
    (c.base.eps : ℝ) ≤ (c.rhs gs).eval env ∧ 0 ≤ (c.base.qpoly gs).eval env ∧
    c.base.signsOk = true ∧ c.base.zeroOk p gs = true := by
  have h' := h
  simp only [GCert.checkPoly, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs, hzero⟩, hG⟩, hr⟩ := h
  have hs' := hs
  simp only [Cert.signsOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hqc, hpos⟩, heps⟩, hq⟩, hb⟩, hql⟩ := hs
  have hz := Poly.eval_eq_zero env _ hr
  rw [GCert.residual, Poly.eval_sub, Poly.eval_mul] at hz
  have h1 := c.base.rhs_ge env gs hg hb
  have h2 := grams_ge env gs hg (c.base.rhs gs) c.grams hG
  refine ⟨by linarith, ?_, ?_, hs', hzero⟩
  · show (c.base.eps : ℝ) ≤ Poly.eval env (List.foldr (fun (b : GramBlock) acc =>
      Poly.add (Poly.mul (gprod gs b.K) b.poly) acc) (c.base.rhs gs) c.grams)
    linarith
  rw [Cert.qpoly, Poly.eval_add, Poly.eval_add, Poly.eval_const, eval_wsos]
  have h1 : (0 : ℝ) ≤ c.base.qc := by exact_mod_cast hqc
  have h2 := wsosEval_nonneg env c.base.qsq hq
  have h3 := qlinPoly_nonneg env gs hg c.base.qlin hql
  linarith

theorem GCert.nonneg_poly (c : GCert) (p : Poly) (gs : List Poly) (h : c.checkPoly p gs = true)
    (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 ≤ p.eval env := by
  obtain ⟨hz, hge, hq0, hs, hzero⟩ := c.facts p gs h env hg
  simp only [Cert.signsOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hqc, hpos⟩, heps⟩, hq⟩, hb⟩, hql⟩ := hs
  by_cases hqpos : 0 < (c.base.qpoly gs).eval env
  · by_contra hp
    push Not at hp
    have hepsr : (0 : ℝ) ≤ c.base.eps := by exact_mod_cast heps
    nlinarith
  · have hqz : (c.base.qpoly gs).eval env = 0 := le_antisymm (not_lt.1 hqpos) hq0
    have hepsr : (0 : ℝ) ≤ c.base.eps := by exact_mod_cast heps
    have heps0 : (c.base.eps : ℝ) = 0 := by rw [hqz, zero_mul] at hz; linarith
    have hepsq : c.base.eps = 0 := by exact_mod_cast heps0
    have hqc0 : c.base.qc = 0 := by
      by_contra hne
      have : 0 < c.base.qc := lt_of_le_of_ne hqc (Ne.symm hne)
      have h1 : (0 : ℝ) < c.base.qc := by exact_mod_cast this
      have h2 := wsosEval_nonneg env c.base.qsq hq
      have h3 := qlinPoly_nonneg env gs hg c.base.qlin hql
      rw [Cert.qpoly, Poly.eval_add, Poly.eval_add, Poly.eval_const, eval_wsos] at hqz
      linarith
    have hqlz : (qlinPoly gs c.base.qlin).eval env = 0 := by
      have h2 := wsosEval_nonneg env c.base.qsq hq
      have h3 := qlinPoly_nonneg env gs hg c.base.qlin hql
      rw [Cert.qpoly, Poly.eval_add, Poly.eval_add, Poly.eval_const, eval_wsos] at hqz
      have hqcz : ((c.base.qc : ℚ) : ℝ) = 0 := by rw [hqc0]; simp
      linarith
    have hnq : ¬ 0 < c.base.qc := by rw [hqc0]; exact lt_irrefl _
    have hne : ¬ 0 < c.base.eps := by rw [hepsq]; exact lt_irrefl _
    simp only [Cert.zeroOk, hnq, hne] at hzero
    cases hv : qlinVars? gs c.base.qlin with
    | none => rw [hv] at hzero; simp at hzero
    | some vs =>
      rw [hv] at hzero
      have hvs := qlinVars_zero env gs hg c.base.qlin vs hv hql hqlz
      have := Poly.eval_eq_zero_of_vanish env vs hvs p hzero
      linarith

theorem GCert.pos_poly (c : GCert) (p : Poly) (gs : List Poly) (h : c.checkPoly p gs = true)
    (heps : 0 < c.base.eps) (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 < p.eval env := by
  obtain ⟨hz, hge, hq0, hs, hzero⟩ := c.facts p gs h env hg
  have hepsr : (0 : ℝ) < c.base.eps := by exact_mod_cast heps
  have hqpos : 0 < (c.base.qpoly gs).eval env := by
    rcases hq0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, zero_mul] at hz; linarith
  by_contra hp
  push Not at hp
  nlinarith

theorem GCert.nonneg (c : GCert) (p : PExpr) (gs : List PExpr) (h : c.check p gs = true)
    (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 ≤ p.eval env := by
  have hg' : ∀ g ∈ gs.map PExpr.toPoly, 0 ≤ g.eval env := by
    intro g hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    rw [PExpr.eval_toPoly]; exact hg e he
  have := c.nonneg_poly _ _ h env hg'
  rwa [PExpr.eval_toPoly] at this

theorem GCert.pos (c : GCert) (p : PExpr) (gs : List PExpr) (h : c.check p gs = true)
    (heps : 0 < c.base.eps) (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 < p.eval env := by
  have hg' : ∀ g ∈ gs.map PExpr.toPoly, 0 ≤ g.eval env := by
    intro g hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    rw [PExpr.eval_toPoly]; exact hg e he
  have := c.pos_poly _ _ h heps env hg'
  rwa [PExpr.eval_toPoly] at this

/-- A checked Gram certificate (text) gives `p ≥ 0` where all `g ≥ 0`. -/
theorem GCert.nonneg_text (s : String) (p : PExpr) (gs : List PExpr)
    (h : GCert.checkText s p gs = true) (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) :
    0 ≤ p.eval env := by
  unfold GCert.checkText at h
  split at h
  · exact GCert.nonneg _ p gs h env hg
  · simp at h

/-- … and `p > 0` with `checkPosText` (`eps > 0`). -/
theorem GCert.pos_text (s : String) (p : PExpr) (gs : List PExpr)
    (h : GCert.checkPosText s p gs = true) (env : ℕ → ℝ)
    (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 < p.eval env := by
  unfold GCert.checkPosText at h
  split at h
  · rename_i c _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact GCert.pos c p gs h.2 h.1 env hg
  · simp at h

end RealFP.SOS
