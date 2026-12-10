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

theorem GCert.sound_poly (c : GCert) (p : Poly) (gs : List Poly) (h : c.checkPoly p gs = true)
    (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) :
    (c.base.eps : ℝ) ≤ c.base.qpoly.eval env * p.eval env ∧ 0 < c.base.qpoly.eval env := by
  simp only [GCert.checkPoly, Cert.signsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hqc, -⟩, hq⟩, hb⟩, hG⟩, hr⟩ := h
  have hz := Poly.eval_eq_zero env _ hr
  rw [GCert.residual, Poly.eval_sub, Poly.eval_mul] at hz
  have h1 := c.base.rhs_ge env gs hg hb
  have h2 := grams_ge env gs hg (c.base.rhs gs) c.grams hG
  have hqpos : 0 < c.base.qpoly.eval env := by
    rw [Cert.qpoly, Poly.eval_add, Poly.eval_const, eval_wsos]
    have : (0 : ℝ) < c.base.qc := by exact_mod_cast hqc
    linarith [wsosEval_nonneg env c.base.qsq hq]
  exact ⟨by unfold GCert.rhs at hz; linarith, hqpos⟩

theorem GCert.sound (c : GCert) (p : PExpr) (gs : List PExpr) (h : c.check p gs = true)
    (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) :
    (c.base.eps : ℝ) ≤ c.base.qpoly.eval env * p.eval env ∧ 0 < c.base.qpoly.eval env := by
  have hg' : ∀ g ∈ gs.map PExpr.toPoly, 0 ≤ g.eval env := by
    intro g hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    rw [PExpr.eval_toPoly]; exact hg e he
  have := c.sound_poly _ _ h env hg'
  rwa [PExpr.eval_toPoly] at this

/-- A checked Gram certificate (text) gives `p ≥ 0` where all `g ≥ 0`. -/
theorem GCert.nonneg_text (s : String) (p : PExpr) (gs : List PExpr)
    (h : GCert.checkText s p gs = true) (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) :
    0 ≤ p.eval env := by
  unfold GCert.checkText at h
  split at h
  · rename_i c _
    obtain ⟨h1, h2⟩ := c.sound p gs h env hg
    have h0 : (0 : ℝ) ≤ c.base.eps := by
      have := h
      simp only [GCert.check, GCert.checkPoly, Cert.signsOk, Bool.and_eq_true,
        decide_eq_true_eq] at this
      exact_mod_cast this.1.1.1.1.2
    rcases le_or_gt 0 (p.eval env) with hp | hp
    · exact hp
    · nlinarith
  · simp at h

/-- … and `p > 0` with `checkPosText` (`eps > 0`). -/
theorem GCert.pos_text (s : String) (p : PExpr) (gs : List PExpr)
    (h : GCert.checkPosText s p gs = true) (env : ℕ → ℝ)
    (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 < p.eval env := by
  unfold GCert.checkPosText at h
  split at h
  · rename_i c _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := c.sound p gs h.2 env hg
    have : (0 : ℝ) < c.base.eps := by exact_mod_cast h.1
    rcases lt_or_ge 0 (p.eval env) with hp | hp
    · exact hp
    · nlinarith
  · simp at h

end RealFP.SOS
