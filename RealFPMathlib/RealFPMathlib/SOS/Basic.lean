/-
Sum-of-squares (SOS) certificates, checked exactly over `ℚ` (`docs/SOS.md`).

A polynomial expression `p` (a `PExpr`: rational constants, variables, `+ - * ^`) is turned
into a sparse polynomial over `ℚ` (`PExpr.toPoly`). A certificate (`Cert`) gives
* a multiplier `q = qc + Σ dᵢ lᵢ²` with `qc > 0` and all `dᵢ ≥ 0` (so `q > 0` everywhere),
* blocks `σ_K = Σ dᵢ lᵢ²` (all `dᵢ ≥ 0`), each attached to a product `g_K = Π_{k ∈ K} g_k` of
  constraint polynomials (`K = []` means `g_K = 1`),
* a constant `eps ≥ 0`,
and `check` verifies the polynomial identity `q · p = eps + Σ_K g_K σ_K` exactly (all
coefficients of the difference are `0`). Then `p ≥ 0` wherever every `g_k ≥ 0`, and `p > 0`
there if `eps > 0` (`Cert.nonneg`, `Cert.pos`).

Soundness does not depend on the polynomial arithmetic being canonical: every operation is
proved to preserve the value (`eval`), and the final test only asks that all coefficients of
the difference are `0`. No floating point is involved; the certificate is found by an untrusted
tool (`sos/realfp_sos.py`) and checked by `decide +kernel` (or `native_decide`).

The definitions are in the Mathlib-free, precompiled module `RealFPSOSNative`; this file has
the value functions over `ℝ` and the soundness proofs.
-/
import RealFPSOSNative
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace RealFP.SOS

/-- Value of a `PExpr` at the point `env`. -/
def PExpr.eval (env : ℕ → ℝ) : PExpr → ℝ
  | .const q => (q : ℝ)
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .neg a => -a.eval env
  | .pow a n => a.eval env ^ n

/-- Value of a monomial whose first exponent belongs to variable `k`. -/
def Mon.evalFrom (env : ℕ → ℝ) : ℕ → Mon → ℝ
  | _, [] => 1
  | k, e :: m => env k ^ e * Mon.evalFrom env (k + 1) m

def Mon.eval (env : ℕ → ℝ) (m : Mon) : ℝ := Mon.evalFrom env 0 m

theorem Mon.evalFrom_mul (env : ℕ → ℝ) :
    ∀ (m n : Mon) (k : ℕ), Mon.evalFrom env k (Mon.mul m n) =
      Mon.evalFrom env k m * Mon.evalFrom env k n
  | [], n, k => by simp [Mon.mul, Mon.evalFrom]
  | a :: m, [], k => by simp [Mon.mul, Mon.evalFrom]
  | a :: m, b :: n, k => by
    simp only [Mon.mul, Mon.evalFrom, Mon.evalFrom_mul env m n (k + 1), pow_add]; ring

theorem Mon.eval_mul (env : ℕ → ℝ) (m n : Mon) :
    (Mon.mul m n).eval env = m.eval env * n.eval env := Mon.evalFrom_mul env m n 0

theorem Mon.evalFrom_var (env : ℕ → ℝ) : ∀ (i k : ℕ),
    Mon.evalFrom env k (List.replicate i 0 ++ [1]) = env (k + i)
  | 0, k => by simp [Mon.evalFrom]
  | i + 1, k => by
    simp only [List.replicate_succ, List.cons_append, Mon.evalFrom, pow_zero, one_mul]
    rw [Mon.evalFrom_var env i (k + 1)]; congr 1; omega

theorem Mon.eval_var (env : ℕ → ℝ) (i : ℕ) : (Mon.var i).eval env = env i := by
  simpa [Mon.eval, Mon.var] using Mon.evalFrom_var env i 0

def Poly.eval (env : ℕ → ℝ) : Poly → ℝ
  | [] => 0
  | t :: p => (t.2 : ℝ) * t.1.eval env + Poly.eval env p

theorem Poly.eval_ins (env : ℕ → ℝ) (m : Mon) (c : ℚ) :
    ∀ p : Poly, (Poly.ins m c p).eval env = (c : ℝ) * m.eval env + p.eval env
  | [] => by
    by_cases h : c = 0 <;> simp [Poly.ins, Poly.eval, h]
  | t :: p => by
    unfold Poly.ins
    split
    · by_cases h : c = 0 <;> simp [Poly.eval, h]
    · simp only [Poly.eval, Poly.eval_ins env m c p]; ring
    · by_cases hm : m = t.1
      · simp only [hm, ↓reduceIte]
        subst hm
        by_cases h : c + t.2 = 0
        · have h' : (c : ℝ) + t.2 = 0 := by exact_mod_cast h
          simp only [h, ↓reduceIte]; simp only [Poly.eval]; linear_combination (-(Mon.eval env t.1)) * h'
        · simp only [h, ↓reduceIte]; simp only [Poly.eval]; push_cast; ring
      · simp only [hm, ↓reduceIte]; simp only [Poly.eval, Poly.eval_ins env m c p]; ring

theorem Poly.eval_append (env : ℕ → ℝ) (p q : Poly) :
    (p ++ q).eval env = p.eval env + q.eval env := by
  induction p with
  | nil => simp [Poly.eval]
  | cons t p ih => simp only [List.cons_append, Poly.eval, ih]; ring

theorem Poly.eval_merge (env : ℕ → ℝ) :
    ∀ (f : ℕ) (p q : Poly), (Poly.merge f p q).eval env = p.eval env + q.eval env
  | 0, p, q => by rw [Poly.merge, Poly.eval_append]
  | f + 1, [], q => by simp [Poly.merge, Poly.eval]
  | f + 1, a :: p, [] => by simp [Poly.merge, Poly.eval]
  | f + 1, a :: p, b :: q => by
    unfold Poly.merge
    split
    · simp only [Poly.eval, Poly.eval_merge env f p (b :: q)]; ring
    · simp only [Poly.eval, Poly.eval_merge env f (a :: p) q]; ring
    · rcases a with ⟨am, ac⟩
      rcases b with ⟨bm, bc⟩
      dsimp only
      by_cases hm : am = bm
      · subst hm
        simp only [↓reduceIte]
        by_cases h : ac + bc = 0
        · have h' : (ac : ℝ) + bc = 0 := by exact_mod_cast h
          simp only [h, ↓reduceIte, Poly.eval, Poly.eval_merge env f p q]
          linear_combination (-Mon.eval env am) * h'
        · simp only [h, ↓reduceIte, Poly.eval, Poly.eval_merge env f p q]; push_cast; ring
      · simp only [hm, ↓reduceIte, Poly.eval, Poly.eval_merge env f p q]; ring

theorem Poly.eval_add (env : ℕ → ℝ) (p q : Poly) :
    (Poly.add p q).eval env = p.eval env + q.eval env := Poly.eval_merge env _ p q

theorem Poly.eval_norm (env : ℕ → ℝ) (p : Poly) : (Poly.norm p).eval env = p.eval env := by
  induction p with
  | nil => simp [Poly.norm, Poly.eval]
  | cons t p ih =>
    simp only [Poly.norm, List.foldr_cons] at ih ⊢
    rw [Poly.eval_ins, ih]; simp only [Poly.eval]

theorem Poly.eval_scale (env : ℕ → ℝ) (m : Mon) (c : ℚ) (q : Poly) :
    (Poly.scale m c q).eval env = (c : ℝ) * m.eval env * q.eval env := by
  unfold Poly.scale
  by_cases hc : c = 0
  · simp [hc, Poly.eval]
  · simp only [hc, ↓reduceIte]
    induction q with
    | nil => simp [Poly.eval]
    | cons t q ih =>
      simp only [List.map_cons, Poly.eval] at ih ⊢
      rw [ih, Mon.eval_mul]; push_cast; ring

theorem Poly.eval_mul (env : ℕ → ℝ) (p q : Poly) :
    (Poly.mul p q).eval env = p.eval env * q.eval env := by
  induction p with
  | nil => simp [Poly.mul, Poly.eval]
  | cons t p ih =>
    simp only [Poly.mul, List.foldr_cons] at ih ⊢
    rw [Poly.eval_add, Poly.eval_scale, ih]; simp only [Poly.eval]; ring

theorem Poly.eval_const (env : ℕ → ℝ) (c : ℚ) : (Poly.const c).eval env = c := by
  simp [Poly.const, Poly.eval_ins, Poly.eval, Mon.eval, Mon.evalFrom]

theorem Poly.eval_neg (env : ℕ → ℝ) (p : Poly) : (Poly.neg p).eval env = -p.eval env := by
  induction p with
  | nil => simp [Poly.neg, Poly.eval]
  | cons t p ih =>
    simp only [Poly.neg, List.map_cons, Poly.eval] at ih ⊢; rw [ih]; push_cast; ring

theorem Poly.eval_sub (env : ℕ → ℝ) (p q : Poly) :
    (Poly.sub p q).eval env = p.eval env - q.eval env := by
  rw [Poly.sub, Poly.eval_add, Poly.eval_neg]; ring

theorem Poly.eval_pow (env : ℕ → ℝ) (p : Poly) (n : ℕ) :
    (Poly.pow p n).eval env = p.eval env ^ n := by
  induction n with
  | zero => simp [Poly.pow, Poly.eval_const]
  | succ n ih => rw [Poly.pow, Poly.eval_mul, ih, pow_succ]

theorem PExpr.eval_toPoly (env : ℕ → ℝ) : ∀ e : PExpr, e.toPoly.eval env = e.eval env
  | .const q => Poly.eval_const env q
  | .var i => by simp [PExpr.toPoly, Poly.eval, Mon.eval_var, PExpr.eval]
  | .add a b => by rw [PExpr.toPoly, Poly.eval_add, eval_toPoly env a, eval_toPoly env b]; rfl
  | .sub a b => by rw [PExpr.toPoly, Poly.eval_sub, eval_toPoly env a, eval_toPoly env b]; rfl
  | .mul a b => by rw [PExpr.toPoly, Poly.eval_mul, eval_toPoly env a, eval_toPoly env b]; rfl
  | .neg a => by rw [PExpr.toPoly, Poly.eval_neg, eval_toPoly env a]; rfl
  | .pow a n => by rw [PExpr.toPoly, Poly.eval_pow, eval_toPoly env a]; rfl

theorem Poly.eval_eq_zero (env : ℕ → ℝ) :
    ∀ p : Poly, p.all (fun t => t.2 == 0) = true → p.eval env = 0
  | [] => fun _ => rfl
  | t :: p => by
    intro h
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [Poly.eval, h.1, Poly.eval_eq_zero env p h.2]

def wsosEval (env : ℕ → ℝ) (L : List (ℚ × Poly)) : ℝ :=
  (L.map fun t => (t.1 : ℝ) * t.2.eval env ^ 2).sum

theorem eval_wsos (env : ℕ → ℝ) (L : List (ℚ × Poly)) :
    (wsos L).eval env = wsosEval env L := by
  induction L with
  | nil => simp [wsos, wsosEval, Poly.eval]
  | cons t L ih =>
    simp only [wsos, List.foldr_cons, wsosEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [Poly.eval_add, Poly.eval_scale, Poly.eval_mul, Poly.eval_norm, ih]
    simp only [Mon.eval, Mon.evalFrom, mul_one]; ring

theorem wsosEval_nonneg (env : ℕ → ℝ) (L : List (ℚ × Poly))
    (h : L.all (fun t => decide (0 ≤ t.1)) = true) : 0 ≤ wsosEval env L := by
  induction L with
  | nil => simp [wsosEval]
  | cons t L ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0 : ℝ) ≤ t.1 := by exact_mod_cast h.1
    have := ih h.2
    simp only [wsosEval, List.map_cons, List.sum_cons] at this ⊢
    positivity

theorem gprod_nonneg (env : ℕ → ℝ) (gs : List Poly) (hg : ∀ g ∈ gs, 0 ≤ g.eval env)
    (K : List ℕ) : 0 ≤ (gprod gs K).eval env := by
  induction K with
  | nil => simp [gprod, Poly.eval_const]
  | cons k K ih =>
    simp only [gprod, List.foldr_cons] at ih ⊢
    rw [Poly.eval_mul]
    refine mul_nonneg ?_ ih
    rw [List.getD_eq_getElem?_getD]
    cases hk : gs[k]? with
    | none => simp [Poly.eval_const]
    | some g => exact hg g (List.mem_of_getElem? hk)

theorem rhs_ge_aux (eps : ℚ) (env : ℕ → ℝ) (gs : List Poly)
    (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : ∀ B : List (List ℕ × List (ℚ × Poly)),
    B.all (fun b => b.2.all (fun t => decide (0 ≤ t.1))) = true →
    (eps : ℝ) ≤ (B.foldr (fun b acc => Poly.add (Poly.mul (gprod gs b.1) (wsos b.2)) acc)
      (Poly.const eps)).eval env
  | [], _ => by simp only [List.foldr_nil, Poly.eval_const, le_refl]
  | b :: B, hb => by
    simp only [List.all_cons, Bool.and_eq_true] at hb
    simp only [List.foldr_cons]
    rw [Poly.eval_add, Poly.eval_mul, eval_wsos]
    have := mul_nonneg (gprod_nonneg env gs hg b.1) (wsosEval_nonneg env b.2 hb.1)
    linarith [rhs_ge_aux eps env gs hg B hb.2]

theorem Cert.rhs_ge (c : Cert) (env : ℕ → ℝ) (gs : List Poly)
    (hg : ∀ g ∈ gs, 0 ≤ g.eval env)
    (hb : c.blocks.all (fun b => b.2.all (fun t => decide (0 ≤ t.1))) = true) :
    (c.eps : ℝ) ≤ (c.rhs gs).eval env :=
  rhs_ge_aux c.eps env gs hg c.blocks hb

/-! ### The constraint part `Σ cⱼ g_{kⱼ}` of the multiplier -/

theorem eval_qlinPoly (env : ℕ → ℝ) (gs : List Poly) : ∀ L : List (ℚ × ℕ),
    (qlinPoly gs L).eval env = (L.map fun t => (t.1 : ℝ) * (gs.getD t.2 (Poly.const 1)).eval env).sum
  | [] => by simp [qlinPoly, Poly.eval]
  | t :: L => by
    show (Poly.add (Poly.scale [] t.1 (gs.getD t.2 (Poly.const 1))) (qlinPoly gs L)).eval env = _
    rw [Poly.eval_add, Poly.eval_scale, eval_qlinPoly env gs L]
    simp [Mon.eval, Mon.evalFrom]

theorem qlin_getD_nonneg (env : ℕ → ℝ) (gs : List Poly) (hg : ∀ g ∈ gs, 0 ≤ g.eval env)
    (k : ℕ) : 0 ≤ (gs.getD k (Poly.const 1)).eval env := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : gs[k]? with
  | none => simp [Poly.eval_const]
  | some g => exact hg g (List.mem_of_getElem? hk)

theorem qlinPoly_nonneg (env : ℕ → ℝ) (gs : List Poly) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) :
    ∀ L : List (ℚ × ℕ), L.all (fun t => decide (0 ≤ t.1)) = true →
    0 ≤ (qlinPoly gs L).eval env
  | [], _ => by simp [qlinPoly, Poly.eval]
  | t :: L, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    show 0 ≤ (Poly.add (Poly.scale [] t.1 (gs.getD t.2 (Poly.const 1))) (qlinPoly gs L)).eval env
    rw [Poly.eval_add, Poly.eval_scale]
    have hc : (0 : ℝ) ≤ t.1 := by exact_mod_cast h.1
    have hgk := qlin_getD_nonneg env gs hg t.2
    have := qlinPoly_nonneg env gs hg L h.2
    simp only [Mon.eval, Mon.evalFrom, mul_one]
    nlinarith [mul_nonneg hc hgk]

theorem qlinPos_exists : ∀ L : List (ℚ × ℕ), qlinPos L = true → ∃ t ∈ L, 0 < t.1
  | [], h => by simp [qlinPos] at h
  | t :: L, h => by
    simp only [qlinPos, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨t, List.mem_cons_self, h⟩
    · obtain ⟨u, hu, hpos⟩ := qlinPos_exists L h
      exact ⟨u, List.mem_cons_of_mem _ hu, hpos⟩

/-- If the constraint part vanishes, every listed constraint with positive coefficient
vanishes. -/
theorem qlinPoly_term_zero (env : ℕ → ℝ) (gs : List Poly) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) :
    ∀ L : List (ℚ × ℕ), L.all (fun t => decide (0 ≤ t.1)) = true →
    (qlinPoly gs L).eval env = 0 → ∀ t ∈ L, 0 < t.1 →
    (gs.getD t.2 (Poly.const 1)).eval env = 0
  | [], _, _, t, ht, _ => by simp at ht
  | u :: L, h, hz, t, ht, hpos => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    replace hz : (Poly.add (Poly.scale [] u.1 (gs.getD u.2 (Poly.const 1)))
      (qlinPoly gs L)).eval env = 0 := hz
    rw [Poly.eval_add, Poly.eval_scale] at hz
    simp only [Mon.eval, Mon.evalFrom, mul_one] at hz
    have hc : (0 : ℝ) ≤ u.1 := by exact_mod_cast h.1
    have hgk := qlin_getD_nonneg env gs hg u.2
    have hrest := qlinPoly_nonneg env gs hg L h.2
    have hp := mul_nonneg hc hgk
    have hprod : (u.1 : ℝ) * (gs.getD u.2 (Poly.const 1)).eval env = 0 := by linarith
    have hrest0 : (qlinPoly gs L).eval env = 0 := by linarith
    rcases List.mem_cons.1 ht with rfl | ht
    · have hcpos : (0 : ℝ) < t.1 := by exact_mod_cast hpos
      exact (mul_eq_zero.1 hprod).resolve_left hcpos.ne'
    · exact qlinPoly_term_zero env gs hg L h.2 hrest0 t ht hpos

theorem Mon.evalFrom_eq_zero_of (env : ℕ → ℝ) : ∀ (m : Mon) (k v : ℕ),
    env v = 0 → k ≤ v → 0 < m.getD (v - k) 0 → Mon.evalFrom env k m = 0
  | [], k, v, _, _, h => by simp at h
  | e :: m, k, v, hv, hkv, h => by
    simp only [Mon.evalFrom]
    rcases Nat.eq_or_lt_of_le hkv with rfl | hlt
    · have : 0 < e := by simpa using h
      rw [hv, zero_pow this.ne', zero_mul]
    · have h1 : v - k = (v - (k + 1)) + 1 := by omega
      rw [h1, List.getD_cons_succ] at h
      rw [Mon.evalFrom_eq_zero_of env m (k + 1) v hv (by omega) h, mul_zero]

theorem Poly.eval_eq_zero_of_vanish (env : ℕ → ℝ) (vs : List ℕ)
    (hv : ∀ v ∈ vs, env v = 0) : ∀ p : Poly, Poly.vanishesOnZeroVars p vs = true →
    p.eval env = 0
  | [], _ => rfl
  | t :: p, h => by
    simp only [Poly.vanishesOnZeroVars, List.all_cons, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at h
    have ih := Poly.eval_eq_zero_of_vanish env vs hv p h.2
    simp only [Poly.eval, ih, add_zero]
    rcases h.1 with h0 | ⟨v, hvmem, hve⟩
    · rw [h0]; simp
    · rw [Mon.eval, Mon.evalFrom_eq_zero_of env t.1 0 v (hv v hvmem) (Nat.zero_le _) hve,
        mul_zero]

theorem Poly.eval_filter_nonzero (env : ℕ → ℝ) : ∀ p : Poly,
    Poly.eval env (p.filter (fun t => t.2 != 0)) = p.eval env
  | [] => rfl
  | t :: p => by
    have ih := Poly.eval_filter_nonzero env p
    by_cases h : t.2 = 0
    · have hf : ((t :: p).filter (fun t => t.2 != 0)) = p.filter (fun t => t.2 != 0) := by
        rw [List.filter_cons_of_neg (by simpa using h)]
      rw [hf, ih]; simp [Poly.eval, h]
    · have hf : ((t :: p).filter (fun t => t.2 != 0)) = t :: p.filter (fun t => t.2 != 0) := by
        rw [List.filter_cons_of_pos (by simpa using h)]
      rw [hf]; simp [Poly.eval, ih]

theorem mem_takeWhile_zero : ∀ (l : List ℕ), ∀ x ∈ l.takeWhile (· == 0), x = 0
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    by_cases ha : a = 0
    · rw [List.takeWhile_cons_of_pos (by simpa using ha)] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact mem_takeWhile_zero l x hx
    · rw [List.takeWhile_cons_of_neg (by simpa using ha)] at hx
      simp at hx

theorem Mon.evalFrom_append_zeros (env : ℕ → ℝ) (z : Mon) (hz : ∀ x ∈ z, x = 0) :
    ∀ (m : Mon) (k : ℕ), Mon.evalFrom env k (m ++ z) = Mon.evalFrom env k m
  | [], k => by
    induction z generalizing k with
    | nil => rfl
    | cons a z ih =>
      have ha : a = 0 := hz a List.mem_cons_self
      subst ha
      simp only [List.nil_append, Mon.evalFrom, pow_zero, one_mul]
      exact ih (fun x hx => hz x (List.mem_cons_of_mem _ hx)) (k + 1)
  | e :: m, k => by
    simp only [List.cons_append, Mon.evalFrom, Mon.evalFrom_append_zeros env z hz m (k + 1)]

/-- If `posVar? g = some v` and `g.eval env = 0`, then `env v = 0`. -/
theorem posVar_zero (env : ℕ → ℝ) (g : Poly) (v : ℕ) (h : Poly.posVar? g = some v)
    (hz : g.eval env = 0) : env v = 0 := by
  unfold Poly.posVar? at h
  split at h
  · rename_i m c heq
    split at h
    · rename_i hc
      split at h
      · rename_i rest hrev
        split at h
        · rename_i hrest
          simp only [Option.some.injEq] at h
          subst h
          have hval : g.eval env = (c : ℝ) * m.eval env := by
            rw [← Poly.eval_filter_nonzero env g, heq]
            simp [Poly.eval]
          rw [hval] at hz
          have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
          have hm : m.eval env = 0 := (mul_eq_zero.1 hz).resolve_left hcpos.ne'
          have hsplit : m.reverse = m.reverse.takeWhile (· == 0) ++ (1 :: rest) := by
            rw [← hrev]; exact (List.takeWhile_append_dropWhile).symm
          have hm_eq : m = rest.reverse ++ [1] ++ (m.reverse.takeWhile (· == 0)).reverse := by
            have := congrArg List.reverse hsplit
            simpa [List.reverse_append, List.append_assoc] using this
          have htz : ∀ x ∈ (m.reverse.takeWhile (· == 0)).reverse, x = 0 := by
            intro x hx
            have := mem_takeWhile_zero _ x (List.mem_reverse.1 hx)
            simpa using this
          rw [Mon.eval, hm_eq, List.append_assoc] at hm
          rw [show rest.reverse ++ ([1] ++ (m.reverse.takeWhile (· == 0)).reverse) =
      (rest.reverse ++ [1]) ++ (m.reverse.takeWhile (· == 0)).reverse by simp,
    Mon.evalFrom_append_zeros env _ htz] at hm
          have hrep : rest.reverse = List.replicate rest.reverse.length 0 :=
            List.eq_replicate_iff.2 ⟨rfl, fun x hx => by
              simpa using List.all_eq_true.1 hrest x (List.mem_reverse.1 hx)⟩
          rw [hrep] at hm
          simp only [List.length_reverse] at hm
          rw [show List.replicate rest.length 0 ++ [1] = Mon.var rest.length from rfl] at hm
          have := Mon.eval_var env rest.length
          rw [Mon.eval] at this
          rw [this] at hm
          simpa using hm
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-- The variables listed by `qlinVars?` all vanish when the constraint part of `q` vanishes. -/
theorem qlinVars_zero (env : ℕ → ℝ) (gs : List Poly) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) :
    ∀ (L : List (ℚ × ℕ)) (vs : List ℕ), qlinVars? gs L = some vs →
    L.all (fun t => decide (0 ≤ t.1)) = true → (qlinPoly gs L).eval env = 0 →
    ∀ v ∈ vs, env v = 0
  | [], vs, hvs, _, _, v, hv => by
    simp only [qlinVars?, Option.some.injEq] at hvs
    subst hvs; simp at hv
  | (c, k) :: L, vs, hvs, hall, hz, v, hv => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hz' : (Poly.add (Poly.scale [] c (gs.getD k (Poly.const 1))) (qlinPoly gs L)).eval env = 0 := hz
    rw [Poly.eval_add, Poly.eval_scale] at hz'
    simp only [Mon.eval, Mon.evalFrom, mul_one] at hz'
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast hall.1
    have hgk := qlin_getD_nonneg env gs hg k
    have hrest := qlinPoly_nonneg env gs hg L hall.2
    have hp := mul_nonneg hc hgk
    have hgk0 : (c : ℝ) * (gs.getD k (Poly.const 1)).eval env = 0 := by linarith
    have hrest0 : (qlinPoly gs L).eval env = 0 := by linarith
    unfold qlinVars? at hvs
    by_cases hc0 : c ≤ 0
    · rw [ite_eq_left hc0] at hvs
      exact qlinVars_zero env gs hg L vs hvs hall.2 hrest0 v hv
    · rw [ite_eq_right hc0] at hvs
      have hcpos : 0 < c := lt_of_not_ge hc0
      by_cases hk : k < gs.length
      · rw [ite_eq_left hk] at hvs
        cases hpv : Poly.posVar? (gs.getD k []) with
        | none => rw [hpv] at hvs; simp at hvs
        | some w =>
          rw [hpv] at hvs
          cases hL : qlinVars? gs L with
          | none => rw [hL] at hvs; simp at hvs
          | some vs' =>
            rw [hL] at hvs
            simp only [Option.map_some, Option.some.injEq] at hvs
            subst hvs
            rcases List.mem_cons.1 hv with rfl | hv
            · have hcpos' : (0 : ℝ) < c := by exact_mod_cast hcpos
              have hg0 : (gs.getD k (Poly.const 1)).eval env = 0 :=
                (mul_eq_zero.1 hgk0).resolve_left hcpos'.ne'
              have hgd : gs.getD k (Poly.const 1) = gs.getD k [] := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hk]
                rfl
              rw [hgd] at hg0
              exact posVar_zero env _ _ hpv hg0
            · exact qlinVars_zero env gs hg L vs' hL hall.2 hrest0 v hv
      · rw [ite_eq_right hk] at hvs; simp at hvs

/-- Squares vanish when the multiplier vanishes and `qc = 0`. -/
theorem wsosEval_term_zero (env : ℕ → ℝ) : ∀ L : List (ℚ × Poly),
    L.all (fun t => decide (0 ≤ t.1)) = true → wsosEval env L = 0 →
    ∀ t ∈ L, 0 < t.1 → t.2.eval env = 0
  | [], _, _, t, ht, _ => by simp at ht
  | u :: L, h, hz, t, ht, hpos => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [wsosEval, List.map_cons, List.sum_cons] at hz
    have hu : (0 : ℝ) ≤ u.1 := by exact_mod_cast h.1
    have hrest := wsosEval_nonneg env L h.2
    have h1 : (u.1 : ℝ) * u.2.eval env ^ 2 = 0 := by
      have := mul_nonneg hu (sq_nonneg (u.2.eval env)); simp only [wsosEval] at hrest; linarith
    have h2 : wsosEval env L = 0 := by
      have := mul_nonneg hu (sq_nonneg (u.2.eval env)); simp only [wsosEval] at hrest ⊢; linarith
    rcases List.mem_cons.1 ht with rfl | ht
    · have hcpos : (0 : ℝ) < t.1 := by exact_mod_cast hpos
      have := (mul_eq_zero.1 h1).resolve_left hcpos.ne'
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    · exact wsosEval_term_zero env L h.2 h2 t ht hpos

/-- Soundness, non-strict goals: a checked certificate gives `p ≥ 0`. -/
theorem Cert.nonneg_poly (c : Cert) (p : Poly) (gs : List Poly) (h : c.checkPoly p gs = true)
    (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 ≤ p.eval env := by
  simp only [Cert.checkPoly, Bool.and_eq_true] at h
  obtain ⟨⟨hs, hzero⟩, hr⟩ := h
  simp only [Cert.signsOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hqc, hpos⟩, heps⟩, hq⟩, hb⟩, hql⟩ := hs
  have hz := Poly.eval_eq_zero env _ hr
  rw [Cert.residual, Poly.eval_sub, Poly.eval_mul] at hz
  have hge := c.rhs_ge env gs hg hb
  have hq0 : 0 ≤ (c.qpoly gs).eval env := by
    rw [Cert.qpoly, Poly.eval_add, Poly.eval_add, Poly.eval_const, eval_wsos]
    have h1 : (0 : ℝ) ≤ c.qc := by exact_mod_cast hqc
    have h2 := wsosEval_nonneg env c.qsq hq
    have h3 := qlinPoly_nonneg env gs hg c.qlin hql
    linarith
  by_cases hqpos : 0 < (c.qpoly gs).eval env
  · by_contra hp
    push Not at hp
    have hepsr : (0 : ℝ) ≤ c.eps := by exact_mod_cast heps
    nlinarith
  · -- q = 0
    have hqz : (c.qpoly gs).eval env = 0 := le_antisymm (not_lt.1 hqpos) hq0
    have hepsr : (0 : ℝ) ≤ c.eps := by exact_mod_cast heps
    have heps0 : (c.eps : ℝ) = 0 := by rw [hqz, zero_mul] at hz; linarith
    have hepsq : c.eps = 0 := by exact_mod_cast heps0
    -- qc = 0
    have hqc0 : c.qc = 0 := by
      by_contra hne
      have : 0 < c.qc := lt_of_le_of_ne hqc (Ne.symm hne)
      have h1 : (0 : ℝ) < c.qc := by exact_mod_cast this
      have h2 := wsosEval_nonneg env c.qsq hq
      have h3 := qlinPoly_nonneg env gs hg c.qlin hql
      rw [Cert.qpoly, Poly.eval_add, Poly.eval_add, Poly.eval_const, eval_wsos] at hqz
      linarith
    have hqcz : ((c.qc : ℚ) : ℝ) = 0 := by rw [hqc0]; simp
    have hqlz : (qlinPoly gs c.qlin).eval env = 0 := by
      have h2 := wsosEval_nonneg env c.qsq hq
      have h3 := qlinPoly_nonneg env gs hg c.qlin hql
      rw [Cert.qpoly, Poly.eval_add, Poly.eval_add, Poly.eval_const, eval_wsos] at hqz
      linarith
    -- use zeroOk
    have hnq : ¬ 0 < c.qc := by rw [hqc0]; exact lt_irrefl _
    have hne : ¬ 0 < c.eps := by rw [hepsq]; exact lt_irrefl _
    simp only [Cert.zeroOk, hnq, hne] at hzero
    cases hv : qlinVars? gs c.qlin with
    | none => rw [hv] at hzero; simp at hzero
    | some vs =>
      rw [hv] at hzero
      have hvs := qlinVars_zero env gs hg c.qlin vs hv hql hqlz
      have := Poly.eval_eq_zero_of_vanish env vs hvs p hzero
      linarith

/-- Soundness, strict goals: if `eps > 0`, a checked certificate gives `p > 0`. -/
theorem Cert.pos_poly (c : Cert) (p : Poly) (gs : List Poly) (h : c.checkPoly p gs = true)
    (heps : 0 < c.eps) (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 < p.eval env := by
  simp only [Cert.checkPoly, Bool.and_eq_true] at h
  obtain ⟨⟨hs, hzero⟩, hr⟩ := h
  simp only [Cert.signsOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hqc, hpos⟩, heps0⟩, hq⟩, hb⟩, hql⟩ := hs
  have hz := Poly.eval_eq_zero env _ hr
  rw [Cert.residual, Poly.eval_sub, Poly.eval_mul] at hz
  have hge := c.rhs_ge env gs hg hb
  have hq0 : 0 ≤ (c.qpoly gs).eval env := by
    rw [Cert.qpoly, Poly.eval_add, Poly.eval_add, Poly.eval_const, eval_wsos]
    have h1 : (0 : ℝ) ≤ c.qc := by exact_mod_cast hqc
    have h2 := wsosEval_nonneg env c.qsq hq
    have h3 := qlinPoly_nonneg env gs hg c.qlin hql
    linarith
  have hepsr : (0 : ℝ) < c.eps := by exact_mod_cast heps
  have hqpos : 0 < (c.qpoly gs).eval env := by
    rcases hq0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, zero_mul] at hz; linarith
  by_contra hp
  push Not at hp
  nlinarith

theorem Cert.nonneg (c : Cert) (p : PExpr) (gs : List PExpr) (h : c.check p gs = true)
    (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 ≤ p.eval env := by
  have hg' : ∀ g ∈ gs.map PExpr.toPoly, 0 ≤ g.eval env := by
    intro g hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    rw [PExpr.eval_toPoly]; exact hg e he
  have := c.nonneg_poly _ _ h env hg'
  rwa [PExpr.eval_toPoly] at this

theorem Cert.pos (c : Cert) (p : PExpr) (gs : List PExpr) (h : c.check p gs = true)
    (heps : 0 < c.eps) (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 < p.eval env := by
  have hg' : ∀ g ∈ gs.map PExpr.toPoly, 0 ≤ g.eval env := by
    intro g hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    rw [PExpr.eval_toPoly]; exact hg e he
  have := c.pos_poly _ _ h heps env hg'
  rwa [PExpr.eval_toPoly] at this

end RealFP.SOS
