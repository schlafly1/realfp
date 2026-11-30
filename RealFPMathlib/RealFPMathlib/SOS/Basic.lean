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
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace RealFP.SOS

/-- Reified real polynomial expression: rational constants, variables `x_i`, `+ - * ^`. -/
inductive PExpr where
  | const (q : ℚ)
  | var (i : ℕ)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | mul (a b : PExpr)
  | neg (a : PExpr)
  | pow (a : PExpr) (n : ℕ)
  deriving Repr, Inhabited

/-- Value of a `PExpr` at the point `env`. -/
def PExpr.eval (env : ℕ → ℝ) : PExpr → ℝ
  | .const q => (q : ℝ)
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .neg a => -a.eval env
  | .pow a n => a.eval env ^ n

/-! ### Monomials: exponent lists `[e₀, e₁, …]` meaning `x₀^e₀ x₁^e₁ ⋯` -/

abbrev Mon := List ℕ

/-- Value of a monomial whose first exponent belongs to variable `k`. -/
def Mon.evalFrom (env : ℕ → ℝ) : ℕ → Mon → ℝ
  | _, [] => 1
  | k, e :: m => env k ^ e * Mon.evalFrom env (k + 1) m

def Mon.eval (env : ℕ → ℝ) (m : Mon) : ℝ := Mon.evalFrom env 0 m

def Mon.mul : Mon → Mon → Mon
  | [], n => n
  | m, [] => m
  | a :: m, b :: n => (a + b) :: Mon.mul m n

/-- Lexicographic order (only used to keep polynomials sorted; soundness does not need it). -/
def Mon.cmp : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: m, b :: n => if a < b then .lt else if b < a then .gt else Mon.cmp m n

/-- The monomial `x_i`. -/
def Mon.var (i : ℕ) : Mon := List.replicate i 0 ++ [1]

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

/-! ### Sparse polynomials: lists of `(monomial, coefficient)` -/

abbrev Poly := List (Mon × ℚ)

def Poly.eval (env : ℕ → ℝ) : Poly → ℝ
  | [] => 0
  | t :: p => (t.2 : ℝ) * t.1.eval env + Poly.eval env p

/-- Add the term `c · m`, keeping the list sorted and merging equal monomials. -/
def Poly.ins (m : Mon) (c : ℚ) : Poly → Poly
  | [] => if c = 0 then [] else [(m, c)]
  | t :: p =>
    match Mon.cmp m t.1 with
    | .lt => if c = 0 then t :: p else (m, c) :: t :: p
    | .gt => t :: Poly.ins m c p
    | .eq => if m = t.1 then (if c + t.2 = 0 then p else (t.1, c + t.2) :: p)
             else t :: Poly.ins m c p

/-- Merge two sorted polynomials (`fuel` bounds the recursion; when it runs out the rest is
appended, which keeps the value, so soundness never depends on the fuel being enough). -/
def Poly.merge : ℕ → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | f + 1, a :: p, b :: q =>
    match Mon.cmp a.1 b.1 with
    | .lt => a :: Poly.merge f p (b :: q)
    | .gt => b :: Poly.merge f (a :: p) q
    | .eq => if a.1 = b.1 then (if a.2 + b.2 = 0 then Poly.merge f p q
               else (a.1, a.2 + b.2) :: Poly.merge f p q)
             else a :: b :: Poly.merge f p q

def Poly.add (p q : Poly) : Poly := Poly.merge (p.length + q.length) p q

/-- Sort and merge an arbitrary term list (insertion). -/
def Poly.norm (p : Poly) : Poly := p.foldr (fun t acc => Poly.ins t.1 t.2 acc) []

/-- `c · m · q` (multiplying by a monomial keeps the lexicographic order). -/
def Poly.scale (m : Mon) (c : ℚ) (q : Poly) : Poly :=
  if c = 0 then [] else q.map fun t => (Mon.mul m t.1, c * t.2)

def Poly.mul (p q : Poly) : Poly := p.foldr (fun t acc => Poly.add (Poly.scale t.1 t.2 q) acc) []

def Poly.const (c : ℚ) : Poly := Poly.ins [] c []

def Poly.neg (p : Poly) : Poly := p.map fun t => (t.1, -t.2)

def Poly.sub (p q : Poly) : Poly := Poly.add p (Poly.neg q)

def Poly.pow (p : Poly) : ℕ → Poly
  | 0 => Poly.const 1
  | n + 1 => Poly.mul (Poly.pow p n) p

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

/-- Sparse polynomial of a `PExpr`. -/
def PExpr.toPoly : PExpr → Poly
  | .const q => Poly.const q
  | .var i => [(Mon.var i, 1)]
  | .add a b => Poly.add a.toPoly b.toPoly
  | .sub a b => Poly.sub a.toPoly b.toPoly
  | .mul a b => Poly.mul a.toPoly b.toPoly
  | .neg a => Poly.neg a.toPoly
  | .pow a n => Poly.pow a.toPoly n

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

/-! ### Weighted sums of squares and certificates -/

/-- `Σ dᵢ lᵢ²`. -/
def wsos (L : List (ℚ × Poly)) : Poly :=
  L.foldr (fun t acc => Poly.add (Poly.scale [] t.1 (Poly.mul (Poly.norm t.2) (Poly.norm t.2))) acc) []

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

/-- Product of the constraints with indices in `K` (an index past the end counts as `1`). -/
def gprod (gs : List Poly) (K : List ℕ) : Poly :=
  K.foldr (fun k acc => Poly.mul (gs.getD k (Poly.const 1)) acc) (Poly.const 1)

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

/-- An SOS / Positivstellensatz certificate (see the module docstring). -/
structure Cert where
  /-- Constant part of the multiplier `q` (must be `> 0`). -/
  qc : ℚ := 1
  /-- Squares of the multiplier: `q = qc + Σ dᵢ lᵢ²`. -/
  qsq : List (ℚ × Poly) := []
  /-- Constant slack: `q · p = eps + …` (`eps > 0` proves `p > 0`). -/
  eps : ℚ := 0
  /-- Blocks `(K, σ_K)`: `q · p = eps + Σ g_K σ_K`. -/
  blocks : List (List ℕ × List (ℚ × Poly))
  deriving Repr, Inhabited

def Cert.qpoly (c : Cert) : Poly := Poly.add (Poly.const c.qc) (wsos c.qsq)

def Cert.rhs (c : Cert) (gs : List Poly) : Poly :=
  c.blocks.foldr (fun b acc => Poly.add (Poly.mul (gprod gs b.1) (wsos b.2)) acc)
    (Poly.const c.eps)

/-- The residual `q · p - (eps + Σ g_K σ_K)` (it must be the zero polynomial). -/
def Cert.residual (c : Cert) (p : Poly) (gs : List Poly) : Poly :=
  Poly.sub (Poly.mul c.qpoly p) (c.rhs gs)

/-- Signs (`qc > 0`, `eps ≥ 0`, all weights `≥ 0`). -/
def Cert.signsOk (c : Cert) : Bool :=
  decide (0 < c.qc) && decide (0 ≤ c.eps) && c.qsq.all (fun t => decide (0 ≤ t.1)) &&
    c.blocks.all (fun b => b.2.all (fun t => decide (0 ≤ t.1)))

/-- The exact check on sparse polynomials. -/
def Cert.checkPoly (c : Cert) (p : Poly) (gs : List Poly) : Bool :=
  c.signsOk && (c.residual p gs).all (fun t => t.2 == 0)

/-- The exact check, for a goal `0 ≤ p` under hypotheses `0 ≤ g` for `g ∈ gs`. -/
def Cert.check (c : Cert) (p : PExpr) (gs : List PExpr) : Bool :=
  c.checkPoly p.toPoly (gs.map PExpr.toPoly)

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

/-- Soundness: a checked certificate gives `p ≥ 0`, and `p > 0` when `eps > 0`. -/
theorem Cert.sound_poly (c : Cert) (p : Poly) (gs : List Poly) (h : c.checkPoly p gs = true)
    (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) :
    (c.eps : ℝ) ≤ c.qpoly.eval env * p.eval env ∧ 0 < c.qpoly.eval env ∧ (0 : ℝ) ≤ c.eps := by
  simp only [Cert.checkPoly, Cert.signsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hqc, heps⟩, hq⟩, hb⟩, hr⟩ := h
  have hz := Poly.eval_eq_zero env _ hr
  rw [Cert.residual, Poly.eval_sub, Poly.eval_mul] at hz
  have hge := c.rhs_ge env gs hg hb
  have hqpos : 0 < c.qpoly.eval env := by
    rw [Cert.qpoly, Poly.eval_add, Poly.eval_const, eval_wsos]
    have : (0 : ℝ) < c.qc := by exact_mod_cast hqc
    linarith [wsosEval_nonneg env c.qsq hq]
  refine ⟨by linarith, hqpos, by exact_mod_cast heps⟩

theorem Cert.nonneg (c : Cert) (p : PExpr) (gs : List PExpr) (h : c.check p gs = true)
    (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 ≤ p.eval env := by
  have hg' : ∀ g ∈ gs.map PExpr.toPoly, 0 ≤ g.eval env := by
    intro g hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    rw [PExpr.eval_toPoly]; exact hg e he
  obtain ⟨h1, h2, h3⟩ := c.sound_poly _ _ h env hg'
  rw [PExpr.eval_toPoly] at h1
  rcases le_or_gt 0 (p.eval env) with hp | hp
  · exact hp
  · nlinarith

theorem Cert.pos (c : Cert) (p : PExpr) (gs : List PExpr) (h : c.check p gs = true)
    (heps : 0 < c.eps) (env : ℕ → ℝ) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) : 0 < p.eval env := by
  have hg' : ∀ g ∈ gs.map PExpr.toPoly, 0 ≤ g.eval env := by
    intro g hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    rw [PExpr.eval_toPoly]; exact hg e he
  obtain ⟨h1, h2, -⟩ := c.sound_poly _ _ h env hg'
  rw [PExpr.eval_toPoly] at h1
  have : (0 : ℝ) < c.eps := by exact_mod_cast heps
  rcases lt_or_ge 0 (p.eval env) with hp | hp
  · exact hp
  · nlinarith

end RealFP.SOS
