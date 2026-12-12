/-
Interval split trees with extra rows (`docs/LP.md`, "Split trees with extra rows").

The root LP `sq`: `x₀ + x₁ ≥ 3/2` on `[0, 1]²` (feasible, e.g. at `(1, 1)`). The model `S` adds
two nonlinear facts the LP does not know: `x₀ x₁ ≤ 1/5` and `x₁ ≤ 1/2 + x₀²`. The tree splits on
`x₀ ≤ 1/2 | x₀ ≥ 1/2` and adds one case fact to each child:

* left (`x₀ ≤ 1/2`): `x₁ ≤ 3/4` (from `x₁ ≤ 1/2 + x₀² ≤ 3/4`);
* right (`x₀ ≥ 1/2`): `x₁ ≤ 2/5` (from `x₁/2 ≤ x₀ x₁ ≤ 1/5`).

Each child is infeasible only thanks to its extra row (without it, `(1/2, 1)` resp. `(1, 1)` is
feasible). The checker verifies the leaf Farkas vectors; the two obligations are proved here.
-/
import RealFPMathlib.LP.IntTreeTactic
import Mathlib.Tactic.IntervalCases   -- was imported transitively before the LP import trimming

namespace RealFP.Examples.LPITree

open RealFP.LP.F

/-- `-x₀ - x₁ ≤ -3/2` on `[0, 1]²`. -/
def sq : IntLP where
  n := 2
  rows := #[[(0, -1, -1), (1, -1, -1)]]
  rhs := #[(-3/2, -3/2)]
  isEq := #[false]
  lo := #[0, 0]
  hi := #[1, 1]

/-- The model. -/
def S (x : ℕ → ℝ) : Prop := x 0 * x 1 ≤ 1/5 ∧ x 1 ≤ 1/2 + x 0 ^ 2

/-- The tree (leaf vectors: root row, split row, extra row). -/
def sqTree : ITree :=
  .splitRows [(0, 1)] (1/2)
    [IRow.ofRat [(1, 1)] (3/4)]
    (.leaf (parseFloats "3ff0000000000000 3ff0000000000000 3ff0000000000000"))
    [IRow.ofRat [(1, 1)] (2/5)]
    (.leaf (parseFloats "3ff0000000000000 0000000000000000 3ff0000000000000"))

/-- The same tree as a `realfp-ilpt-cert 1` certificate. -/
def sqCert : String := "realfp-ilpt-cert 1
splitrows 1/2 0:1
rowL le 3/4 1:1
rowR le 2/5 1:1
y 3ff0000000000000 3ff0000000000000 3ff0000000000000
y 3ff0000000000000 0000000000000000 3ff0000000000000
"

theorem sq_check : checkITree sq sqTree = true := by native_decide

theorem box0 {x : ℕ → ℝ} (hb : sq.inBox x) : 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  have := IntLP.mem_box hb (j := 0) (by decide)
  simpa [sq, IntLP.l, IntLP.u] using this

theorem box1 {x : ℕ → ℝ} (hb : sq.inBox x) : 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  have := IntLP.mem_box hb (j := 1) (by decide)
  simpa [sq, IntLP.l, IntLP.u] using this

/-- Left obligation: `x₀ ≤ 1/2 → x₁ ≤ 3/4` on the model. -/
theorem oblL {P : (ℕ → ℝ) → Prop} (hP : ∀ x, P x → S x ∧ sq.inBox x) :
    ∀ x, P x → lin [(0, 1)] x ≤ ((1/2 : ℚ) : ℝ) → RowsHold [IRow.ofRat [(1, 1)] (3/4)] x := by
  intro x hx ha
  obtain ⟨⟨_, h2⟩, hb⟩ := hP x hx
  have h0 := (box0 hb).1
  refine rowsHold_singleton.2 (IRow.holds_ofRat_iff.2 ?_)
  simp [lin] at ha ⊢
  nlinarith

/-- Right obligation: `x₀ ≥ 1/2 → x₁ ≤ 2/5` on the model. -/
theorem oblR {P : (ℕ → ℝ) → Prop} (hP : ∀ x, P x → S x ∧ sq.inBox x) :
    ∀ x, P x → ((1/2 : ℚ) : ℝ) ≤ lin [(0, 1)] x → RowsHold [IRow.ofRat [(1, 1)] (2/5)] x := by
  intro x hx ha
  obtain ⟨⟨h1, _⟩, hb⟩ := hP x hx
  have h0 := (box1 hb).1
  refine rowsHold_singleton.2 (IRow.holds_ofRat_iff.2 ?_)
  simp [lin] at ha ⊢
  nlinarith [mul_le_mul_of_nonneg_right ha h0]

/-- The main theorem, directly. -/
theorem sq_inf : ∀ a b, sq.Encl a b → ¬ ∃ x, S x ∧ sq.inBox x ∧ sq.feasibleWith a b x := by
  intro a b he
  refine IntLP.not_exists_of_checkITree_on sq_check S a b he ⟨?_, ?_, trivial, trivial⟩
  · exact oblL fun _ hx => ⟨hx.1, hx.2.1⟩
  · exact oblR fun _ hx => ⟨hx.1, hx.2.1⟩

/-- The tactic, tree in the goal. -/
theorem sq_tac1 : ∀ a b, sq.Encl a b →
    sqTree.Oblig (fun x => S x ∧ sq.inBox x ∧ sq.feasibleWith a b x) →
    ¬ ∃ x, S x ∧ sq.inBox x ∧ sq.feasibleWith a b x := by
  realfp_lp

/-- The tactic from the certificate: it checks the tree and leaves the two obligations. -/
theorem sq_tac2 : ∀ a b, sq.Encl a b → ¬ ∃ x, S x ∧ sq.inBox x ∧ sq.feasibleWith a b x := by
  realfp_lp (cert := "realfp-ilpt-cert 1
splitrows 1/2 0:1
rowL le 3/4 1:1
rowR le 2/5 1:1
y 3ff0000000000000 3ff0000000000000 3ff0000000000000
y 3ff0000000000000 0000000000000000 3ff0000000000000
")
  · exact oblL fun _ hx => ⟨hx.1, hx.2.1⟩
  · exact oblR fun _ hx => ⟨hx.1, hx.2.1⟩

/-- Root form (each row valid under the root case and its split side). -/
theorem sq_root : ∀ a b, sq.Encl a b → ¬ ∃ x, S x ∧ sq.inBox x ∧ sq.feasibleWith a b x :=
  fun a b he => IntLP.not_exists_of_checkITree_root sq_check S a b he
    ⟨oblL fun _ hx => ⟨hx.1, hx.2.1⟩, oblR fun _ hx => ⟨hx.1, hx.2.1⟩, trivial, trivial⟩

/-! ### Rule form: a Boolean test on the rows plus one soundness lemma

For many trees (Flyspeck-sized), the extra rows come from a few families; a Boolean test `V` says
which family a row belongs to (from the path rows `ctx` above it), `native_decide` checks it on
every row, and one lemma proves the families valid. -/

/-- The two families of this example. -/
def V (ctx : List IRow) (r : IRow) : Bool :=
  (decide (r = IRow.ofRat [(1, 1)] (3/4)) && decide (IRow.ofRat [(0, 1)] (1/2) ∈ ctx)) ||
  (decide (r = IRow.ofRat [(1, 1)] (2/5)) && decide (IRow.ofRat (negForm [(0, 1)]) (-(1/2)) ∈ ctx))

theorem sq_rules_ok : rulesOk V [] sqTree = true := by native_decide

theorem V_sound : ∀ ctx r, V ctx r = true → ∀ x, S x → sq.inBox x → RowsHold ctx x → r.Holds x := by
  intro ctx r hv x hS hb hc
  simp only [V, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · have ha := IRow.holds_ofRat_iff.1 (hc _ hm)
    exact (rowsHold_singleton.1 (oblL (P := fun x => S x ∧ sq.inBox x) (fun _ h => h) x ⟨hS, hb⟩ ha))
  · have ha := IRow.holds_ofRat_iff.1 (hc _ hm)
    rw [lin_negForm] at ha
    have ha' : ((1/2 : ℚ) : ℝ) ≤ lin [(0, 1)] x := by push_cast at ha ⊢; linarith
    exact (rowsHold_singleton.1 (oblR (P := fun x => S x ∧ sq.inBox x) (fun _ h => h) x ⟨hS, hb⟩ ha'))

theorem sq_rules : ∀ a b, sq.Encl a b → ¬ ∃ x, S x ∧ sq.inBox x ∧ sq.feasibleWith a b x :=
  fun a b he => IntLP.not_exists_of_checkITree_rules sq_check sq_rules_ok S a b he
    fun ctx r hv x hS hb _ hc => V_sound ctx r hv x hS hb hc

/-! ### The statement about reals -/

theorem no_point : ¬ ∃ x : ℕ → ℝ, (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∧
    3/2 ≤ x 0 + x 1 ∧ x 0 * x 1 ≤ 1/5 ∧ x 1 ≤ 1/2 + x 0 ^ 2 := by
  rintro ⟨x, ⟨h0, h1, h2, h3⟩, hs, hS⟩
  refine sq_inf (fun _ _ => -1) (fun _ => -3/2) ?_ ⟨x, hS, ?_, ?_⟩
  · intro i hi
    have : i = 0 := by simp [IntLP.m, sq] at hi; omega
    subst this
    simp [sq, IntLP.row, IntLP.bLo, IntLP.bHi, EnclRow]
  · unfold IntLP.inBox
    intro j hj
    have : j < 2 := hj
    interval_cases j <;> simp [sq, IntLP.l, IntLP.u] <;> constructor <;> assumption
  · unfold IntLP.feasibleWith
    intro i hi
    have : i = 0 := by simp [IntLP.m, sq] at hi; omega
    subst this
    simp [sq, IntLP.row, IntLP.eq, linA]
    linarith

/-! ### Rejections -/

/-- The certificate parses to the same tree (same text). -/
example : ((parseITree? sqCert).map ITree.toText) = some sqTree.toText := by native_decide

/-- The leaf bounds (both negative). -/
example : (itreeBounds sq sqTree).all (· < 0) = true := by native_decide

/-- A wrong (too weak) extra row: `x₁ ≤ 3/5` on the right does not make the leaf infeasible. -/
example : checkITree sq (.splitRows [(0, 1)] (1/2)
    [IRow.ofRat [(1, 1)] (3/4)]
    (.leaf (parseFloats "3ff0000000000000 3ff0000000000000 3ff0000000000000"))
    [IRow.ofRat [(1, 1)] (3/5)]
    (.leaf (parseFloats "3ff0000000000000 0000000000000000 3ff0000000000000"))) = false := by
  native_decide

/-- A bad dual: the right leaf without the extra row's multiplier. -/
example : checkITree sq (.splitRows [(0, 1)] (1/2)
    [IRow.ofRat [(1, 1)] (3/4)]
    (.leaf (parseFloats "3ff0000000000000 3ff0000000000000 3ff0000000000000"))
    [IRow.ofRat [(1, 1)] (2/5)]
    (.leaf (parseFloats "3ff0000000000000 0000000000000000 0000000000000000"))) = false := by
  native_decide

/-- Without the extra rows (a plain split), the same vectors (truncated) fail. -/
example : checkITree sq (.split [(0, 1)] (1/2)
    (.leaf (parseFloats "3ff0000000000000 3ff0000000000000"))
    (.leaf (parseFloats "3ff0000000000000 0000000000000000"))) = false := by
  native_decide

/-- A row family test that rejects the left row (wrong context) fails `rulesOk`. -/
example : rulesOk (fun ctx r => decide (r = IRow.ofRat [(1, 1)] (3/4)) &&
    decide (IRow.ofRat (negForm [(0, 1)]) (-(1/2)) ∈ ctx)) [] sqTree = false := by
  native_decide

end RealFP.Examples.LPITree
