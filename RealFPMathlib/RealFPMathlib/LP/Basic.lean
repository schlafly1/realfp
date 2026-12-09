/-
Soundness of the exact LP certificates (`docs/LP.md`): `RealFP.LP.check` (in the Mathlib-free
`RealFPLPNative`) proves the goal row at every real point satisfying the rows.

* `RealFP.LP.veval a x = Σᵢ aᵢ xᵢ`, `Row.holds`;
* `RealFP.LP.check_sound`: `check rows g ys = true → (∀ r ∈ rows, r.holds x) → g.holds x`;
* `RealFP.LP.checkL_sound`: the same for reified constraints (`LCons`), used by `realfp_lp`.
-/
import RealFPLPNative
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace RealFP.LP

/-- `Σᵢ aᵢ xᵢ` for a dense coefficient list. -/
noncomputable def veval : List ℚ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: l, x => (a : ℝ) * x 0 + veval l (fun i => x (i + 1))

/-- The row holds at the point `x`. -/
def Row.holds (r : Row) (x : ℕ → ℝ) : Prop :=
  match r.kind with
  | .le => veval r.coef x ≤ r.rhs
  | .lt => veval r.coef x < r.rhs
  | .eq => veval r.coef x = r.rhs

@[simp] theorem veval_nil (x : ℕ → ℝ) : veval [] x = 0 := rfl
@[simp] theorem veval_cons (a : ℚ) (l : List ℚ) (x : ℕ → ℝ) :
    veval (a :: l) x = (a : ℝ) * x 0 + veval l (fun i => x (i + 1)) := rfl

theorem veval_vadd : ∀ (a b : List ℚ) (x : ℕ → ℝ), veval (vadd a b) x = veval a x + veval b x
  | [], b, x => by simp [vadd]
  | _ :: _, [], x => by simp [vadd]
  | p :: a, q :: b, x => by
    simp only [vadd, veval_cons, veval_vadd a b, Rat.cast_add]; ring

theorem veval_vscale (y : ℚ) : ∀ (a : List ℚ) (x : ℕ → ℝ), veval (vscale y a) x = y * veval a x
  | [], x => by simp [vscale]
  | p :: a, x => by
    have := veval_vscale y a (fun i => x (i + 1))
    simp only [vscale, List.map_cons, veval_cons] at this ⊢
    rw [this]; push_cast; ring

theorem veval_of_vzero : ∀ (a : List ℚ) (x : ℕ → ℝ), vzero a = true → veval a x = 0
  | [], _, _ => rfl
  | p :: a, x, h => by
    simp only [vzero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1, veval_of_vzero a _ h.2]

theorem veval_of_veq : ∀ (a b : List ℚ) (x : ℕ → ℝ), veq a b = true → veval a x = veval b x
  | [], b, x, h => by rw [veval_of_vzero b x h]; rfl
  | p :: a, [], x, h => by rw [veval_of_vzero _ x h]; rfl
  | p :: a, q :: b, x, h => by
    simp only [veq, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1, veval_of_veq a b _ h.2]

/-- `veval acc.c x - acc.s` decreases along the combination (strictly once a strict row is used). -/
theorem comb_spec (x : ℕ → ℝ) : ∀ (rs : List Row) (ys : List ℚ) (acc : Acc),
    (∀ r ∈ rs, r.holds x) → signsOk rs ys = true →
    veval (comb rs ys acc).c x - (comb rs ys acc).s ≤ veval acc.c x - acc.s ∧
    ((comb rs ys acc).st = true → acc.st = true ∨
      veval (comb rs ys acc).c x - (comb rs ys acc).s < veval acc.c x - acc.s)
  | [], _, acc, _, _ => by simp [comb]
  | _ :: _, [], acc, _, _ => by simp [comb]
  | r :: rs, y :: ys, acc, hr, hs => by
    simp only [signsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    have ih := comb_spec x rs ys (acc.step r y) (fun r h => hr r (List.mem_cons_of_mem _ h)) hs.2
    have h0 := hr r List.mem_cons_self
    simp only [comb]
    -- one step: `y (a·x - b)` is `≤ 0`, and `< 0` for a strict row with `y > 0`
    have hstep : veval (acc.step r y).c x - (acc.step r y).s =
        veval acc.c x - acc.s + y * (veval r.coef x - r.rhs) := by
      unfold Acc.step
      split_ifs with hy
      · simp [hy]
      · simp only [veval_vadd, veval_vscale, Rat.cast_add, Rat.cast_mul]; ring
    have hle : (y : ℝ) * (veval r.coef x - r.rhs) ≤ 0 := by
      unfold Row.holds at h0
      rcases hk : r.kind with _ | _ | _ <;> rw [hk] at h0 hs
      · have : (0 : ℝ) ≤ y := by exact_mod_cast (hs.1.resolve_left (by decide))
        nlinarith
      · have : (0 : ℝ) ≤ y := by exact_mod_cast (hs.1.resolve_left (by decide))
        nlinarith
      · rw [h0, sub_self, mul_zero]
    have hlt : (acc.step r y).st = true → acc.st = true ∨
        (y : ℝ) * (veval r.coef x - r.rhs) < 0 := by
      intro h
      unfold Acc.step at h
      split_ifs at h with hy0
      · exact Or.inl h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨hk, hy⟩
      · exact Or.inl h
      · right
        unfold Row.holds at h0; rw [hk] at h0
        have : (0 : ℝ) < y := by exact_mod_cast hy
        nlinarith
    rw [hstep] at ih
    refine ⟨by linarith [ih.1], fun h => ?_⟩
    rcases ih.2 h with h' | h'
    · rcases hlt h' with h'' | h''
      · exact Or.inl h''
      · right; linarith [ih.1]
    · right; linarith

/-- Soundness of the exact check. -/
theorem check_sound {rows : List Row} {g : Row} {ys : List ℚ} (h : check rows g ys = true)
    (x : ℕ → ℝ) (hx : ∀ r ∈ rows, r.holds x) : g.holds x := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hs, ha⟩ := h
  have hc := comb_spec x rows ys {} hx hs
  set t := comb rows ys {}
  simp only [veval_nil, Rat.cast_zero, sub_zero] at hc
  have hst : t.st = true → veval t.c x - t.s < 0 := fun h => by
    rcases hc.2 h with h' | h'
    · exact absurd h' (by decide)
    · simpa using h'
  simp only [accOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
  rcases ha with ⟨hv, hk⟩ | ⟨hz, hk⟩
  · have he := veval_of_veq _ _ x hv
    unfold Row.holds
    rcases hg : g.kind with _ | _ | _ <;> rw [hg] at hk <;> simp only [Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hk
    · have : (t.s : ℝ) ≤ g.rhs := by exact_mod_cast hk
      linarith [hc.1]
    · rcases hk with hk | ⟨h1, h2⟩
      · have : (t.s : ℝ) < g.rhs := by exact_mod_cast hk
        linarith [hc.1]
      · have : (t.s : ℝ) ≤ g.rhs := by exact_mod_cast h2
        linarith [hst h1]
  · exfalso
    have he := veval_of_vzero _ x hz
    rcases hk with hk | ⟨h1, h2⟩
    · have : (t.s : ℝ) < 0 := by exact_mod_cast hk
      linarith [hc.1]
    · have : (t.s : ℝ) ≤ 0 := by exact_mod_cast h2
      linarith [hst h1]

/-! ### Reified expressions -/

/-- Value of a reified expression at `x`. -/
noncomputable def LExpr.eval (x : ℕ → ℝ) : LExpr → ℝ
  | .const q => q
  | .var i => x i
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .neg a => - a.eval x
  | .smul q a => q * a.eval x

theorem veval_addAt : ∀ (i : ℕ) (s : ℚ) (l : List ℚ) (x : ℕ → ℝ),
    veval (addAt i s l) x = s * x i + veval l x
  | 0, s, [], x => by simp [addAt]
  | 0, s, a :: l, x => by simp only [addAt, veval_cons, Rat.cast_add]; ring
  | i + 1, s, [], x => by
    simp only [addAt, veval_cons, Rat.cast_zero, zero_mul, zero_add, veval_addAt i s [], veval_nil]
  | i + 1, s, a :: l, x => by
    simp only [addAt, veval_cons, veval_addAt i s l]; ring

theorem LExpr.coefInto_eq (x : ℕ → ℝ) : ∀ (e : LExpr) (s : ℚ) (acc : List ℚ),
    veval (e.coefInto s acc) x = s * (e.eval x - e.constOf) + veval acc x
  | .const q, s, acc => by simp [coefInto, eval, constOf]
  | .var i, s, acc => by simp [coefInto, eval, constOf, veval_addAt]
  | .add a b, s, acc => by
    simp only [coefInto, coefInto_eq x b, coefInto_eq x a, eval, constOf, Rat.cast_add]; ring
  | .sub a b, s, acc => by
    simp only [coefInto, coefInto_eq x b, coefInto_eq x a, eval, constOf, Rat.cast_sub,
      Rat.cast_neg]; ring
  | .neg a, s, acc => by
    simp only [coefInto, coefInto_eq x a, eval, constOf, Rat.cast_neg]; ring
  | .smul q a, s, acc => by
    simp only [coefInto, coefInto_eq x a, eval, constOf, Rat.cast_mul]; ring

theorem LExpr.eval_eq (x : ℕ → ℝ) (e : LExpr) : e.eval x = veval (e.coefInto 1 []) x + e.constOf := by
  rw [coefInto_eq]; simp

/-- A reified constraint holds at `x`. -/
def LCons.holds (c : LCons) (x : ℕ → ℝ) : Prop :=
  match c.kind with
  | .le => c.lhs.eval x ≤ c.rhs.eval x
  | .lt => c.lhs.eval x < c.rhs.eval x
  | .eq => c.lhs.eval x = c.rhs.eval x

theorem LCons.toRow_holds (c : LCons) (x : ℕ → ℝ) : c.toRow.holds x ↔ c.holds x := by
  have h1 := LExpr.eval_eq x c.lhs
  have h2 := LExpr.eval_eq x c.rhs
  have h3 := LExpr.eval_eq x (.sub c.lhs c.rhs)
  simp only [LExpr.eval] at h3
  unfold LCons.toRow LExpr.toRow Row.holds LCons.holds
  rcases c.kind with _ | _ | _ <;> simp only [Rat.cast_neg] <;> constructor <;> intro h <;> linarith

/-- Soundness of the check on reified constraints. -/
theorem checkL_sound {hs : List LCons} {g : LCons} {ys : List ℚ} (h : checkL hs g ys = true)
    (x : ℕ → ℝ) (hx : ∀ c ∈ hs, c.holds x) : g.holds x := by
  refine (LCons.toRow_holds g x).1 (check_sound h x ?_)
  intro r hr
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
  exact (LCons.toRow_holds c x).2 (hx c hc)

end RealFP.LP
