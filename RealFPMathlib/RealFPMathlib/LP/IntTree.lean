/-
Soundness of the interval split trees with extra rows (`RealFPLPITree`, `docs/LP.md` "Split
trees with extra rows"). Standard axioms only.

**Semantics.** The root `D : IntLP` encloses a real LP `(a, b)` (`D.Encl a b`). An extra row
`r : IRow` is an *interval* row; `r.Holds x` says that `x` satisfies *some* real row enclosed by
`r` (real coefficients `f k ∈ [aLoₖ, aHiₖ]`, a real right side `β ∈ [lo, hi]`). Users prove it by
naming their true real row (`IRow.holds_of`), or, for a point row, by `IRow.holds_ofRat_iff`.

**Obligations.** For a predicate `P` on points (the "parent case"; at the root
`fun x => S x ∧ D.inBox x ∧ D.feasibleWith a b x` with the user's model predicate `S`),
`T.Oblig P` asks, at each `splitRows a t rowsL l rowsR r` node, for

* `∀ x, P x → lin a x ≤ t → RowsHold rowsL x` and `∀ x, P x → t ≤ lin a x → RowsHold rowsR x`,

where `P` grows down the tree: a child's case is the parent's case, its split side and (for
`splitRows`) its extra rows. A leaf and a plain `split` ask nothing.

**Easier forms.** `ObligRoot`: each side's rows hold under the root case alone (no path facts);
`rulesOk`: every extra row passes a user Boolean test, checked by `native_decide`, with one user
lemma proving the test sound.

Since `S` is arbitrary, the extra rows may encode facts that are not linear consequences of the
LP (for `S = True` and a linear case, any valid row is already implied by the LP, by duality).
-/
import RealFPLPITree
import RealFPMathlib.LP.Tree
import RealFPMathlib.LP.Interval

namespace RealFP.LP.F

/-! ## Real semantics of interval rows -/

/-- `x` satisfies some real row enclosed by the interval row `r`. -/
def IRow.Holds (r : IRow) (x : ℕ → ℝ) : Prop :=
  ∃ (f : ℕ → ℝ) (β : ℝ), EnclRow r.es f ∧ (r.lo : ℝ) ≤ β ∧ β ≤ (r.hi : ℝ) ∧
    (if r.eq then linA r.es f x = β else linA r.es f x ≤ β)

/-- Every row of `rs` holds at `x`. -/
def RowsHold (rs : List IRow) (x : ℕ → ℝ) : Prop := ∀ r ∈ rs, r.Holds x

/-- A `≤` interval row holds when the user's true real row (enclosed by it) holds. -/
theorem IRow.holds_of {r : IRow} {x : ℕ → ℝ} (f : ℕ → ℝ) (β : ℝ) (hf : EnclRow r.es f)
    (h1 : (r.lo : ℝ) ≤ β) (h2 : β ≤ (r.hi : ℝ)) (he : r.eq = false) (hx : linA r.es f x ≤ β) :
    r.Holds x :=
  ⟨f, β, hf, h1, h2, by simp [he, hx]⟩

/-- An `=` interval row holds when the user's true real equation holds. -/
theorem IRow.holds_of_eq {r : IRow} {x : ℕ → ℝ} (f : ℕ → ℝ) (β : ℝ) (hf : EnclRow r.es f)
    (h1 : (r.lo : ℝ) ≤ β) (h2 : β ≤ (r.hi : ℝ)) (he : r.eq = true) (hx : linA r.es f x = β) :
    r.Holds x :=
  ⟨f, β, hf, h1, h2, by simp [he, hx]⟩

/-! ### Rows from lists of real coefficients

`IRow.holds_of` takes the real coefficients as a function `f : ℕ → ℝ` of the *position* `k` of
an entry of `r.es` (not of its column). `IRow.holds_of_list` takes them as a list `c` in the same
order as `r.es`, with the real row written as a `zipWith` sum. Entries are positional, so a
column may occur more than once in `r.es`: no distinctness hypothesis is needed. -/

/-- Position `k` of `c` (0 past the end). -/
def coeffAt (c : List ℝ) (k : ℕ) : ℝ := c.getD k 0

theorem coeffAt_cons_zero (a : ℝ) (c : List ℝ) : coeffAt (a :: c) 0 = a := rfl

theorem coeffAt_cons_succ (a : ℝ) (c : List ℝ) (k : ℕ) : coeffAt (a :: c) (k + 1) = coeffAt c k :=
  rfl

theorem enclRow_coeffAt : ∀ {es : List (ℕ × ℚ × ℚ)} {c : List ℝ}, c.length = es.length →
    (∀ k (hk : k < es.length) (hk' : k < c.length), ((es[k]).2.1 : ℝ) ≤ c[k]'hk' ∧
      c[k]'hk' ≤ ((es[k]).2.2 : ℝ)) →
    EnclRow es (coeffAt c)
  | [], _, _, _ => trivial
  | p :: es, [], hlen, _ => by simp at hlen
  | p :: es, a :: c, hlen, hc => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    refine ⟨?_, enclRow_coeffAt hlen fun k hk hk2 => ?_⟩
    · have := hc 0 (by simp) (by simp)
      simpa [coeffAt] using this
    · have := hc (k + 1) (by simpa using hk) (by simpa using hk2)
      simpa [coeffAt, List.getElem_cons_succ] using this

theorem linA_coeffAt : ∀ {es : List (ℕ × ℚ × ℚ)} {c : List ℝ} (x : ℕ → ℝ),
    c.length = es.length →
    linA es (coeffAt c) x = (List.zipWith (fun p ck => ck * x p.1) es c).sum
  | [], c, x, hlen => by
    have : c = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst this; simp [linA]
  | p :: es, [], x, hlen => by simp at hlen
  | p :: es, a :: c, x, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [linA, List.zipWith_cons_cons, List.sum_cons]
    rw [show (fun k => coeffAt (a :: c) (k + 1)) = coeffAt c from
      funext (coeffAt_cons_succ a c)]
    rw [linA_coeffAt x hlen, coeffAt_cons_zero]

/-- A `≤` interval row holds when the real coefficients, given as a list `c` in the order of
    `r.es`, lie in their intervals and `Σₖ cₖ x_{jₖ} ≤ β` for a real right side `β` in
    `[r.lo, r.hi]`. -/
theorem IRow.holds_of_list {r : IRow} {x : ℕ → ℝ} (c : List ℝ) (β : ℝ)
    (hlen : c.length = r.es.length)
    (hc : ∀ k (hk : k < r.es.length), ((r.es[k]).2.1 : ℝ) ≤ c[k]'(hlen ▸ hk) ∧
      c[k]'(hlen ▸ hk) ≤ ((r.es[k]).2.2 : ℝ))
    (h1 : (r.lo : ℝ) ≤ β) (h2 : β ≤ (r.hi : ℝ)) (he : r.eq = false)
    (hx : (List.zipWith (fun p ck => ck * x p.1) r.es c).sum ≤ β) : r.Holds x := by
  refine IRow.holds_of (coeffAt c) β (enclRow_coeffAt hlen fun k hk hk' => ?_) h1 h2 he ?_
  · have := hc k hk
    simpa using this
  · rwa [linA_coeffAt x hlen]

/-- An `=` interval row holds when the real coefficients, given as a list `c` in the order of
    `r.es`, lie in their intervals and `Σₖ cₖ x_{jₖ} = β` for a real right side `β` in
    `[r.lo, r.hi]`. -/
theorem IRow.holds_of_list_eq {r : IRow} {x : ℕ → ℝ} (c : List ℝ) (β : ℝ)
    (hlen : c.length = r.es.length)
    (hc : ∀ k (hk : k < r.es.length), ((r.es[k]).2.1 : ℝ) ≤ c[k]'(hlen ▸ hk) ∧
      c[k]'(hlen ▸ hk) ≤ ((r.es[k]).2.2 : ℝ))
    (h1 : (r.lo : ℝ) ≤ β) (h2 : β ≤ (r.hi : ℝ)) (he : r.eq = true)
    (hx : (List.zipWith (fun p ck => ck * x p.1) r.es c).sum = β) : r.Holds x := by
  refine IRow.holds_of_eq (coeffAt c) β (enclRow_coeffAt hlen fun k hk hk' => ?_) h1 h2 he ?_
  · have := hc k hk
    simpa using this
  · rwa [linA_coeffAt x hlen]

theorem rowsHold_nil (x : ℕ → ℝ) : RowsHold [] x := fun _ h => absurd h List.not_mem_nil

theorem rowsHold_cons {r : IRow} {rs : List IRow} {x : ℕ → ℝ} :
    RowsHold (r :: rs) x ↔ r.Holds x ∧ RowsHold rs x := by
  simp [RowsHold]

theorem rowsHold_append {l₁ l₂ : List IRow} {x : ℕ → ℝ} :
    RowsHold (l₁ ++ l₂) x ↔ RowsHold l₁ x ∧ RowsHold l₂ x := by
  simp only [RowsHold, List.mem_append]
  constructor
  · intro h; exact ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩
  · rintro ⟨h1, h2⟩ r (hr | hr)
    · exact h1 r hr
    · exact h2 r hr

theorem rowsHold_singleton {r : IRow} {x : ℕ → ℝ} : RowsHold [r] x ↔ r.Holds x := by
  simp [RowsHold]

/-! ### Point rows -/

theorem linA_ofRat : ∀ (a : List (ℕ × ℚ)) (x : ℕ → ℝ),
    linA (a.map fun p => (p.1, p.2, p.2)) (fun k => ((a.getD k (0, 0)).2 : ℝ)) x = lin a x
  | [], x => by simp [linA, lin]
  | p :: l, x => by
    simp only [List.map_cons, linA, List.getD_cons_zero, List.getD_cons_succ]
    rw [linA_ofRat l x]
    simp [lin]

theorem enclRow_ofRat : ∀ (a : List (ℕ × ℚ)),
    EnclRow (a.map fun p => (p.1, p.2, p.2)) (fun k => ((a.getD k (0, 0)).2 : ℝ))
  | [] => trivial
  | p :: l => by
    simp only [List.map_cons, EnclRow, List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨⟨le_rfl, le_rfl⟩, enclRow_ofRat l⟩

theorem linA_ofRat_eq : ∀ (a : List (ℕ × ℚ)) (f : ℕ → ℝ) (x : ℕ → ℝ),
    EnclRow (a.map fun p => (p.1, p.2, p.2)) f → linA (a.map fun p => (p.1, p.2, p.2)) f x = lin a x
  | [], _, _, _ => by simp [linA, lin]
  | p :: l, f, x, h => by
    simp only [List.map_cons, EnclRow] at h
    obtain ⟨⟨h1, h2⟩, hl⟩ := h
    simp only [List.map_cons, linA]
    rw [linA_ofRat_eq l _ x hl, le_antisymm h2 h1]
    simp [lin]

/-- A point row `a·x ≤ t` holds exactly when `a·x ≤ t`. -/
theorem IRow.holds_ofRat_iff {a : List (ℕ × ℚ)} {t : ℚ} {x : ℕ → ℝ} :
    (IRow.ofRat a t).Holds x ↔ lin a x ≤ t := by
  constructor
  · rintro ⟨f, β, hf, h1, h2, h⟩
    simp only [IRow.ofRat, Bool.false_eq_true, ↓reduceIte] at hf h1 h2 h
    rw [linA_ofRat_eq a f x hf] at h
    exact h.trans h2
  · intro h
    refine ⟨_, (t : ℝ), enclRow_ofRat a, le_rfl, le_rfl, ?_⟩
    simp only [IRow.ofRat, Bool.false_eq_true, ↓reduceIte]
    rw [linA_ofRat]; exact h

namespace IntLP

/-- A row of the root holds at a feasible point of an enclosed real LP (to use root rows in
    obligations). -/
theorem holds_irow {D : IntLP} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {x : ℕ → ℝ} (he : D.Encl a b)
    (hf : D.feasibleWith a b x) {i : ℕ} (hi : i < D.m) : (D.irow i).Holds x := by
  unfold feasibleWith at hf
  exact ⟨a i, b i, (he i hi).1, (he i hi).2.1, (he i hi).2.2, hf i hi⟩

/-- The box bounds of a point of the box. -/
theorem mem_box {D : IntLP} {x : ℕ → ℝ} (h : D.inBox x) {j : ℕ} (hj : j < D.n) :
    (D.l j : ℝ) ≤ x j ∧ x j ≤ (D.u j : ℝ) := by
  unfold inBox at h; exact h j hj

/-! ## Appending rows -/

theorem addRow_m (D : IntLP) (r : IRow) : (D.addRow r).m = D.m + 1 := by
  simp [addRow, m]

theorem addRow_row_lt {D : IntLP} {r : IRow} {i : ℕ} (hi : i < D.m) :
    (D.addRow r).row i = D.row i := by
  have hi' : i < D.rows.size := hi
  simp only [addRow, row, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  simp [Nat.ne_of_lt hi']

theorem addRow_row_m (D : IntLP) (r : IRow) : (D.addRow r).row D.m = r.es := by
  simp [addRow, row, m, Array.getD_eq_getD_getElem?]

theorem addRow_rhs_lt {D : IntLP} {r : IRow} {i : ℕ} (hi : i < D.m) :
    (D.addRow r).rhs.getD i (0, 0) = (D.bLo i, D.bHi i) := by
  simp only [addRow, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_ofFn]
  simp [Nat.ne_of_lt hi, hi]

theorem addRow_rhs_m (D : IntLP) (r : IRow) : (D.addRow r).rhs.getD D.m (0, 0) = (r.lo, r.hi) := by
  simp only [addRow, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_ofFn]
  simp

theorem addRow_bLo_lt {D : IntLP} {r : IRow} {i : ℕ} (hi : i < D.m) :
    (D.addRow r).bLo i = D.bLo i := by
  unfold bLo; rw [addRow_rhs_lt hi]; rfl

theorem addRow_bHi_lt {D : IntLP} {r : IRow} {i : ℕ} (hi : i < D.m) :
    (D.addRow r).bHi i = D.bHi i := by
  unfold bHi; rw [addRow_rhs_lt hi]; rfl

theorem addRow_bLo_m (D : IntLP) (r : IRow) : (D.addRow r).bLo D.m = r.lo := by
  unfold bLo; rw [addRow_rhs_m]

theorem addRow_bHi_m (D : IntLP) (r : IRow) : (D.addRow r).bHi D.m = r.hi := by
  unfold bHi; rw [addRow_rhs_m]

theorem addRow_eq_lt {D : IntLP} {r : IRow} {i : ℕ} (hi : i < D.m) :
    (D.addRow r).eq i = D.eq i := by
  simp only [addRow, eq, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_ofFn]
  simp [Nat.ne_of_lt hi, hi]

theorem addRow_eq_m (D : IntLP) (r : IRow) : (D.addRow r).eq D.m = r.eq := by
  simp only [addRow, eq, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_ofFn]
  simp

theorem inBox_addRow {D : IntLP} {r : IRow} {x : ℕ → ℝ} : (D.addRow r).inBox x ↔ D.inBox x := by
  unfold inBox; rfl

theorem inBox_addRows : ∀ {rs : List IRow} {D : IntLP} {x : ℕ → ℝ},
    (D.addRows rs).inBox x ↔ D.inBox x
  | [], _, _ => Iff.rfl
  | r :: rs, D, _ => (inBox_addRows (rs := rs) (D := D.addRow r)).trans inBox_addRow

/-- Appending a row that holds at `x` keeps `x` feasible for some enclosed real LP. -/
theorem feasible_addRow {D : IntLP} {r : IRow} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {x : ℕ → ℝ}
    (he : D.Encl a b) (hf : D.feasibleWith a b x) (hr : r.Holds x) :
    ∃ a' b', (D.addRow r).Encl a' b' ∧ (D.addRow r).feasibleWith a' b' x := by
  obtain ⟨f, β, hE, h1, h2, hx⟩ := hr
  refine ⟨fun i => if i = D.m then f else a i, fun i => if i = D.m then β else b i, ?_, ?_⟩
  · intro i hi
    rw [addRow_m] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hne : i ≠ D.m := Nat.ne_of_lt hi
      simp only [hne, ↓reduceIte, addRow_row_lt hi, addRow_bLo_lt hi, addRow_bHi_lt hi]
      exact he i hi
    · simp only [↓reduceIte, addRow_row_m, addRow_bLo_m, addRow_bHi_m]
      exact ⟨hE, h1, h2⟩
  · unfold feasibleWith at hf ⊢
    intro i hi
    rw [addRow_m] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hne : i ≠ D.m := Nat.ne_of_lt hi
      simp only [hne, ↓reduceIte, addRow_row_lt hi, addRow_eq_lt hi]
      exact hf i hi
    · simp only [↓reduceIte, addRow_row_m, addRow_eq_m]
      exact hx

theorem feasible_addRows : ∀ (rs : List IRow) {D : IntLP} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    {x : ℕ → ℝ}, D.Encl a b → D.feasibleWith a b x → RowsHold rs x →
    ∃ a' b', (D.addRows rs).Encl a' b' ∧ (D.addRows rs).feasibleWith a' b' x
  | [], _, a, b, _, he, hf, _ => ⟨a, b, he, hf⟩
  | r :: rs, D, _, _, x, he, hf, hr => by
    obtain ⟨a', b', he', hf'⟩ := feasible_addRow he hf (rowsHold_cons.1 hr).1
    exact feasible_addRows rs (D := D.addRow r) he' hf' (rowsHold_cons.1 hr).2

/-- `x` is in the box and satisfies some real LP enclosed by `D`. -/
def Sat (D : IntLP) (x : ℕ → ℝ) : Prop :=
  D.inBox x ∧ ∃ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), D.Encl a b ∧ D.feasibleWith a b x

theorem sat_addRows {D : IntLP} {rs : List IRow} {x : ℕ → ℝ} (h : D.Sat x) (hr : RowsHold rs x) :
    (D.addRows rs).Sat x := by
  obtain ⟨hb, a, b, he, hf⟩ := h
  exact ⟨inBox_addRows.2 hb, feasible_addRows rs he hf hr⟩

theorem sat_addRow {D : IntLP} {r : IRow} {x : ℕ → ℝ} (h : D.Sat x) (hr : r.Holds x) :
    (D.addRow r).Sat x :=
  sat_addRows (rs := [r]) h (rowsHold_singleton.2 hr)

/-! ### LPs built from rows (`IntLP.ofRows`) -/

theorem ofRows_m (n : ℕ) (lo hi : Array ℚ) (rs : Array IRow) :
    (IntLP.ofRows n lo hi rs).m = rs.size := by
  simp [IntLP.ofRows, m]

theorem ofRows_row {n : ℕ} {lo hi : Array ℚ} {rs : Array IRow} {i : ℕ} (hi' : i < rs.size) :
    (IntLP.ofRows n lo hi rs).row i = rs[i].es := by
  simp [IntLP.ofRows, row, Array.getD_eq_getD_getElem?, hi']

theorem ofRows_rhs {n : ℕ} {lo hi : Array ℚ} {rs : Array IRow} {i : ℕ} (hi' : i < rs.size) :
    (IntLP.ofRows n lo hi rs).rhs.getD i (0, 0) = (rs[i].lo, rs[i].hi) := by
  simp [IntLP.ofRows, Array.getD_eq_getD_getElem?, hi']

theorem ofRows_bLo {n : ℕ} {lo hi : Array ℚ} {rs : Array IRow} {i : ℕ} (hi' : i < rs.size) :
    (IntLP.ofRows n lo hi rs).bLo i = rs[i].lo := by
  unfold bLo; rw [ofRows_rhs hi']

theorem ofRows_bHi {n : ℕ} {lo hi : Array ℚ} {rs : Array IRow} {i : ℕ} (hi' : i < rs.size) :
    (IntLP.ofRows n lo hi rs).bHi i = rs[i].hi := by
  unfold bHi; rw [ofRows_rhs hi']

theorem ofRows_eq {n : ℕ} {lo hi : Array ℚ} {rs : Array IRow} {i : ℕ} (hi' : i < rs.size) :
    (IntLP.ofRows n lo hi rs).eq i = rs[i].eq := by
  simp [IntLP.ofRows, eq, Array.getD_eq_getD_getElem?, hi']

open Classical in
/-- Real coefficients of the row `r`, by position `k`: from a witness of `r.Holds x`
    (arbitrary when `r` does not hold at `x`). -/
noncomputable def rowCoeff (r : IRow) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  if h : r.Holds x then Classical.choose h k else 0

open Classical in
/-- Real right side of the row `r`: from a witness of `r.Holds x`. -/
noncomputable def rowRhs (r : IRow) (x : ℕ → ℝ) : ℝ :=
  if h : r.Holds x then Classical.choose (Classical.choose_spec h) else 0

theorem row_spec {r : IRow} {x : ℕ → ℝ} (h : r.Holds x) :
    EnclRow r.es (rowCoeff r x) ∧ (r.lo : ℝ) ≤ rowRhs r x ∧ rowRhs r x ≤ (r.hi : ℝ) ∧
      (if r.eq then linA r.es (rowCoeff r x) x = rowRhs r x
        else linA r.es (rowCoeff r x) x ≤ rowRhs r x) := by
  have hc : rowCoeff r x = Classical.choose h := by
    funext k
    simp only [rowCoeff]
    exact dite_eq_left h
  have hb : rowRhs r x = Classical.choose (Classical.choose_spec h) := dite_eq_left h
  rw [hc, hb]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- **Rows that hold give a satisfied LP**: if `x` is in the box `lo j ≤ x j ≤ hi j`
    (`j < n`) and every row of `rs` holds at `x`, then `x` satisfies `IntLP.ofRows n lo hi rs`. -/
theorem sat_ofRows {n : ℕ} {lo hi : Array ℚ} {rs : Array IRow} {x : ℕ → ℝ}
    (hbox : ∀ j < n, ((lo.getD j 0 : ℚ) : ℝ) ≤ x j ∧ x j ≤ ((hi.getD j 0 : ℚ) : ℝ))
    (hrows : ∀ r ∈ rs, r.Holds x) :
    (IntLP.ofRows n lo hi rs).Sat x := by
  refine ⟨?_, fun i => rowCoeff (rs.getD i default) x, fun i => rowRhs (rs.getD i default) x,
    ?_, ?_⟩
  · unfold inBox
    exact hbox
  · intro i hi'
    rw [ofRows_m] at hi'
    have hget : rs.getD i default = rs[i] := by simp [Array.getD_eq_getD_getElem?, hi']
    obtain ⟨hE, h1, h2, -⟩ := row_spec (r := rs.getD i default) (by rw [hget]; exact hrows _ (by simp))
    rw [ofRows_row hi', ofRows_bLo hi', ofRows_bHi hi', ← hget]
    exact ⟨hE, h1, h2⟩
  · unfold feasibleWith
    intro i hi'
    rw [ofRows_m] at hi'
    have hget : rs.getD i default = rs[i] := by simp [Array.getD_eq_getD_getElem?, hi']
    obtain ⟨-, -, -, hx⟩ := row_spec (r := rs.getD i default) (by rw [hget]; exact hrows _ (by simp))
    rw [ofRows_row hi', ofRows_eq hi', ← hget]
    exact hx

/-- **A checked Farkas vector rules out every satisfied point**: if `D.checkInf y`, no `x`
    satisfies `D` (`IntLP.Sat`). -/
theorem not_sat_of_checkInf {D : IntLP} {y : FloatArray}
    (h : D.checkInf y = true) (x : ℕ → ℝ) : ¬ D.Sat x :=
  fun ⟨hb, _a, _b, he, hf⟩ => infeasible_of_checkInf h he hb hf

/-- **Rows that hold and a checked Farkas vector give `False`**: the form for a leaf whose LP
    is built by `IntLP.ofRows` from rows proved to hold at the point `x`. -/
theorem false_of_checkInf_ofRows {n : ℕ} {lo hi : Array ℚ} {rs : Array IRow}
    {y : FloatArray} (h : (IntLP.ofRows n lo hi rs).checkInf y = true) (x : ℕ → ℝ)
    (hbox : ∀ j < n, ((lo.getD j 0 : ℚ) : ℝ) ≤ x j ∧ x j ≤ ((hi.getD j 0 : ℚ) : ℝ))
    (hrows : ∀ r ∈ rs, r.Holds x) : False :=
  not_sat_of_checkInf h x (sat_ofRows hbox hrows)

theorem sat_childL {D : IntLP} {a : List (ℕ × ℚ)} {t : ℚ} {rs : List IRow} {x : ℕ → ℝ}
    (h : D.Sat x) (ha : lin a x ≤ t) (hr : RowsHold rs x) : (D.childL a t rs).Sat x :=
  sat_addRows (sat_addRow h (IRow.holds_ofRat_iff.2 ha)) hr

theorem sat_childR {D : IntLP} {a : List (ℕ × ℚ)} {t : ℚ} {rs : List IRow} {x : ℕ → ℝ}
    (h : D.Sat x) (ha : (t : ℝ) ≤ lin a x) (hr : RowsHold rs x) : (D.childR a t rs).Sat x := by
  refine sat_addRows (sat_addRow h (IRow.holds_ofRat_iff.2 ?_)) hr
  rw [lin_negForm]; push_cast; linarith

end IntLP

/-! ## Obligations -/

namespace ITree

/-- The user's obligations for the tree `T` under the case predicate `P` (see the module doc):
    at each `splitRows` node, the left rows hold on the left side of the case and the right rows on
    the right side; the case grows by the split side and the extra rows. -/
def Oblig : ((ℕ → ℝ) → Prop) → ITree → Prop
  | _, .leaf _ => True
  | P, .split a t l r =>
    Oblig (fun x => P x ∧ lin a x ≤ t) l ∧ Oblig (fun x => P x ∧ (t : ℝ) ≤ lin a x) r
  | P, .splitRows a t rL l rR r =>
    (∀ x, P x → lin a x ≤ t → RowsHold rL x) ∧
    (∀ x, P x → (t : ℝ) ≤ lin a x → RowsHold rR x) ∧
    Oblig (fun x => P x ∧ lin a x ≤ t ∧ RowsHold rL x) l ∧
    Oblig (fun x => P x ∧ (t : ℝ) ≤ lin a x ∧ RowsHold rR x) r

/-- The obligations as a list, each with the path of the child it belongs to (`false` = left,
    `a·x ≤ t`; `true` = right), in preorder. -/
def obligs : ((ℕ → ℝ) → Prop) → ITree → List (List Bool × Prop)
  | _, .leaf _ => []
  | P, .split a t l r =>
    (obligs (fun x => P x ∧ lin a x ≤ t) l).map (fun o => (false :: o.1, o.2)) ++
    (obligs (fun x => P x ∧ (t : ℝ) ≤ lin a x) r).map (fun o => (true :: o.1, o.2))
  | P, .splitRows a t rL l rR r =>
    ([false], ∀ x, P x → lin a x ≤ t → RowsHold rL x) ::
    ([true], ∀ x, P x → (t : ℝ) ≤ lin a x → RowsHold rR x) ::
    ((obligs (fun x => P x ∧ lin a x ≤ t ∧ RowsHold rL x) l).map (fun o => (false :: o.1, o.2)) ++
     (obligs (fun x => P x ∧ (t : ℝ) ≤ lin a x ∧ RowsHold rR x) r).map (fun o => (true :: o.1, o.2)))

theorem oblig_of_obligs : ∀ (T : ITree) (P : (ℕ → ℝ) → Prop), (∀ o ∈ T.obligs P, o.2) → T.Oblig P
  | .leaf _, _, _ => trivial
  | .split a t l r, P, h => by
    simp only [obligs, List.mem_append, List.mem_map] at h
    exact ⟨oblig_of_obligs l _ fun o ho => h (false :: o.1, o.2) (Or.inl ⟨o, ho, rfl⟩),
      oblig_of_obligs r _ fun o ho => h (true :: o.1, o.2) (Or.inr ⟨o, ho, rfl⟩)⟩
  | .splitRows a t rL l rR r, P, h => by
    simp only [obligs, List.mem_cons, List.mem_append, List.mem_map] at h
    refine ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), ?_, ?_⟩
    · exact oblig_of_obligs l _ fun o ho =>
        h (false :: o.1, o.2) (Or.inr (Or.inr (Or.inl ⟨o, ho, rfl⟩)))
    · exact oblig_of_obligs r _ fun o ho =>
        h (true :: o.1, o.2) (Or.inr (Or.inr (Or.inr ⟨o, ho, rfl⟩)))

/-- **Root form** of the obligations: each `splitRows` side's rows hold for every point of the
    root case `P` on that side of the split (no path facts are used). -/
def ObligRoot (P : (ℕ → ℝ) → Prop) : ITree → Prop
  | .leaf _ => True
  | .split _ _ l r => ObligRoot P l ∧ ObligRoot P r
  | .splitRows a t rL l rR r =>
    (∀ x, P x → lin a x ≤ t → RowsHold rL x) ∧ (∀ x, P x → (t : ℝ) ≤ lin a x → RowsHold rR x) ∧
    ObligRoot P l ∧ ObligRoot P r

theorem oblig_of_root : ∀ (T : ITree) {P Q : (ℕ → ℝ) → Prop}, (∀ x, Q x → P x) →
    T.ObligRoot P → T.Oblig Q
  | .leaf _, _, _, _, _ => trivial
  | .split _ _ l r, _, _, hPQ, h =>
    ⟨oblig_of_root l (fun x hx => hPQ x hx.1) h.1, oblig_of_root r (fun x hx => hPQ x hx.1) h.2⟩
  | .splitRows _ _ _ l _ r, _, _, hPQ, h =>
    ⟨fun x hx ha => h.1 x (hPQ x hx) ha, fun x hx ha => h.2.1 x (hPQ x hx) ha,
      oblig_of_root l (fun x hx => hPQ x hx.1) h.2.2.1,
      oblig_of_root r (fun x hx => hPQ x hx.1) h.2.2.2⟩

/-- **Rule form**: if every extra row passes the user's Boolean test `V` (`rulesOk`) and the test
    is sound (`hV`), the obligations hold. -/
theorem oblig_of_rulesOk {V : List IRow → IRow → Bool} {P : (ℕ → ℝ) → Prop}
    (hV : ∀ ctx r, V ctx r = true → ∀ x, P x → RowsHold ctx x → r.Holds x) :
    ∀ (T : ITree) (ctx : List IRow) {Q : (ℕ → ℝ) → Prop}, (∀ x, Q x → P x ∧ RowsHold ctx x) →
    rulesOk V ctx T = true → T.Oblig Q
  | .leaf _, _, _, _, _ => trivial
  | .split a t l r, ctx, Q, hQ, h => by
    simp only [rulesOk, Bool.and_eq_true] at h
    refine ⟨oblig_of_rulesOk hV l _ ?_ h.1, oblig_of_rulesOk hV r _ ?_ h.2⟩
    · intro x ⟨hx, ha⟩
      exact ⟨(hQ x hx).1, rowsHold_append.2 ⟨(hQ x hx).2,
        rowsHold_singleton.2 (IRow.holds_ofRat_iff.2 ha)⟩⟩
    · intro x ⟨hx, ha⟩
      refine ⟨(hQ x hx).1, rowsHold_append.2 ⟨(hQ x hx).2,
        rowsHold_singleton.2 (IRow.holds_ofRat_iff.2 ?_)⟩⟩
      rw [lin_negForm]; push_cast; linarith
  | .splitRows a t rL l rR r, ctx, Q, hQ, h => by
    simp only [rulesOk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have cL : ∀ x, Q x → lin a x ≤ t → P x ∧ RowsHold (ctx ++ [IRow.ofRat a t]) x :=
      fun x hx ha => ⟨(hQ x hx).1, rowsHold_append.2 ⟨(hQ x hx).2,
        rowsHold_singleton.2 (IRow.holds_ofRat_iff.2 ha)⟩⟩
    have cR : ∀ x, Q x → (t : ℝ) ≤ lin a x →
        P x ∧ RowsHold (ctx ++ [IRow.ofRat (negForm a) (-t)]) x := by
      intro x hx ha
      refine ⟨(hQ x hx).1, rowsHold_append.2 ⟨(hQ x hx).2,
        rowsHold_singleton.2 (IRow.holds_ofRat_iff.2 ?_)⟩⟩
      rw [lin_negForm]; push_cast; linarith
    refine ⟨fun x hx ha r hr => hV _ r (h1 r hr) x (cL x hx ha).1 (cL x hx ha).2,
      fun x hx ha r hr => hV _ r (h2 r hr) x (cR x hx ha).1 (cR x hx ha).2,
      oblig_of_rulesOk hV l _ ?_ h3, oblig_of_rulesOk hV r _ ?_ h4⟩
    · rintro x ⟨hx, ha, hr⟩
      exact ⟨(cL x hx ha).1, rowsHold_append.2 ⟨(cL x hx ha).2, hr⟩⟩
    · rintro x ⟨hx, ha, hr⟩
      exact ⟨(cR x hx ha).1, rowsHold_append.2 ⟨(cR x hx ha).2, hr⟩⟩

/-! ## Soundness -/

/-- Core induction: a passing tree, its obligations, and a case predicate whose points are
    feasible for `D` give an empty case. -/
theorem sound : ∀ (T : ITree) {D : IntLP} {P : (ℕ → ℝ) → Prop}, checkITree D T = true →
    T.Oblig P → (∀ x, P x → D.Sat x) → ∀ x, ¬ P x
  | .leaf _, _, _, h, _, hI, x, hx => by
    obtain ⟨hb, a, b, he, hf⟩ := hI x hx
    exact IntLP.infeasible_of_checkInf h he hb hf
  | .split a t l r, _, _, h, ho, hI, x, hx => by
    simp only [checkITree, Bool.and_eq_true] at h
    rcases le_total (lin a x) (t : ℝ) with ha | ha
    · exact sound l h.1 ho.1
        (fun z hz => IntLP.sat_childL (hI z hz.1) hz.2 (rowsHold_nil z)) x ⟨hx, ha⟩
    · exact sound r h.2 ho.2
        (fun z hz => IntLP.sat_childR (hI z hz.1) hz.2 (rowsHold_nil z)) x ⟨hx, ha⟩
  | .splitRows a t rL l rR r, _, _, h, ho, hI, x, hx => by
    simp only [checkITree, Bool.and_eq_true] at h
    obtain ⟨hoL, hoR, hol, hor⟩ := ho
    rcases le_total (lin a x) (t : ℝ) with ha | ha
    · exact sound l h.1 hol
        (fun z hz => IntLP.sat_childL (hI z hz.1) hz.2.1 hz.2.2) x ⟨hx, ha, hoL x hx ha⟩
    · exact sound r h.2 hor
        (fun z hz => IntLP.sat_childR (hI z hz.1) hz.2.1 hz.2.2) x ⟨hx, ha, hoR x hx ha⟩

end ITree

namespace IntLP

/-- **Split trees with extra rows** (main form): for the user's model predicate `S`, if the tree
    checks and the obligations hold (`ITree.Oblig`, under the root case
    `S x ∧ D.inBox x ∧ D.feasibleWith a b x`), no point of the model is in the box and satisfies
    the real LP `(a, b)` enclosed by `D`. -/
theorem not_exists_of_checkITree_on {D : IntLP} {T : ITree} (h : checkITree D T = true)
    (S : (ℕ → ℝ) → Prop) :
    ∀ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), D.Encl a b →
      T.Oblig (fun x => S x ∧ D.inBox x ∧ D.feasibleWith a b x) →
      ¬ ∃ x, S x ∧ D.inBox x ∧ D.feasibleWith a b x :=
  fun a b he ho ⟨x, hx⟩ => ITree.sound T h ho (fun _ hz => ⟨hz.2.1, a, b, he, hz.2.2⟩) x hx

/-- **Split trees with extra rows**, without a model predicate (the shape of
    `not_exists_of_checkInf` plus the obligations). Useful when the tree has only plain splits, or
    when the extra rows have interval or real data the user wants as named case facts. -/
theorem not_exists_of_checkITree {D : IntLP} {T : ITree} (h : checkITree D T = true) :
    ∀ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), D.Encl a b →
      T.Oblig (fun x => D.inBox x ∧ D.feasibleWith a b x) →
      ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x :=
  fun a b he ho ⟨x, hx⟩ => ITree.sound T h ho (fun _ hz => ⟨hz.1, a, b, he, hz.2⟩) x hx

/-- **Root form**: each extra row is valid on its side of its split for every point of the root
    case (model, box and root rows), whatever the path. -/
theorem not_exists_of_checkITree_root {D : IntLP} {T : ITree} (h : checkITree D T = true)
    (S : (ℕ → ℝ) → Prop) :
    ∀ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), D.Encl a b →
      T.ObligRoot (fun x => S x ∧ D.inBox x ∧ D.feasibleWith a b x) →
      ¬ ∃ x, S x ∧ D.inBox x ∧ D.feasibleWith a b x :=
  fun a b he ho => not_exists_of_checkITree_on h S a b he (ITree.oblig_of_root T (fun _ hx => hx) ho)

/-- **Rule form**: every extra row passes the Boolean test `V ctx r` (`rulesOk V [] T`, closed by
    `native_decide` like the tree check), and the test is sound: a row that passes holds at every
    point of the root case where the path rows `ctx` above it hold. -/
theorem not_exists_of_checkITree_rules {D : IntLP} {T : ITree} (h : checkITree D T = true)
    {V : List IRow → IRow → Bool} (hr : rulesOk V [] T = true) (S : (ℕ → ℝ) → Prop) :
    ∀ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), D.Encl a b →
      (∀ ctx r, V ctx r = true → ∀ x, S x → D.inBox x → D.feasibleWith a b x →
        RowsHold ctx x → r.Holds x) →
      ¬ ∃ x, S x ∧ D.inBox x ∧ D.feasibleWith a b x := by
  intro a b he hV
  refine not_exists_of_checkITree_on h S a b he
    (ITree.oblig_of_rulesOk (P := fun x => S x ∧ D.inBox x ∧ D.feasibleWith a b x)
      (fun ctx r hv x hx hc => hV ctx r hv x hx.1 hx.2.1 hx.2.2 hc) T [] ?_ hr)
  intro x hx
  exact ⟨hx, rowsHold_nil x⟩

end IntLP

end RealFP.LP.F
