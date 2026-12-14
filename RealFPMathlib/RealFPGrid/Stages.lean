import RealFPGrid.Pass

/-! # RealFP.Grid: composing certificate stages (docs/stages.md)

A proof by exhaustion often runs in **stages**: stage 0 starts on the whole domain and leaves some
boxes open; stage 1 starts on (a superset of) those boxes, possibly with a different problem (other
atoms, other goal constants, other tables), and so on; the last stage leaves nothing open. This
file composes such stages into one statement on the whole domain, generically (no floating point,
no particular problem):

* `Stage X`: a domain `dom`, a claim `claim`, a remainder `rest` and the proof `valid` that every
  point of `dom` satisfies `claim` or lies in `rest`.
* `Linked Ss`: stage `k`'s remainder lies in stage `k + 1`'s domain, and the last stage's remainder
  is empty.
* `stages_sound`: if the stages are linked and every stage's claim implies the common target `Q` on
  that stage's domain, then `Q` holds on stage 0's domain.

For box certificates over a split system (`SplitSys`):

* `chainOpen`: a chain of passes (as `chainLeaves`) whose last pass may keep open leaves; it returns
  the closed leaves and the remaining open boxes.
* `chainOpen_sound`: a property of every closed leaf box holds at every root point, unless the
  point lies in a remaining open box. `chainOpen_of_chainLeaves`: a complete chain is the special
  case with no open box left.
* `boxStage`: a checked `chainOpen` as a `Stage` (domain = union of the roots, remainder = union of
  the open boxes).
* `rest_sub_dom_of_mem` / `rest_sub_dom_of_all`: the decidable link condition: every open box of
  stage `k` is literally one of stage `k + 1`'s roots. -/

namespace RealFP.Grid

universe u

/-- A certified stage over points `X`: on `dom`, `claim` holds or the point is in `rest`. -/
structure Stage (X : Type u) where
  dom : X → Prop
  claim : X → Prop
  rest : X → Prop
  valid : ∀ x, dom x → claim x ∨ rest x

variable {X : Type u}

/-- Consecutive stages are linked: each remainder lies in the next domain; the last stage leaves
nothing (the empty list is linked vacuously). -/
def Linked : List (Stage X) → Prop
  | [] => True
  | [S] => ∀ x, ¬ S.rest x
  | S :: T :: Ss => (∀ x, S.rest x → T.dom x) ∧ Linked (T :: Ss)

/-- **Composition of stages.** Linked stages whose claims each imply the target `Q` (on their own
domains) prove `Q` on the first stage's domain. -/
theorem stages_sound (Q : X → Prop) :
    ∀ (S : Stage X) (Ss : List (Stage X)), Linked (S :: Ss) →
      (∀ R ∈ S :: Ss, ∀ x, R.dom x → R.claim x → Q x) →
      ∀ x, S.dom x → Q x := by
  intro S Ss
  induction Ss generalizing S with
  | nil =>
    intro hL hQ x hx
    rcases S.valid x hx with h | h
    · exact hQ S (List.mem_singleton_self _) x hx h
    · exact absurd h (hL x)
  | cons T Ss ih =>
    intro hL hQ x hx
    rcases S.valid x hx with h | h
    · exact hQ S (List.mem_cons_self ..) x hx h
    · exact ih T hL.2 (fun R hR => hQ R (List.mem_cons_of_mem _ hR)) x (hL.1 x h)

/-- **Composition on a domain `D`** contained in the first stage's domain. -/
theorem stages_sound_on (Q D : X → Prop) (S : Stage X) (Ss : List (Stage X))
    (hD : ∀ x, D x → S.dom x) (hL : Linked (S :: Ss))
    (hQ : ∀ R ∈ S :: Ss, ∀ x, R.dom x → R.claim x → Q x) : ∀ x, D x → Q x :=
  fun x hx => stages_sound Q S Ss hL hQ x (hD x hx)

/-- Two stages (the common case), unfolded. -/
theorem two_stages_sound (Q : X → Prop) (S T : Stage X) (hST : ∀ x, S.rest x → T.dom x)
    (hT : ∀ x, ¬ T.rest x) (hS : ∀ x, S.dom x → S.claim x → Q x)
    (hT' : ∀ x, T.dom x → T.claim x → Q x) : ∀ x, S.dom x → Q x :=
  stages_sound Q S [T] ⟨hST, hT⟩ (by
    intro R hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact hS
    · exact hT')

/-- Weakening a stage's claim (e.g. to a common target) keeps it a stage. -/
def Stage.weaken (S : Stage X) (C : X → Prop) (h : ∀ x, S.dom x → S.claim x → C x) : Stage X where
  dom := S.dom
  claim := C
  rest := S.rest
  valid x hx := (S.valid x hx).imp (h x hx) id

/-! ### Box stages: chains of passes with open leaves left -/

variable {B Y ι μ L : Type}

/-- **A chain of passes that may stop with open leaves.** As `chainLeaves`, but the last pass may
have open leaves: the result is (all closed leaves, the open leaf boxes of the last pass in
preorder). With no pass, the roots themselves are open. -/
def chainOpen (ok : ι → μ → Bool) (lower upper : B → ι → μ → B) (isOpen : L → Bool) :
    List (List (CTree ι μ L)) → List B → Option (List (B × L) × List B)
  | [], roots => some ([], roots)
  | ts :: rest, roots =>
    match leavesAll ok lower upper roots ts with
    | none => none
    | some lv =>
      match chainOpen ok lower upper isOpen rest ((lv.filter (fun p => isOpen p.2)).map (·.1)) with
      | none => none
      | some (c, o) => some (lv.filter (fun p => !isOpen p.2) ++ c, o)

/-- A complete chain (`chainLeaves`) is a `chainOpen` with no open box left. -/
theorem chainOpen_of_chainLeaves (ok : ι → μ → Bool) (lower upper : B → ι → μ → B)
    (isOpen : L → Bool) :
    ∀ (passes : List (List (CTree ι μ L))) (roots : List B) (ls : List (B × L)),
      chainLeaves ok lower upper isOpen passes roots = some ls →
      chainOpen ok lower upper isOpen passes roots = some (ls, []) := by
  intro passes
  induction passes with
  | nil =>
    intro roots ls h
    simp only [chainLeaves] at h
    split at h
    · rename_i he
      simp only [List.isEmpty_iff] at he
      simp only [Option.some.injEq] at h
      subst he h; rfl
    · simp at h
  | cons ts rest ih =>
    intro roots ls h
    simp only [chainLeaves] at h
    simp only [chainOpen]
    split at h
    · simp at h
    · rename_i lv hlv
      rw [hlv]
      split at h
      · simp at h
      · rename_i c hc
        simp only [Option.some.injEq] at h
        subst h
        simp only [ih _ c hc]

/-- **Soundness of a chain with open leaves.** If `Q` holds on every closed leaf box, every root
point satisfies `Q` or lies in one of the remaining open boxes. -/
theorem chainOpen_sound (S : SplitSys B Y ι μ) (isOpen : L → Bool) (Q : Y → Prop) :
    ∀ (passes : List (List (CTree ι μ L))) (roots : List B) (ls : List (B × L)) (opens : List B),
      chainOpen S.ok S.lower S.upper isOpen passes roots = some (ls, opens) →
      (∀ p ∈ ls, ∀ x, S.mem p.1 x → Q x) →
      ∀ b ∈ roots, ∀ x, S.mem b x → Q x ∨ ∃ o ∈ opens, S.mem o x := by
  intro passes
  induction passes with
  | nil =>
    intro roots ls opens h _ b hb x hx
    simp only [chainOpen, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact Or.inr ⟨b, hb, hx⟩
  | cons ts rest ih =>
    intro roots ls opens h hQ b hb x hx
    simp only [chainOpen] at h
    split at h
    · simp at h
    · rename_i lv hlv
      split at h
      · simp at h
      · rename_i c o hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨p, hp, hpx⟩ := leavesAll_cover S roots ts lv hlv b hb x hx
        cases ho : isOpen p.2
        · exact Or.inl (hQ p (List.mem_append_left _ (List.mem_filter.2 ⟨hp, by simp [ho]⟩)) x hpx)
        · refine ih _ c _ hc (fun q hq => hQ q (List.mem_append_right _ hq)) p.1 ?_ x hpx
          exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, ho⟩, rfl⟩

/-- Points of some box of a list. -/
def InSome (S : SplitSys B Y ι μ) (bs : List B) (x : Y) : Prop := ∃ b ∈ bs, S.mem b x

/-- **A box stage**: a checked chain with open leaves (`chainOpen … = some (ls, opens)`) whose
closed leaf boxes all satisfy `claim`. Domain: the roots; remainder: the open boxes. -/
def boxStage (S : SplitSys B Y ι μ) (isOpen : L → Bool) (claim : Y → Prop)
    (passes : List (List (CTree ι μ L))) (roots : List B) (ls : List (B × L)) (opens : List B)
    (hc : chainOpen S.ok S.lower S.upper isOpen passes roots = some (ls, opens))
    (hl : ∀ p ∈ ls, ∀ x, S.mem p.1 x → claim x) : Stage Y where
  dom := InSome S roots
  claim := claim
  rest := InSome S opens
  valid x := fun ⟨b, hb, hx⟩ => chainOpen_sound S isOpen claim passes roots ls opens hc hl b hb x hx

/-- **The link condition**: if every open box is one of the next roots, the remainder lies in the
next domain. -/
theorem rest_sub_dom_of_mem (S : SplitSys B Y ι μ) {opens roots' : List B}
    (h : ∀ o ∈ opens, o ∈ roots') : ∀ x, InSome S opens x → InSome S roots' x :=
  fun _ ⟨o, ho, hx⟩ => ⟨o, h o ho, hx⟩

/-- The link condition from a Boolean check (for `decide` / `native_decide`). -/
theorem rest_sub_dom_of_all [BEq B] [LawfulBEq B] (S : SplitSys B Y ι μ) {opens roots' : List B}
    (h : opens.all (fun o => roots'.contains o) = true) :
    ∀ x, InSome S opens x → InSome S roots' x :=
  rest_sub_dom_of_mem S fun o ho => by simpa using List.all_eq_true.1 h o ho

/-- No open box: an empty remainder (the last stage). -/
theorem rest_nil (S : SplitSys B Y ι μ) : ∀ x, ¬ InSome S ([] : List B) x :=
  fun _ ⟨_, hb, _⟩ => by simp at hb

end RealFP.Grid
