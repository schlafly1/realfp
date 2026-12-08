import Mathlib.Basic.Real.Basic
import RealFPGridNative.Campaign

/-! # RealFP.Grid: split trees and multi-pass certificates, generically (`docs/Campaign.md`)

The combinatorics of campaign certificates, independent of floating point: a *split system*
(`SplitSys`) is a type of boxes with a membership relation and two children per split, such that
every point of a box lies in one of the children of any allowed split. Then

* `CTree.cover`: the leaf boxes of a split tree cover its root box;
* `chain_sound`: in a chain of passes (`chainLeaves`, pass `p + 1` = one tree per open leaf of pass
  `p`, the last pass has no open leaf), a property that holds on every closed leaf box holds on
  every root box;
* `PassCertified.sound`: the same for the nested (`Prop`) form of an `n`-pass certificate.

Two instances: real boxes in `Fin n → ℝ` (`realSys`; generalises the four-squares project's
`FourSquares.Box`, `CTree.cover` and `PassCertified.excluded` from `Fin 9` to `Fin n`, with any
leaf type), and realfp's boxes of `Float` bit patterns (`kiSys`, `RealFPGrid/Campaign.lean`),
where the closed leaves are format-4 sub-certificates checked by `checkV_sound`. -/

namespace RealFP.Grid

/-- A split system: boxes `B` of points `X`; a split of a box at `(i, m)` (allowed if
`ok i m`) has a lower and an upper child, and they cover the box. -/
structure SplitSys (B X ι μ : Type) where
  mem : B → X → Prop
  lower : B → ι → μ → B
  upper : B → ι → μ → B
  ok : ι → μ → Bool
  split : ∀ b x i m, ok i m = true → mem b x → mem (lower b i m) x ∨ mem (upper b i m) x

variable {B X ι μ L : Type}

/-- **Coverage.** Every point of the root box lies in some leaf box. -/
theorem CTree.cover (S : SplitSys B X ι μ) :
    ∀ (t : CTree ι μ L) (b : B) (ls : List (B × L)), t.leaves S.ok S.lower S.upper b = some ls →
      ∀ x, S.mem b x → ∃ p ∈ ls, S.mem p.1 x := by
  intro t
  induction t with
  | leaf k =>
    intro b ls h x hx
    simp only [CTree.leaves, Option.some.injEq] at h
    subst h
    exact ⟨(b, k), List.mem_singleton_self _, hx⟩
  | split i m l r ihl ihr =>
    intro b ls h x hx
    simp only [CTree.leaves] at h
    split at h
    · rename_i hok
      split at h
      · rename_i y z hy hz
        simp only [Option.some.injEq] at h
        subst h
        rcases S.split b x i m hok hx with h1 | h1
        · obtain ⟨p, hp, hpx⟩ := ihl _ _ hy x h1
          exact ⟨p, List.mem_append_left _ hp, hpx⟩
        · obtain ⟨p, hp, hpx⟩ := ihr _ _ hz x h1
          exact ⟨p, List.mem_append_right _ hp, hpx⟩
      · simp at h
    · simp at h

theorem leavesAll_cover (S : SplitSys B X ι μ) :
    ∀ (bs : List B) (ts : List (CTree ι μ L)) (ls : List (B × L)),
      leavesAll S.ok S.lower S.upper bs ts = some ls →
      ∀ b ∈ bs, ∀ x, S.mem b x → ∃ p ∈ ls, S.mem p.1 x := by
  intro bs
  induction bs with
  | nil => intro ts ls _ b hb; simp at hb
  | cons b0 bs ih =>
    intro ts ls h b hb x hx
    cases ts with
    | nil => simp [leavesAll] at h
    | cons t ts =>
      simp only [leavesAll] at h
      split at h
      · rename_i y z hy hz
        simp only [Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hb with rfl | hb
        · obtain ⟨p, hp, hpx⟩ := CTree.cover S t _ _ hy x hx
          exact ⟨p, List.mem_append_left _ hp, hpx⟩
        · obtain ⟨p, hp, hpx⟩ := ih ts z hz b hb x hx
          exact ⟨p, List.mem_append_right _ hp, hpx⟩
      · simp at h

/-- **Multi-pass soundness (chains).** If a property holds on every closed leaf box of a chain
of passes, it holds on every root box of the first pass. -/
theorem chain_sound (S : SplitSys B X ι μ) (isOpen : L → Bool) (Q : X → Prop) :
    ∀ (passes : List (List (CTree ι μ L))) (roots : List B) (ls : List (B × L)),
      chainLeaves S.ok S.lower S.upper isOpen passes roots = some ls →
      (∀ p ∈ ls, ∀ x, S.mem p.1 x → Q x) →
      ∀ b ∈ roots, ∀ x, S.mem b x → Q x := by
  intro passes
  induction passes with
  | nil =>
    intro roots ls h _ b hb
    simp only [chainLeaves] at h
    split at h
    · rename_i he
      simp only [List.isEmpty_iff] at he
      subst he; simp at hb
    · simp at h
  | cons ts rest ih =>
    intro roots ls h hQ b hb x hx
    simp only [chainLeaves] at h
    split at h
    · simp at h
    · rename_i lv hlv
      split at h
      · simp at h
      · rename_i c hc
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨p, hp, hpx⟩ := leavesAll_cover S roots ts lv hlv b hb x hx
        cases ho : isOpen p.2
        · exact hQ p (List.mem_append_left _ (List.mem_filter.2 ⟨hp, by simp [ho]⟩)) x hpx
        · refine ih _ c hc (fun q hq => hQ q (List.mem_append_right _ hq)) p.1 ?_ x hpx
          exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, ho⟩, rfl⟩

/-- An `(n + 1)`-pass certificate of the box `b` (the nested form): a tree whose closed leaves
satisfy `Good` and whose open leaves have `n`-pass certificates; with `0` passes left, a tree
with no open leaves. -/
def PassCertified (S : SplitSys B X ι μ) (isOpen : L → Bool) (Good : B → L → Prop) :
    ℕ → B → Prop
  | 0, b => ∃ (t : CTree ι μ L) (ls : List (B × L)), t.leaves S.ok S.lower S.upper b = some ls ∧
      ∀ p ∈ ls, isOpen p.2 = false ∧ Good p.1 p.2
  | n + 1, b => ∃ (t : CTree ι μ L) (ls : List (B × L)), t.leaves S.ok S.lower S.upper b = some ls ∧
      ∀ p ∈ ls, (isOpen p.2 = true → PassCertified S isOpen Good n p.1) ∧
        (isOpen p.2 = false → Good p.1 p.2)

/-- **Multi-pass soundness (nested form).** -/
theorem PassCertified.sound (S : SplitSys B X ι μ) (isOpen : L → Bool) (Good : B → L → Prop)
    (Q : X → Prop) (hG : ∀ b k, Good b k → ∀ x, S.mem b x → Q x) :
    ∀ (n : ℕ) (b : B), PassCertified S isOpen Good n b → ∀ x, S.mem b x → Q x
  | 0, b, ⟨t, ls, ht, hl⟩, x, hx => by
      obtain ⟨p, hp, hpx⟩ := CTree.cover S t b ls ht x hx
      exact hG _ _ (hl p hp).2 x hpx
  | n + 1, b, ⟨t, ls, ht, hl⟩, x, hx => by
      obtain ⟨p, hp, hpx⟩ := CTree.cover S t b ls ht x hx
      cases ho : isOpen p.2
      · exact hG _ _ ((hl p hp).2 ho) x hpx
      · exact PassCertified.sound S isOpen Good Q hG n p.1 ((hl p hp).1 ho) x hpx

/-! ### Real boxes in `Fin n → ℝ` -/

/-- A closed box `∏ᵢ [lo i, hi i]` in `ℝⁿ`. -/
structure Box (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ

namespace Box

variable {n : ℕ}

/-- Membership in a closed box. -/
def Mem (b : Box n) (x : Fin n → ℝ) : Prop := ∀ i, b.lo i ≤ x i ∧ x i ≤ b.hi i

/-- The lower child of a split of variable `v` at `m`: the upper end of `v` becomes `m`. -/
noncomputable def lower (b : Box n) (v : Fin n) (m : ℝ) : Box n := ⟨b.lo, Function.update b.hi v m⟩

/-- The upper child of a split of variable `v` at `m`: the lower end of `v` becomes `m`. -/
noncomputable def upper (b : Box n) (v : Fin n) (m : ℝ) : Box n := ⟨Function.update b.lo v m, b.hi⟩

/-- A point of a box lies in one of the two closed children of any split (no condition on `m`). -/
theorem mem_lower_or_upper {b : Box n} {x : Fin n → ℝ} (hx : b.Mem x) (v : Fin n) (m : ℝ) :
    (b.lower v m).Mem x ∨ (b.upper v m).Mem x := by
  unfold Box.Mem at hx ⊢
  rcases le_total (x v) m with h | h
  · left
    intro i
    simp only [lower, Function.update_apply]
    split_ifs with hi
    · subst hi; exact ⟨(hx _).1, h⟩
    · exact hx i
  · right
    intro i
    simp only [upper, Function.update_apply]
    split_ifs with hi
    · subst hi; exact ⟨h, (hx _).2⟩
    · exact hx i

end Box

/-- Real boxes as a split system (every split allowed). -/
noncomputable def realSys (n : ℕ) : SplitSys (Box n) (Fin n → ℝ) (Fin n) ℝ where
  mem := Box.Mem
  lower := Box.lower
  upper := Box.upper
  ok := fun _ _ => true
  split := fun _ _ v m _ hx => Box.mem_lower_or_upper hx v m

/-- `Excluded P b`: no point of the box `b` satisfies `P`. -/
def Excluded {n : ℕ} (P : (Fin n → ℝ) → Prop) (b : Box n) : Prop := ∀ x, b.Mem x → ¬ P x

/-- If every leaf box of a tree excludes `P`, the root box excludes `P` (four squares'
`CTree.excluded`, for `Fin n`). -/
theorem CTree.excluded {n : ℕ} (t : CTree (Fin n) ℝ L) {P : (Fin n → ℝ) → Prop} {b : Box n}
    {ls : List (Box n × L)} (ht : t.leaves (realSys n).ok (realSys n).lower (realSys n).upper b = some ls)
    (h : ∀ p ∈ ls, Excluded P p.1) : Excluded P b := by
  intro x hx hP
  obtain ⟨p, hp, hpx⟩ := CTree.cover (realSys n) t b ls ht x hx
  exact h p hp x hpx hP

/-- **Multi-pass exclusion** (four squares' `PassCertified.excluded`, for `Fin n` and any leaf
type): a multi-pass certificate whose closed leaf boxes exclude `P` excludes `P` from its root. -/
theorem PassCertified.excluded {n : ℕ} (isOpen : L → Bool) {P : (Fin n → ℝ) → Prop} :
    ∀ (k : ℕ) (b : Box n), PassCertified (realSys n) isOpen (fun b _ => Excluded P b) k b →
      Excluded P b :=
  fun k b h x hx => PassCertified.sound (realSys n) isOpen (fun b _ => Excluded P b) (fun x => ¬ P x)
    (fun _ _ hb x hx => hb x hx) k b h x hx

/-- Monotonicity of exclusion in the box. -/
theorem Excluded.mono {n : ℕ} {P : (Fin n → ℝ) → Prop} {b b' : Box n} (h : Excluded P b)
    (hsub : ∀ x, b'.Mem x → b.Mem x) : Excluded P b' :=
  fun x hx => h x (hsub x hx)

end RealFP.Grid
