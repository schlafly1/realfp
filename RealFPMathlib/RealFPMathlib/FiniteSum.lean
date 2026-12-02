/-
Soundness of the finite-sum evaluator (`Interval64/Kernel/Sum.lean`) over `ℝ`.

* `SumSpec.val` — the real sum `∑ i ∈ Finset.Ico lo (lo + n), e.denote (atoms at i)`.
* `SumSpec.val_mem_encI` / `encK_toI` — the native enclosure contains the sum, and the kernel
  enclosure is the native one (`toI`), for any summand `e` and any block size.
* `sum_le_K` … `sum_gt_I` — an outer expression `outer` in the sums (variable `j` = sum `j`) is
  `≤ c` / `< c` / `≥ c` / `> c` whenever the (kernel or native) check returns `true`.

Nothing is assumed: the proofs reuse `eval_sound`, `evalK_toI`, `add_toI` and the goal-predicate
lemmas `gLe_sound` … of the `interval` tactic. The native checks (`*_I`) are only closed by
`native_decide`; the kernel checks (`*_K`) by `decide +kernel`.
-/
import RealFPMathlib.IntervalSound
import Interval64.Kernel.Sum

open Interval64 Interval64.KF
open Interval64Proofs.FloatBits

noncomputable section

namespace RealFP.FiniteSum

/-- The real value of an atom at the index `i`. -/
def _root_.Interval64.KF.SAtom.real : SAtom → ℕ → ℝ
  | .idx, i => (i : ℝ)
  | .qpow q, i => (q : ℝ) ^ i
  | .fact, i => (i.factorial : ℝ)

theorem natFact_eq : ∀ n, natFact n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [natFact, Nat.factorial_succ, natFact_eq n]

theorem atom_mem (a : SAtom) (i : ℕ) : a.real i ∈ (a.encI i).toSet := by
  cases a with
  | idx =>
    have := mem_toSet_ofRat (i : ℚ)
    simpa [SAtom.real, SAtom.encI] using this
  | qpow q => exact mem_pown (mem_toSet_ofRat q) i
  | fact =>
    have := mem_toSet_ofRat ((natFact i : ℕ) : ℚ)
    rw [natFact_eq] at this
    simpa [SAtom.real, SAtom.encI, natFact_eq] using this

theorem atom_toI (a : SAtom) (i : ℕ) : toI (a.encK i) = a.encI i ∧ WF (a.encK i) := by
  cases a with
  | idx => exact ofRat_toI _
  | qpow q =>
    obtain ⟨h1, h2⟩ := ofRat_toI q
    obtain ⟨h3, h4⟩ := pown_toI h2 i
    exact ⟨by simp only [SAtom.encK, SAtom.encI]; rw [h3, h1], h4⟩
  | fact => exact ofRat_toI _

/-! ### Generic leaf and tree sums -/

section generic
variable {γ α : Type} (R : γ → α → Prop) (aγ : γ → γ → γ) (aα : α → α → α)
  (hadd : ∀ x X y Y, R x X → R y Y → R (aγ x y) (aα X Y))
  (g : ℕ → γ) (f : ℕ → α) (hf : ∀ i, R (g i) (f i))
include hadd hf

theorem leafG_rel : ∀ (n a : ℕ) (accγ : γ) (accα : α), R accγ accα →
    R (leafG aγ g n a accγ) (leafG aα f n a accα) := by
  intro n
  induction n with
  | zero => intro a x X h; exact h
  | succ n ih => intro a x X h; exact ih (a + 1) _ _ (hadd _ _ _ _ h (hf a))

theorem treeG_rel (zγ : γ) (zα : α) (hz : R zγ zα) : ∀ (fuel blk a n : ℕ),
    R (treeG aγ zγ g fuel blk a n) (treeG aα zα f fuel blk a n) := by
  intro fuel
  induction fuel with
  | zero => intro blk a n; exact leafG_rel R aγ aα hadd g f hf n a _ _ hz
  | succ fuel ih =>
    intro blk a n
    simp only [treeG]
    cases hb : Nat.ble n blk
    · simp only [Bool.cond_false]; exact hadd _ _ _ _ (ih _ _ _) (ih _ _ _)
    · simp only [Bool.cond_true]; exact leafG_rel R aγ aα hadd g f hf n a _ _ hz
end generic

theorem leafG_sum (g : ℕ → ℝ) : ∀ (n a : ℕ) (acc : ℝ),
    leafG (· + ·) g n a acc = acc + ∑ i ∈ Finset.Ico a (a + n), g i := by
  intro n
  induction n with
  | zero => intro a acc; simp [leafG]
  | succ n ih =>
    intro a acc
    simp only [leafG]
    rw [ih, Finset.sum_eq_sum_Ico_succ_bot (by omega : a < a + (n + 1))]
    have : a + (n + 1) = a + 1 + n := by omega
    rw [this]; ring

theorem treeG_sum (g : ℕ → ℝ) : ∀ (fuel blk a n : ℕ),
    treeG (· + ·) (0 : ℝ) g fuel blk a n = ∑ i ∈ Finset.Ico a (a + n), g i := by
  intro fuel
  induction fuel with
  | zero => intro blk a n; simp [treeG, leafG_sum]
  | succ fuel ih =>
    intro blk a n
    simp only [treeG]
    cases hb : Nat.ble n blk
    · simp only [Bool.cond_false]
      rw [ih, ih, Finset.sum_Ico_consecutive _ (by omega : a ≤ a + n / 2) (by omega : a + n / 2 ≤ a + n / 2 + (n - n / 2))]
      congr 2; omega
    · simp only [Bool.cond_true]; simp [leafG_sum]

/-! ### The sums -/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [ExtTbl] [ExtSem]

/-- The real value of the sum. -/
def _root_.Interval64.KF.SumSpec.val (s : SumSpec) : ℝ :=
  ∑ i ∈ Finset.Ico s.lo (s.lo + s.n), s.e.denote (s.atoms.map fun a => a.real i)

omit [ExtTbl] [ExtSem] in
theorem atoms_mem (as : List SAtom) (i : ℕ) :
    List.Forall₂ (fun x X => x ∈ X.toSet) (as.map fun a => a.real i) (as.map fun a => a.encI i) := by
  induction as with
  | nil => exact List.Forall₂.nil
  | cons a t ih => exact List.Forall₂.cons (atom_mem a i) ih

omit [ExtTbl] [ExtSem] in
theorem atoms_wf (as : List SAtom) (i : ℕ) : ∀ X ∈ as.map (fun a => a.encK i), WF X := by
  intro X hX
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hX
  exact (atom_toI a i).2

omit [ExtTbl] [ExtSem] in
theorem atoms_toI (as : List SAtom) (i : ℕ) :
    (as.map fun a => a.encK i).map toI = as.map fun a => a.encI i := by
  induction as with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons]; rw [(atom_toI a i).1, ih]

theorem term_mem (s : SumSpec) (i : ℕ) :
    s.e.denote (s.atoms.map fun a => a.real i) ∈ (s.termI i).toSet :=
  eval_sound (atoms_mem s.atoms i) s.e

omit [ExtSem] in
theorem termK_toI (s : SumSpec) (i : ℕ) : toI (s.termK i) = s.termI i ∧ WF (s.termK i) := by
  have := evalK_toI (atoms_wf s.atoms i) s.e
  rw [atoms_toI] at this
  exact this

/-- The native enclosure contains the sum. -/
theorem val_mem_encI (s : SumSpec) : s.val ∈ s.encI.toSet := by
  have := treeG_rel (fun (x : ℝ) (X : Interval64) => x ∈ X.toSet) (· + ·) (· + ·)
    (fun _ _ _ _ hx hy => add_mem_toSet hx hy)
    (fun i => s.e.denote (s.atoms.map fun a => a.real i)) s.termI (term_mem s) 0 zeroI
    zero_mem_zeroI 64 s.blk s.lo s.n
  rw [treeG_sum] at this
  exact this

/-- The kernel enclosure is the native one. -/
theorem encK_toI (s : SumSpec) : toI s.encK = s.encI ∧ WF s.encK := by
  have := treeG_rel (fun (X : Interval64) (Y : KI) => toI Y = X ∧ WF Y) (· + ·) KI.add
    (fun _ X _ Y hX hY => ⟨by rw [add_toI hX.2 hY.2, hX.1, hY.1], add_wf hX.2 hY.2⟩)
    s.termI s.termK (fun i => (termK_toI s i)) zeroI zeroK ⟨toI_zeroK, wf_zeroK⟩ 64 s.blk s.lo s.n
  exact this

/-- The values `xs` are the sums `ss` (lists of equal length). -/
def Vals : List ℝ → List SumSpec → Prop
  | [], [] => True
  | x :: xs, s :: ss => x = s.val ∧ Vals xs ss
  | _, _ => False

theorem sumsI_mem : ∀ {xs : List ℝ} {ss : List SumSpec}, Vals xs ss →
    List.Forall₂ (fun x X => x ∈ X.toSet) xs (sumsI ss)
  | [], [], _ => List.Forall₂.nil
  | x :: xs, s :: ss, h => List.Forall₂.cons (h.1 ▸ val_mem_encI s) (sumsI_mem h.2)
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id

theorem sumsK_wf (ss : List SumSpec) : ∀ X ∈ sumsK ss, WF X := by
  intro X hX
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hX
  exact (encK_toI s).2

theorem sumsK_toI (ss : List SumSpec) : (sumsK ss).map toI = sumsI ss := by
  induction ss with
  | nil => rfl
  | cons s t ih => simp only [sumsK, sumsI, List.map_cons] at ih ⊢; rw [(encK_toI s).1, ih]

/-- Kernel evaluation: the outer expression lies in the enclosure. -/
theorem outer_mem_K (outer : IExpr) {xs : List ℝ} {ss : List SumSpec} (h : Vals xs ss) :
    outer.denote xs ∈ (toI (sumEvalK outer ss)).toSet ∧ WF (sumEvalK outer ss) := by
  have ev := evalK_toI (sumsK_wf ss) outer
  have hm := eval_sound (sumsI_mem h) outer
  rw [← sumsK_toI] at hm
  exact ⟨by rw [sumEvalK, ev.1]; exact hm, ev.2⟩

/-- Native evaluation: as `outer_mem_K`, for the check `g` (which rejects NaN ends). -/
theorem outer_mem_I (outer : IExpr) {xs : List ℝ} {ss : List SumSpec} (h : Vals xs ss)
    (g : KI → Bool) (P : ℝ → Prop)
    (hg : ∀ F, WF F → g F = true → ∀ y ∈ (toI F).toSet, P y)
    (hn : ∀ F, g F = true → isNaN F.lo = false ∧ isNaN F.hi = false)
    (hc : g (sumEvalI outer ss) = true) : P (outer.denote xs) := by
  have hm := eval_sound (sumsI_mem h) outer
  set X := evalI (sumsI ss) outer with hX
  have hnn := hn _ hc
  have hY := ofI_wf X
  have hl : isNaN (ofI X).lo = false := hnn.1
  have hh : isNaN (ofI X).hi = false := hnn.2
  have hl' : X.lo.isNaN = false := by simpa [ofI, isNaN_toBits] using hl
  have hh' : X.hi.isNaN = false := by simpa [ofI, isNaN_toBits] using hh
  have hset : (toI (ofI X)).toSet = X.toSet := by
    simp only [Interval64.toSet, toI, ofI, toBits_toF_toBits hl', toBits_toF_toBits hh']
  exact hg _ hY hc _ (hset ▸ hm)

omit [ExtTbl] [ExtSem] in
theorem gLe_nan (c : Nat) : ∀ F, gLe c F = true → isNaN F.lo = false ∧ isNaN F.hi = false := by
  intro F h; simp only [gLe, Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1.1.1, h.1.1.2⟩
omit [ExtTbl] [ExtSem] in
theorem gLt_nan (c : Nat) : ∀ F, gLt c F = true → isNaN F.lo = false ∧ isNaN F.hi = false := by
  intro F h; simp only [gLt, Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1.1.1, h.1.1.2⟩
omit [ExtTbl] [ExtSem] in
theorem gGe_nan (c : Nat) : ∀ F, gGe c F = true → isNaN F.lo = false ∧ isNaN F.hi = false := by
  intro F h; simp only [gGe, Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1.1.1, h.1.1.2⟩
omit [ExtTbl] [ExtSem] in
theorem gGt_nan (c : Nat) : ∀ F, gGt c F = true → isNaN F.lo = false ∧ isNaN F.hi = false := by
  intro F h; simp only [gGt, Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1.1.1, h.1.1.2⟩

/-! ### Entry points -/

theorem sum_le_K (outer : IExpr) (ss : List SumSpec) (c : ℚ)
    (h : sumLeK outer ss (KI.ofRat c).lo = true) (xs : List ℝ) (hxs : Vals xs ss) :
    outer.denote xs ≤ (c : ℝ) :=
  gLe_sound c _ (outer_mem_K outer hxs).2 h _ (outer_mem_K outer hxs).1
theorem sum_lt_K (outer : IExpr) (ss : List SumSpec) (c : ℚ)
    (h : sumLtK outer ss (KI.ofRat c).lo = true) (xs : List ℝ) (hxs : Vals xs ss) :
    outer.denote xs < (c : ℝ) :=
  gLt_sound c _ (outer_mem_K outer hxs).2 h _ (outer_mem_K outer hxs).1
theorem sum_ge_K (outer : IExpr) (ss : List SumSpec) (c : ℚ)
    (h : sumGeK outer ss (KI.ofRat c).hi = true) (xs : List ℝ) (hxs : Vals xs ss) :
    (c : ℝ) ≤ outer.denote xs :=
  gGe_sound c _ (outer_mem_K outer hxs).2 h _ (outer_mem_K outer hxs).1
theorem sum_gt_K (outer : IExpr) (ss : List SumSpec) (c : ℚ)
    (h : sumGtK outer ss (KI.ofRat c).hi = true) (xs : List ℝ) (hxs : Vals xs ss) :
    (c : ℝ) < outer.denote xs :=
  gGt_sound c _ (outer_mem_K outer hxs).2 h _ (outer_mem_K outer hxs).1

theorem sum_le_I (outer : IExpr) (ss : List SumSpec) (c : ℚ)
    (h : sumLeI outer ss (KI.ofRat c).lo = true) (xs : List ℝ) (hxs : Vals xs ss) :
    outer.denote xs ≤ (c : ℝ) :=
  outer_mem_I outer hxs _ (fun y => y ≤ (c : ℝ)) (gLe_sound c) (gLe_nan _) h
theorem sum_lt_I (outer : IExpr) (ss : List SumSpec) (c : ℚ)
    (h : sumLtI outer ss (KI.ofRat c).lo = true) (xs : List ℝ) (hxs : Vals xs ss) :
    outer.denote xs < (c : ℝ) :=
  outer_mem_I outer hxs _ (fun y => y < (c : ℝ)) (gLt_sound c) (gLt_nan _) h
theorem sum_ge_I (outer : IExpr) (ss : List SumSpec) (c : ℚ)
    (h : sumGeI outer ss (KI.ofRat c).hi = true) (xs : List ℝ) (hxs : Vals xs ss) :
    (c : ℝ) ≤ outer.denote xs :=
  outer_mem_I outer hxs _ (fun y => (c : ℝ) ≤ y) (gGe_sound c) (gGe_nan _) h
theorem sum_gt_I (outer : IExpr) (ss : List SumSpec) (c : ℚ)
    (h : sumGtI outer ss (KI.ofRat c).hi = true) (xs : List ℝ) (hxs : Vals xs ss) :
    (c : ℝ) < outer.denote xs :=
  outer_mem_I outer hxs _ (fun y => (c : ℝ) < y) (gGt_sound c) (gGt_nan _) h

end RealFP.FiniteSum
