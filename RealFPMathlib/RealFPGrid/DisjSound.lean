import RealFPGrid.TM2Sound
import RealFPMathlib.IntervalDeriv
import RealFPGridNative.Disj
import RealFPGridNative.Gpu

/-! # RealFP.Grid: soundness of format-4 certificates (disjunctions, monotonicity nodes)

`checkV_sound`: an accepted format-4 tree (`RealFPGridNative/Disj.lean`) proves, at every point of
its box, **some** atom allowed by `act`. Leaves reuse the format-2/3 enclosures (`encF_eq`,
`RealFP.encK_mem`, `q2F_sound`). A monotonicity node (`mono_face`) is Mathlib's mean value
theorem along the segment from `x` to its projection on the face: `∂ᵢe` has a sign on the box
(`hasDerivAt_box`, `mvt_uIcc`, `mono_step` from `RealFPMathlib/IntervalDeriv.lean`), so the
atom at `x` follows from the atom on the face, which the subtree proves. Entry point for the
tactic: `proveV` (`AnyHolds as xs`, a disjunction). Standard axioms only, except the opt-in
`proveVGpu`, which uses the GPU axiom `gpu_check_trusted` (`RealFPGridNative/Gpu.lean`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.IntervalTactic
open Interval64Proofs.FloatBits

namespace RealFP.Grid

set_option linter.concreteInstances false

/-- The real predicate of an atom on a value. -/
def GAtom.P (a : GAtom) (y : ℝ) : Prop := if a.upper then y ≤ (a.c : ℝ) else (a.c : ℝ) ≤ y

/-- The atom holds at `xs`. -/
def GAtom.Holds (a : GAtom) (xs : List ℝ) : Prop := a.P (a.e.denote xs)

/-- Some atom of the list holds (right-nested `∨`, `False` for the empty list). -/
def AnyHolds : List GAtom → List ℝ → Prop
  | [], _ => False
  | [a], xs => a.Holds xs
  | a :: t, xs => a.Holds xs ∨ AnyHolds t xs

theorem GAtom.g_canon (a : GAtom) : CanonOK a.g := by
  unfold GAtom.g; split
  · exact gLe_canon _
  · exact gGe_canon _

theorem GAtom.g_sound (a : GAtom) : ∀ F, WF F → a.g F = true → ∀ y ∈ (toI F).toSet, a.P y := by
  intro F hF hg y hy
  unfold GAtom.g GAtom.cb at hg; unfold GAtom.P
  cases hu : a.upper <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hg ⊢
  · exact RealFP.gGe_sound a.c F hF hg y hy
  · exact RealFP.gLe_sound a.c F hF hg y hy

theorem GAtom.P_mono (a : GAtom) : ∀ y z, (if a.upper then z ≤ y else y ≤ z) → a.P y → a.P z := by
  intro y z h hy
  unfold GAtom.P at *
  cases hu : a.upper <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at h hy ⊢ <;> linarith

theorem anyHolds_of_mem {as : List GAtom} {xs : List ℝ} {j : Nat} {a : GAtom}
    (hj : as[j]? = some a) (h : a.Holds xs) : AnyHolds as xs := by
  induction as generalizing j with
  | nil => simp at hj
  | cons b t ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      cases t with
      | nil => exact h
      | cons _ _ => exact Or.inl h
    | succ n =>
      simp only [List.getElem?_cons_succ] at hj
      cases t with
      | nil => simp at hj
      | cons c t' => exact Or.inr (ih hj)

/-- **Monotonicity step.** If `∂ᵢe` has the sign `inc` on the box and `e` is differentiable there,
the predicate (closed in the direction `upper`) at `xs` follows from the predicate on the face
where variable `i` is the endpoint `hi` (if `inc = upper`) or `lo`. -/
theorem mono_face {e : IExpr} {upper inc : Bool} {P : ℝ → Prop}
    (hP : ∀ y z, (if upper then z ≤ y else y ≤ z) → P y → P z)
    {env : List KI} {xs : List ℝ} (hw : ∀ X ∈ env, WF X)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) {i : Nat} (hi : i < xs.length)
    (hdom : domOK env e = true)
    (hsign : ∀ zs, List.Forall₂ (fun x X => x ∈ (toI X).toSet) zs env →
      (if inc then 0 ≤ (e.deriv i).denote zs else (e.deriv i).denote zs ≤ 0))
    (hfin : finK (if inc == upper then (env.getD i zeroK).hi else (env.getD i zeroK).lo) = true)
    (hface : ∀ ys, List.Forall₂ (fun x X => x ∈ (toI X).toSet) ys
      (env.set i (let p := if inc == upper then (env.getD i zeroK).hi else (env.getD i zeroK).lo
        ⟨p, p⟩)) → P (e.denote ys)) :
    P (e.denote xs) := by
  have hwi := getD_wf hw i
  have hx := getD_mem_toI hxs i
  have hself := set_getD_self hi
  generalize hX : env.getD i zeroK = X at hx hwi hfin hface
  have key : ∀ p : Nat, finK p = true → (∀ r : ℝ, (toF p).toE = r → r ∈ (toI X).toSet ∧
        (if (inc == upper) then xs.getD i 0 ≤ r else r ≤ xs.getD i 0)) →
      (∀ ys, List.Forall₂ (fun x X => x ∈ (toI X).toSet) ys (env.set i ⟨p, p⟩) → P (e.denote ys)) →
      P (e.denote xs) := by
    intro p hp hr hcp
    obtain ⟨r, hre, hrm, hwp⟩ := finK_point hp
    obtain ⟨hrX, hxr⟩ := hr r hre
    have hPr := hcp (xs.set i r) (forall2_set2 hxs i hrm)
    obtain ⟨d, hd, hmv⟩ := mvt_uIcc (S := fun d => if inc then 0 ≤ d else d ≤ 0)
      (φ := fun s => e.denote (xs.set i s)) (a := xs.getD i 0) (b := r) (fun t ht => by
        have htX := seg_mem hx hrX ht
        rw [← hX] at htX
        exact ⟨_, hsign _ (forall2_setx hxs i htX), hasDerivAt_box hw hxs hi hdom htX⟩)
    have hmono := mono_step upper inc hd hmv hxr
    simp only [hself] at hmono
    exact hP _ _ hmono hPr
  revert hfin hface
  cases hb : (inc == upper) <;> intro hfin hface
  · refine key X.lo hfin (fun r hr => ⟨?_, ?_⟩) hface
    · obtain ⟨⟨hl, -⟩, ⟨hh, hx2⟩⟩ := mem_toSet_iff_toE.1 hx
      obtain ⟨⟨-, hx1⟩, -⟩ := mem_toSet_iff_toE.1 hx
      exact mem_toSet_of_toE hl hh (le_of_eq hr) (le_trans (hr ▸ hx1) hx2)
    · obtain ⟨⟨-, hx1⟩, -⟩ := mem_toSet_iff_toE.1 hx
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact EReal.coe_le_coe_iff.1 (hr ▸ hx1)
  · refine key X.hi hfin (fun r hr => ⟨?_, ?_⟩) hface
    · obtain ⟨⟨hl, hx1⟩, ⟨hh, hx2⟩⟩ := mem_toSet_iff_toE.1 hx
      exact mem_toSet_of_toE hl hh (le_trans hx1 (hr ▸ hx2)) (ge_of_eq hr)
    · obtain ⟨-, ⟨-, hx2⟩⟩ := mem_toSet_iff_toE.1 hx
      simp only [hb, ↓reduceIte]
      exact EReal.coe_le_coe_iff.1 (hr ▸ hx2)

theorem checkV_split_map (as : List GAtom) (act : Option Nat) (i m : Nat) (l r : VCert)
    (env : List KI) :
    checkV as act (.split i m l r) (env.map toIC) =
      (!isNaN m && Nat.blt m (2 ^ 64) &&
        checkV as act l ((env.set i ⟨(env.getD i zeroK).lo, m⟩).map toIC) &&
        checkV as act r ((env.set i ⟨m, (env.getD i zeroK).hi⟩).map toIC)) := by
  simp only [checkV, getD_map_toIC, List.map_set]
  rfl

/-- `finK` of a float endpoint's canonical bits gives `finK` of the bits themselves. -/
theorem finK_of_canon {p : Nat} (hp : p < 2 ^ 64) (h : finK (toFlC p).toBits.toNat = true) :
    finK p = true := by
  have e1 : (toFlC p).toBits.toNat = canon p := toNat_toBits_toF hp
  rw [e1] at h
  have hn : isNaN p = false := by
    have : isNaN (canon p) = false := by
      simp only [finK, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1
    rwa [isNaN_canon] at this
  rwa [canon_of_not_isNaN hn] at h

/-- **Soundness of the format-4 checker.** -/
theorem checkV_sound (as : List GAtom) :
    ∀ (t : VCert) (act : Option Nat) (env : List KI) (xs : List ℝ), (∀ X ∈ env, WF X) →
      List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env →
      checkV as act t (env.map toIC) = true →
      ∃ j a, as[j]? = some a ∧ actOK act j = true ∧ a.Holds xs := by
  intro t
  induction t with
  | leaf j k =>
    intro act env xs hw hxs h
    simp only [checkV, Bool.and_eq_true] at h
    obtain ⟨hact, h⟩ := h
    cases hj : as[j]? with
    | none => simp [hj] at h
    | some a =>
      simp only [hj] at h
      obtain ⟨h1, h2⟩ := encF_eq a.e k env hw
      rw [h1, bitsOf_toI h2] at h
      have m := RealFP.encK_mem a.e (toEC a.e k env) env xs hw hxs
      exact ⟨j, a, hj, hact, a.g_sound _ m.2 (a.g_canon _ _ h) _ m.1⟩
  | q2 j =>
    intro act env xs hw hxs h
    simp only [checkV, Bool.and_eq_true] at h
    obtain ⟨hact, h⟩ := h
    cases hj : as[j]? with
    | none => simp [hj] at h
    | some a =>
      simp only [hj, Bool.and_eq_true] at h
      exact ⟨j, a, hj, hact, q2F_sound a.e a.upper a.g a.g_canon a.P a.g_sound a.P_mono env xs hw
        hxs h.2⟩
  | mono j i inc c ih =>
    intro act env xs hw hxs h
    simp only [checkV, Bool.and_eq_true] at h
    obtain ⟨hact, h⟩ := h
    cases hj : as[j]? with
    | none => simp [hj] at h
    | some a =>
      simp only [hj, Bool.and_eq_true] at h
      obtain ⟨hmo, hc⟩ := h
      simp only [monoOK, Bool.and_eq_true, List.length_map] at hmo
      obtain ⟨⟨⟨hil, hdc⟩, hsg⟩, hfin⟩ := hmo
      have hlen := hxs.length_eq
      have hi : i < xs.length := by rw [hlen]; exact Nat.blt_eq ▸ hil
      have hdom := domConds_sound hw a.e hdc
      have hwi := getD_wf hw i
      have hpt : monoPt a.upper inc (env.map toIC) i =
          toFlC (if inc == a.upper then (env.getD i zeroK).hi else (env.getD i zeroK).lo) := by
        unfold monoPt; rw [getD_map_toIC]; split <;> rfl
      rw [hpt] at hfin hc
      have hfin' := finK_of_canon (by split <;> [exact hwi.2; exact hwi.1]) hfin
      refine ⟨j, a, hj, hact, ?_⟩
      refine mono_face (upper := a.upper) (inc := inc) a.P_mono hw hxs hi hdom ?_ hfin' ?_
      · intro zs hzs
        have hD := evalFE_map hw (a.e.deriv i)
        have hK := (evalK_toI hw (a.e.deriv i)).2
        have hm := memK hw hzs (a.e.deriv i)
        cases inc
        · simp only [Bool.false_eq_true, ↓reduceIte, hD, bitsOf_toI hK] at hsg ⊢
          have := RealFP.gLe_sound 0 _ hK (gLe_canon _ _ _ hsg) _ hm.1
          simpa using this
        · simp only [↓reduceIte, hD, bitsOf_toI hK] at hsg ⊢
          have := RealFP.gGe_sound 0 _ hK (gGe_canon _ _ _ hsg) _ hm.1
          simpa using this
      · intro ys hys
        have hset : (env.map toIC).set i
            ⟨toFlC (if inc == a.upper then (env.getD i zeroK).hi else (env.getD i zeroK).lo),
             toFlC (if inc == a.upper then (env.getD i zeroK).hi else (env.getD i zeroK).lo)⟩ =
            (env.set i (let p := if inc == a.upper then (env.getD i zeroK).hi
              else (env.getD i zeroK).lo; ⟨p, p⟩)).map toIC := by
          rw [List.map_set]; rfl
        rw [hset] at hc
        have hwp : WF (let p := if inc == a.upper then (env.getD i zeroK).hi
            else (env.getD i zeroK).lo; (⟨p, p⟩ : KI)) := by
          dsimp only; split
          · exact ⟨hwi.2, hwi.2⟩
          · exact ⟨hwi.1, hwi.1⟩
        obtain ⟨j', a', hj', hact', hh⟩ := ih (some j) _ ys (set_wf hw i hwp) hys hc
        simp only [actOK, beq_iff_eq] at hact'
        subst hact'
        rw [hj] at hj'
        cases hj'
        exact hh
  | split i m l r ihl ihr =>
    intro act env xs hw hxs h
    rw [checkV_split_map] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hn, hm⟩, hcl⟩, hcr⟩ := h
    have hm' : m < 2 ^ 64 := Nat.blt_eq ▸ hm
    have hwi := getD_wf hw i
    have hx := RealFP.getD_mem_toI hxs i
    generalize env.getD i zeroK = X at hx hwi hcl hcr
    rcases RealFP.split_mem (lo := X.lo) (hi := X.hi) hm' hn hx with h1 | h1
    · exact ihl act (env.set i ⟨X.lo, m⟩) xs (set_wf hw i (Y := ⟨X.lo, m⟩) ⟨hwi.1, hm'⟩)
        (RealFP.forall2_set hxs i (Y := ⟨X.lo, m⟩) h1) hcl
    · exact ihr act (env.set i ⟨m, X.hi⟩) xs (set_wf hw i (Y := ⟨m, X.hi⟩) ⟨hm', hwi.2⟩)
        (RealFP.forall2_set hxs i (Y := ⟨m, X.hi⟩) h1) hcr
  | bad => intro act env xs _ _ h; simp [checkV] at h

/-- **Disjunction on the boxes `bs`** from one format-4 certificate (`native_decide` on the C
checker `checkGridV`): some atom holds at every point. -/
theorem proveV (as : List GAtom) (bs : List (ℚ × ℚ)) (d : Nat) (hex : String)
    (h : checkGridV as d 0 hex none ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs := by
  rw [checkGridV_eq] at h
  obtain ⟨j, a, hj, -, hh⟩ := checkV_sound as _ none _ xs (boxes_wf bs) (RealFP.boxes_mem hxs) h
  exact anyHolds_of_mem hj hh

/-- **Format 4c** (`interval_grid (split := widest)`): `proveV` for a certificate decoded with the
split rule `sr` (`splitVarR`; `sr = 1`: the widest variable, `splitVarW`). The same proof: the
soundness of `checkV` does not depend on which variable a split node splits. The GPU check:
`proveVGpuR`. -/
theorem proveVR (as : List GAtom) (bs : List (ℚ × ℚ)) (d sr : Nat) (hex : String)
    (h : checkGridV as d 0 hex none ((boxes bs).map toIC) sr = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs := by
  rw [checkGridV_eq (sr := sr)] at h
  obtain ⟨j, a, hj, -, hh⟩ := checkV_sound as _ none _ xs (boxes_wf bs) (RealFP.boxes_mem hxs) h
  exact anyHolds_of_mem hj hh

/-- `proveV` from the **GPU** check (`gpuCheckV`, `RealFPGridNative/Gpu.lean`), through the
axiom `gpu_check_trusted`: theorems using it show that axiom in `#print axioms`. -/
theorem proveVGpu (as : List GAtom) (bs : List (ℚ × ℚ)) (d : Nat) (hex : String)
    (h : gpuCheckV as d 0 hex none ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs :=
  proveV as bs d hex (gpu_check_trusted as d 0 hex none _ 0 h) xs hxs

/-- **Format 4c** from the **GPU** check: `proveVR` through the axiom `gpu_check_trusted` with the
split rule `sr`. -/
theorem proveVGpuR (as : List GAtom) (bs : List (ℚ × ℚ)) (d sr : Nat) (hex : String)
    (h : gpuCheckV as d 0 hex none ((boxes bs).map toIC) sr = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs :=
  proveVR as bs d sr hex (gpu_check_trusted as d 0 hex none _ sr h) xs hxs

/-! ### Glue for the `interval_grid` tactic (explicit arguments, built by the tactic) -/

theorem anyHolds_or (a b : GAtom) (t : List GAtom) (xs : List ℝ) (P Q : Prop)
    (h : AnyHolds (a :: b :: t) xs) (hp : a.Holds xs → P) (hq : AnyHolds (b :: t) xs → Q) :
    P ∨ Q := Or.imp hp hq h

theorem anyHolds_one (a : GAtom) (xs : List ℝ) (P : Prop) (h : AnyHolds [a] xs)
    (hp : a.Holds xs → P) : P := hp h

theorem holds_le (e : IExpr) (c : ℚ) (o : Nat) (xs : List ℝ)
    (h : GAtom.Holds ⟨e, true, c, o⟩ xs) : e.denote xs ≤ (c : ℝ) := h

theorem holds_ge (e : IExpr) (c : ℚ) (o : Nat) (xs : List ℝ)
    (h : GAtom.Holds ⟨e, false, c, o⟩ xs) : (c : ℝ) ≤ e.denote xs := h

/-- Transport a stored format-4 / 4c theorem (e.g. `holds` from `grid/campaign_lean.py`) to the
reified goal (`interval_grid (use := thm)`; the equalities are proved by `decide +kernel`). -/
theorem useV {as as' : List GAtom} {bs bs' : List (ℚ × ℚ)}
    (h : ∀ xs, RealFP.InBoxes xs bs' → AnyHolds as' xs)
    (has : as = as') (hbs : bs = bs')
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs := by
  subst has hbs; exact h xs hxs

end RealFP.Grid
