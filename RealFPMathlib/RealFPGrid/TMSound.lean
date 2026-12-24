import RealFPMathlib.Opt
import RealFPGrid.Sound
import RealFPGridNative.TM

/-! # RealFP.Grid: soundness of centred-form (format 2) certificates

`checkT3_sound`: the `Float`-box checker `checkT3` (natural and nested centred-form leaves,
`RealFPGridNative/TM.lean`) on `env.map toIC` implies realfp's kernel checker `KF.checkM` on
`env`, whose soundness `RealFP.checkM_sound` rests on `RealFP.encK_mem` (Mathlib's mean value
theorem and `HasDerivAt` rules for every `IExpr` node). Entry points: `proveT_le` / `proveT_ge`
(one certificate) and `proveTopT_le` / `proveTopT_ge` (split certificates). -/

open Interval64 Interval64.KF RealFP.IntervalTactic

namespace RealFP.Grid

set_option linter.concreteInstances false

theorem bitsOf_toI {X : KI} (h : WF X) : bitsOf (toI X) = ⟨canon X.lo, canon X.hi⟩ := by
  show KI.mk (toF X.lo).toBits.toNat (toF X.hi).toBits.toNat = _
  rw [toNat_toBits_toF h.1, toNat_toBits_toF h.2]

theorem evalFE_map {env : List KI} (hw : ∀ X ∈ env, WF X) (e : IExpr) :
    evalFE (env.map toIC) (compile e) = toI (evalK env e) := by
  rw [evalFE_compile]
  exact (evalK_toI hw e).1.symm

theorem isNaN_canon (n : Nat) : isNaN (canon n) = isNaN n := by
  unfold KF.canon
  cases h : isNaN n <;> simp [h, isNaN_qNaN]

theorem canon_of_not_isNaN {n : Nat} (h : isNaN n = false) : canon n = n := by
  simp [KF.canon, h]

theorem posK_canon {a b : Nat} (h : posK ⟨canon a, canon b⟩ = true) : posK ⟨a, b⟩ = true := by
  unfold posK at *
  cases ha : isNaN a <;> cases hb : isNaN b <;> simp_all [KF.canon, isNaN_qNaN]

theorem nzK_canon {a b : Nat} (h : nzK ⟨canon a, canon b⟩ = true) : nzK ⟨a, b⟩ = true := by
  unfold nzK at *
  cases ha : isNaN a <;> cases hb : isNaN b <;> simp_all [KF.canon, isNaN_qNaN]

theorem condF_pos {env : List KI} (hw : ∀ X ∈ env, WF X) {a : IExpr}
    (h : condF (env.map toIC) (.pos a) = true) : posK (evalK env a) = true := by
  simp only [condF, evalFE_map hw, bitsOf_toI (evalK_toI hw a).2] at h
  exact posK_canon h

theorem condF_nz {env : List KI} (hw : ∀ X ∈ env, WF X) {a : IExpr}
    (h : condF (env.map toIC) (.nz a) = true) : nzK (evalK env a) = true := by
  simp only [condF, evalFE_map hw, bitsOf_toI (evalK_toI hw a).2] at h
  exact nzK_canon h

/-- The side-condition list implies `domOK`. -/
theorem domConds_sound {env : List KI} (hw : ∀ X ∈ env, WF X) :
    ∀ e : IExpr, (domConds e).all (condF (env.map toIC)) = true → domOK env e = true := by
  intro e
  induction e with
  | var => intro _; rfl
  | rat => intro _; rfl
  | pi => intro _; rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro h
    simp only [domConds, List.all_append, Bool.and_eq_true] at h
    simp only [domOK, iha h.1, ihb h.2, Bool.and_self]
  | div a b iha ihb =>
    intro h
    simp only [domConds, List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil,
      Bool.and_true] at h
    simp only [domOK, iha h.1.1, ihb h.1.2, condF_nz hw h.2, Bool.and_self]
  | inv a iha | abs a iha =>
    intro h
    simp only [domConds, List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil,
      Bool.and_true] at h
    simp only [domOK, iha h.1, condF_nz hw h.2, Bool.and_self]
  | tan a iha =>
    intro h
    simp only [domConds, List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil,
      Bool.and_true] at h
    simp only [domOK, iha h.1, condF_nz hw h.2, Bool.and_self]
  | sqrt a iha | log a iha | log2 a iha | log10 a iha | asin a iha | acos a iha =>
    intro h
    simp only [domConds, List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil,
      Bool.and_true] at h
    simp only [domOK, iha h.1, condF_pos hw h.2, Bool.and_self]
  | neg a iha | pow a _ iha | exp a iha | sin a iha | cos a iha | atan a iha | sinh a iha
    | cosh a iha | tanh a iha =>
    intro h
    simp only [domConds] at h
    simp only [domOK, iha h]
  | atan2 | matan | ext | extN =>
    intro h
    simp [domConds, condF] at h

theorem cenOKF_sound {env : List KI} (hw : ∀ X ∈ env, WF X) {e : IExpr} {i m : Nat}
    (h : cenOKF (env.map toIC) e i m = true) : cenOK env e i m = true := by
  have hX := getD_wf hw i
  simp only [cenOKF, getD_map_toIC, List.length_map, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hl, hd⟩, hf⟩, hln⟩, hhn⟩, hlm⟩, hmh⟩ := h
  have e1 : (toIC (env.getD i zeroK)).lo.toBits.toNat = canon (env.getD i zeroK).lo :=
    toNat_toBits_toF hX.1
  have e2 : (toIC (env.getD i zeroK)).hi.toBits.toNat = canon (env.getD i zeroK).hi :=
    toNat_toBits_toF hX.2
  rw [e1, isNaN_canon] at hln
  rw [e2, isNaN_canon] at hhn
  rw [e1, canon_of_not_isNaN hln] at hlm
  rw [e2, canon_of_not_isNaN hhn] at hmh
  simp only [cenOK, hl, domConds_sound hw e hd, hf, hln, hhn, hlm, hmh, Bool.not_false,
    Bool.and_self]

/-- The kernel centring that `encF` performs on `env.map toIC` (a failed side condition becomes
the natural enclosure). -/
def toEC (e : IExpr) : CenF → List KI → ECert
  | .nat, _ => .nat
  | .cen i m k, env =>
    if cenOKF (env.map toIC) e i m then .cen i m (toEC e k (env.set i ⟨m, m⟩)) else .nat

theorem encF_eq (e : IExpr) : ∀ (k : CenF) (env : List KI), (∀ X ∈ env, WF X) →
    encF e k (env.map toIC) = toI (encK e (toEC e k env) env) ∧ WF (encK e (toEC e k env) env) := by
  intro k
  induction k with
  | nat =>
    intro env hw
    exact ⟨evalFE_map hw e, (evalK_toI hw e).2⟩
  | cen i m k ih =>
    intro env hw
    cases hc : cenOKF (env.map toIC) e i m
    · simp only [encF, toEC, hc, Bool.false_eq_true, ↓reduceIte, encK]
      exact ⟨evalFE_map hw e, (evalK_toI hw e).2⟩
    have hK := cenOKF_sound hw hc
    have hfin : finK m = true := by
      simp only [cenOK, Bool.and_eq_true] at hK; exact hK.1.1.1.1.2
    have hmw : m < 2 ^ 64 := by
      simp only [finK, Bool.and_eq_true] at hfin; exact Nat.blt_eq ▸ hfin.2
    have hwp : WF ⟨m, m⟩ := ⟨hmw, hmw⟩
    have hw' := set_wf hw i hwp
    obtain ⟨ih1, ih2⟩ := ih (env.set i ⟨m, m⟩) hw'
    have hX := getD_wf hw i
    have hD := evalK_toI hw (e.deriv i)
    have hset : (env.map toIC).set i ⟨toFlC m, toFlC m⟩ = (env.set i ⟨m, m⟩).map toIC := by
      rw [List.map_set]; rfl
    simp only [encF, toEC, hc, ↓reduceIte, encK, hK, Bool.cond_true]
    refine ⟨?_, add_wf ih2 (mul_wf hD.2 (sub_wf hX hwp))⟩
    rw [add_toI ih2 (mul_wf hD.2 (sub_wf hX hwp)), mul_toI hD.2 (sub_wf hX hwp), sub_toI hX hwp,
      hset, ih1, evalFE_map hw, getD_map_toIC]
    rfl

/-- **Enclosure theorem for the first-order (centred-form) Taylor model.** For any centring `k`
(e.g. `cenOf`: every non-degenerate variable at its midpoint) and any point `xs` of the box `env`,
`encF e k` encloses `e` — whether or not the side conditions hold (then it is the natural
enclosure). Real-number semantics (`IExpr.denote`, including `exp`, `log`, `sin`, ...). -/
theorem encF_mem (e : IExpr) (k : CenF) (env : List KI) (hw : ∀ X ∈ env, WF X) (xs : List ℝ)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) :
    e.denote xs ∈ (encF e k (env.map toIC)).toSet := by
  rw [(encF_eq e k env hw).1]
  exact (RealFP.encK_mem e _ env xs hw hxs).1

/-- The kernel certificate checked by `checkT3` on `env.map toIC`. -/
def TCert.toM (e : IExpr) : TCert → List KI → MCert
  | .leaf k, env => .enc (toEC e k env)
  | .split i m l r, env =>
    .split i m (l.toM e (env.set i ⟨(env.getD i zeroK).lo, m⟩))
      (r.toM e (env.set i ⟨m, (env.getD i zeroK).hi⟩))

theorem checkT3_sound (e : IExpr) (g : KI → Bool) (hg : CanonOK g) (upper : Bool) :
    ∀ (t : TCert) (env : List KI), (∀ X ∈ env, WF X) → checkT3 e g t (env.map toIC) = true →
      checkM e g upper (t.toM e env) env = true := by
  intro t
  induction t with
  | leaf k =>
    intro env hw h
    obtain ⟨h1, h2⟩ := encF_eq e k env hw
    simp only [checkT3, h1, bitsOf_toI h2] at h
    simp only [TCert.toM, checkM]
    exact hg _ _ h
  | split i m l r ihl ihr =>
    intro env hw h
    rw [checkT3_split_map] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hn, hm⟩, hl⟩, hr⟩ := h
    have hm' : m < 2 ^ 64 := Nat.blt_eq ▸ hm
    have hwi := getD_wf hw i
    have hwl : ∀ X ∈ env.set i ⟨(env.getD i zeroK).lo, m⟩, WF X :=
      set_wf hw i (Y := ⟨(env.getD i zeroK).lo, m⟩) ⟨hwi.1, hm'⟩
    have hwr : ∀ X ∈ env.set i ⟨m, (env.getD i zeroK).hi⟩, WF X :=
      set_wf hw i (Y := ⟨m, (env.getD i zeroK).hi⟩) ⟨hm', hwi.2⟩
    simp only [TCert.toM, checkM, hn, hm,
      ihl _ hwl hl, ihr _ hwr hr, Bool.and_self]


/-- `e ≤ c` on the boxes `bs` from one format-2 certificate (`native_decide` on `checkGridT`). -/
theorem proveT_le (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (d : Nat) (hex : String)
    (h : checkGridT e true (KI.ofRat c).lo d 0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : e.denote xs ≤ (c : ℝ) := by
  rw [checkGridT_eq] at h
  simp only [↓reduceIte] at h
  exact RealFP.proveM_le e bs c _ (checkT3_sound e _ (gLe_canon _) true _ _ (boxes_wf bs) h) xs hxs

theorem proveT_ge (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (d : Nat) (hex : String)
    (h : checkGridT e false (KI.ofRat c).hi d 0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : (c : ℝ) ≤ e.denote xs := by
  rw [checkGridT_eq] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact RealFP.proveM_ge e bs c _ (checkT3_sound e _ (gGe_canon _) false _ _ (boxes_wf bs) h) xs hxs

/-- Split format-2 certificate: `midsOK` (kernel) and every sub-check (`native_decide`). -/
theorem proveTopT_le (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (d : Nat) (t : Top)
    (hm : t.midsOK = true)
    (hj : AllP (fun j => Job.checkT e true (KI.ofRat c).lo d j = true) (t.jobs (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : e.denote xs ≤ (c : ℝ) := by
  have h := Top.soundTP e true (KI.ofRat c).lo d t (boxes bs) hm hj
  simp only [↓reduceIte] at h
  exact RealFP.proveM_le e bs c _ (checkT3_sound e _ (gLe_canon _) true _ _ (boxes_wf bs) h) xs hxs

theorem proveTopT_ge (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (d : Nat) (t : Top)
    (hm : t.midsOK = true)
    (hj : AllP (fun j => Job.checkT e false (KI.ofRat c).hi d j = true) (t.jobs (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : (c : ℝ) ≤ e.denote xs := by
  have h := Top.soundTP e false (KI.ofRat c).hi d t (boxes bs) hm hj
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact RealFP.proveM_ge e bs c _ (checkT3_sound e _ (gGe_canon _) false _ _ (boxes_wf bs) h) xs hxs

/-- Two-level split format-2 certificate (`grid/gen_lean.py` on a format-2 split certificate). -/
theorem proveTopT2_le (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (t : TopT) (hm : t.midsOK = true)
    (hl : AllP (fun p => checkT3 e (gLe (KI.ofRat c).lo) p.1 (p.2.map toIC) = true)
      (t.leaves (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : e.denote xs ≤ (c : ℝ) :=
  RealFP.proveM_le e bs c _ (checkT3_sound e _ (gLe_canon _) true _ _ (boxes_wf bs)
    (TopT.sound e _ t _ hm hl)) xs hxs

theorem proveTopT2_ge (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (t : TopT) (hm : t.midsOK = true)
    (hl : AllP (fun p => checkT3 e (gGe (KI.ofRat c).hi) p.1 (p.2.map toIC) = true)
      (t.leaves (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : (c : ℝ) ≤ e.denote xs :=
  RealFP.proveM_ge e bs c _ (checkT3_sound e _ (gGe_canon _) false _ _ (boxes_wf bs)
    (TopT.sound e _ t _ hm hl)) xs hxs

end RealFP.Grid
