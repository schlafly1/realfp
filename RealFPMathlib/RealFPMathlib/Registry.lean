/-
Extension registry: plug a new real function into every realfp tactic.

A user supplies (see `RealFPMathlib/Extensions/Erf.lean` for a complete example):

* the Mathlib-side function `f : ℝ → ℝ` (a constant, applied to one argument in goals);
* an `ExtFn` (core, Mathlib-free): the kernel enclosure `evK : KI → KI`, a domain test `domK`, and
  the derivative as an `IExpr` template in `var 0` (built-in functions only); a C fast path can be
  attached to `evK` with `@[implemented_by]`;
* a proof `ExtSound f D F` (enclosure, domain, derivative), tagged `@[realfp_fn]`.

The tactics then reify `f a` as `IExpr.ext k d a` (`k` a key derived from the `ExtFn`'s name),
and every proof they build is stated for an extension table built here from the registered
functions: `ExtTbl.ofList` (the enclosures, used by the kernel) and `ExtSem.ofList` (the real
functions and the user's soundness proofs). Nothing else is trusted: no axioms are added.
-/
import RealFPMathlib.IntervalSound
import RealFPMathlib.IntervalDeriv

open Lean Meta Elab Tactic
open Interval64 Interval64.KF

namespace RealFP

/-! ### Tables from lists -/

/-- The function with key `k` in `l` (first match), `ExtFn.none` if absent. -/
def lookupE (k : Nat) : List (Nat × ExtFn) → ExtFn
  | [] => ExtFn.none
  | (k', F) :: l => if k = k' then F else lookupE k l

/-- The multi-argument function with key `k` in `lN` (first match), `ExtFnN.none` if absent. -/
def lookupEN (k : Nat) : List (Nat × ExtFnN) → ExtFnN
  | [] => ExtFnN.none
  | (k', F) :: l => if k = k' then F else lookupEN k l

/-- Extension table of lists of unary and multi-argument `(key, function)` pairs. -/
@[reducible] def _root_.Interval64.KF.ExtTbl.ofLists (l : List (Nat × ExtFn))
    (lN : List (Nat × ExtFnN)) : ExtTbl :=
  ⟨fun k => lookupE k l, fun k => lookupEN k lN⟩

/-- Extension table of a list of unary `(key, function)` pairs. -/
@[reducible] def _root_.Interval64.KF.ExtTbl.ofList (l : List (Nat × ExtFn)) : ExtTbl :=
  ExtTbl.ofLists l []

/-- The real function and domain with key `k` (parallel lists). -/
noncomputable def lookupR (k : Nat) : List (Nat × ExtFn) → List ((ℝ → ℝ) × (ℝ → Prop)) →
    (ℝ → ℝ) × (ℝ → Prop)
  | (k', _) :: l, q :: qs => if k = k' then q else lookupR k l qs
  | _, _ => (fun _ => 0, fun _ => False)

/-- The multi-argument real function and domain with key `k` (parallel lists). -/
noncomputable def lookupRN (k : Nat) : List (Nat × ExtFnN) → List ((List ℝ → ℝ) × (List ℝ → Prop)) →
    (List ℝ → ℝ) × (List ℝ → Prop)
  | (k', _) :: l, q :: qs => if k = k' then q else lookupRN k l qs
  | _, _ => (fun _ => 0, fun _ => False)

/-- Unified unary soundness relative to table semantics `(fn, fnN)` (covers both `ExtSound`
and `ExtSoundDep`). -/
structure ExtSound1 (fn : Nat → ℝ → ℝ) (fnN : Nat → List ℝ → ℝ)
    (f : ℝ → ℝ) (D : ℝ → Prop) (F : ExtFn) : Prop where
  enc : ∀ X : KI, WF X → isNaN X.lo = false → isNaN X.hi = false → WF (F.evK X) →
    ∀ x : ℝ, x ∈ (toI X).toSet → f x ∈ (toI (F.evK X)).toSet
  dom : ∀ X : KI, WF X → isNaN X.lo = false → isNaN X.hi = false → F.domK X = true →
    ∀ x : ℝ, x ∈ (toI X).toSet → D x
  deriv : ∀ x, D x → HasDerivAt f (F.deriv.denoteWith fn fnN [x]) x

theorem extSound1_none {fn : Nat → ℝ → ℝ} {fnN : Nat → List ℝ → ℝ} :
    ExtSound1 fn fnN (fun _ => 0) (fun _ => False) ExtFn.none where
  enc := extSound_none.enc
  dom := extSound_none.dom
  deriv _ h := h.elim

theorem ExtSound.to1 {fn : Nat → ℝ → ℝ} {fnN : Nat → List ℝ → ℝ}
    {f : ℝ → ℝ} {D : ℝ → Prop} {F : ExtFn} (h : ExtSound f D F) :
    ExtSound1 fn fnN f D F where
  enc := h.enc
  dom := h.dom
  deriv x hx := by rw [denoteWith_of_extFree _ h.deriv_extFree]; exact h.deriv x hx

theorem ExtSoundDep.to1 {fn : Nat → ℝ → ℝ} {fnN : Nat → List ℝ → ℝ}
    {f : ℝ → ℝ} {D : ℝ → Prop} {F : ExtFn} {k' : Nat} {f' : ℝ → ℝ}
    (h : ExtSoundDep f D F k' f') (hfn : fn k' = f') :
    ExtSound1 fn fnN f D F where
  enc := h.enc
  dom := h.dom
  deriv x hx := by
    obtain ⟨d', hd⟩ := h.deriv_eq
    rw [hd]
    simpa [IExpr.denoteWith, hfn] using h.deriv x hx

theorem lookup_sound1 {fn : Nat → ℝ → ℝ} {fnN : Nat → List ℝ → ℝ} :
    ∀ (l : List (Nat × ExtFn)) (qs : List ((ℝ → ℝ) × (ℝ → Prop))),
    List.Forall₂ (fun p q => ExtSound1 fn fnN q.1 q.2 p.2) l qs →
    ∀ k, ExtSound1 fn fnN (lookupR k l qs).1 (lookupR k l qs).2 (lookupE k l)
  | [], [], _, _ => extSound1_none
  | (k', F) :: l, q :: qs, .cons h hs, k => by
    unfold lookupR lookupE
    split_ifs
    · exact h
    · exact lookup_sound1 l qs hs k

theorem lookupN_sound : ∀ (lN : List (Nat × ExtFnN)) (qsN : List ((List ℝ → ℝ) × (List ℝ → Prop))),
    List.Forall₂ (fun p q => ExtSoundN q.1 q.2 p.2) lN qsN →
    ∀ k, ExtSoundN (lookupRN k lN qsN).1 (lookupRN k lN qsN).2 (lookupEN k lN)
  | [], [], _, _ => extSoundN_none
  | (k', F) :: lN, q :: qsN, .cons h hs, k => by
    unfold lookupRN lookupEN
    split_ifs
    · exact h
    · exact lookupN_sound lN qsN hs k

/-- Real semantics of `ExtTbl.ofLists l lN`, from the soundness proofs `h` and `hN`. -/
@[reducible] noncomputable def _root_.RealFP.ExtSem.ofLists
    (l : List (Nat × ExtFn)) (qs : List ((ℝ → ℝ) × (ℝ → Prop)))
    (lN : List (Nat × ExtFnN)) (qsN : List ((List ℝ → ℝ) × (List ℝ → Prop)))
    (h : List.Forall₂ (fun p q => ExtSound1 (fun k => (lookupR k l qs).1)
      (fun k => (lookupRN k lN qsN).1) q.1 q.2 p.2) l qs)
    (hN : List.Forall₂ (fun p q => ExtSoundN q.1 q.2 p.2) lN qsN) :
    @ExtSem (ExtTbl.ofLists l lN) :=
  @ExtSem.mk (ExtTbl.ofLists l lN)
    (fun k => (lookupR k l qs).1)
    (fun k => (lookupRN k lN qsN).1)
    (fun k => (lookupR k l qs).2)
    (fun k => (lookupRN k lN qsN).2)
    (fun k => (lookup_sound1 l qs h k).enc)
    (fun k => (lookup_sound1 l qs h k).dom)
    (fun k => (lookup_sound1 l qs h k).deriv)
    (lookupN_sound lN qsN hN)


/-- Convenience wrapper for 2-argument functions `f : ℝ → ℝ → ℝ`. Tag with `@[realfp_fn]`. -/
structure ExtSound2 (f : ℝ → ℝ → ℝ) (D : ℝ → ℝ → Prop) (F : ExtFnN) : Prop where
  arity : F.arity = 2
  enc : ∀ X Y : KI, WF X → isNaN X.lo = false → isNaN X.hi = false →
    WF Y → isNaN Y.lo = false → isNaN Y.hi = false → WF (F.evK [X, Y]) →
    ∀ x y : ℝ, x ∈ (toI X).toSet → y ∈ (toI Y).toSet → f x y ∈ (toI (F.evK [X, Y])).toSet
  dom : ∀ X Y : KI, WF X → isNaN X.lo = false → isNaN X.hi = false →
    WF Y → isNaN Y.lo = false → isNaN Y.hi = false → F.domK [X, Y] = true →
    ∀ x y : ℝ, x ∈ (toI X).toSet → y ∈ (toI Y).toSet → D x y
  derivs_len : F.derivs.length = 2
  derivs_extFree : F.derivs.all IExpr.extFree = true
  deriv : ∀ {x₀ : ℝ} {g₀ g₁ : ℝ → ℝ} {g₀' g₁' : ℝ},
    D (g₀ x₀) (g₁ x₀) → HasDerivAt g₀ g₀' x₀ → HasDerivAt g₁ g₁' x₀ →
    HasDerivAt (fun t => f (g₀ t) (g₁ t))
      ((F.derivs.getD 0 (.rat 0)).denoteB [g₀ x₀, g₁ x₀] * g₀' +
       (F.derivs.getD 1 (.rat 0)).denoteB [g₀ x₀, g₁ x₀] * g₁') x₀

theorem ExtSound2.toN {f : ℝ → ℝ → ℝ} {D : ℝ → ℝ → Prop} {F : ExtFnN} (h : ExtSound2 f D F) :
    ExtSoundN (fun xs => f (xs.getD 0 0) (xs.getD 1 0))
      (fun xs => D (xs.getD 0 0) (xs.getD 1 0)) F where
  enc Xs hlen hwf hF xs hmem := by
    rw [h.arity] at hlen
    rcases Xs with _ | ⟨X, _ | ⟨Y, _ | _⟩⟩ <;> simp at hlen
    rcases hmem with _ | ⟨hx, _ | ⟨hy, _⟩⟩
    have hX := hwf X (by simp)
    have hY := hwf Y (by simp)
    exact h.enc X Y hX.1 hX.2.1 hX.2.2 hY.1 hY.2.1 hY.2.2 hF _ _ hx hy
  dom Xs hlen hwf hdom xs hmem := by
    rw [h.arity] at hlen
    rcases Xs with _ | ⟨X, _ | ⟨Y, _ | _⟩⟩ <;> simp at hlen
    rcases hmem with _ | ⟨hx, _ | ⟨hy, _⟩⟩
    have hX := hwf X (by simp)
    have hY := hwf Y (by simp)
    exact h.dom X Y hX.1 hX.2.1 hX.2.2 hY.1 hY.2.1 hY.2.2 hdom _ _ hx hy
  derivs_len := h.derivs_len.trans h.arity.symm
  derivs_extFree := h.derivs_extFree
  deriv x₀ gs g's hgs hg's hD hfor := by
    rw [h.arity] at hgs hg's
    rcases gs with _ | ⟨g₀, _ | ⟨g₁, _ | _⟩⟩ <;> simp at hgs
    rcases g's with _ | ⟨g₀', _ | ⟨g₁', _ | _⟩⟩ <;> simp at hg's
    rcases hfor with _ | ⟨hd₀, _ | ⟨hd₁, _⟩⟩
    rcases hdF : F.derivs with _ | ⟨d₀, _ | ⟨d₁, _ | _⟩⟩
    · have := h.derivs_len; rw [hdF] at this; simp at this
    · have := h.derivs_len; rw [hdF] at this; simp at this
    · have hd := h.deriv (by simpa using hD) hd₀ hd₁
      rw [hdF] at hd
      simpa [List.zipWith, add_zero] using hd
    · have := h.derivs_len; rw [hdF] at this; simp at this

/-- Convenience wrapper for 3-argument functions `f : ℝ → ℝ → ℝ → ℝ`. Tag with `@[realfp_fn]`. -/
structure ExtSound3 (f : ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ → Prop) (F : ExtFnN) : Prop where
  arity : F.arity = 3
  enc : ∀ X Y Z : KI, WF X → isNaN X.lo = false → isNaN X.hi = false →
    WF Y → isNaN Y.lo = false → isNaN Y.hi = false →
    WF Z → isNaN Z.lo = false → isNaN Z.hi = false → WF (F.evK [X, Y, Z]) →
    ∀ x y z : ℝ, x ∈ (toI X).toSet → y ∈ (toI Y).toSet → z ∈ (toI Z).toSet →
      f x y z ∈ (toI (F.evK [X, Y, Z])).toSet
  dom : ∀ X Y Z : KI, WF X → isNaN X.lo = false → isNaN X.hi = false →
    WF Y → isNaN Y.lo = false → isNaN Y.hi = false →
    WF Z → isNaN Z.lo = false → isNaN Z.hi = false → F.domK [X, Y, Z] = true →
    ∀ x y z : ℝ, x ∈ (toI X).toSet → y ∈ (toI Y).toSet → z ∈ (toI Z).toSet → D x y z
  derivs_len : F.derivs.length = 3
  derivs_extFree : F.derivs.all IExpr.extFree = true
  deriv : ∀ {x₀ : ℝ} {g₀ g₁ g₂ : ℝ → ℝ} {g₀' g₁' g₂' : ℝ},
    D (g₀ x₀) (g₁ x₀) (g₂ x₀) → HasDerivAt g₀ g₀' x₀ → HasDerivAt g₁ g₁' x₀ → HasDerivAt g₂ g₂' x₀ →
    HasDerivAt (fun t => f (g₀ t) (g₁ t) (g₂ t))
      ((F.derivs.getD 0 (.rat 0)).denoteB [g₀ x₀, g₁ x₀, g₂ x₀] * g₀' +
       (F.derivs.getD 1 (.rat 0)).denoteB [g₀ x₀, g₁ x₀, g₂ x₀] * g₁' +
       (F.derivs.getD 2 (.rat 0)).denoteB [g₀ x₀, g₁ x₀, g₂ x₀] * g₂') x₀

theorem ExtSound3.toN {f : ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ → Prop} {F : ExtFnN} (h : ExtSound3 f D F) :
    ExtSoundN (fun xs => f (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0))
      (fun xs => D (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0)) F where
  enc Xs hlen hwf hF xs hmem := by
    rw [h.arity] at hlen
    rcases Xs with _ | ⟨X, _ | ⟨Y, _ | ⟨Z, _ | _⟩⟩⟩ <;> simp at hlen
    rcases hmem with _ | ⟨hx, _ | ⟨hy, _ | ⟨hz, _⟩⟩⟩
    have hX := hwf X (by simp); have hY := hwf Y (by simp); have hZ := hwf Z (by simp)
    exact h.enc X Y Z hX.1 hX.2.1 hX.2.2 hY.1 hY.2.1 hY.2.2 hZ.1 hZ.2.1 hZ.2.2 hF _ _ _ hx hy hz
  dom Xs hlen hwf hdom xs hmem := by
    rw [h.arity] at hlen
    rcases Xs with _ | ⟨X, _ | ⟨Y, _ | ⟨Z, _ | _⟩⟩⟩ <;> simp at hlen
    rcases hmem with _ | ⟨hx, _ | ⟨hy, _ | ⟨hz, _⟩⟩⟩
    have hX := hwf X (by simp); have hY := hwf Y (by simp); have hZ := hwf Z (by simp)
    exact h.dom X Y Z hX.1 hX.2.1 hX.2.2 hY.1 hY.2.1 hY.2.2 hZ.1 hZ.2.1 hZ.2.2 hdom _ _ _ hx hy hz
  derivs_len := h.derivs_len.trans h.arity.symm
  derivs_extFree := h.derivs_extFree
  deriv x₀ gs g's hgs hg's hD hfor := by
    rw [h.arity] at hgs hg's
    rcases gs with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | _⟩⟩⟩ <;> simp at hgs
    rcases g's with _ | ⟨g₀', _ | ⟨g₁', _ | ⟨g₂', _ | _⟩⟩⟩ <;> simp at hg's
    rcases hfor with _ | ⟨hd₀, _ | ⟨hd₁, _ | ⟨hd₂, _⟩⟩⟩
    rcases hdF : F.derivs with _ | ⟨d₀, _ | ⟨d₁, _ | ⟨d₂, _ | _⟩⟩⟩
    · have := h.derivs_len; rw [hdF] at this; simp at this
    · have := h.derivs_len; rw [hdF] at this; simp at this
    · have := h.derivs_len; rw [hdF] at this; simp at this
    · have hd := h.deriv (by simpa using hD) hd₀ hd₁ hd₂
      rw [hdF] at hd
      refine hd.congr_deriv ?_
      simp [List.zipWith]; ring
    · have := h.derivs_len; rw [hdF] at this; simp at this


/-! ### Monotone functions from rational point bounds

`ExtFn.ofMono fl fu m M` encloses a monotone `f` on `[a, b]` by `[fl a, fu b]` (rational lower
and upper bounds of `f` at the endpoints, `m`/`M` global bounds for infinite endpoints), rounded
outward to floats. `ExtSound.ofMono` proves it sound from the point bounds. -/

/-- Rational value of a bit pattern (`none` for `±∞`/NaN). -/
def ratOfBits (b : Nat) : Option ℚ := Spec.bitsToRat? (UInt64.ofNat b)

/-- Monotone extension from rational point bounds `fl ≤ f ≤ fu` and global bounds `m ≤ f ≤ M`. -/
def _root_.Interval64.KF.ExtFn.ofMono (name : String) (fl fu : ℚ → ℚ) (m M : ℚ)
    (domK : KI → Bool) (deriv : IExpr) : ExtFn where
  name := name
  evK X := KI.ofRatInterval ((ratOfBits X.lo).elim m fl) ((ratOfBits X.hi).elim M fu)
  domK := domK
  deriv := deriv

theorem le_of_mem_lo {X : KI} (hX : WF X) (hn : isNaN X.lo = false) {a : ℚ}
    (ha : ratOfBits X.lo = some a) {x : ℝ} (hx : x ∈ (toI X).toSet) : (a : ℝ) ≤ x := by
  have hb : Spec.bitsToRat? (toF X.lo).toBits = some a := by
    rw [toBits_toF_of_not_nan hX.1 hn]; exact ha
  have h := (mem_toSet_iff_toE.1 hx).1.2
  rw [show (toI X).lo = toF X.lo from rfl, toE_of_bitsToRat? hb] at h
  exact_mod_cast h

theorem ge_of_mem_hi {X : KI} (hX : WF X) (hn : isNaN X.hi = false) {b : ℚ}
    (hb : ratOfBits X.hi = some b) {x : ℝ} (hx : x ∈ (toI X).toSet) : x ≤ (b : ℝ) := by
  have hb' : Spec.bitsToRat? (toF X.hi).toBits = some b := by
    rw [toBits_toF_of_not_nan hX.2 hn]; exact hb
  have h := (mem_toSet_iff_toE.1 hx).2.2
  rw [show (toI X).hi = toF X.hi from rfl, toE_of_bitsToRat? hb'] at h
  exact_mod_cast h

theorem ExtSound.ofMono {f : ℝ → ℝ} {D : ℝ → Prop} {name : String} {fl fu : ℚ → ℚ} {m M : ℚ}
    {domK : KI → Bool} {deriv : IExpr} (hmono : Monotone f)
    (hl : ∀ q : ℚ, (fl q : ℝ) ≤ f q) (hu : ∀ q : ℚ, f q ≤ (fu q : ℝ))
    (hm : ∀ x, (m : ℝ) ≤ f x) (hM : ∀ x, f x ≤ (M : ℝ))
    (hdom : ∀ X : KI, WF X → isNaN X.lo = false → isNaN X.hi = false → domK X = true →
      ∀ x : ℝ, x ∈ (toI X).toSet → D x)
    (hfree : deriv.extFree = true) (hder : ∀ x, D x → HasDerivAt f (deriv.denoteB [x]) x) :
    ExtSound f D (ExtFn.ofMono name fl fu m M domK deriv) where
  enc X hX hlo hhi _ x hx := by
    show f x ∈ (toI (KI.ofRatInterval _ _)).toSet
    rw [(KF.ofRatInterval_toI _ _).1]
    apply mem_toSet_ofRatInterval
    · cases ha : ratOfBits X.lo with
      | none => exact hm x
      | some a => exact (hl a).trans (hmono (le_of_mem_lo hX hlo ha hx))
    · cases hb : ratOfBits X.hi with
      | none => exact hM x
      | some b => exact (hmono (ge_of_mem_hi hX hhi hb hx)).trans (hu b)
  dom := hdom
  deriv_extFree := hfree
  deriv := hder


/-! ### Monotone functions from point enclosures

`ExtFn.ofMonoK P guard` encloses a function `f` that is monotone on a set `S` by
`[(P a).lo, (P b).hi]` on `X = [a, b]`, where `P b : KI` encloses `f` at the point with bit
pattern `b` (e.g. a built-in expression evaluated by `evalK [ptK b] e`, or rational bounds near a
removable singularity). `guard X` must imply `X ⊆ S` (otherwise the result is `whole`). -/

/-- The point interval of a bit pattern. -/
def ptK (b : Nat) : KI := ⟨b, b⟩

theorem mem_ptK {b : Nat} (hb0 : b < 2 ^ 64) {q : ℚ} (hq : ratOfBits b = some q) :
    (q : ℝ) ∈ (toI (ptK b)).toSet := by
  have hb : Spec.bitsToRat? (toF b).toBits = some q := by
    unfold Spec.bitsToRat?; rw [unpack_toF hb0, ← unpackBits_ofNat hb0]; exact hq
  have hn := isNaN_false_of_bitsToRat? hb
  have he := toE_of_bitsToRat? hb
  exact mem_toSet_of_toE hn hn (by show (toF b).toE ≤ _; rw [he])
    (by show _ ≤ (toF b).toE; rw [he])

/-- A built-in expression evaluated by the kernel at a point encloses its value there. -/
theorem denote_mem_evalK_pt {b : Nat} (hb : b < 2 ^ 64) {q : ℚ} (hq : ratOfBits b = some q)
    (e : IExpr) : e.denote [(q : ℝ)] ∈ (toI (evalK [ptK b] e)).toSet := by
  have hw : ∀ X ∈ [ptK b], WF X := by
    intro X hX; simp only [List.mem_singleton] at hX; subst hX; exact ⟨hb, hb⟩
  rw [(evalK_toI hw e).1]
  exact eval_sound (List.Forall₂.cons (mem_ptK hb hq) List.Forall₂.nil) e


/-- A built-in expression evaluated by the kernel on a box encloses its values there. -/
theorem denote_mem_evalK {X : KI} (hX : WF X) {x : ℝ} (hx : x ∈ (toI X).toSet) (e : IExpr) :
    e.denote [x] ∈ (toI (evalK [X] e)).toSet := by
  have hw : ∀ Y ∈ [X], WF Y := by
    intro Y hY; simp only [List.mem_singleton] at hY; subst hY; exact hX
  rw [(evalK_toI hw e).1]
  exact eval_sound (List.Forall₂.cons hx List.Forall₂.nil) e

/-- Combine the lower end of one enclosure with the upper end of another. -/
theorem mem_mix {Y Z : KI} {u v r : ℝ} (hu : u ∈ (toI Y).toSet) (hv : v ∈ (toI Z).toSet)
    (h1 : u ≤ r) (h2 : r ≤ v) : r ∈ (toI (⟨Y.lo, Z.hi⟩ : KI)).toSet := by
  have a := mem_toSet_iff_toE.1 hu
  have b := mem_toSet_iff_toE.1 hv
  apply mem_toSet_iff_toE.2
  exact ⟨⟨a.1.1, a.1.2.trans (by exact_mod_cast h1)⟩,
    ⟨b.2.1, (by exact_mod_cast h2 : (r : EReal) ≤ v).trans b.2.2⟩⟩

/-- Monotone (on `guard`ed boxes) extension from point enclosures `P`. -/
def _root_.Interval64.KF.ExtFn.ofMonoK (name : String) (P : Nat → KI) (guard : KI → Bool)
    (domK : KI → Bool) (deriv : IExpr) : ExtFn where
  name := name
  evK X := bif guard X then
      ⟨match ratOfBits X.lo with | some _ => (P X.lo).lo | none => KI.whole.lo,
       match ratOfBits X.hi with | some _ => (P X.hi).hi | none => KI.whole.hi⟩
    else KI.whole
  domK := domK
  deriv := deriv

theorem whole_lo_toE (y : ℝ) : (toF KI.whole.lo).isNaN = false ∧ (toF KI.whole.lo).toE ≤ (y : EReal) :=
  (mem_toSet_iff_toE.1 (show y ∈ (toI KI.whole).toSet by rw [toI_whole]; exact mem_toSet_whole _)).1

theorem whole_hi_toE (y : ℝ) : (toF KI.whole.hi).isNaN = false ∧ (y : EReal) ≤ (toF KI.whole.hi).toE :=
  (mem_toSet_iff_toE.1 (show y ∈ (toI KI.whole).toSet by rw [toI_whole]; exact mem_toSet_whole _)).2

/-- An endpoint with a rational value belongs to a nonempty box. -/
theorem lo_mem {X : KI} (hX : WF X) (hn : isNaN X.lo = false) {a : ℚ} (ha : ratOfBits X.lo = some a)
    {x : ℝ} (hx : x ∈ (toI X).toSet) : (a : ℝ) ∈ (toI X).toSet := by
  have hb : Spec.bitsToRat? (toF X.lo).toBits = some a := by
    rw [toBits_toF_of_not_nan hX.1 hn]; exact ha
  have h := mem_toSet_iff_toE.1 hx
  refine mem_toSet_of_toE h.1.1 h.2.1 ?_ ?_
  · show (toF X.lo).toE ≤ _; rw [toE_of_bitsToRat? hb]
  · exact le_trans (by exact_mod_cast le_of_mem_lo hX hn ha hx) h.2.2

theorem hi_mem {X : KI} (hX : WF X) (hn : isNaN X.hi = false) {b : ℚ} (hb : ratOfBits X.hi = some b)
    {x : ℝ} (hx : x ∈ (toI X).toSet) : (b : ℝ) ∈ (toI X).toSet := by
  have hb' : Spec.bitsToRat? (toF X.hi).toBits = some b := by
    rw [toBits_toF_of_not_nan hX.2 hn]; exact hb
  have h := mem_toSet_iff_toE.1 hx
  refine mem_toSet_of_toE h.1.1 h.2.1 ?_ ?_
  · exact le_trans h.1.2 (by exact_mod_cast ge_of_mem_hi hX hn hb hx)
  · show _ ≤ (toF X.hi).toE; rw [toE_of_bitsToRat? hb']

theorem ExtSound.ofMonoK {f : ℝ → ℝ} {D : ℝ → Prop} {S : Set ℝ} {name : String} {P : Nat → KI}
    {guard domK : KI → Bool} {deriv : IExpr} (hmono : MonotoneOn f S)
    (hg : ∀ X : KI, WF X → isNaN X.lo = false → isNaN X.hi = false → guard X = true →
      ∀ x : ℝ, x ∈ (toI X).toSet → x ∈ S)
    (hP : ∀ (b : Nat) (q : ℚ), b < 2 ^ 64 → ratOfBits b = some q → (q : ℝ) ∈ S →
      f q ∈ (toI (P b)).toSet)
    (hdom : ∀ X : KI, WF X → isNaN X.lo = false → isNaN X.hi = false → domK X = true →
      ∀ x : ℝ, x ∈ (toI X).toSet → D x)
    (hfree : deriv.extFree = true) (hder : ∀ x, D x → HasDerivAt f (deriv.denoteB [x]) x) :
    ExtSound f D (ExtFn.ofMonoK name P guard domK deriv) where
  enc X hX hlo hhi _ x hx := by
    show f x ∈ (toI (bif guard X then _ else _)).toSet
    cases hgX : guard X with
    | false => simp only [Bool.cond_false]; rw [toI_whole]; exact mem_toSet_whole _
    | true =>
      simp only [Bool.cond_true]
      have hS := hg X hX hlo hhi hgX
      apply mem_toSet_iff_toE.2
      constructor
      · rcases ha : ratOfBits X.lo with _ | a
        · exact whole_lo_toE (f x)
        · have hm := mem_toSet_iff_toE.1 (hP X.lo a hX.1 ha (hS _ (lo_mem hX hlo ha hx)))
          refine ⟨hm.1.1, le_trans hm.1.2 ?_⟩
          exact_mod_cast hmono (hS _ (lo_mem hX hlo ha hx)) (hS x hx) (le_of_mem_lo hX hlo ha hx)
      · rcases hb : ratOfBits X.hi with _ | b
        · exact whole_hi_toE (f x)
        · have hm := mem_toSet_iff_toE.1 (hP X.hi b hX.2 hb (hS _ (hi_mem hX hhi hb hx)))
          refine ⟨hm.2.1, le_trans ?_ hm.2.2⟩
          exact_mod_cast hmono (hS x hx) (hS _ (hi_mem hX hhi hb hx)) (ge_of_mem_hi hX hhi hb hx)
  dom := hdom
  deriv_extFree := hfree
  deriv := hder


/-- A function vanishing at `0` with nonnegative derivative on `[0, x]` is nonnegative at `x`
(for proving point bounds by comparing derivatives). -/
theorem nonneg_of_hasDerivAt {F F' : ℝ → ℝ} {x : ℝ} (h0 : F 0 = 0)
    (hd : ∀ y, 0 ≤ y → y ≤ x → HasDerivAt F (F' y) y)
    (hpos : ∀ y, 0 ≤ y → y ≤ x → 0 ≤ F' y) (hx : 0 ≤ x) : 0 ≤ F x := by
  have hm : MonotoneOn F (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun y hy => (hd y hy.1 hy.2).continuousAt.continuousWithinAt
    · intro y hy; rw [interior_Icc] at hy
      exact (hd y hy.1.le hy.2.le).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Icc] at hy
      rw [(hd y hy.1.le hy.2.le).deriv]; exact hpos y hy.1.le hy.2.le
  have := hm ⟨le_refl (0:ℝ), hx⟩ ⟨hx, le_refl x⟩ hx
  rw [h0] at this; exact this

/-! ### The registry -/

structure ExtEntry where
  fn : Name
  ext : Name
  sound : Name
  key : Nat
  depKey : Option Nat := none
  deriving Inhabited, Repr

inductive ExtNKind where
  | s2
  | s3
  | sN
  deriving Inhabited, Repr, BEq

structure ExtEntryN where
  fn : Name
  arity : Nat
  ext : Name
  sound : Name
  key : Nat
  kind : ExtNKind
  deriving Inhabited, Repr

initialize extRegistry : SimplePersistentEnvExtension ExtEntry (Array ExtEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

initialize extRegistryN : SimplePersistentEnvExtension ExtEntryN (Array ExtEntryN) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

/-- Key of an `ExtFn` or `ExtFnN` declaration (stable: a hash of its name). -/
def extKey : Name → Nat
  | .anonymous => 5381
  | .str p s => s.toList.foldl (fun h c => (h * 131 + c.toNat) % 4294967296) (extKey p)
  | .num p n => (extKey p * 131 + n) % 4294967296

/-- Extract head constant and arity from a `List ℝ → ℝ` uncurried lambda
`fun xs => c (xs.getD 0 0) ... (xs.getD (k - 1) 0)`. -/
def parseUncurriedN (f : Expr) : Option (Name × Nat) :=
  match f with
  | .lam _ _ body _ =>
    let (h, args) := body.getAppFnArgs
    if h.isAnonymous || args.isEmpty then none else some (h, args.size)
  | _ => none

inductive ParsedSound where
  | unary (f D F : Expr)
  | unaryDep (f D F k' f' : Expr)
  | multi2 (f D F : Expr)
  | multi3 (f D F : Expr)
  | multiN (f D F : Expr) (fn : Name) (arity : Nat)

def parseSoundAny (thm : Name) : MetaM ParsedSound := do
  let ty ← whnfR (← inferType (← mkConstWithLevelParams thm))
  match ty.getAppFnArgs with
  | (``ExtSound, #[f, D, F]) => return .unary f D F
  | (``ExtSoundDep, #[f, D, F, k', f']) => return .unaryDep f D F k' f'
  | (``ExtSound2, #[f, D, F]) => return .multi2 f D F
  | (``ExtSound3, #[f, D, F]) => return .multi3 f D F
  | (``ExtSoundN, #[f, D, F]) =>
    let some (fn, arity) := parseUncurriedN f
      | throwError "realfp_fn: for ExtSoundN, f must be fun xs => c (xs.getD 0 0) ... (xs.getD (k-1) 0), got {f}"
    return .multiN f D F fn arity
  | _ => throwError "realfp_fn: `{thm}` must prove ExtSound, ExtSoundDep, ExtSound2, ExtSound3, or ExtSoundN, got{indentExpr ty}"

initialize registerBuiltinAttribute {
  name := `realfp_fn
  descr := "register a real function (unary or multi-argument) for the realfp tactics"
  add := fun thm _ kind => do
    unless kind == AttributeKind.global do throwError "realfp_fn: must be global"
    let ps ← (parseSoundAny thm).run' {} {}
    match ps with
    | .unary f _ F =>
      let some fn := f.constName? | throwError "realfp_fn: the function must be a constant, got {f}"
      let some ext := F.constName? | throwError "realfp_fn: the ExtFn must be a constant, got {F}"
      modifyEnv (extRegistry.addEntry · { fn, ext, sound := thm, key := extKey ext })
    | .unaryDep f _ F k' _ =>
      let some fn := f.constName? | throwError "realfp_fn: the function must be a constant, got {f}"
      let some ext := F.constName? | throwError "realfp_fn: the ExtFn must be a constant, got {F}"
      let k' ← (Meta.reduce k').run' {} {}
      let some dk := k'.rawNatLit? <|> k'.nat? | throwError "realfp_fn: ExtSoundDep key must reduce to a Nat, got {k'}"
      modifyEnv (extRegistry.addEntry · { fn, ext, sound := thm, key := extKey ext, depKey := some dk })
    | .multi2 f _ F =>
      let some fn := f.constName? | throwError "realfp_fn: the function must be a constant, got {f}"
      let some ext := F.constName? | throwError "realfp_fn: the ExtFnN must be a constant, got {F}"
      modifyEnv (extRegistryN.addEntry · { fn, arity := 2, ext, sound := thm, key := extKey ext, kind := .s2 })
    | .multi3 f _ F =>
      let some fn := f.constName? | throwError "realfp_fn: the function must be a constant, got {f}"
      let some ext := F.constName? | throwError "realfp_fn: the ExtFnN must be a constant, got {F}"
      modifyEnv (extRegistryN.addEntry · { fn, arity := 3, ext, sound := thm, key := extKey ext, kind := .s3 })
    | .multiN _ _ F fn arity =>
      let some ext := F.constName? | throwError "realfp_fn: the ExtFnN must be a constant, got {F}"
      modifyEnv (extRegistryN.addEntry · { fn, arity, ext, sound := thm, key := extKey ext, kind := .sN })
}

def registered : CoreM (Array ExtEntry) := do
  return extRegistry.getState (← getEnv)

def registeredN : CoreM (Array ExtEntryN) := do
  return extRegistryN.getState (← getEnv)

def findEntry? (fn : Name) : CoreM (Option ExtEntry) := do
  return (← registered).reverse.find? (·.fn == fn)

def findEntryN? (fn : Name) : CoreM (Option ExtEntryN) := do
  return (← registeredN).reverse.find? (·.fn == fn)

unsafe def evalExtFnImpl (n : Name) : MetaM ExtFn := do
  match (← getEnv).evalConst ExtFn (← getOptions) n with
  | .ok F => return F
  | .error err => throwError "realfp: cannot evaluate the extension `{n}` natively: {err}"

@[implemented_by evalExtFnImpl]
opaque evalExtFn (n : Name) : MetaM ExtFn

unsafe def evalExtFnNImpl (n : Name) : MetaM ExtFnN := do
  match (← getEnv).evalConst ExtFnN (← getOptions) n with
  | .ok F => return F
  | .error err => throwError "realfp: cannot evaluate the multi-arg extension `{n}` natively: {err}"

@[implemented_by evalExtFnNImpl]
opaque evalExtFnN (n : Name) : MetaM ExtFnN

def runtimeTbls (es : Array ExtEntry) (esN : Array ExtEntryN) : MetaM ExtTbl := do
  let l ← es.toList.mapM fun e => return (e.key, ← evalExtFn e.ext)
  let lN ← esN.toList.mapM fun e => return (e.key, ← evalExtFnN e.ext)
  return ExtTbl.ofLists l lN

def runtimeTbl (es : Array ExtEntry) : MetaM ExtTbl := runtimeTbls es #[]

/-! ### Proof-term context -/

def optTbl : Name := `realfp.extTbl
def optSem : Name := `realfp.extSem
def optCount : Name := `realfp.extCount
def optCountN : Name := `realfp.extCountN

def ctxInsts : CoreM (Expr × Expr) := do
  let o ← getOptions
  let t : Name := o.get optTbl Name.anonymous
  let s : Name := o.get optSem Name.anonymous
  if t.isAnonymous then return (mkConst ``ExtTbl.empty, mkConst ``ExtSem.empty)
  return (mkConst t, mkConst s)

def mkC (n : Name) : MetaM Expr := do
  let info ← getConstInfo n
  let c ← if info.levelParams.isEmpty then pure (mkConst n) else mkConstWithFreshMVarLevels n
  let (tblE, semE) ← ctxInsts
  let rec go (ty : Expr) (acc : Array Expr) : Array Expr :=
    match ty with
    | .forallE _ d b .instImplicit =>
      if d.isConstOf ``ExtTbl then go b (acc.push tblE)
      else if d.isAppOf ``ExtSem then go b (acc.push semE)
      else acc
    | _ => acc
  return mkAppN c (go info.type #[])

def entriesIn (e : Expr) : MetaM (Array ExtEntry) := do
  let all ← registered
  if all.isEmpty then return #[]
  let consts := e.getUsedConstants
  let mut out : Array ExtEntry := #[]
  for en in all.reverse do
    if consts.contains en.fn && !out.any (·.key == en.key) then
      out := out.push en
  for _ in List.range all.size do
    let mut added := false
    for en in out do
      if let some dk := en.depKey then
        if !out.any (·.key == dk) then
          if let some dep := all.reverse.find? (·.key == dk) then
            out := out.push dep
            added := true
    if !added then break
  return out

def entriesNIn (e : Expr) : MetaM (Array ExtEntryN) := do
  let all ← registeredN
  if all.isEmpty then return #[]
  let consts := e.getUsedConstants
  let mut out : Array ExtEntryN := #[]
  for en in all.reverse do
    if consts.contains en.fn && !out.any (·.key == en.key) then
      out := out.push en
  return out

def withExtCtx {α} (es : Array ExtEntry) (esN : Array ExtEntryN) (k : TacticM α) : TacticM α := do
  if es.isEmpty && esN.isEmpty then return ← k
  let pairT := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ExtFn)
  let pairNT := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ExtFnN)
  let lE ← mkListLit pairT (es.toList.map fun e =>
    mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ExtFn) (toExpr e.key)
      (mkConst e.ext))
  let lNE ← mkListLit pairNT (esN.toList.map fun e =>
    mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ExtFnN) (toExpr e.key)
      (mkConst e.ext))
  let tblV := mkApp2 (mkConst ``ExtTbl.ofLists) lE lNE
  let tblN ← Term.mkAuxName `_realfp_extTbl
  let tblTy := mkConst ``ExtTbl
  addAndCompile <| Declaration.defnDecl
    { name := tblN, levelParams := [], type := tblTy, value := tblV, hints := ReducibilityHints.abbrev,
      safety := DefinitionSafety.safe }
  let rT ← mkArrow (mkConst ``Real) (mkConst ``Real)
  let dT ← mkArrow (mkConst ``Real) (mkSort 0)
  let qT := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) rT dT
  let mut qs := #[]
  let mut uParsed : Array ParsedSound := #[]
  for e in es do
    let ps ← parseSoundAny e.sound
    uParsed := uParsed.push ps
    match ps with
    | .unary f D _ | .unaryDep f D _ _ _ =>
      qs := qs.push (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) rT dT f D)
    | _ => throwError "realfp: internal error: non-unary entry in unary list"
  let qsE ← mkListLit qT qs.toList
  let listR := mkApp (mkConst ``List [Level.zero]) (mkConst ``Real)
  let rNT ← mkArrow listR (mkConst ``Real)
  let dNT ← mkArrow listR (mkSort 0)
  let qNT := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) rNT dNT
  let mut qsN := #[]
  let mut pfsN := #[]
  let mut fnsN : Array Expr := #[]
  let z0Inst ← synthInstance (mkApp2 (mkConst ``OfNat [Level.zero]) (mkConst ``Real) (mkRawNatLit 0))
  let z0 := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Real) (mkRawNatLit 0) z0Inst
  for e in esN do
    let ps ← parseSoundAny e.sound
    let pf0 ← mkConstWithLevelParams e.sound
    match ps with
    | .multi2 f D F =>
      fnsN := fnsN.push f
      let fU ← withLocalDeclD `xs listR fun xs => do
        let x0 ← mkAppM ``List.getD #[xs, toExpr (0 : Nat), z0]
        let x1 ← mkAppM ``List.getD #[xs, toExpr (1 : Nat), z0]
        mkLambdaFVars #[xs] (mkApp2 f x0 x1)
      let dU ← withLocalDeclD `xs listR fun xs => do
        let x0 ← mkAppM ``List.getD #[xs, toExpr (0 : Nat), z0]
        let x1 ← mkAppM ``List.getD #[xs, toExpr (1 : Nat), z0]
        mkLambdaFVars #[xs] (mkApp2 D x0 x1)
      qsN := qsN.push (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) rNT dNT fU dU)
      pfsN := pfsN.push (mkApp4 (mkConst ``ExtSound2.toN) f D F pf0)
    | .multi3 f D F =>
      fnsN := fnsN.push f
      let fU ← withLocalDeclD `xs listR fun xs => do
        let x0 ← mkAppM ``List.getD #[xs, toExpr (0 : Nat), z0]
        let x1 ← mkAppM ``List.getD #[xs, toExpr (1 : Nat), z0]
        let x2 ← mkAppM ``List.getD #[xs, toExpr (2 : Nat), z0]
        mkLambdaFVars #[xs] (mkApp3 f x0 x1 x2)
      let dU ← withLocalDeclD `xs listR fun xs => do
        let x0 ← mkAppM ``List.getD #[xs, toExpr (0 : Nat), z0]
        let x1 ← mkAppM ``List.getD #[xs, toExpr (1 : Nat), z0]
        let x2 ← mkAppM ``List.getD #[xs, toExpr (2 : Nat), z0]
        mkLambdaFVars #[xs] (mkApp3 D x0 x1 x2)
      qsN := qsN.push (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) rNT dNT fU dU)
      pfsN := pfsN.push (mkApp4 (mkConst ``ExtSound3.toN) f D F pf0)
    | .multiN f D _ fn _ =>
      fnsN := fnsN.push (mkConst fn)
      qsN := qsN.push (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) rNT dNT f D)
      pfsN := pfsN.push pf0
    | _ => throwError "realfp: internal error: unary entry in multi-arg list"
  let qsNE ← mkListLit qNT qsN.toList
  let fnE ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    mkLambdaFVars #[k] (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) rT dT
      (mkApp3 (mkConst ``lookupR) k lE qsE))
  let fnNE ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    mkLambdaFVars #[k] (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) rNT dNT
      (mkApp3 (mkConst ``lookupRN) k lNE qsNE))
  let R ← withLocalDeclD `p pairT fun p => withLocalDeclD `q qT fun q => do
    mkLambdaFVars #[p, q] (mkApp5 (mkConst ``ExtSound1) fnE fnNE
      (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) rT dT q)
      (mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) rT dT q)
      (mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ExtFn) p))
  let mut pfs := #[]
  for e in es, ps in uParsed do
    let pf0 ← mkConstWithLevelParams e.sound
    match ps with
    | .unary f D F =>
      pfs := pfs.push (mkAppN (mkConst ``ExtSound.to1) #[fnE, fnNE, f, D, F, pf0])
    | .unaryDep f D F k' f' =>
      let hfn ← mkEqRefl f'
      pfs := pfs.push (mkAppN (mkConst ``ExtSoundDep.to1) #[fnE, fnNE, f, D, F, k', f', pf0, hfn])
    | _ => throwError "realfp: internal error"
  let rec mkF2 : List (ExtEntry × Expr × Expr) → MetaM Expr
    | [] => return mkApp3 (mkConst ``List.Forall₂.nil [Level.zero, Level.zero]) pairT qT R
    | (e, q, pf) :: rest => do
      let h ← mkF2 rest
      let p := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ExtFn) (toExpr e.key)
        (mkConst e.ext)
      let lt ← mkListLit pairT (rest.map fun (e', _, _) =>
        mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ExtFn) (toExpr e'.key)
          (mkConst e'.ext))
      let qt ← mkListLit qT (rest.map fun (_, q', _) => q')
      return mkAppN (mkConst ``List.Forall₂.cons [Level.zero, Level.zero]) #[pairT, qT, R, p, q, lt, qt, pf, h]
  let hE ← mkF2 (es.toList.zip (qs.toList.zip pfs.toList))
  let RN ← withLocalDeclD `p pairNT fun p => withLocalDeclD `q qNT fun q => do
    mkLambdaFVars #[p, q] (mkApp3 (mkConst ``ExtSoundN)
      (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) rNT dNT q)
      (mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) rNT dNT q)
      (mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ExtFnN) p))
  let rec mkF2N : List (ExtEntryN × Expr × Expr) → MetaM Expr
    | [] => return mkApp3 (mkConst ``List.Forall₂.nil [Level.zero, Level.zero]) pairNT qNT RN
    | (e, q, pf) :: rest => do
      let h ← mkF2N rest
      let p := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ExtFnN) (toExpr e.key)
        (mkConst e.ext)
      let lt ← mkListLit pairNT (rest.map fun (e', _, _) =>
        mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ExtFnN) (toExpr e'.key)
          (mkConst e'.ext))
      let qt ← mkListLit qNT (rest.map fun (_, q', _) => q')
      return mkAppN (mkConst ``List.Forall₂.cons [Level.zero, Level.zero]) #[pairNT, qNT, RN, p, q, lt, qt, pf, h]
  let hNE ← mkF2N (esN.toList.zip (qsN.toList.zip pfsN.toList))
  let semV := mkAppN (mkConst ``ExtSem.ofLists) #[lE, qsE, lNE, qsNE, hE, hNE]
  let semTy := mkApp (mkConst ``ExtSem) (mkConst tblN)
  check semV
  let semN ← Term.mkAuxName `_realfp_extSem
  addDecl <| Declaration.defnDecl
    { name := semN, levelParams := [], type := semTy, value := semV, hints := ReducibilityHints.abbrev,
      safety := DefinitionSafety.safe }
  setReducibleAttribute semN
  setReducibleAttribute tblN
  for e in es, q in qs, i in [0:es.size] do
    let f := q.appFn!.appArg!
    let ty ← withLocalDeclD `x (mkConst ``Real) fun x => do
      mkForallFVars #[x] (← mkEq (mkApp4 (mkConst ``ExtSem.fn) (mkConst tblN) (mkConst semN)
        (toExpr e.key) x) (mkApp f x))
    let pf ← withLocalDeclD `x (mkConst ``Real) fun x => do
      mkLambdaFVars #[x] (← mkEqRefl (mkApp f x))
    addDecl <| Declaration.thmDecl
      { name := semN ++ Name.mkSimple s!"fn{i}", levelParams := [], type := ty, value := pf }
  for e in esN, f in fnsN, i in [0:esN.size] do
    let decls : Array (Name × (Array Expr → TacticM Expr)) :=
      (List.range e.arity).toArray.map fun j => (Name.mkSimple s!"x{j}", fun _ => pure (mkConst ``Real))
    let (ty, pf) ← withLocalDeclsD decls fun xs => do
      let xsLit ← mkListLit (mkConst ``Real) xs.toList
      let lhs := mkApp4 (mkConst ``ExtSem.fnN) (mkConst tblN) (mkConst semN) (toExpr e.key) xsLit
      let rhs := mkAppN f xs
      let ty ← mkForallFVars xs (← mkEq lhs rhs)
      let pf ← mkLambdaFVars xs (← mkEqRefl rhs)
      return (ty, pf)
    addDecl <| Declaration.thmDecl
      { name := semN ++ Name.mkSimple s!"fnN{i}", levelParams := [], type := ty, value := pf }
  withOptions (fun o => (((o.set optTbl tblN).set optSem semN).set optCount es.size).set optCountN esN.size) k

def withRegistered {α} (k : [ExtTbl] → TacticM α) : TacticM α := do
  let g ← getMainGoal
  let (es, esN) ← g.withContext do
    let mut t ← instantiateMVars (← g.getType)
    for d in ← getLCtx do
      unless d.isImplementationDetail do t := mkApp t (← instantiateMVars d.type)
    return (← entriesIn t, ← entriesNIn t)
  if es.isEmpty && esN.isEmpty then return ← @k ExtTbl.empty
  let tbl ← runtimeTbls es esN
  withExtCtx es esN (@k tbl)

def extSimpLemmas : CoreM (Array Name) := do
  let o ← getOptions
  let s : Name := o.get optSem Name.anonymous
  if s.isAnonymous then return #[]
  let n : Nat := o.get optCount 0
  let nN : Nat := o.get optCountN 0
  let u := (List.range n).toArray.map fun i => s ++ Name.mkSimple s!"fn{i}"
  let m := (List.range nN).toArray.map fun i => s ++ Name.mkSimple s!"fnN{i}"
  return u ++ m

end RealFP
