/-
Soundness of the reflective interval checker (`Interval64.KF.checkK`) over `ℝ`.

* `IExpr.denote xs e : ℝ` — real value of an expression (`xs` = values of the variables).
* `eval_sound` — `denote xs e ∈ evalI env e` whenever each `xs[i] ∈ env[i]`.
* `checkK_sound` — a bisection certificate accepted by `checkK` proves a goal predicate for every
  point of the box.
* `prove_le` / `prove_lt` / `prove_ge` / `prove_gt` — the statements the `interval` tactic uses.
-/
import RealFPMathlib.Conv
import RealFPMathlib.Ops
import RealFPMathlib.Mem
import RealFPMathlib.Tight
import RealFPMathlib.Unbounded
import RealFPMathlib.Transc
import RealFPMathlib.Trig
import RealFPMathlib.InvTrig
import RealFPMathlib.Hyp
import RealFPMathlib.Asin
import Interval64Proofs.KernelReflect
import RealFPMathlib.Matan

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open RealFP.Transc RealFP.Trig RealFP.InvTrig

noncomputable section

namespace RealFP

/-- Real value of an expression with built-in functions only (extension nodes are `0`); used
for the derivative templates of extension functions. -/
def _root_.Interval64.KF.IExpr.denoteB (xs : List ℝ) : IExpr → ℝ
  | .var i => xs.getD i 0
  | .rat q => (q : ℝ)
  | .add a b => a.denoteB xs + b.denoteB xs
  | .sub a b => a.denoteB xs - b.denoteB xs
  | .mul a b => a.denoteB xs * b.denoteB xs
  | .div a b => a.denoteB xs / b.denoteB xs
  | .neg a => -a.denoteB xs
  | .inv a => (a.denoteB xs)⁻¹
  | .sqrt a => Real.sqrt (a.denoteB xs)
  | .abs a => |a.denoteB xs|
  | .pow a n => a.denoteB xs ^ n
  | .exp a => Real.exp (a.denoteB xs)
  | .log a => Real.log (a.denoteB xs)
  | .sin a => Real.sin (a.denoteB xs)
  | .cos a => Real.cos (a.denoteB xs)
  | .pi => Real.pi
  | .atan a => Real.arctan (a.denoteB xs)
  | .atan2 a b => Complex.arg (((b.denoteB xs : ℝ) : ℂ) + ((a.denoteB xs : ℝ) : ℂ) * Complex.I)
  | .sinh a => Real.sinh (a.denoteB xs)
  | .cosh a => Real.cosh (a.denoteB xs)
  | .tanh a => Real.tanh (a.denoteB xs)
  | .log2 a => Real.logb 2 (a.denoteB xs)
  | .log10 a => Real.logb 10 (a.denoteB xs)
  | .tan a => Real.tan (a.denoteB xs)
  | .asin a => Real.arcsin (a.denoteB xs)
  | .acos a => Real.arccos (a.denoteB xs)
  | .matan a => RealFP.matan (a.denoteB xs)
  | .ext _ _ _ => 0
  | .extN _ _ _ => 0

end RealFP
namespace Interval64.KF.IExpr
mutual
/-- Real value of an expression parameterized by extension semantics (no typeclass needed). -/
def denoteWith (fn : Nat → ℝ → ℝ) (fnN : Nat → List ℝ → ℝ)
    (xs : List ℝ) : IExpr → ℝ
  | .var i => xs.getD i 0
  | .rat q => (q : ℝ)
  | .add a b => a.denoteWith fn fnN xs + b.denoteWith fn fnN xs
  | .sub a b => a.denoteWith fn fnN xs - b.denoteWith fn fnN xs
  | .mul a b => a.denoteWith fn fnN xs * b.denoteWith fn fnN xs
  | .div a b => a.denoteWith fn fnN xs / b.denoteWith fn fnN xs
  | .neg a => -a.denoteWith fn fnN xs
  | .inv a => (a.denoteWith fn fnN xs)⁻¹
  | .sqrt a => Real.sqrt (a.denoteWith fn fnN xs)
  | .abs a => |a.denoteWith fn fnN xs|
  | .pow a n => a.denoteWith fn fnN xs ^ n
  | .exp a => Real.exp (a.denoteWith fn fnN xs)
  | .log a => Real.log (a.denoteWith fn fnN xs)
  | .sin a => Real.sin (a.denoteWith fn fnN xs)
  | .cos a => Real.cos (a.denoteWith fn fnN xs)
  | .pi => Real.pi
  | .atan a => Real.arctan (a.denoteWith fn fnN xs)
  | .atan2 a b => Complex.arg (((b.denoteWith fn fnN xs : ℝ) : ℂ) + ((a.denoteWith fn fnN xs : ℝ) : ℂ) * Complex.I)
  | .sinh a => Real.sinh (a.denoteWith fn fnN xs)
  | .cosh a => Real.cosh (a.denoteWith fn fnN xs)
  | .tanh a => Real.tanh (a.denoteWith fn fnN xs)
  | .log2 a => Real.logb 2 (a.denoteWith fn fnN xs)
  | .log10 a => Real.logb 10 (a.denoteWith fn fnN xs)
  | .tan a => Real.tan (a.denoteWith fn fnN xs)
  | .asin a => Real.arcsin (a.denoteWith fn fnN xs)
  | .acos a => Real.arccos (a.denoteWith fn fnN xs)
  | .matan a => RealFP.matan (a.denoteWith fn fnN xs)
  | .ext k _ a => fn k (a.denoteWith fn fnN xs)
  | .extN k _ args => fnN k (denoteWithList fn fnN xs args)
def denoteWithList (fn : Nat → ℝ → ℝ) (fnN : Nat → List ℝ → ℝ)
    (xs : List ℝ) : List IExpr → List ℝ
  | [] => []
  | a :: as => denoteWith fn fnN xs a :: denoteWithList fn fnN xs as
end
end Interval64.KF.IExpr
namespace RealFP

theorem denoteWithList_eq_map (fn : Nat → ℝ → ℝ) (fnN : Nat → List ℝ → ℝ) (xs : List ℝ) :
    ∀ l : List IExpr, _root_.Interval64.KF.IExpr.denoteWithList fn fnN xs l = l.map (IExpr.denoteWith fn fnN xs)
  | [] => rfl
  | a :: as => congrArg (a.denoteWith fn fnN xs :: ·) (denoteWithList_eq_map fn fnN xs as)

theorem denoteWith_of_extFree {fn : Nat → ℝ → ℝ} {fnN : Nat → List ℝ → ℝ} {xs : List ℝ} :
    ∀ e : IExpr, e.extFree = true → e.denoteWith fn fnN xs = e.denoteB xs := by
  intro e; induction e <;> simp_all [IExpr.extFree, IExpr.denoteWith, IExpr.denoteB]

/-! ### Extension functions: the real side

An extension function (`Interval64.KF.ExtFn`, the `ext` node of `IExpr`) is sound for a real
function `f` with domain of differentiability `D` when its kernel enclosure contains `f`, its
domain test implies `D`, and its derivative template is `f'` on `D` (`ExtSound`). `ExtSem` gives,
for the current extension table `ExtTbl`, the real function of every key with the proof. The
default table is empty (`ExtSem.empty`); the tactics build both from the registered functions
(`RealFPMathlib/Registry.lean`). Every theorem below is stated for any table and any `ExtSem`,
so the proofs go through the user's soundness theorems only. -/

/-- `F` is a sound kernel implementation of `f`, differentiable on `D`. -/
structure ExtSound (f : ℝ → ℝ) (D : ℝ → Prop) (F : ExtFn) : Prop where
  /-- Enclosure on non-NaN boxes (when the result is well formed). -/
  enc : ∀ X : KI, WF X → isNaN X.lo = false → isNaN X.hi = false → WF (F.evK X) →
    ∀ x : ℝ, x ∈ (toI X).toSet → f x ∈ (toI (F.evK X)).toSet
  /-- The domain test implies the domain. -/
  dom : ∀ X : KI, WF X → isNaN X.lo = false → isNaN X.hi = false → F.domK X = true →
    ∀ x : ℝ, x ∈ (toI X).toSet → D x
  /-- The derivative template uses built-in functions only. -/
  deriv_extFree : F.deriv.extFree = true
  /-- The derivative template is the derivative on `D`. -/
  deriv : ∀ x, D x → HasDerivAt f (F.deriv.denoteB [x]) x

/-- Soundness of a unary extension whose derivative is another registered extension `k'` (with
real function `f'`), e.g. `Real.sinc` whose derivative `sincDeriv` is smooth across `0`. -/
structure ExtSoundDep (f : ℝ → ℝ) (D : ℝ → Prop) (F : ExtFn) (k' : Nat) (f' : ℝ → ℝ) : Prop where
  enc : ∀ X : KI, WF X → isNaN X.lo = false → isNaN X.hi = false → WF (F.evK X) →
    ∀ x : ℝ, x ∈ (toI X).toSet → f x ∈ (toI (F.evK X)).toSet
  dom : ∀ X : KI, WF X → isNaN X.lo = false → isNaN X.hi = false → F.domK X = true →
    ∀ x : ℝ, x ∈ (toI X).toSet → D x
  deriv_eq : ∃ d', F.deriv = .ext k' d' (.var 0)
  deriv : ∀ x, D x → HasDerivAt f (f' x) x

/-- `F` is a sound kernel implementation of `f : List ℝ → ℝ`, differentiable on `D`. -/
structure ExtSoundN (f : List ℝ → ℝ) (D : List ℝ → Prop) (F : ExtFnN) : Prop where
  enc : ∀ Xs : List KI, Xs.length = F.arity →
    (∀ X ∈ Xs, WF X ∧ isNaN X.lo = false ∧ isNaN X.hi = false) →
    WF (F.evK Xs) →
    ∀ xs : List ℝ, List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs Xs →
      f xs ∈ (toI (F.evK Xs)).toSet
  dom : ∀ Xs : List KI, Xs.length = F.arity →
    (∀ X ∈ Xs, WF X ∧ isNaN X.lo = false ∧ isNaN X.hi = false) →
    F.domK Xs = true →
    ∀ xs : List ℝ, List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs Xs → D xs
  derivs_len : F.derivs.length = F.arity
  derivs_extFree : F.derivs.all IExpr.extFree = true
  deriv : ∀ (x₀ : ℝ) (gs : List (ℝ → ℝ)) (g's : List ℝ),
    gs.length = F.arity → g's.length = F.arity →
    D (gs.map (· x₀)) →
    List.Forall₂ (fun g g' => HasDerivAt g g' x₀) gs g's →
    HasDerivAt (fun t => f (gs.map (· t)))
      ((List.zipWith (fun d g' => d.denoteB (gs.map (· x₀)) * g') F.derivs g's).sum) x₀

theorem extSound_none : ExtSound (fun _ => 0) (fun _ => False) ExtFn.none where
  enc _ _ _ _ _ x _ := by show _ ∈ (toI KI.whole).toSet; rw [toI_whole]; exact mem_toSet_whole _
  dom _ _ _ _ h := by simp [ExtFn.none] at h
  deriv_extFree := rfl
  deriv _ h := h.elim

theorem extSoundN_none : ExtSoundN (fun _ => 0) (fun _ => False) ExtFnN.none where
  enc _ _ _ _ _ _ := by show _ ∈ (toI KI.whole).toSet; rw [toI_whole]; exact mem_toSet_whole _
  dom _ _ _ h := by simp [ExtFnN.none] at h
  derivs_len := rfl
  derivs_extFree := rfl
  deriv _ _ _ _ _ h := h.elim

/-- The real semantics of the extension table (unary and multi-argument). -/
class ExtSem [T : ExtTbl] where
  fn : Nat → ℝ → ℝ
  fnN : Nat → List ℝ → ℝ := fun _ _ => 0
  dom : Nat → ℝ → Prop
  domN : Nat → List ℝ → Prop := fun _ _ => False
  enc : ∀ k (X : KI), WF X → isNaN X.lo = false → isNaN X.hi = false →
    WF ((T.get k).evK X) → ∀ x : ℝ, x ∈ (toI X).toSet → fn k x ∈ (toI ((T.get k).evK X)).toSet
  dom_sound : ∀ k (X : KI), WF X → isNaN X.lo = false → isNaN X.hi = false →
    (T.get k).domK X = true → ∀ x : ℝ, x ∈ (toI X).toSet → dom k x
  deriv_sound : ∀ k x, dom k x →
    HasDerivAt (fn k) ((T.get k).deriv.denoteWith fn fnN [x]) x
  soundN : ∀ k, ExtSoundN (fnN k) (domN k) (T.getN k)

instance (priority := low) ExtSem.empty : @ExtSem ExtTbl.empty where
  fn := fun _ _ => 0
  fnN := fun _ _ => 0
  dom := fun _ _ => False
  domN := fun _ _ => False
  enc := fun _ => extSound_none.enc
  dom_sound := fun _ => extSound_none.dom
  deriv_sound := fun _ _ h => h.elim
  soundN := fun _ => extSoundN_none

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem]

end RealFP
namespace Interval64.KF.IExpr
section
set_option linter.concreteInstances false
variable [ExtTbl] [RealFP.ExtSem]
mutual
/-- Real value of an expression; `xs` gives the variables (missing ones are `0`). -/
def denote (xs : List ℝ) : IExpr → ℝ
  | .var i => xs.getD i 0
  | .rat q => (q : ℝ)
  | .add a b => a.denote xs + b.denote xs
  | .sub a b => a.denote xs - b.denote xs
  | .mul a b => a.denote xs * b.denote xs
  | .div a b => a.denote xs / b.denote xs
  | .neg a => -a.denote xs
  | .inv a => (a.denote xs)⁻¹
  | .sqrt a => Real.sqrt (a.denote xs)
  | .abs a => |a.denote xs|
  | .pow a n => a.denote xs ^ n
  | .exp a => Real.exp (a.denote xs)
  | .log a => Real.log (a.denote xs)
  | .sin a => Real.sin (a.denote xs)
  | .cos a => Real.cos (a.denote xs)
  | .pi => Real.pi
  | .atan a => Real.arctan (a.denote xs)
  | .atan2 a b => Complex.arg (((b.denote xs : ℝ) : ℂ) + ((a.denote xs : ℝ) : ℂ) * Complex.I)
  | .sinh a => Real.sinh (a.denote xs)
  | .cosh a => Real.cosh (a.denote xs)
  | .tanh a => Real.tanh (a.denote xs)
  | .log2 a => Real.logb 2 (a.denote xs)
  | .log10 a => Real.logb 10 (a.denote xs)
  | .tan a => Real.tan (a.denote xs)
  | .asin a => Real.arcsin (a.denote xs)
  | .acos a => Real.arccos (a.denote xs)
  | .matan a => RealFP.matan (a.denote xs)
  | .ext k _ a => RealFP.ExtSem.fn k (a.denote xs)
  | .extN k _ args => RealFP.ExtSem.fnN k (denoteList xs args)
def denoteList (xs : List ℝ) : List IExpr → List ℝ
  | [] => []
  | a :: as => denote xs a :: denoteList xs as
end
end
end Interval64.KF.IExpr
namespace RealFP

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem]

theorem denoteList_eq_map (xs : List ℝ) : ∀ l : List IExpr, _root_.Interval64.KF.IExpr.denoteList xs l = l.map (IExpr.denote xs)
  | [] => rfl
  | a :: as => congrArg (a.denote xs :: ·) (denoteList_eq_map xs as)

theorem denote_eq_denoteWith (xs : List ℝ) : ∀ e : IExpr, e.denote xs = e.denoteWith ExtSem.fn ExtSem.fnN xs := by
  intro e; induction e with
  | extN k _ args _ ih =>
    simp only [IExpr.denote, IExpr.denoteWith, denoteList_eq_map, denoteWithList_eq_map]
    congr 1; exact List.map_congr_left ih
  | _ => simp_all [IExpr.denote, IExpr.denoteWith]

omit [ExtTbl] [ExtSem] in
theorem zero_mem_zeroI : (0 : ℝ) ∈ zeroI.toSet := by
  have h := mem_toSet_ofRat 0
  have e1 : KI.ofRat 0 = zeroK := by
    have h1 : (KI.ofRat 0).lo = 0 := by decide +kernel
    have h2 : (KI.ofRat 0).hi = 0 := by decide +kernel
    cases hk : KI.ofRat 0; simp_all [zeroK]
  have e : ofRat 0 = zeroI := by rw [← (ofRat_toI 0).1, e1, toI_zeroK]
  rw [e] at h; simpa using h

omit [ExtTbl] [ExtSem] in
theorem getD_mem {xs : List ℝ} {env : List Interval64}
    (h : List.Forall₂ (fun x X => x ∈ X.toSet) xs env) (i : Nat) :
    xs.getD i 0 ∈ (env.getD i zeroI).toSet := by
  induction h generalizing i with
  | nil => simpa using zero_mem_zeroI
  | cons hxX _ ih =>
    cases i with
    | zero => simpa using hxX
    | succ n => simpa using ih n

omit [ExtTbl] [ExtSem] in
theorem sqrtI_mem {X : Interval64} {x : ℝ} (hx : x ∈ X.toSet) : Real.sqrt x ∈ (sqrtI X).toSet := by
  unfold sqrtI
  by_cases h0 : 0 ≤ x
  · have hs := mem_toSet_sqrt hx h0
    split_ifs
    · exact mem_hull_right hs
    · exact hs
  · push Not at h0
    rw [Real.sqrt_eq_zero'.2 h0.le]
    obtain ⟨⟨hl, hl'⟩, -⟩ := mem_toSet_iff_toE.1 hx
    split_ifs with hlt
    · exact mem_hull_left zero_mem_zeroI
    · exfalso
      have hz : (0 : Float).isNaN = false := by decide +kernel
      have : ¬ X.lo < 0 := by simpa using hlt
      rw [float_lt_iff_toE hl hz] at this
      have e0 : (0 : Float).toE = ((0 : ℝ) : EReal) := by simp
      rw [e0, not_lt] at this
      have := le_trans this hl'
      exact absurd (EReal.coe_le_coe_iff.1 this) (not_le.2 h0)

omit [ExtTbl] [ExtSem] in
theorem logI_mem {X : Interval64} {x : ℝ} (hx : x ∈ X.toSet) : Real.log x ∈ (logI X).toSet := by
  unfold logI
  split_ifs with hlt
  · obtain ⟨⟨hl, hl'⟩, -⟩ := mem_toSet_iff_toE.1 hx
    have hz : (0 : Float).isNaN = false := by decide +kernel
    have h1 : (0 : Float) < X.lo := by simpa using hlt
    rw [float_lt_iff_toE hz hl] at h1
    have e0 : (0 : Float).toE = ((0 : ℝ) : EReal) := by simp
    rw [e0] at h1
    have := lt_of_lt_of_le h1 hl'
    exact log_mem_toSet hx (EReal.coe_lt_coe_iff.1 this)
  · exact mem_toSet_whole _

omit [ExtTbl] [ExtSem] in
theorem logBI_mem (ten : Bool) {X : Interval64} {x : ℝ} (hx : x ∈ X.toSet) :
    Real.logb (RealFP.Hyp.baseR ten) x ∈ (logBI ten X).toSet := by
  unfold logBI
  split_ifs with hlt
  · obtain ⟨⟨hl, hl'⟩, -⟩ := mem_toSet_iff_toE.1 hx
    have h1 : (0 : Float) < X.lo := by simpa using hlt
    rw [zero_lt_iff_toE hl] at h1
    exact RealFP.Hyp.logB_mem_toSet ten hx (EReal.coe_pos.1 (lt_of_lt_of_le h1 hl'))
  · exact mem_toSet_whole _

omit [ExtTbl] [ExtSem] in
theorem atan2I_mem {X Y : Interval64} {x y : ℝ} (hx : x ∈ X.toSet) (hy : y ∈ Y.toSet) :
    Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) ∈ (atan2I Y X).toSet := by
  obtain ⟨⟨hXl, hXl'⟩, ⟨hXh, hXh'⟩⟩ := mem_toSet_iff_toE.1 hx
  obtain ⟨⟨hYl, hYl'⟩, ⟨hYh, hYh'⟩⟩ := mem_toSet_iff_toE.1 hy
  have hnan : anyNan Y X = false := by simp [anyNan, hXl, hXh, hYl, hYh]
  unfold atan2I
  simp only [hnan, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : 0 < X.lo
  · simp only [h1, decide_true, ↓reduceIte]
    have h0 : (0 : EReal) < X.lo.toE := (zero_lt_iff_toE hXl).1 h1
    have hxp : 0 < x := EReal.coe_pos.1 (lt_of_lt_of_le h0 hXl')
    rw [arg_right hxp, div_eq_mul_inv]
    exact atan_mem_toSet (mem_toSet_mul hy (mem_inv hx hxp.ne'))
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : 0 < Y.lo
    · simp only [h2, decide_true, ↓reduceIte]
      have h0 : (0 : EReal) < Y.lo.toE := (zero_lt_iff_toE hYl).1 h2
      have hyp : 0 < y := EReal.coe_pos.1 (lt_of_lt_of_le h0 hYl')
      rw [arg_upper hyp, div_eq_mul_inv]
      exact sub_mem_toSet halfPi_mem_toSet (atan_mem_toSet (mem_toSet_mul hx (mem_inv hy hyp.ne')))
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : Y.hi < 0
      · simp only [h3, decide_true, ↓reduceIte]
        have h0 : Y.hi.toE < (0 : EReal) := (lt_zero_iff_toE hYh).1 h3
        have hyn : y < 0 := EReal.coe_neg'.1 (lt_of_le_of_lt hYh' h0)
        rw [arg_lower hyn, div_eq_mul_inv]
        exact sub_mem_toSet negHalfPi_mem_toSet (atan_mem_toSet (mem_toSet_mul hx (mem_inv hy hyn.ne)))
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact arg_mem_argHull _

theorem extI_mem (k : Nat) {X : Interval64} {x : ℝ} (hx : x ∈ X.toSet) :
    ExtSem.fn k x ∈ (extI k X).toSet := by
  unfold extI
  split_ifs with h
  · exact mem_toSet_whole _
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    have hY := ofI_wf X
    have hl : isNaN (ofI X).lo = false := by simp only [ofI, isNaN_toBits]; exact h.1
    have hh : isNaN (ofI X).hi = false := by simp only [ofI, isNaN_toBits]; exact h.2
    have hset : (toI (ofI X)).toSet = X.toSet := by
      simp only [Interval64.toSet, toI, ofI, toBits_toF_toBits h.1, toBits_toF_toBits h.2]
    unfold sanitizeK
    cases h1 : Nat.blt ((ExtTbl.get k).evK (ofI X)).lo (2 ^ 64) <;>
      cases h2 : Nat.blt ((ExtTbl.get k).evK (ofI X)).hi (2 ^ 64) <;>
      simp only [Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false, toIv_eq, toI_whole]
    all_goals first
      | exact mem_toSet_whole _
      | exact ExtSem.enc k _ hY hl hh ⟨Nat.blt_eq ▸ h1, Nat.blt_eq ▸ h2⟩ x (hset ▸ hx)

theorem extNI_mem (k : Nat) {Xs : List Interval64} {xs : List ℝ}
    (hxs : List.Forall₂ (fun x X => x ∈ X.toSet) xs Xs) :
    ExtSem.fnN k xs ∈ (extNI k Xs).toSet := by
  unfold extNI
  split_ifs with h
  · exact mem_toSet_whole _
  · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Nat.beq_eq] at h
    obtain ⟨hlen, hnan⟩ := h
    have hnan' : ∀ X ∈ Xs, X.lo.isNaN = false ∧ X.hi.isNaN = false := by
      intro X hX
      have h1 : (X.lo.isNaN || X.hi.isNaN) = false := by
        by_contra hc
        have hc' : (X.lo.isNaN || X.hi.isNaN) = true := Bool.eq_true_of_not_eq_false hc
        exact hnan (List.any_eq_true.2 ⟨X, hX, hc'⟩)
      exact Bool.or_eq_false_iff.1 h1
    have hwf : ∀ Y ∈ Xs.map ofI, WF Y ∧ isNaN Y.lo = false ∧ isNaN Y.hi = false := by
      intro Y hY
      rcases List.mem_map.1 hY with ⟨X, hX, rfl⟩
      have hn := hnan' X hX
      exact ⟨ofI_wf X, by simp only [ofI, isNaN_toBits]; exact hn.1,
        by simp only [ofI, isNaN_toBits]; exact hn.2⟩
    have hmem : List.Forall₂ (fun x Y => x ∈ (toI Y).toSet) xs (Xs.map ofI) := by
      let rec hgo : ∀ {as : List ℝ} {Bs : List Interval64},
          List.Forall₂ (fun x X => x ∈ X.toSet) as Bs →
          (∀ X ∈ Bs, X.lo.isNaN = false ∧ X.hi.isNaN = false) →
          List.Forall₂ (fun x Y => x ∈ (toI Y).toSet) as (Bs.map ofI) := by
        intro as Bs hab hnb
        match as, Bs, hab with
        | [], [], .nil => simp
        | x :: as', X :: Bs', .cons hxX hrest =>
          have hn := hnb X (by simp)
          have hset : (toI (ofI X)).toSet = X.toSet := by
            simp only [Interval64.toSet, toI, ofI, toBits_toF_toBits hn.1, toBits_toF_toBits hn.2]
          exact List.Forall₂.cons (hset ▸ hxX) (hgo hrest (fun Z hZ => hnb Z (by simp [hZ])))
      exact hgo hxs hnan'
    unfold sanitizeK
    cases h1 : Nat.blt ((ExtTbl.getN k).evK (Xs.map ofI)).lo (2 ^ 64) <;>
      cases h2 : Nat.blt ((ExtTbl.getN k).evK (Xs.map ofI)).hi (2 ^ 64) <;>
      simp only [Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false, toIv_eq, toI_whole]
    all_goals first
      | exact mem_toSet_whole _
      | exact (ExtSem.soundN k).enc (Xs.map ofI) (by simp [hlen]) hwf
          ⟨Nat.blt_eq ▸ h1, Nat.blt_eq ▸ h2⟩ xs hmem

/-! ### `matan`: soundness of `matanI`

The point enclosures `matanPosI` / `matanNegI` / `matanSerI` on `[x, x]` are, by definition,
`evalI [[x, x]]` of built-in expressions, whose operations are sound. Monotonicity and the
series bound are in `RealFPMathlib/Matan.lean`. (`evalK` uses `matanKs`, equal to `matanI` by
`matanKs_toI`.) -/

omit [ExtTbl] [ExtSem] in
theorem mt_mem_pt {x : Float} {q : ℚ} (hq : Spec.bitsToRat? x.toBits = some q) :
    (q : ℝ) ∈ (⟨x, x⟩ : Interval64).toSet := by
  have hn := isNaN_false_of_bitsToRat? hq
  have he := toE_of_bitsToRat? hq
  exact mem_toSet_of_toE hn hn (by show x.toE ≤ _; rw [he]) (by show _ ≤ x.toE; rw [he])

omit [ExtTbl] [ExtSem] in
theorem mt_le_of_mem_lo {X : Interval64} {a : ℚ} (ha : Spec.bitsToRat? X.lo.toBits = some a)
    {x : ℝ} (hx : x ∈ X.toSet) : (a : ℝ) ≤ x := by
  have h := (mem_toSet_iff_toE.1 hx).1.2
  rw [toE_of_bitsToRat? ha] at h
  exact_mod_cast h

omit [ExtTbl] [ExtSem] in
theorem mt_ge_of_mem_hi {X : Interval64} {b : ℚ} (hb : Spec.bitsToRat? X.hi.toBits = some b)
    {x : ℝ} (hx : x ∈ X.toSet) : x ≤ (b : ℝ) := by
  have h := (mem_toSet_iff_toE.1 hx).2.2
  rw [toE_of_bitsToRat? hb] at h
  exact_mod_cast h

omit [ExtTbl] [ExtSem] in
/-- The lower end of one enclosure with the upper end of another. -/
theorem mt_mem_mix {Y Z : Interval64} {u v r : ℝ} (hu : u ∈ Y.toSet) (hv : v ∈ Z.toSet)
    (h1 : u ≤ r) (h2 : r ≤ v) : r ∈ (⟨Y.lo, Z.hi⟩ : Interval64).toSet := by
  have a := mem_toSet_iff_toE.1 hu
  have b := mem_toSet_iff_toE.1 hv
  apply mem_toSet_iff_toE.2
  exact ⟨⟨a.1.1, a.1.2.trans (by exact_mod_cast h1)⟩,
    ⟨b.2.1, (by exact_mod_cast h2 : (r : EReal) ≤ v).trans b.2.2⟩⟩

/-- Horner form `c₀ + x (c₁ + x (…))` as an expression in `var 0`. -/
def matanHornerE : List ℚ → IExpr
  | [] => .rat 0
  | c :: cs => .add (.rat c) (.mul (.var 0) (matanHornerE cs))

/-- Its real value. -/
def matanHornerR (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + x * matanHornerR x cs

omit [ExtSem] in
theorem matanHornerI_eq (X : Interval64) :
    ∀ cs, matanHornerI X (cs.map ofRat) = evalI [X] (matanHornerE cs)
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, matanHornerI, matanHornerE, evalI, matanHornerI_eq X cs]; rfl

omit [ExtSem] in
theorem matanHornerR_mem {X : Interval64} {x : ℝ} (hx : x ∈ X.toSet) :
    ∀ cs, matanHornerR x cs ∈ (evalI [X] (matanHornerE cs)).toSet
  | [] => by simpa [matanHornerR, matanHornerE, evalI] using mem_toSet_ofRat 0
  | c :: cs => by
    simp only [matanHornerR, matanHornerE, evalI]
    exact add_mem_toSet (mem_toSet_ofRat c)
      (mem_toSet_mul (by simpa using hx) (matanHornerR_mem hx cs))

omit [ExtTbl] [ExtSem] in
theorem matanHornerR_range' (f : ℕ → ℚ) (x : ℝ) : ∀ n s : ℕ,
    matanHornerR x ((List.range' s n).map f) = ∑ i ∈ Finset.range n, (f (s + i) : ℝ) * x ^ i
  | 0, s => by simp [matanHornerR]
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, matanHornerR, matanHornerR_range' f x n (s + 1),
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [add_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show s + 1 + i = s + (i + 1) by omega, pow_succ]; ring

omit [ExtTbl] [ExtSem] in
theorem matanHornerR_coeffs (x : ℝ) :
    matanHornerR x matanCoeffs = ∑ n ∈ Finset.range 18, (-x) ^ n / (2 * n + 1) := by
  rw [matanCoeffs, List.range_eq_range', matanHornerR_range']
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [neg_pow]; ring

omit [ExtSem] in
theorem matanPtI_mem {x : Float} {q : ℚ} (hq : Spec.bitsToRat? x.toBits = some q) :
    RealFP.matan q ∈ (matanPtI x).toSet := by
  have hx' := mt_mem_pt hq
  have hx : (q : ℝ) ∈ ([(⟨x, x⟩ : Interval64)].getD 0 zeroI).toSet := by simpa using hx'
  unfold matanPtI; rw [hq]; dsimp only
  split_ifs with h1 h2 h3
  · exact mem_toSet_whole _
  · -- `-1 < q < -1/8`: `log ((1 + s)/(1 - s)) / (2 s)`
    have q1 : (-1 : ℝ) < q := by exact_mod_cast not_le.1 h1
    have q0 : (q : ℝ) < 0 := by
      have : (q : ℝ) < -1/8 := by exact_mod_cast h2
      linarith
    rw [matan_of_neg' q0 q1]
    have hs := sqrtI_mem (mem_neg hx)
    have h1' : ((1 : ℚ) : ℝ) = 1 := by norm_num
    have h2' : ((2 : ℚ) : ℝ) = 2 := by norm_num
    have m1 := mem_toSet_ofRat 1
    have m2 := mem_toSet_ofRat 2
    rw [h1'] at m1; rw [h2'] at m2
    exact mem_toSet_mul (logI_mem (mem_toSet_mul (add_mem_toSet m1 hs)
      (mem_invTotal (sub_mem_toSet m1 hs)))) (mem_invTotal (mem_toSet_mul m2 hs))
  · -- `|q| ≤ 1/8`: the series
    have q1 : (-1/8 : ℝ) ≤ q := by exact_mod_cast not_lt.1 h2
    have q2 : (q : ℝ) ≤ 1/8 := by
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
    have hab : |(q : ℝ)| ≤ 1/8 := abs_le.2 ⟨by linarith, q2⟩
    have hbd := abs_matan_sub_le18 hab
    rw [← matanHornerR_coeffs] at hbd
    have hH := matanHornerR_mem hx matanCoeffs
    rw [← matanHornerI_eq] at hH
    have hE : (8 / 259 * (q : ℝ) ^ 18) ∈
        (ofRat matanErrC * pown (⟨x, x⟩ : Interval64) 18).toSet := by
      have m := mem_toSet_ofRat matanErrC
      rw [show ((matanErrC : ℚ) : ℝ) = 8 / 259 by norm_num [matanErrC]] at m
      exact mem_toSet_mul m (mem_pown hx' 18)
    unfold matanSerI
    apply mt_mem_mix (u := matanHornerR q matanCoeffs - 8 / 259 * (q : ℝ) ^ 18)
      (v := matanHornerR q matanCoeffs + 8 / 259 * (q : ℝ) ^ 18)
    · exact sub_mem_toSet hH hE
    · exact add_mem_toSet hH hE
    · linarith [(abs_le.1 hbd).1]
    · linarith [(abs_le.1 hbd).2]
  · -- `q > 1/8`: `arctan √q / √q`
    have q0 : (0 : ℝ) < q := by
      have : (1/8 : ℝ) < q := by
        have := (Rat.cast_lt (K := ℝ)).2 (not_le.1 h3); push_cast at this; exact this
      linarith
    rw [matan_of_pos q0, div_eq_mul_inv]
    exact mem_toSet_mul (atan_mem_toSet (sqrtI_mem hx')) (mem_invTotal (sqrtI_mem hx'))

omit [ExtSem] in
theorem matanI_mem {X : Interval64} {x : ℝ} (hx : x ∈ X.toSet) :
    RealFP.matan x ∈ (matanI X).toSet := by
  unfold matanI
  split_ifs with hN
  · exact mem_toSet_whole _
  split
  · rename_i a c ha hc
    split_ifs with h
    · have h1 := mt_le_of_mem_lo ha hx
      have h2 := mt_ge_of_mem_hi hc hx
      have ha1 : (-1 : ℝ) < a := by exact_mod_cast h
      have hm := matan_antitoneOn
      exact mt_mem_mix (matanPtI_mem hc) (matanPtI_mem ha)
        (hm (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) h2)
        (hm (Set.mem_Ioi.2 ha1) (Set.mem_Ioi.2 (by linarith)) h1)
    · exact mem_toSet_whole _
  · rename_i a ha _
    split_ifs with h
    · have h1 := mt_le_of_mem_lo ha hx
      have ha1 : (-1 : ℝ) < a := by exact_mod_cast h
      exact mt_mem_mix (Y := zeroI) zero_mem_zeroI (matanPtI_mem ha)
        (matan_nonneg (by linarith))
        (matan_antitoneOn (Set.mem_Ioi.2 ha1) (Set.mem_Ioi.2 (by linarith)) h1)
    · exact mem_toSet_whole _
  · exact mem_toSet_whole _

theorem eval_sound {xs : List ℝ} {env : List Interval64}
    (h : List.Forall₂ (fun x X => x ∈ X.toSet) xs env) :
    ∀ e : IExpr, e.denote xs ∈ (evalI env e).toSet := by
  intro e
  induction e with
  | var i => exact getD_mem h i
  | rat q => exact mem_toSet_ofRat q
  | add a b iha ihb => exact add_mem_toSet iha ihb
  | sub a b iha ihb => exact sub_mem_toSet iha ihb
  | mul a b iha ihb => exact mem_toSet_mul iha ihb
  | div a b iha ihb =>
    show a.denote xs / b.denote xs ∈ _
    rw [div_eq_mul_inv]; exact mem_toSet_mul iha (mem_invTotal ihb)
  | neg a iha => exact mem_neg iha
  | inv a iha => exact mem_invTotal iha
  | sqrt a iha => exact sqrtI_mem iha
  | abs a iha => exact mem_abs iha
  | pow a n iha => exact mem_pown iha n
  | exp a iha => exact exp_mem_toSet iha
  | log a iha => exact logI_mem iha
  | sin a iha => exact sin_mem_toSet iha
  | cos a iha => exact cos_mem_toSet iha
  | pi => exact pi_mem_toSet
  | atan a iha => exact atan_mem_toSet iha
  | atan2 a b iha ihb => exact atan2I_mem ihb iha
  | sinh a iha => exact RealFP.Hyp.sinh_mem_toSet iha
  | cosh a iha => exact RealFP.Hyp.cosh_mem_toSet iha
  | tanh a iha => exact RealFP.Hyp.tanh_mem_toSet iha
  | log2 a iha =>
    have := logBI_mem false iha
    simp only [RealFP.Hyp.baseR, Bool.false_eq_true, ↓reduceIte] at this; exact this
  | log10 a iha =>
    have := logBI_mem true iha
    simp only [RealFP.Hyp.baseR, ↓reduceIte] at this; exact this
  | tan a iha => exact RealFP.Tan.tan_mem_toSet iha
  | asin a iha => exact RealFP.Asin.asin_mem_toSet iha
  | acos a iha => exact RealFP.Asin.acos_mem_toSet iha
  | matan a iha => exact matanI_mem iha
  | ext k _ a _ iha => exact extI_mem k iha
  | extN k _ args _ ih =>
    simp only [IExpr.denote, evalI, denoteList_eq_map, evalIList_eq_map]
    apply extNI_mem k
    have hgo : ∀ l : List IExpr, (∀ a ∈ l, a.denote xs ∈ (evalI env a).toSet) →
        List.Forall₂ (fun x X => x ∈ X.toSet) (l.map (IExpr.denote xs)) (l.map (evalI env)) := by
      intro l hl; induction l with
      | nil => simp
      | cons a rest ih' =>
        exact List.Forall₂.cons (hl a (by simp)) (ih' (fun b hb => hl b (by simp [hb])))
    exact hgo args ih

/-! ### Bisection -/

omit [ExtTbl] [ExtSem] in
theorem split_mem {lo hi m : Nat} {y : ℝ} (hm : m < 2 ^ 64) (hn : isNaN m = false)
    (hy : y ∈ (toI ⟨lo, hi⟩).toSet) :
    y ∈ (toI ⟨lo, m⟩).toSet ∨ y ∈ (toI ⟨m, hi⟩).toSet := by
  obtain ⟨⟨hl, hl'⟩, ⟨hh, hh'⟩⟩ := mem_toSet_iff_toE.1 hy
  have hmn : (toF m).isNaN = false := by rw [isNaN_toF hm]; exact hn
  rcases le_total (y : EReal) (toF m).toE with h | h
  · exact Or.inl (mem_toSet_of_toE hl hmn hl' h)
  · exact Or.inr (mem_toSet_of_toE hmn hh h hh')

omit [ExtTbl] [ExtSem] in
theorem forall2_set {xs : List ℝ} {env : List KI}
    (h : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) (i : Nat) {Y : KI}
    (hY : xs.getD i 0 ∈ (toI Y).toSet) :
    List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs (env.set i Y) := by
  induction h generalizing i with
  | nil => simp
  | cons hxX _ ih =>
    cases i with
    | zero => exact List.Forall₂.cons (by simpa using hY) (by assumption)
    | succ n => exact List.Forall₂.cons hxX (ih n (by simpa using hY))

omit [ExtTbl] [ExtSem] in
theorem getD_mem_toI {xs : List ℝ} {env : List KI}
    (h : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) (i : Nat) :
    xs.getD i 0 ∈ (toI (env.getD i zeroK)).toSet := by
  induction h generalizing i with
  | nil => simpa [toI_zeroK] using zero_mem_zeroI
  | cons hxX _ ih =>
    cases i with
    | zero => simpa using hxX
    | succ n => simpa using ih n

omit [ExtTbl] [ExtSem] in
theorem forall2_map {xs : List ℝ} {env : List KI}
    (h : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) :
    List.Forall₂ (fun x X => x ∈ X.toSet) xs (env.map toI) := by
  induction h with
  | nil => simp
  | cons hxX _ ih => exact List.Forall₂.cons hxX ih

theorem checkK_sound (e : IExpr) (g : KI → Bool) (P : ℝ → Prop)
    (hg : ∀ F, WF F → g F = true → ∀ y ∈ (toI F).toSet, P y) :
    ∀ (c : Cert) (env : List KI) (xs : List ℝ), (∀ X ∈ env, WF X) →
      List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env →
      checkK e g c env = true → P (e.denote xs) := by
  intro c
  induction c with
  | leaf =>
    intro env xs hwf hxs hc
    have := evalK_toI hwf e
    refine hg _ this.2 hc _ ?_
    rw [this.1]; exact eval_sound (forall2_map hxs) e
  | split i m l r ihl ihr =>
    intro env xs hwf hxs hc
    simp only [checkK, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hn, hm⟩, hcl⟩, hcr⟩ := hc
    have hm' : m < 2 ^ 64 := Nat.blt_eq ▸ hm
    have hwi := getD_wf hwf i
    have hx := getD_mem_toI hxs i
    generalize env.getD i zeroK = X at hx hwi hcl hcr
    rcases split_mem (lo := X.lo) (hi := X.hi) hm' hn hx with h1 | h1
    · exact ihl (env.set i ⟨X.lo, m⟩) xs (set_wf hwf i (Y := ⟨X.lo, m⟩) ⟨hwi.1, hm'⟩)
        (forall2_set hxs i (Y := ⟨X.lo, m⟩) h1) hcl
    · exact ihr (env.set i ⟨m, X.hi⟩) xs (set_wf hwf i (Y := ⟨m, X.hi⟩) ⟨hm', hwi.2⟩)
        (forall2_set hxs i (Y := ⟨m, X.hi⟩) h1) hcr

/-! ### Goal predicates -/

omit [ExtTbl] [ExtSem] in
theorem toE_ofRatDown_le (c : ℚ) : (toF (KI.ofRat c).lo).toE ≤ ((c : ℝ) : EReal) ∧
    (toF (KI.ofRat c).lo).isNaN = false := by
  have h := loR_ofBits (ofRatDown_loR (c := c) (y := (c : ℝ)) le_rfl)
  rw [loR_iff_toE] at h
  show (toF (ofRatDown c).toNat).toE ≤ _ ∧ (toF (ofRatDown c).toNat).isNaN = false
  rw [toF_toNat]; exact ⟨h.2, h.1⟩

omit [ExtTbl] [ExtSem] in
theorem le_toE_ofRatUp (c : ℚ) : ((c : ℝ) : EReal) ≤ (toF (KI.ofRat c).hi).toE ∧
    (toF (KI.ofRat c).hi).isNaN = false := by
  have h := hiR_ofBits (ofRatUp_hiR (c := c) (y := (c : ℝ)) le_rfl)
  rw [hiR_iff_toE] at h
  show _ ≤ (toF (ofRatUp c).toNat).toE ∧ (toF (ofRatUp c).toNat).isNaN = false
  rw [toF_toNat]; exact ⟨h.2, h.1⟩

omit [ExtTbl] [ExtSem] in
theorem gLe_sound (c : ℚ) : ∀ F, WF F → gLe (KI.ofRat c).lo F = true →
    ∀ y ∈ (toI F).toSet, y ≤ (c : ℝ) := by
  intro F hF hg y hy
  have hc := toE_ofRatDown_le c
  have hcw : (KI.ofRat c).lo < 2 ^ 64 := (ofRat_toI c).2.1
  simp only [gLe, Bool.and_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨-, hh⟩, -⟩, hle⟩ := hg
  obtain ⟨-, ⟨-, hy2⟩⟩ := mem_toSet_iff_toE.1 hy
  have hhn : (toF F.hi).isNaN = false := by rw [isNaN_toF hF.2]; exact hh
  have h1 : toF F.hi ≤ toF (KI.ofRat c).lo := by
    have := le_toF hF.2 hcw; rw [hle] at this; exact of_decide_eq_true this
  rw [float_le_iff_toE hhn hc.2] at h1
  exact EReal.coe_le_coe_iff.1 (le_trans hy2 (le_trans h1 hc.1))

omit [ExtTbl] [ExtSem] in
theorem gLt_sound (c : ℚ) : ∀ F, WF F → gLt (KI.ofRat c).lo F = true →
    ∀ y ∈ (toI F).toSet, y < (c : ℝ) := by
  intro F hF hg y hy
  have hc := toE_ofRatDown_le c
  have hcw : (KI.ofRat c).lo < 2 ^ 64 := (ofRat_toI c).2.1
  simp only [gLt, Bool.and_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨-, hh⟩, -⟩, hlt⟩ := hg
  obtain ⟨-, ⟨-, hy2⟩⟩ := mem_toSet_iff_toE.1 hy
  have hhn : (toF F.hi).isNaN = false := by rw [isNaN_toF hF.2]; exact hh
  have h1 : toF F.hi < toF (KI.ofRat c).lo := by
    have := lt_toF hF.2 hcw; rw [hlt] at this; exact of_decide_eq_true this
  rw [float_lt_iff_toE hhn hc.2] at h1
  exact EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt hy2 (lt_of_lt_of_le h1 hc.1))

omit [ExtTbl] [ExtSem] in
theorem gGe_sound (c : ℚ) : ∀ F, WF F → gGe (KI.ofRat c).hi F = true →
    ∀ y ∈ (toI F).toSet, (c : ℝ) ≤ y := by
  intro F hF hg y hy
  have hc := le_toE_ofRatUp c
  have hcw : (KI.ofRat c).hi < 2 ^ 64 := (ofRat_toI c).2.2
  simp only [gGe, Bool.and_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨hl, -⟩, -⟩, hle⟩ := hg
  obtain ⟨⟨-, hy1⟩, -⟩ := mem_toSet_iff_toE.1 hy
  have hln : (toF F.lo).isNaN = false := by rw [isNaN_toF hF.1]; exact hl
  have h1 : toF (KI.ofRat c).hi ≤ toF F.lo := by
    have := le_toF hcw hF.1; rw [hle] at this; exact of_decide_eq_true this
  rw [float_le_iff_toE hc.2 hln] at h1
  exact EReal.coe_le_coe_iff.1 (le_trans hc.1 (le_trans h1 hy1))

omit [ExtTbl] [ExtSem] in
theorem gGt_sound (c : ℚ) : ∀ F, WF F → gGt (KI.ofRat c).hi F = true →
    ∀ y ∈ (toI F).toSet, (c : ℝ) < y := by
  intro F hF hg y hy
  have hc := le_toE_ofRatUp c
  have hcw : (KI.ofRat c).hi < 2 ^ 64 := (ofRat_toI c).2.2
  simp only [gGt, Bool.and_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨hl, -⟩, -⟩, hlt⟩ := hg
  obtain ⟨⟨-, hy1⟩, -⟩ := mem_toSet_iff_toE.1 hy
  have hln : (toF F.lo).isNaN = false := by rw [isNaN_toF hF.1]; exact hl
  have h1 : toF (KI.ofRat c).hi < toF F.lo := by
    have := lt_toF hcw hF.1; rw [hlt] at this; exact of_decide_eq_true this
  rw [float_lt_iff_toE hc.2 hln] at h1
  exact EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt hc.1 (lt_of_lt_of_le h1 hy1))

/-! ### Entry points for the tactic -/

/-- Variables in their rational boxes. -/
def InBoxes : List ℝ → List (ℚ × ℚ) → Prop :=
  List.Forall₂ (fun x b => (b.1 : ℝ) ≤ x ∧ x ≤ (b.2 : ℝ))

omit [ExtTbl] [ExtSem] in
theorem boxes_mem {xs : List ℝ} {bs : List (ℚ × ℚ)} (h : InBoxes xs bs) :
    List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs (boxes bs) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih =>
    refine List.Forall₂.cons ?_ ih
    rw [(ofRatInterval_toI _ _).1]; exact mem_toSet_ofRatInterval hx.1 hx.2

theorem prove_le (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (cert : Cert)
    (h : checkK e (gLe (KI.ofRat c).lo) cert (boxes bs) = true) (xs : List ℝ)
    (hxs : InBoxes xs bs) : e.denote xs ≤ (c : ℝ) :=
  checkK_sound e _ _ (gLe_sound c) cert _ xs (boxes_wf bs) (boxes_mem hxs) h

theorem prove_lt (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (cert : Cert)
    (h : checkK e (gLt (KI.ofRat c).lo) cert (boxes bs) = true) (xs : List ℝ)
    (hxs : InBoxes xs bs) : e.denote xs < (c : ℝ) :=
  checkK_sound e _ _ (gLt_sound c) cert _ xs (boxes_wf bs) (boxes_mem hxs) h

theorem prove_ge (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (cert : Cert)
    (h : checkK e (gGe (KI.ofRat c).hi) cert (boxes bs) = true) (xs : List ℝ)
    (hxs : InBoxes xs bs) : (c : ℝ) ≤ e.denote xs :=
  checkK_sound e _ _ (gGe_sound c) cert _ xs (boxes_wf bs) (boxes_mem hxs) h

theorem prove_gt (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (cert : Cert)
    (h : checkK e (gGt (KI.ofRat c).hi) cert (boxes bs) = true) (xs : List ℝ)
    (hxs : InBoxes xs bs) : (c : ℝ) < e.denote xs :=
  checkK_sound e _ _ (gGt_sound c) cert _ xs (boxes_wf bs) (boxes_mem hxs) h

end RealFP
