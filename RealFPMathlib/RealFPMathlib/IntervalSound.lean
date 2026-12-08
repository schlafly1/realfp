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

/-- The real semantics of the extension table. -/
class ExtSem [T : ExtTbl] where
  fn : Nat → ℝ → ℝ
  dom : Nat → ℝ → Prop
  sound : ∀ k, ExtSound (fn k) (dom k) (T.get k)

theorem extSound_none : ExtSound (fun _ => 0) (fun _ => False) ExtFn.none where
  enc _ _ _ _ _ x _ := by show _ ∈ (toI KI.whole).toSet; rw [toI_whole]; exact mem_toSet_whole _
  dom _ _ _ _ h := by simp [ExtFn.none] at h
  deriv_extFree := rfl
  deriv _ h := h.elim

instance (priority := low) ExtSem.empty : @ExtSem ExtTbl.empty :=
  @ExtSem.mk ExtTbl.empty (fun _ _ => 0) (fun _ _ => False) (fun _ => extSound_none)

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem]

/-- Real value of an expression; `xs` gives the variables (missing ones are `0`). -/
def _root_.Interval64.KF.IExpr.denote (xs : List ℝ) : IExpr → ℝ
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
  | .ext k _ a => ExtSem.fn k (a.denote xs)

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
    exact atan_mem_toSet (mem_toSet_mul hy (mem_inv hx))
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : 0 < Y.lo
    · simp only [h2, decide_true, ↓reduceIte]
      have h0 : (0 : EReal) < Y.lo.toE := (zero_lt_iff_toE hYl).1 h2
      have hyp : 0 < y := EReal.coe_pos.1 (lt_of_lt_of_le h0 hYl')
      rw [arg_upper hyp, div_eq_mul_inv]
      exact sub_mem_toSet halfPi_mem_toSet (atan_mem_toSet (mem_toSet_mul hx (mem_inv hy)))
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : Y.hi < 0
      · simp only [h3, decide_true, ↓reduceIte]
        have h0 : Y.hi.toE < (0 : EReal) := (lt_zero_iff_toE hYh).1 h3
        have hyn : y < 0 := EReal.coe_neg'.1 (lt_of_le_of_lt hYh' h0)
        rw [arg_lower hyn, div_eq_mul_inv]
        exact sub_mem_toSet negHalfPi_mem_toSet (atan_mem_toSet (mem_toSet_mul hx (mem_inv hy)))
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
      | exact (ExtSem.sound k).enc _ hY hl hh ⟨Nat.blt_eq ▸ h1, Nat.blt_eq ▸ h2⟩ x (hset ▸ hx)

/-! ### `matan`: soundness of the kernel enclosure `matanK`

The point enclosures `matanPosK` / `matanNegK` / `matanSerK` are, by definition, `evalK [P]` of
built-in expressions on the point `P`; `evalK_toI` turns them into `evalI`, whose operations are
sound. Monotonicity and the series bound are in `RealFPMathlib/Matan.lean`. -/

omit [ExtTbl] [ExtSem] in
theorem mt_mem_ptK {b : Nat} (hb0 : b < 2 ^ 64) {q : ℚ}
    (hq : Spec.bitsToRat? (UInt64.ofNat b) = some q) : (q : ℝ) ∈ (toI (matanPtK b)).toSet := by
  have hb : Spec.bitsToRat? (toF b).toBits = some q := by
    unfold Spec.bitsToRat?; rw [unpack_toF hb0, ← unpackBits_ofNat hb0]; exact hq
  have hn := isNaN_false_of_bitsToRat? hb
  have he := toE_of_bitsToRat? hb
  exact mem_toSet_of_toE hn hn (by show (toF b).toE ≤ _; rw [he])
    (by show _ ≤ (toF b).toE; rw [he])

omit [ExtTbl] [ExtSem] in
theorem mt_le_of_mem_lo {X : KI} (hX : WF X) (hn : isNaN X.lo = false) {a : ℚ}
    (ha : Spec.bitsToRat? (UInt64.ofNat X.lo) = some a) {x : ℝ} (hx : x ∈ (toI X).toSet) :
    (a : ℝ) ≤ x := by
  have hb : Spec.bitsToRat? (toF X.lo).toBits = some a := by
    rw [toBits_toF_of_not_nan hX.1 hn]; exact ha
  have h := (mem_toSet_iff_toE.1 hx).1.2
  rw [show (toI X).lo = toF X.lo from rfl, toE_of_bitsToRat? hb] at h
  exact_mod_cast h

omit [ExtTbl] [ExtSem] in
theorem mt_ge_of_mem_hi {X : KI} (hX : WF X) (hn : isNaN X.hi = false) {b : ℚ}
    (hb : Spec.bitsToRat? (UInt64.ofNat X.hi) = some b) {x : ℝ} (hx : x ∈ (toI X).toSet) :
    x ≤ (b : ℝ) := by
  have hb' : Spec.bitsToRat? (toF X.hi).toBits = some b := by
    rw [toBits_toF_of_not_nan hX.2 hn]; exact hb
  have h := (mem_toSet_iff_toE.1 hx).2.2
  rw [show (toI X).hi = toF X.hi from rfl, toE_of_bitsToRat? hb'] at h
  exact_mod_cast h

omit [ExtTbl] [ExtSem] in
/-- The lower end of one enclosure with the upper end of another. -/
theorem mt_mem_mix {Y Z : KI} {u v r : ℝ} (hu : u ∈ (toI Y).toSet) (hv : v ∈ (toI Z).toSet)
    (h1 : u ≤ r) (h2 : r ≤ v) : r ∈ (toI (⟨Y.lo, Z.hi⟩ : KI)).toSet := by
  have a := mem_toSet_iff_toE.1 hu
  have b := mem_toSet_iff_toE.1 hv
  apply mem_toSet_iff_toE.2
  exact ⟨⟨a.1.1, a.1.2.trans (by exact_mod_cast h1)⟩,
    ⟨b.2.1, (by exact_mod_cast h2 : (r : EReal) ≤ v).trans b.2.2⟩⟩

omit [ExtTbl] [ExtSem] in
theorem mt_mem_whole (y : ℝ) : y ∈ (toI KI.whole).toSet := by
  rw [toI_whole]; exact mem_toSet_whole _

/-- Horner form `c₀ + x (c₁ + x (…))` as an expression in `var 0`. -/
def matanHornerE : List ℚ → IExpr
  | [] => .rat 0
  | c :: cs => .add (.rat c) (.mul (.var 0) (matanHornerE cs))

/-- Its real value. -/
def matanHornerR (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + x * matanHornerR x cs

omit [ExtSem] in
theorem matanHornerK_eq (P : KI) : ∀ cs, matanHornerK P cs = evalK [P] (matanHornerE cs)
  | [] => rfl
  | c :: cs => by
    simp only [matanHornerK, matanHornerE, evalK, matanHornerK_eq P cs]; rfl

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
theorem matanPt_mem {b : Nat} (hb : b < 2 ^ 64) {q : ℚ}
    (hq : Spec.bitsToRat? (UInt64.ofNat b) = some q) :
    RealFP.matan q ∈ (toI (matanPt b)).toSet := by
  have hP := mt_mem_ptK hb hq
  have hw : ∀ X ∈ [matanPtK b], WF X := by
    intro X hX; simp only [List.mem_singleton] at hX; subst hX; exact ⟨hb, hb⟩
  have hx : (q : ℝ) ∈ ([toI (matanPtK b)].getD 0 zeroI).toSet := by simpa using hP
  unfold matanPt; rw [hq]; dsimp only
  split_ifs with h1 h2 h3
  · exact mt_mem_whole _
  · -- `-1 < q < -1/8`: `log ((1 + s)/(1 - s)) / (2 s)`
    have e : matanNegK (matanPtK b) = evalK [matanPtK b] (.div (.log (.div
        (.add (.rat 1) (.sqrt (.neg (.var 0)))) (.sub (.rat 1) (.sqrt (.neg (.var 0))))))
        (.mul (.rat 2) (.sqrt (.neg (.var 0))))) := rfl
    rw [e, (evalK_toI hw _).1]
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
      (mem_inv (sub_mem_toSet m1 hs)))) (mem_inv (mem_toSet_mul m2 hs))
  · -- `|q| ≤ 1/8`: the series
    have q1 : (-1/8 : ℝ) ≤ q := by exact_mod_cast not_lt.1 h2
    have q2 : (q : ℝ) ≤ 1/8 := by
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
    have hab : |(q : ℝ)| ≤ 1/8 := abs_le.2 ⟨by linarith, q2⟩
    have hbd := abs_matan_sub_le18 hab
    rw [← matanHornerR_coeffs] at hbd
    have hH := matanHornerR_mem hx matanCoeffs
    have hE : (8 / 259 * (q : ℝ) ^ 18) ∈ (evalI [toI (matanPtK b)]
        (.mul (.rat matanErrC) (.pow (.var 0) 18))).toSet := by
      have m := mem_toSet_ofRat matanErrC
      rw [show ((matanErrC : ℚ) : ℝ) = 8 / 259 by norm_num [matanErrC]] at m
      exact mem_toSet_mul m (mem_pown hx 18)
    have eS : matanSerK (matanPtK b) =
        ⟨(evalK [matanPtK b] (.sub (matanHornerE matanCoeffs)
            (.mul (.rat matanErrC) (.pow (.var 0) 18)))).lo,
         (evalK [matanPtK b] (.add (matanHornerE matanCoeffs)
            (.mul (.rat matanErrC) (.pow (.var 0) 18)))).hi⟩ := by
      unfold matanSerK; rw [matanHornerK_eq]; rfl
    rw [eS]
    apply mt_mem_mix (u := matanHornerR q matanCoeffs - 8 / 259 * (q : ℝ) ^ 18)
      (v := matanHornerR q matanCoeffs + 8 / 259 * (q : ℝ) ^ 18)
    · rw [(evalK_toI hw _).1]; exact sub_mem_toSet hH hE
    · rw [(evalK_toI hw _).1]; exact add_mem_toSet hH hE
    · linarith [(abs_le.1 hbd).1]
    · linarith [(abs_le.1 hbd).2]
  · -- `q > 1/8`: `arctan √q / √q`
    have e : matanPosK (matanPtK b) =
        evalK [matanPtK b] (.div (.atan (.sqrt (.var 0))) (.sqrt (.var 0))) := rfl
    rw [e, (evalK_toI hw _).1]
    have q0 : (0 : ℝ) < q := by
      have : (1/8 : ℝ) < q := by
        have := (Rat.cast_lt (K := ℝ)).2 (not_le.1 h3); push_cast at this; exact this
      linarith
    rw [matan_of_pos q0, div_eq_mul_inv]
    exact mem_toSet_mul (atan_mem_toSet (sqrtI_mem hx)) (mem_inv (sqrtI_mem hx))

omit [ExtSem] in
theorem matanK_mem {X : KI} (hX : WF X) (hlo : isNaN X.lo = false) (hhi : isNaN X.hi = false)
    {x : ℝ} (hx : x ∈ (toI X).toSet) : RealFP.matan x ∈ (toI (matanK X)).toSet := by
  unfold matanK
  split
  · rename_i a c ha hc
    split_ifs with h
    · have h1 := mt_le_of_mem_lo hX hlo ha hx
      have h2 := mt_ge_of_mem_hi hX hhi hc hx
      have ha1 : (-1 : ℝ) < a := by exact_mod_cast h
      have hm := matan_antitoneOn
      exact mt_mem_mix (matanPt_mem hX.2 hc) (matanPt_mem hX.1 ha)
        (hm (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) h2)
        (hm (Set.mem_Ioi.2 ha1) (Set.mem_Ioi.2 (by linarith)) h1)
    · exact mt_mem_whole _
  · rename_i a ha _
    split_ifs with h
    · have h1 := mt_le_of_mem_lo hX hlo ha hx
      have ha1 : (-1 : ℝ) < a := by exact_mod_cast h
      have h0 : (0 : ℝ) ∈ (toI zeroK).toSet := by rw [toI_zeroK]; exact zero_mem_zeroI
      exact mt_mem_mix (Y := zeroK) h0 (matanPt_mem hX.1 ha) (matan_nonneg (by linarith))
        (matan_antitoneOn (Set.mem_Ioi.2 ha1) (Set.mem_Ioi.2 (by linarith)) h1)
    · exact mt_mem_whole _
  · exact mt_mem_whole _

omit [ExtSem] in
theorem matanI_mem {X : Interval64} {x : ℝ} (hx : x ∈ X.toSet) :
    RealFP.matan x ∈ (matanI X).toSet := by
  unfold matanI
  split_ifs with h
  · exact mem_toSet_whole _
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    have hY := ofI_wf X
    have hl : isNaN (ofI X).lo = false := by simp only [ofI, isNaN_toBits]; exact h.1
    have hh : isNaN (ofI X).hi = false := by simp only [ofI, isNaN_toBits]; exact h.2
    have hset : (toI (ofI X)).toSet = X.toSet := by
      simp only [Interval64.toSet, toI, ofI, toBits_toF_toBits h.1, toBits_toF_toBits h.2]
    unfold sanitizeK
    cases h1 : Nat.blt (matanK (ofI X)).lo (2 ^ 64) <;>
      cases h2 : Nat.blt (matanK (ofI X)).hi (2 ^ 64) <;>
      simp only [Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false, toIv_eq, toI_whole]
    all_goals first
      | exact mem_toSet_whole _
      | exact matanK_mem hY hl hh (hset ▸ hx)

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
    rw [div_eq_mul_inv]; exact mem_toSet_mul iha (mem_inv ihb)
  | neg a iha => exact mem_neg iha
  | inv a iha => exact mem_inv iha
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
