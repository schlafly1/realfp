/-
Reflective interval checker (Mathlib-free part).

`IExpr` is an arithmetic expression over variables `x₀, x₁, …`. `evalI` evaluates it with
`Interval64` operations (the semantics used in soundness proofs) and `evalK` with the kernel
fast path `KI` (proved equal: `Interval64Proofs/KernelReflect.lean`). `checkK` walks a
bisection certificate: at a leaf it evaluates the expression on the current box and tests a
goal predicate; at a split it checks both halves of one variable's interval. The real
denotation and the soundness theorem are in `RealFPMathlib/IntervalTactic.lean`.
-/
import Interval64.Kernel.Interval
import Interval64.Ops

namespace Interval64.KF

/-- Expressions for the `interval` tactic. `div a b` is evaluated as `a * inv b`. -/
inductive IExpr where
  | var (i : Nat)
  | rat (q : Rat)
  | add (a b : IExpr)
  | sub (a b : IExpr)
  | mul (a b : IExpr)
  | div (a b : IExpr)
  | neg (a : IExpr)
  | inv (a : IExpr)
  | sqrt (a : IExpr)
  | abs (a : IExpr)
  | pow (a : IExpr) (n : Nat)
  | exp (a : IExpr)
  | log (a : IExpr)
  | sin (a : IExpr)
  | cos (a : IExpr)
  | pi
  | atan (a : IExpr)
  /-- `atan2 y x = Complex.arg (x + y i)`. -/
  | atan2 (y x : IExpr)
  | sinh (a : IExpr)
  | cosh (a : IExpr)
  | tanh (a : IExpr)
  /-- `Real.logb 2`. -/
  | log2 (a : IExpr)
  /-- `Real.logb 10`. -/
  | log10 (a : IExpr)
  | tan (a : IExpr)
  /-- Mathlib's `Real.arcsin` (clamped outside `[-1, 1]`). -/
  | asin (a : IExpr)
  /-- Mathlib's `Real.arccos`. -/
  | acos (a : IExpr)
  /-- Flyspeck's `matan x = arctan (√x) / √x` (`x > 0`), `1` (`x = 0`), `artanh (√-x) / √-x`
  (`x < 0`); see `RealFPMathlib/Matan.lean`. Enclosure: `matanK`. -/
  | matan (a : IExpr)
  /-- A registered extension function (see `RealFPMathlib/Registry.lean`): key `k` in the
  extension table (`ExtTbl`), applied to `a`. `d` is the function's derivative as an expression
  in `var 0` (built-in functions only); `domOK` checks it is the registered one. -/
  | ext (k : Nat) (d : IExpr) (a : IExpr)
  /-- A registered multi-argument extension function: key `k` in `ExtTbl.getN`, applied to `args`.
  `ds` are the partial derivative templates in `var 0, …, var (arity - 1)` (built-in functions only). -/
  | extN (k : Nat) (ds : List IExpr) (args : List IExpr)
  deriving Repr, Inhabited

def IExpr.beq : IExpr → IExpr → Bool
  | .var i, .var j => i == j
  | .rat p, .rat q => p == q
  | .add a₁ b₁, .add a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .sub a₁ b₁, .sub a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .mul a₁ b₁, .mul a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .div a₁ b₁, .div a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .neg a₁, .neg a₂ => a₁.beq a₂
  | .inv a₁, .inv a₂ => a₁.beq a₂
  | .sqrt a₁, .sqrt a₂ => a₁.beq a₂
  | .abs a₁, .abs a₂ => a₁.beq a₂
  | .pow a₁ n₁, .pow a₂ n₂ => a₁.beq a₂ && n₁ == n₂
  | .exp a₁, .exp a₂ => a₁.beq a₂
  | .log a₁, .log a₂ => a₁.beq a₂
  | .sin a₁, .sin a₂ => a₁.beq a₂
  | .cos a₁, .cos a₂ => a₁.beq a₂
  | .pi, .pi => true
  | .atan a₁, .atan a₂ => a₁.beq a₂
  | .atan2 a₁ b₁, .atan2 a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .sinh a₁, .sinh a₂ => a₁.beq a₂
  | .cosh a₁, .cosh a₂ => a₁.beq a₂
  | .tanh a₁, .tanh a₂ => a₁.beq a₂
  | .log2 a₁, .log2 a₂ => a₁.beq a₂
  | .log10 a₁, .log10 a₂ => a₁.beq a₂
  | .tan a₁, .tan a₂ => a₁.beq a₂
  | .asin a₁, .asin a₂ => a₁.beq a₂
  | .acos a₁, .acos a₂ => a₁.beq a₂
  | .matan a₁, .matan a₂ => a₁.beq a₂
  | .ext k₁ d₁ a₁, .ext k₂ d₂ a₂ => k₁ == k₂ && d₁.beq d₂ && a₁.beq a₂
  | .extN k₁ ds₁ as₁, .extN k₂ ds₂ as₂ =>
    k₁ == k₂ && go ds₁ ds₂ && go as₁ as₂
  | _, _ => false
where
  go : List IExpr → List IExpr → Bool
    | [], [] => true
    | a :: as, b :: bs => a.beq b && go as bs
    | _, _ => false

theorem IExpr.beq_iff (a b : IExpr) : a.beq b = true ↔ a = b := by
  have hgo : ∀ (l₁ l₂ : List IExpr),
      (∀ x ∈ l₁, ∀ y, x.beq y = true ↔ x = y) →
      (IExpr.beq.go l₁ l₂ = true ↔ l₁ = l₂) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ _; cases l₂ <;> simp [IExpr.beq.go]
    | cons x xs ih =>
      intro l₂ hx
      cases l₂ with
      | nil => simp [IExpr.beq.go]
      | cons y ys =>
        simp only [IExpr.beq.go, Bool.and_eq_true, List.cons.injEq]
        rw [hx x (by simp) y, ih ys (fun z hz => hx z (by simp [hz]))]
  match a with
  | .var i => cases b <;> simp [IExpr.beq]
  | .rat p => cases b <;> simp [IExpr.beq]
  | .add a₁ b₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁, IExpr.beq_iff b₁]
  | .sub a₁ b₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁, IExpr.beq_iff b₁]
  | .mul a₁ b₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁, IExpr.beq_iff b₁]
  | .div a₁ b₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁, IExpr.beq_iff b₁]
  | .neg a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .inv a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .sqrt a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .abs a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .pow a₁ n₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .exp a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .log a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .sin a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .cos a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .pi => cases b <;> simp [IExpr.beq]
  | .atan a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .atan2 a₁ b₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁, IExpr.beq_iff b₁]
  | .sinh a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .cosh a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .tanh a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .log2 a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .log10 a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .tan a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .asin a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .acos a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .matan a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff a₁]
  | .ext k₁ d₁ a₁ => cases b <;> simp [IExpr.beq, IExpr.beq_iff d₁, IExpr.beq_iff a₁, and_assoc]
  | .extN k₁ ds₁ as₁ =>
    cases b <;> try (simp [IExpr.beq]; done)
    rename_i k₂ ds₂ as₂
    simp only [IExpr.beq, Bool.and_eq_true, beq_iff_eq, IExpr.extN.injEq]
    rw [hgo ds₁ ds₂ (fun x hx y => IExpr.beq_iff x y),
        hgo as₁ as₂ (fun x hx y => IExpr.beq_iff x y)]
    exact and_assoc

instance : DecidableEq IExpr := fun a b => decidable_of_iff (a.beq b = true) (IExpr.beq_iff a b)

/-- Induction principle for `IExpr` (handles the nested `List IExpr` in `extN`). -/
@[induction_eliminator]
theorem IExpr.ind {motive : IExpr → Prop}
    (var : ∀ i, motive (.var i))
    (rat : ∀ q, motive (.rat q))
    (add : ∀ a b, motive a → motive b → motive (.add a b))
    (sub : ∀ a b, motive a → motive b → motive (.sub a b))
    (mul : ∀ a b, motive a → motive b → motive (.mul a b))
    (div : ∀ a b, motive a → motive b → motive (.div a b))
    (neg : ∀ a, motive a → motive (.neg a))
    (inv : ∀ a, motive a → motive (.inv a))
    (sqrt : ∀ a, motive a → motive (.sqrt a))
    (abs : ∀ a, motive a → motive (.abs a))
    (pow : ∀ a n, motive a → motive (.pow a n))
    (exp : ∀ a, motive a → motive (.exp a))
    (log : ∀ a, motive a → motive (.log a))
    (sin : ∀ a, motive a → motive (.sin a))
    (cos : ∀ a, motive a → motive (.cos a))
    (pi : motive .pi)
    (atan : ∀ a, motive a → motive (.atan a))
    (atan2 : ∀ y x, motive y → motive x → motive (.atan2 y x))
    (sinh : ∀ a, motive a → motive (.sinh a))
    (cosh : ∀ a, motive a → motive (.cosh a))
    (tanh : ∀ a, motive a → motive (.tanh a))
    (log2 : ∀ a, motive a → motive (.log2 a))
    (log10 : ∀ a, motive a → motive (.log10 a))
    (tan : ∀ a, motive a → motive (.tan a))
    (asin : ∀ a, motive a → motive (.asin a))
    (acos : ∀ a, motive a → motive (.acos a))
    (matan : ∀ a, motive a → motive (.matan a))
    (ext : ∀ k d a, motive d → motive a → motive (.ext k d a))
    (extN : ∀ k ds args, (∀ d ∈ ds, motive d) → (∀ a ∈ args, motive a) → motive (.extN k ds args)) :
    ∀ e : IExpr, motive e := fun e =>
  match e with
  | .var i => var i
  | .rat q => rat q
  | .add a b => add a b (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a) (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN b)
  | .sub a b => sub a b (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a) (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN b)
  | .mul a b => mul a b (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a) (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN b)
  | .div a b => div a b (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a) (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN b)
  | .neg a => neg a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .inv a => inv a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .sqrt a => sqrt a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .abs a => abs a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .pow a n => pow a n (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .exp a => exp a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .log a => log a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .sin a => sin a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .cos a => cos a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .pi => pi
  | .atan a => atan a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .atan2 y x => atan2 y x (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN y) (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN x)
  | .sinh a => sinh a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .cosh a => cosh a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .tanh a => tanh a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .log2 a => log2 a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .log10 a => log10 a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .tan a => tan a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .asin a => asin a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .acos a => acos a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .matan a => matan a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .ext k d a => ext k d a (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN d) (IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)
  | .extN k ds args => extN k ds args (fun d _ => IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN d) (fun a _ => IExpr.ind var rat add sub mul div neg inv sqrt abs pow exp log sin cos pi atan atan2 sinh cosh tanh log2 log10 tan asin acos matan ext extN a)


mutual
/-- Substitute `σ i` for `var i`. -/
def IExpr.subst (σ : Nat → IExpr) : IExpr → IExpr
  | .var i => σ i
  | .rat q => .rat q
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)
  | .mul a b => .mul (a.subst σ) (b.subst σ)
  | .div a b => .div (a.subst σ) (b.subst σ)
  | .neg a => .neg (a.subst σ)
  | .inv a => .inv (a.subst σ)
  | .sqrt a => .sqrt (a.subst σ)
  | .abs a => .abs (a.subst σ)
  | .pow a n => .pow (a.subst σ) n
  | .exp a => .exp (a.subst σ)
  | .log a => .log (a.subst σ)
  | .sin a => .sin (a.subst σ)
  | .cos a => .cos (a.subst σ)
  | .pi => .pi
  | .atan a => .atan (a.subst σ)
  | .atan2 a b => .atan2 (a.subst σ) (b.subst σ)
  | .sinh a => .sinh (a.subst σ)
  | .cosh a => .cosh (a.subst σ)
  | .tanh a => .tanh (a.subst σ)
  | .log2 a => .log2 (a.subst σ)
  | .log10 a => .log10 (a.subst σ)
  | .tan a => .tan (a.subst σ)
  | .asin a => .asin (a.subst σ)
  | .acos a => .acos (a.subst σ)
  | .matan a => .matan (a.subst σ)
  | .ext k d a => .ext k d (a.subst σ)
  | .extN k ds args => .extN k ds (IExpr.substList σ args)
def IExpr.substList (σ : Nat → IExpr) : List IExpr → List IExpr
  | [] => []
  | a :: as => a.subst σ :: IExpr.substList σ as
end

/-- `e` uses no extension function. -/
def IExpr.extFree : IExpr → Bool
  | .var _ | .rat _ | .pi => true
  | .add a b | .sub a b | .mul a b | .div a b | .atan2 a b => a.extFree && b.extFree
  | .neg a | .inv a | .sqrt a | .abs a | .pow a _ | .exp a | .log a | .sin a | .cos a | .atan a
  | .sinh a | .cosh a | .tanh a | .log2 a | .log10 a | .tan a | .asin a | .acos a | .matan a => a.extFree
  | .ext .. | .extN .. => false

/-- Substitution for `var 0` (other variables become `0`): the argument of a derivative
template. -/
def IExpr.subst0 (a : IExpr) : Nat → IExpr := fun i => bif Nat.beq i 0 then a else .rat 0

/-- Substitution for `var 0, …, var (n - 1)` (other variables become `0`): arguments of a
multi-argument derivative template. -/
def IExpr.substL (args : List IExpr) : Nat → IExpr := fun i => args.getD i (.rat 0)

/-! ### Extension functions

An extension function is plugged in by giving its kernel enclosure `evK` (on bit-pattern
intervals `KI`; used by the kernel checks, and natively by the search), a domain test `domK`
(where it is differentiable with derivative `deriv`), and the derivative as an `IExpr` in
`var 0`. The real function and the soundness proofs live in the Mathlib layer
(`RealFP.ExtSem`, `RealFPMathlib/Registry.lean`). A C fast path can be attached to `evK` with
`@[implemented_by]` (trusted only by `native_decide`). -/

structure ExtFn where
  /-- Name shown in messages. -/
  name : String := "ext"
  /-- Enclosure: for a non-NaN box `X`, `evK X` contains `f x` for every `x ∈ X`. -/
  evK : KI → KI
  /-- `domK X = true` ⇒ every `x ∈ X` is in the function's domain of differentiability. -/
  domK : KI → Bool := fun _ => false
  /-- Derivative template in `var 0` (built-in functions only). -/
  deriv : IExpr := .rat 0

instance : Inhabited ExtFn := ⟨{ evK := fun _ => KI.whole }⟩

/-- No function: enclosure `whole`, never differentiable. -/
def ExtFn.none : ExtFn := { evK := fun _ => KI.whole }

/-- Multi-argument extension function: key ↦ arity, kernel enclosure, domain test, and partial
derivative templates `[∂₀ f, ∂₁ f, …]` in `var 0, …, var (arity - 1)`. -/
structure ExtFnN where
  name : String := "extN"
  arity : Nat := 2
  evK : List KI → KI
  domK : List KI → Bool := fun _ => false
  derivs : List IExpr := []

instance : Inhabited ExtFnN := ⟨{ evK := fun _ => KI.whole }⟩

/-- No multi-argument function: enclosure `whole`, never differentiable. -/
def ExtFnN.none : ExtFnN := { arity := 0, evK := fun _ => KI.whole }

/-- The extension table: key ↦ function (unary and multi-argument). The default instance is empty;
the tactics supply the registered functions (`RealFPMathlib/Registry.lean`). -/
class ExtTbl where
  get : Nat → ExtFn
  getN : Nat → ExtFnN := fun _ => ExtFnN.none

instance (priority := low) ExtTbl.empty : ExtTbl := ⟨fun _ => ExtFn.none, fun _ => ExtFnN.none⟩

/-- Out-of-range bit patterns are replaced by `whole` (so the result is always well formed). -/
def sanitizeK (Y : KI) : KI :=
  bif Nat.blt Y.lo (2 ^ 64) && Nat.blt Y.hi (2 ^ 64) then Y else KI.whole

/-- Kernel enclosure of extension `k` on `X` (`whole` on NaN input). -/
def extK [ExtTbl] (k : Nat) (X : KI) : KI :=
  bif isNaN X.lo || isNaN X.hi then KI.whole else sanitizeK ((ExtTbl.get k).evK X)

/-- `Interval64` → bit patterns. -/
def ofI (X : Interval64) : KI := ⟨X.lo.toBits.toNat, X.hi.toBits.toNat⟩
/-- Bit patterns → `Interval64`. -/
def toIv (X : KI) : Interval64 := ⟨Float.ofBits (UInt64.ofNat X.lo), Float.ofBits (UInt64.ofNat X.hi)⟩

/-- `Interval64` enclosure of extension `k` (through the kernel enclosure). -/
def extI [ExtTbl] (k : Nat) (X : Interval64) : Interval64 :=
  if X.lo.isNaN || X.hi.isNaN then whole else toIv (sanitizeK ((ExtTbl.get k).evK (ofI X)))

/-- Domain test of extension `k` on `X` (false on NaN input). -/
def extDomK [ExtTbl] (k : Nat) (X : KI) : Bool :=
  !isNaN X.lo && !isNaN X.hi && (ExtTbl.get k).domK X

/-- Kernel enclosure of multi-argument extension `k` on `Xs` (`whole` on NaN input). -/
def extNK [ExtTbl] (k : Nat) (Xs : List KI) : KI :=
  bif !Nat.beq Xs.length (ExtTbl.getN k).arity || Xs.any (fun X => isNaN X.lo || isNaN X.hi) then KI.whole
  else sanitizeK ((ExtTbl.getN k).evK Xs)

/-- `Interval64` enclosure of multi-argument extension `k` (through the kernel enclosure). -/
def extNI [ExtTbl] (k : Nat) (Xs : List Interval64) : Interval64 :=
  if !Nat.beq Xs.length (ExtTbl.getN k).arity || Xs.any (fun X => X.lo.isNaN || X.hi.isNaN) then whole
  else toIv (sanitizeK ((ExtTbl.getN k).evK (Xs.map ofI)))

/-- Domain test of multi-argument extension `k` on `Xs` (false on NaN input). -/
def extNDomK [ExtTbl] (k : Nat) (Xs : List KI) : Bool :=
  !(Xs.any (fun X => isNaN X.lo || isNaN X.hi)) && (ExtTbl.getN k).domK Xs


variable [ExtTbl]

/-! ### `Interval64` semantics -/

def zeroI : Interval64 := ⟨0, 0⟩

/-- `√X` extended to negative members (`Real.sqrt x = 0` for `x < 0`). -/
def sqrtI (X : Interval64) : Interval64 :=
  if decide (X.lo < 0) then hull zeroI (Interval64.sqrt X) else Interval64.sqrt X

/-- `log X` if `X > 0`, else the whole line. -/
def logI (X : Interval64) : Interval64 :=
  if decide (0 < X.lo) then Interval64.log X else whole

/-- `log2` / `log10` if `X > 0`, else the whole line (`Real.logb b x = log x / log b`). -/
def logBI (ten : Bool) (X : Interval64) : Interval64 :=
  if decide (0 < X.lo) then Interval64.logB ten X else whole

/-- `atan2` for the tactic, with `Y / X` as `Y * inv X` (as `IExpr.div`); see `Interval64.atan2`. -/
def atan2I (y x : Interval64) : Interval64 :=
  if anyNan y x then invalid
  else if decide (0 < x.lo) then Interval64.atan (y * inv x)
  else if decide (0 < y.lo) then halfPi - Interval64.atan (x * inv y)
  else if decide (y.hi < 0) then negHalfPi - Interval64.atan (x * inv y)
  else argHull

/-! ### `matan` (Flyspeck)

`matanI X` encloses `matan` (decreasing on `(-1, ∞)`) on `X = [a, c]` by
`[(matanPtI c).lo, (matanPtI a).hi]` (`[0, (matanPtI a).hi]` if `c = +∞`), `whole` unless `a` is
finite and `> -1`. `matanPtI x` encloses `matan` at the float `x = q`: for `|q| ≤ 1/8` the Taylor
polynomial `∑_{k<18} (-q)^k/(2k+1)` (Horner) `± (8/259) q^18` (the remainder bound), for
`q > 1/8` `arctan √q / √q`, for `-1 < q < -1/8` `log ((1+s)/(1-s)) / (2s)` with `s = √-q`, with
the interval operations of `evalI` on the point `[q, q]`. The kernel version `matanK` (below,
used by `evalK`) does the same with the `KI` operations (`matanKs_toI`). Soundness:
`RealFPMathlib/IntervalSound.lean` (`matanI_mem`); the real function and its properties:
`RealFPMathlib/Matan.lean`. -/

/-- Taylor coefficients `(-1)^k / (2k+1)`, `k < 18`. -/
def matanCoeffs : List Rat := (List.range 18).map fun k : Nat => (-1 : Rat) ^ k / (2 * (k : Rat) + 1)

/-- Remainder constant: `|x|^18 / (37 (1 - |x|)) ≤ (8/259) x^18` for `|x| ≤ 1/8`. -/
def matanErrC : Rat := 8 / 259

/-- The coefficients as intervals (a closed term: computed once in compiled code). -/
def matanCoeffsI : List Interval64 := matanCoeffs.map ofRat

/-- Horner: `C₀ + X (C₁ + X (…))`. -/
def matanHornerI (X : Interval64) : List Interval64 → Interval64
  | [] => ofRat 0
  | C :: Cs => C + X * matanHornerI X Cs

/-- `arctan √x / √x` (`evalI [X]` of `div (atan (sqrt x)) (sqrt x)`). -/
def matanPosI (X : Interval64) : Interval64 := Interval64.atan (sqrtI X) * invTotal (sqrtI X)

/-- `log ((1 + s)/(1 - s)) / (2 s)`, `s = √-x`. -/
def matanNegI (X : Interval64) : Interval64 :=
  logI ((ofRat 1 + sqrtI (-X)) * invTotal (ofRat 1 - sqrtI (-X))) * invTotal (ofRat 2 * sqrtI (-X))

/-- Series enclosure: `[lo (P - E), hi (P + E)]`, `E = (8/259) X^18`. -/
def matanSerI (X : Interval64) : Interval64 :=
  ⟨(matanHornerI X matanCoeffsI - ofRat matanErrC * pown X 18).lo,
   (matanHornerI X matanCoeffsI + ofRat matanErrC * pown X 18).hi⟩

/-- Enclosure of `matan` at the float `x`. -/
def matanPtI (x : Float) : Interval64 :=
  match Spec.bitsToRat? x.toBits with
  | none => whole
  | some q =>
    if q ≤ -1 then whole
    else if q < -1/8 then matanNegI ⟨x, x⟩
    else if q ≤ 1/8 then matanSerI ⟨x, x⟩
    else matanPosI ⟨x, x⟩

/-- Enclosure of `matan` on a box. -/
def matanI (X : Interval64) : Interval64 :=
  if X.lo.isNaN || X.hi.isNaN then whole else
  match Spec.bitsToRat? X.lo.toBits, Spec.bitsToRat? X.hi.toBits with
  | some a, some _ => if -1 < a then ⟨(matanPtI X.hi).lo, (matanPtI X.lo).hi⟩ else whole
  | some a, none => if -1 < a then ⟨0, (matanPtI X.lo).hi⟩ else whole
  | none, _ => whole

mutual
def evalI (env : List Interval64) : IExpr → Interval64
  | .var i => env.getD i zeroI
  | .rat q => ofRat q
  | .add a b => evalI env a + evalI env b
  | .sub a b => evalI env a - evalI env b
  | .mul a b => evalI env a * evalI env b
  | .div a b => evalI env a * invTotal (evalI env b)
  | .neg a => -evalI env a
  | .inv a => invTotal (evalI env a)
  | .sqrt a => sqrtI (evalI env a)
  | .abs a => Interval64.abs (evalI env a)
  | .pow a n => pown (evalI env a) n
  | .exp a => Interval64.exp (evalI env a)
  | .log a => logI (evalI env a)
  | .sin a => Interval64.sin (evalI env a)
  | .cos a => Interval64.cos (evalI env a)
  | .pi => Interval64.pi
  | .atan a => Interval64.atan (evalI env a)
  | .atan2 a b => atan2I (evalI env a) (evalI env b)
  | .sinh a => Interval64.sinh (evalI env a)
  | .cosh a => Interval64.cosh (evalI env a)
  | .tanh a => Interval64.tanh (evalI env a)
  | .log2 a => logBI false (evalI env a)
  | .log10 a => logBI true (evalI env a)
  | .tan a => Interval64.tan (evalI env a)
  | .asin a => Interval64.asin (evalI env a)
  | .acos a => Interval64.acos (evalI env a)
  | .matan a => matanI (evalI env a)
  | .ext k _ a => extI k (evalI env a)
  | .extN k _ args => extNI k (evalIList env args)
def evalIList (env : List Interval64) : List IExpr → List Interval64
  | [] => []
  | a :: as => evalI env a :: evalIList env as
end

/-! ### Kernel semantics -/

def zeroK : KI := ⟨0, 0⟩

def sqrtK (X : KI) : KI := bif lt X.lo 0 then KI.hull zeroK (KI.sqrt X) else KI.sqrt X

def logK (X : KI) : KI := bif lt 0 X.lo then KI.log X else KI.whole

def logBK (ten : Bool) (X : KI) : KI := bif lt 0 X.lo then KI.logB ten X else KI.whole

def atan2K (y x : KI) : KI :=
  bif KI.anyNan y x then KI.invalid
  else bif lt 0 x.lo then KI.atan (KI.mul y (KI.inv x))
  else bif lt 0 y.lo then KI.sub KI.halfPi (KI.atan (KI.mul x (KI.inv y)))
  else bif lt y.hi 0 then KI.sub KI.negHalfPi (KI.atan (KI.mul x (KI.inv y)))
  else KI.argHull

/-! `matan` on bit patterns (`matanI` with the `KI` operations; `matanKs_toI`). -/

def matanCoeffsK : List KI := matanCoeffs.map KI.ofRat

def matanHornerK (X : KI) : List KI → KI
  | [] => KI.ofRat 0
  | C :: Cs => KI.add C (KI.mul X (matanHornerK X Cs))

def matanPosK (X : KI) : KI := KI.mul (KI.atan (sqrtK X)) (KI.invTotal (sqrtK X))

def matanNegK (X : KI) : KI :=
  KI.mul (logK (KI.mul (KI.add (KI.ofRat 1) (sqrtK (KI.neg X)))
      (KI.invTotal (KI.sub (KI.ofRat 1) (sqrtK (KI.neg X))))))
    (KI.invTotal (KI.mul (KI.ofRat 2) (sqrtK (KI.neg X))))

def matanSerK (X : KI) : KI :=
  ⟨(KI.sub (matanHornerK X matanCoeffsK) (KI.mul (KI.ofRat matanErrC) (KI.pown X 18))).lo,
   (KI.add (matanHornerK X matanCoeffsK) (KI.mul (KI.ofRat matanErrC) (KI.pown X 18))).hi⟩

/-- `matanPtI` at the float with bits `b`. -/
def matanPt (b : Nat) : KI :=
  match Spec.bitsToRat? (UInt64.ofNat b) with
  | none => KI.whole
  | some q =>
    if q ≤ -1 then KI.whole
    else if q < -1/8 then matanNegK ⟨b, b⟩
    else if q ≤ 1/8 then matanSerK ⟨b, b⟩
    else matanPosK ⟨b, b⟩

/-- `matanI` on bit patterns (for non-NaN `X`). -/
def matanK (X : KI) : KI :=
  match Spec.bitsToRat? (UInt64.ofNat X.lo), Spec.bitsToRat? (UInt64.ofNat X.hi) with
  | some a, some _ => if -1 < a then ⟨(matanPt X.hi).lo, (matanPt X.lo).hi⟩ else KI.whole
  | some a, none => if -1 < a then ⟨0, (matanPt X.lo).hi⟩ else KI.whole
  | none, _ => KI.whole

/-- `matanK` for `evalK` (`whole` on NaN input). -/
def matanKs (X : KI) : KI := bif isNaN X.lo || isNaN X.hi then KI.whole else matanK X

mutual
def evalK (env : List KI) : IExpr → KI
  | .var i => env.getD i zeroK
  | .rat q => KI.ofRat q
  | .add a b => KI.add (evalK env a) (evalK env b)
  | .sub a b => KI.sub (evalK env a) (evalK env b)
  | .mul a b => KI.mul (evalK env a) (evalK env b)
  | .div a b => KI.mul (evalK env a) (KI.invTotal (evalK env b))
  | .neg a => KI.neg (evalK env a)
  | .inv a => KI.invTotal (evalK env a)
  | .sqrt a => sqrtK (evalK env a)
  | .abs a => KI.abs (evalK env a)
  | .pow a n => KI.pown (evalK env a) n
  | .exp a => KI.exp (evalK env a)
  | .log a => logK (evalK env a)
  | .sin a => KI.sin (evalK env a)
  | .cos a => KI.cos (evalK env a)
  | .pi => KI.pi
  | .atan a => KI.atan (evalK env a)
  | .atan2 a b => atan2K (evalK env a) (evalK env b)
  | .sinh a => KI.sinh (evalK env a)
  | .cosh a => KI.cosh (evalK env a)
  | .tanh a => KI.tanh (evalK env a)
  | .log2 a => logBK false (evalK env a)
  | .log10 a => logBK true (evalK env a)
  | .tan a => KI.tan (evalK env a)
  | .asin a => KI.asin (evalK env a)
  | .acos a => KI.acos (evalK env a)
  | .matan a => matanKs (evalK env a)
  | .ext k _ a => extK k (evalK env a)
  | .extN k _ args => extNK k (evalKList env args)
def evalKList (env : List KI) : List IExpr → List KI
  | [] => []
  | a :: as => evalK env a :: evalKList env as
end

/-! ### Goal predicates on the enclosure `F` of the expression -/

/-- `f ≤ c` (`c` = bit pattern of a float `≤` the real bound). -/
def gLe (c : Nat) (F : KI) : Bool := !isNaN F.lo && !isNaN F.hi && !isNaN c && le F.hi c
/-- `f < c`. -/
def gLt (c : Nat) (F : KI) : Bool := !isNaN F.lo && !isNaN F.hi && !isNaN c && lt F.hi c
/-- `c ≤ f` (`c` = bit pattern of a float `≥` the real bound). -/
def gGe (c : Nat) (F : KI) : Bool := !isNaN F.lo && !isNaN F.hi && !isNaN c && le c F.lo
/-- `c < f`. -/
def gGt (c : Nat) (F : KI) : Bool := !isNaN F.lo && !isNaN F.hi && !isNaN c && lt c F.lo

/-! ### Bisection certificates -/

/-- `split i m l r`: split variable `i` at the float with bits `m`. -/
inductive Cert where
  | leaf
  | split (i : Nat) (m : Nat) (l r : Cert)
  deriving Repr, Inhabited

def checkK (e : IExpr) (g : KI → Bool) : Cert → List KI → Bool
  | .leaf, env => g (evalK env e)
  | .split i m l r, env =>
    !isNaN m && Nat.blt m (2 ^ 64) &&
      checkK e g l (env.set i ⟨(env.getD i zeroK).lo, m⟩) &&
      checkK e g r (env.set i ⟨m, (env.getD i zeroK).hi⟩)

/-- Initial boxes from rational bounds. -/
def boxes : List (Rat × Rat) → List KI
  | [] => []
  | (a, b) :: t => KI.ofRatInterval a b :: boxes t

end Interval64.KF
