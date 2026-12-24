/-
The `realfp_complex` tactic: kernel-checked bounds for expressions over `ℂ`.

* `RealFP.CK.CExpr` / `RealFP.CK.RExpr`: expressions over `ℂ` and real-valued observations of
  them (`re`, `im`, `‖·‖`, `normSq`, `arg`, and arithmetic combinations).
* `CExpr.evalK` / `RExpr.evalK`: kernel-reducible evaluation on a list of `KCBox` boxes, built
  from the `KCBox` operations. Partial operations (`⁻¹`, `/`, negative powers, `log`, `sqrt`,
  `cpow`, `tan`, `tanh`) return the whole plane when the argument box may contain a
  singularity, so evaluation is sound for every value (Mathlib's junk values included).
* `CGoal` / `checkC`: goals (comparisons of real observations with rational bounds, `e ≠ 0`,
  conjunctions) and a bisection checker over certificates `CCert` (split variable `i` along its
  real or imaginary part at a float).
* `checkC_sound`: if `checkC` accepts, the goal holds for every assignment whose variables lie
  in the boxes.

Copyright Roger Schlafly.  Apache-2.0.
-/
import RealFPMathlib.Complex
import RealFPMathlib.IntervalTactic

open Interval64 Interval64.KF
open RealFP.KCBox

namespace RealFP

noncomputable section

/-! ### Splitting a real interval at a float -/

/-- `x ∈ [lo, m] ∨ x ∈ [m, hi]` whenever `x ∈ [lo, hi]` and `m` is not NaN. -/
theorem split_cover {X : Interval64} {x : ℝ} (hx : x ∈ X) {m : Float} (hm : m.isNaN = false) :
    x ∈ (⟨X.lo, m⟩ : Interval64) ∨ x ∈ (⟨m, X.hi⟩ : Interval64) := by
  obtain ⟨⟨hl, hl'⟩, ⟨hh, hh'⟩⟩ := mem_toSet_iff_toE.1 hx
  rcases le_total (x : EReal) m.toE with h | h
  · exact Or.inl (mem_toSet_of_toE (I := ⟨X.lo, m⟩) hl hm hl' h)
  · exact Or.inr (mem_toSet_of_toE (I := ⟨m, X.hi⟩) hm hh h hh')

theorem wf_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a := Nat.lt_or_ge a b

theorem toF_lt_pow {m : Nat} (_h : m < 2 ^ 64) : (toF m).toBits.toNat < 2 ^ 64 :=
  (toF m).toBits.toNat_lt

namespace KCBox

/-- `0` is not in the box of `normSq`: then every point of the box is nonzero. -/
def nonzero (a : KCBox) : Bool := kiIsPos a.normSq

/-- Total reciprocal: `a⁻¹`, or the whole plane if `0` may be in `a`. -/
def invS (a : KCBox) : KCBox := if nonzero a then a⁻¹ else KCBox.whole

/-- Total quotient: `a / b`, or the whole plane if `0` may be in `b`. -/
def divS (a b : KCBox) : KCBox := if nonzero b then a / b else KCBox.whole

/-- Total integer power. -/
def zpowS (a : KCBox) : ℤ → KCBox
  | .ofNat n => a.npow n
  | .negSucc n => (a.npow (n + 1)).invS

/-- Total logarithm. -/
def clogS (a : KCBox) : KCBox := if nonzero a then a.clog else KCBox.whole

/-- Total principal square root. -/
def csqrtS (a : KCBox) : KCBox := if nonzero a then a.csqrt else KCBox.whole

/-- Total principal power. -/
def cpowS (a b : KCBox) : KCBox := if nonzero a then a.cpow b else KCBox.whole

/-- Total tangent. -/
def ctanS (a : KCBox) : KCBox := a.csin.divS a.ccos

/-- Total hyperbolic tangent. -/
def ctanhS (a : KCBox) : KCBox := a.csinh.divS a.ccosh

theorem nonzero_ne {a : KCBox} (ha : a.WF) (h : nonzero a = true) {z : ℂ}
    (hz : z ∈ a.toCBox) : z ≠ 0 :=
  ne_zero_of_K ha hz h

theorem invS_wf {a : KCBox} (ha : a.WF) : a.invS.WF := by
  unfold invS; split
  · exact (inv_toCBox ha).2
  · exact whole_toCBox.2

theorem invS_mem {a : KCBox} (ha : a.WF) {z : ℂ} (hz : z ∈ a.toCBox) : z⁻¹ ∈ a.invS.toCBox := by
  unfold invS; split
  · next h => rw [(inv_toCBox ha).1]; exact CBox.inv_mem hz (nonzero_ne ha h hz)
  · rw [whole_toCBox.1]; exact CBox.mem_whole _

theorem divS_wf {a b : KCBox} (ha : a.WF) (hb : b.WF) : (a.divS b).WF := by
  unfold divS; split
  · exact (div_toCBox ha hb).2
  · exact whole_toCBox.2

theorem divS_mem {a b : KCBox} (ha : a.WF) (hb : b.WF) {z w : ℂ} (hz : z ∈ a.toCBox)
    (hw : w ∈ b.toCBox) : z / w ∈ (a.divS b).toCBox := by
  unfold divS; split
  · next h => rw [(div_toCBox ha hb).1]; exact CBox.div_mem hz hw (nonzero_ne hb h hw)
  · rw [whole_toCBox.1]; exact CBox.mem_whole _

theorem zpowS_wf {a : KCBox} (ha : a.WF) : ∀ k : ℤ, (a.zpowS k).WF
  | .ofNat n => (npow_toCBox ha n).2
  | .negSucc n => invS_wf (npow_toCBox ha (n + 1)).2

theorem zpowS_mem {a : KCBox} (ha : a.WF) {z : ℂ} (hz : z ∈ a.toCBox) :
    ∀ k : ℤ, z ^ k ∈ (a.zpowS k).toCBox
  | .ofNat n => by
    show z ^ (Int.ofNat n) ∈ (a.npow n).toCBox
    rw [show (Int.ofNat n) = (n : ℤ) from rfl, zpow_natCast, (npow_toCBox ha n).1]; exact CBox.npow_mem hz n
  | .negSucc n => by
    show z ^ (Int.negSucc n) ∈ ((a.npow (n + 1)).invS).toCBox
    rw [zpow_negSucc]
    refine invS_mem (npow_toCBox ha (n + 1)).2 ?_
    rw [(npow_toCBox ha (n + 1)).1]
    exact CBox.npow_mem hz (n + 1)

theorem clogS_wf {a : KCBox} (ha : a.WF) : a.clogS.WF := by
  unfold clogS; split
  · exact (clog_toCBox ha).2
  · exact whole_toCBox.2

theorem clogS_mem {a : KCBox} (ha : a.WF) {z : ℂ} (hz : z ∈ a.toCBox) :
    Complex.log z ∈ a.clogS.toCBox := by
  unfold clogS; split
  · next h => rw [(clog_toCBox ha).1]; exact CBox.clog_mem hz (nonzero_ne ha h hz)
  · rw [whole_toCBox.1]; exact CBox.mem_whole _

theorem csqrtS_wf {a : KCBox} (ha : a.WF) : a.csqrtS.WF := by
  unfold csqrtS; split
  · exact (csqrt_toCBox ha).2
  · exact whole_toCBox.2

theorem csqrtS_mem {a : KCBox} (ha : a.WF) {z : ℂ} (hz : z ∈ a.toCBox) :
    z ^ (1 / 2 : ℂ) ∈ a.csqrtS.toCBox := by
  unfold csqrtS; split
  · next h =>
    by_cases hz0 : z = 0
    · exact absurd hz0 (nonzero_ne ha h hz)
    · rw [(csqrt_toCBox ha).1]; exact CBox.csqrt_mem hz hz0
  · rw [whole_toCBox.1]; exact CBox.mem_whole _

theorem cpowS_wf {a b : KCBox} (ha : a.WF) (hb : b.WF) : (a.cpowS b).WF := by
  unfold cpowS; split
  · exact (cpow_toCBox ha hb).2
  · exact whole_toCBox.2

/-- `0 ^ w` is `0` or `1`. -/
theorem zero_cpow_mem_whole (w : ℂ) : (0 : ℂ) ^ w ∈ CBox.whole := CBox.mem_whole _

theorem cpowS_mem {a b : KCBox} (ha : a.WF) (hb : b.WF) {z w : ℂ} (hz : z ∈ a.toCBox)
    (hw : w ∈ b.toCBox) : z ^ w ∈ (a.cpowS b).toCBox := by
  unfold cpowS; split
  · next h =>
    by_cases hz0 : z = 0
    · exact absurd hz0 (nonzero_ne ha h hz)
    · rw [(cpow_toCBox ha hb).1]; exact CBox.cpow_mem hz hw hz0
  · rw [whole_toCBox.1]; exact CBox.mem_whole _

theorem ctanS_wf {a : KCBox} (ha : a.WF) : a.ctanS.WF :=
  divS_wf (csin_toCBox ha).2 (ccos_toCBox ha).2

theorem ctanS_mem {a : KCBox} (ha : a.WF) {z : ℂ} (hz : z ∈ a.toCBox) :
    Complex.tan z ∈ a.ctanS.toCBox := by
  rw [Complex.tan_eq_sin_div_cos]
  have h := divS_mem (csin_toCBox ha).2 (ccos_toCBox ha).2
    (z := Complex.sin z) (w := Complex.cos z)
    (by rw [(csin_toCBox ha).1]; exact CBox.csin_mem hz)
    (by rw [(ccos_toCBox ha).1]; exact CBox.ccos_mem hz)
  exact h

theorem ctanhS_wf {a : KCBox} (ha : a.WF) : a.ctanhS.WF :=
  divS_wf (csinh_toCBox ha).2 (ccosh_toCBox ha).2

theorem ctanhS_mem {a : KCBox} (ha : a.WF) {z : ℂ} (hz : z ∈ a.toCBox) :
    Complex.tanh z ∈ a.ctanhS.toCBox := by
  rw [Complex.tanh_eq_sinh_div_cosh]
  exact divS_mem (csinh_toCBox ha).2 (ccosh_toCBox ha).2
    (by rw [(csinh_toCBox ha).1]; exact CBox.csinh_mem hz)
    (by rw [(ccosh_toCBox ha).1]; exact CBox.ccosh_mem hz)

end KCBox

namespace CK

/-! ### Expressions -/

/-- Expressions over `ℂ`. `var i` is the `i`-th complex variable. -/
inductive CExpr where
  | var (i : Nat)
  | rat (q : ℚ)
  | I
  | pi
  | add (a b : CExpr)
  | sub (a b : CExpr)
  | mul (a b : CExpr)
  | div (a b : CExpr)
  | neg (a : CExpr)
  | inv (a : CExpr)
  | conj (a : CExpr)
  | npow (a : CExpr) (n : Nat)
  | zpow (a : CExpr) (k : ℤ)
  | exp (a : CExpr)
  | sin (a : CExpr)
  | cos (a : CExpr)
  | tan (a : CExpr)
  | sinh (a : CExpr)
  | cosh (a : CExpr)
  | tanh (a : CExpr)
  | log (a : CExpr)
  | sqrt (a : CExpr)
  | cpow (a b : CExpr)
  deriving Repr, Inhabited, BEq

/-- Real-valued expressions built from complex expressions. -/
inductive RExpr where
  | const (q : ℚ)
  | re (a : CExpr)
  | im (a : CExpr)
  | abs (a : CExpr)
  | normSq (a : CExpr)
  | arg (a : CExpr)
  | add (a b : RExpr)
  | sub (a b : RExpr)
  | mul (a b : RExpr)
  | neg (a : RExpr)
  | ofC (a : CExpr)
  deriving Repr, Inhabited, BEq

/-- Value of a complex expression (`xs` = values of the variables). -/
def CExpr.denote (xs : List ℂ) : CExpr → ℂ
  | .var i => xs.getD i 0
  | .rat q => (q : ℂ)
  | .I => Complex.I
  | .pi => (Real.pi : ℂ)
  | .add a b => a.denote xs + b.denote xs
  | .sub a b => a.denote xs - b.denote xs
  | .mul a b => a.denote xs * b.denote xs
  | .div a b => a.denote xs / b.denote xs
  | .neg a => -a.denote xs
  | .inv a => (a.denote xs)⁻¹
  | .conj a => (starRingEnd ℂ) (a.denote xs)
  | .npow a n => a.denote xs ^ n
  | .zpow a k => a.denote xs ^ k
  | .exp a => Complex.exp (a.denote xs)
  | .sin a => Complex.sin (a.denote xs)
  | .cos a => Complex.cos (a.denote xs)
  | .tan a => Complex.tan (a.denote xs)
  | .sinh a => Complex.sinh (a.denote xs)
  | .cosh a => Complex.cosh (a.denote xs)
  | .tanh a => Complex.tanh (a.denote xs)
  | .log a => Complex.log (a.denote xs)
  | .sqrt a => a.denote xs ^ (1 / 2 : ℂ)
  | .cpow a b => a.denote xs ^ b.denote xs

/-- Value of a real observation. `ofC a` is `(a).re`, used when a real coercion appears. -/
def RExpr.denote (xs : List ℂ) : RExpr → ℝ
  | .const q => (q : ℝ)
  | .re a => (a.denote xs).re
  | .im a => (a.denote xs).im
  | .abs a => ‖a.denote xs‖
  | .normSq a => Complex.normSq (a.denote xs)
  | .arg a => Complex.arg (a.denote xs)
  | .add a b => a.denote xs + b.denote xs
  | .sub a b => a.denote xs - b.denote xs
  | .mul a b => a.denote xs * b.denote xs
  | .neg a => -a.denote xs
  | .ofC a => (a.denote xs).re

/-- Kernel evaluation of a complex expression on boxes. -/
def CExpr.evalK (env : List KCBox) : CExpr → KCBox
  | .var i => env.getD i KCBox.whole
  | .rat q => KCBox.ofRat q
  | .I => KCBox.I
  | .pi => KCBox.pi
  | .add a b => a.evalK env + b.evalK env
  | .sub a b => a.evalK env - b.evalK env
  | .mul a b => a.evalK env * b.evalK env
  | .div a b => (a.evalK env).divS (b.evalK env)
  | .neg a => -(a.evalK env)
  | .inv a => (a.evalK env).invS
  | .conj a => (a.evalK env).conj
  | .npow a n => (a.evalK env).npow n
  | .zpow a k => (a.evalK env).zpowS k
  | .exp a => (a.evalK env).cexp
  | .sin a => (a.evalK env).csin
  | .cos a => (a.evalK env).ccos
  | .tan a => (a.evalK env).ctanS
  | .sinh a => (a.evalK env).csinh
  | .cosh a => (a.evalK env).ccosh
  | .tanh a => (a.evalK env).ctanhS
  | .log a => (a.evalK env).clogS
  | .sqrt a => (a.evalK env).csqrtS
  | .cpow a b => (a.evalK env).cpowS (b.evalK env)

/-- Kernel evaluation of a real observation. -/
def RExpr.evalK (env : List KCBox) : RExpr → KI
  | .const q => KI.ofRat q
  | .re a => (a.evalK env).re
  | .im a => (a.evalK env).im
  | .abs a => (a.evalK env).abs
  | .normSq a => (a.evalK env).normSq
  | .arg a => (a.evalK env).carg
  | .add a b => KI.add (a.evalK env) (b.evalK env)
  | .sub a b => KI.sub (a.evalK env) (b.evalK env)
  | .mul a b => KI.mul (a.evalK env) (b.evalK env)
  | .neg a => KI.neg (a.evalK env)
  | .ofC a => (a.evalK env).re

/-! ### Environments -/

/-- Every box of the environment is well formed. -/
def EnvWF (env : List KCBox) : Prop := ∀ b ∈ env, b.WF

/-- The values `xs` lie in the boxes `env` (extra variables are unconstrained). -/
def EnvMem (env : List KCBox) (xs : List ℂ) : Prop :=
  ∀ i, i < env.length → xs.getD i 0 ∈ (env.getD i KCBox.whole).toCBox

theorem whole_wf : KCBox.whole.WF := whole_toCBox.2

theorem envWF_getD {env : List KCBox} (h : EnvWF env) (i : Nat) : (env.getD i KCBox.whole).WF := by
  induction env generalizing i with
  | nil => exact whole_wf
  | cons b t ih =>
    cases i with
    | zero => exact h b (by simp)
    | succ j => exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) j

theorem envMem_getD {env : List KCBox} {xs : List ℂ} (h : EnvMem env xs) (i : Nat) :
    xs.getD i 0 ∈ (env.getD i KCBox.whole).toCBox := by
  by_cases hi : i < env.length
  · exact h i hi
  · have : env.getD i KCBox.whole = KCBox.whole := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this, whole_toCBox.1]
    exact CBox.mem_whole _

theorem envWF_set {env : List KCBox} (h : EnvWF env) (i : Nat) {b : KCBox} (hb : b.WF) :
    EnvWF (env.set i b) := by
  intro c hc
  rcases List.mem_or_eq_of_mem_set hc with h1 | h1
  · exact h c h1
  · exact h1 ▸ hb

/-! ### Soundness of evaluation -/

theorem evalK_sound (e : CExpr) : ∀ (env : List KCBox) (xs : List ℂ), EnvWF env → EnvMem env xs →
    e.denote xs ∈ (e.evalK env).toCBox ∧ (e.evalK env).WF := by
  induction e with
  | var i => intro env xs hwf hmem; exact ⟨envMem_getD hmem i, envWF_getD hwf i⟩
  | rat q => intro env xs _ _; exact ⟨by simpa [CExpr.denote, CExpr.evalK, (ofRat_toCBox q).1] using CBox.mem_ofRat q, (ofRat_toCBox q).2⟩
  | I => intro env xs _ _; exact ⟨by simpa [CExpr.denote, CExpr.evalK, I_toCBox.1] using CBox.I_mem, I_toCBox.2⟩
  | pi =>
    intro env xs _ _
    refine ⟨?_, pi_toCBox.2⟩
    simp only [CExpr.denote, CExpr.evalK, pi_toCBox.1]
    exact CBox.mem_ofReal Iv.pi_mem
  | add a b iha ihb =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := iha env xs hwf hmem
    obtain ⟨hb, hwb⟩ := ihb env xs hwf hmem
    refine ⟨?_, (add_toCBox hwa hwb).2⟩
    simp only [CExpr.denote, CExpr.evalK, (add_toCBox hwa hwb).1]
    exact CBox.add_mem ha hb
  | sub a b iha ihb =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := iha env xs hwf hmem
    obtain ⟨hb, hwb⟩ := ihb env xs hwf hmem
    refine ⟨?_, (sub_toCBox hwa hwb).2⟩
    simp only [CExpr.denote, CExpr.evalK, (sub_toCBox hwa hwb).1]
    exact CBox.sub_mem ha hb
  | mul a b iha ihb =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := iha env xs hwf hmem
    obtain ⟨hb, hwb⟩ := ihb env xs hwf hmem
    refine ⟨?_, (mul_toCBox hwa hwb).2⟩
    simp only [CExpr.denote, CExpr.evalK, (mul_toCBox hwa hwb).1]
    exact CBox.mul_mem ha hb
  | div a b iha ihb =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := iha env xs hwf hmem
    obtain ⟨hb, hwb⟩ := ihb env xs hwf hmem
    exact ⟨divS_mem hwa hwb ha hb, divS_wf hwa hwb⟩
  | neg a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    refine ⟨?_, (neg_toCBox hwa).2⟩
    simp only [CExpr.denote, CExpr.evalK, (neg_toCBox hwa).1]
    exact CBox.neg_mem ha
  | inv a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    exact ⟨invS_mem hwa ha, invS_wf hwa⟩
  | conj a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    refine ⟨?_, (conj_toCBox hwa).2⟩
    simp only [CExpr.denote, CExpr.evalK, (conj_toCBox hwa).1]
    exact CBox.conj_mem ha
  | npow a n ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    refine ⟨?_, (npow_toCBox hwa n).2⟩
    simp only [CExpr.denote, CExpr.evalK, (npow_toCBox hwa n).1]
    exact CBox.npow_mem ha n
  | zpow a k ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    exact ⟨zpowS_mem hwa ha k, zpowS_wf hwa k⟩
  | exp a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    refine ⟨?_, (cexp_toCBox hwa).2⟩
    simp only [CExpr.denote, CExpr.evalK, (cexp_toCBox hwa).1]
    exact CBox.cexp_mem ha
  | sin a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    refine ⟨?_, (csin_toCBox hwa).2⟩
    simp only [CExpr.denote, CExpr.evalK, (csin_toCBox hwa).1]
    exact CBox.csin_mem ha
  | cos a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    refine ⟨?_, (ccos_toCBox hwa).2⟩
    simp only [CExpr.denote, CExpr.evalK, (ccos_toCBox hwa).1]
    exact CBox.ccos_mem ha
  | tan a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    exact ⟨ctanS_mem hwa ha, ctanS_wf hwa⟩
  | sinh a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    refine ⟨?_, (csinh_toCBox hwa).2⟩
    simp only [CExpr.denote, CExpr.evalK, (csinh_toCBox hwa).1]
    exact CBox.csinh_mem ha
  | cosh a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    refine ⟨?_, (ccosh_toCBox hwa).2⟩
    simp only [CExpr.denote, CExpr.evalK, (ccosh_toCBox hwa).1]
    exact CBox.ccosh_mem ha
  | tanh a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    exact ⟨ctanhS_mem hwa ha, ctanhS_wf hwa⟩
  | log a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    exact ⟨clogS_mem hwa ha, clogS_wf hwa⟩
  | sqrt a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    exact ⟨csqrtS_mem hwa ha, csqrtS_wf hwa⟩
  | cpow a b iha ihb =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := iha env xs hwf hmem
    obtain ⟨hb, hwb⟩ := ihb env xs hwf hmem
    exact ⟨cpowS_mem hwa hwb ha hb, cpowS_wf hwa hwb⟩

theorem revalK_sound (e : RExpr) : ∀ (env : List KCBox) (xs : List ℂ), EnvWF env → EnvMem env xs →
    e.denote xs ∈ toI (e.evalK env) ∧ Interval64.KF.WF (e.evalK env) := by
  induction e with
  | const q => intro env xs _ _; exact ⟨by simpa [RExpr.denote, RExpr.evalK, (ofRat_toI q).1] using ratCoe_mem q, (ofRat_toI q).2⟩
  | re a =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := evalK_sound a env xs hwf hmem
    exact ⟨ha.1, hwa.1⟩
  | im a =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := evalK_sound a env xs hwf hmem
    exact ⟨ha.2, hwa.2⟩
  | abs a =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := evalK_sound a env xs hwf hmem
    obtain ⟨heq, hw⟩ := abs_toI hwa
    exact ⟨heq ▸ CBox.abs_mem ha, hw⟩
  | normSq a =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := evalK_sound a env xs hwf hmem
    obtain ⟨heq, hw⟩ := normSq_toI hwa
    exact ⟨heq ▸ CBox.normSq_mem ha, hw⟩
  | arg a =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := evalK_sound a env xs hwf hmem
    obtain ⟨heq, hw⟩ := carg_toI hwa
    exact ⟨heq ▸ CBox.carg_mem ha, hw⟩
  | add a b iha ihb =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := iha env xs hwf hmem
    obtain ⟨hb, hwb⟩ := ihb env xs hwf hmem
    refine ⟨?_, add_wf hwa hwb⟩
    simp only [RExpr.denote, RExpr.evalK, add_toI hwa hwb]
    exact Iv.add_mem ha hb
  | sub a b iha ihb =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := iha env xs hwf hmem
    obtain ⟨hb, hwb⟩ := ihb env xs hwf hmem
    refine ⟨?_, sub_wf hwa hwb⟩
    simp only [RExpr.denote, RExpr.evalK, sub_toI hwa hwb]
    exact Iv.sub_mem ha hb
  | mul a b iha ihb =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := iha env xs hwf hmem
    obtain ⟨hb, hwb⟩ := ihb env xs hwf hmem
    refine ⟨?_, mul_wf hwa hwb⟩
    simp only [RExpr.denote, RExpr.evalK, mul_toI hwa hwb]
    exact Iv.mem_mul ha hb
  | neg a ih =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := ih env xs hwf hmem
    refine ⟨?_, neg_wf hwa⟩
    simp only [RExpr.denote, RExpr.evalK, neg_toI hwa]
    exact mem_neg ha
  | ofC a =>
    intro env xs hwf hmem
    obtain ⟨ha, hwa⟩ := evalK_sound a env xs hwf hmem
    exact ⟨ha.1, hwa.1⟩

/-! ### Goals and the bisection checker -/

/-- Goals the checker can verify. -/
inductive CGoal where
  | le (a : RExpr) (c : ℚ)
  | lt (a : RExpr) (c : ℚ)
  | ge (a : RExpr) (c : ℚ)
  | gt (a : RExpr) (c : ℚ)
  | neZero (a : CExpr)
  | and (g h : CGoal)
  deriving Repr, Inhabited, BEq

/-- Meaning of a goal. -/
def CGoal.holds (xs : List ℂ) : CGoal → Prop
  | .le a c => a.denote xs ≤ (c : ℝ)
  | .lt a c => a.denote xs < (c : ℝ)
  | .ge a c => (c : ℝ) ≤ a.denote xs
  | .gt a c => (c : ℝ) < a.denote xs
  | .neZero a => a.denote xs ≠ 0
  | .and g h => g.holds xs ∧ h.holds xs

/-- Check a goal on one list of boxes. -/
def CGoal.checkLeaf (env : List KCBox) : CGoal → Bool
  | .le a c => gLe (KI.ofRat c).lo (a.evalK env)
  | .lt a c => gLt (KI.ofRat c).lo (a.evalK env)
  | .ge a c => gGe (KI.ofRat c).hi (a.evalK env)
  | .gt a c => gGt (KI.ofRat c).hi (a.evalK env)
  | .neZero a => kiIsPos (a.evalK env).normSq
  | .and g h => g.checkLeaf env && h.checkLeaf env

theorem checkLeaf_sound (g : CGoal) : ∀ (env : List KCBox) (xs : List ℂ), EnvWF env →
    EnvMem env xs → g.checkLeaf env = true → g.holds xs := by
  induction g with
  | le a c =>
    intro env xs hwf hmem h
    obtain ⟨ha, hwa⟩ := revalK_sound a env xs hwf hmem
    exact gLe_sound c _ hwa h _ ha
  | lt a c =>
    intro env xs hwf hmem h
    obtain ⟨ha, hwa⟩ := revalK_sound a env xs hwf hmem
    exact gLt_sound c _ hwa h _ ha
  | ge a c =>
    intro env xs hwf hmem h
    obtain ⟨ha, hwa⟩ := revalK_sound a env xs hwf hmem
    exact gGe_sound c _ hwa h _ ha
  | gt a c =>
    intro env xs hwf hmem h
    obtain ⟨ha, hwa⟩ := revalK_sound a env xs hwf hmem
    exact gGt_sound c _ hwa h _ ha
  | neZero a =>
    intro env xs hwf hmem h
    obtain ⟨ha, hwa⟩ := evalK_sound a env xs hwf hmem
    exact nonzero_ne hwa h ha
  | and g h ihg ihh =>
    intro env xs hwf hmem hc
    simp only [CGoal.checkLeaf, Bool.and_eq_true] at hc
    exact ⟨ihg env xs hwf hmem hc.1, ihh env xs hwf hmem hc.2⟩

/-- Bisection certificate: `splitRe i m` / `splitIm i m` split variable `i` along its real /
imaginary part at the float with bit pattern `m`. -/
inductive CCert where
  | leaf
  | splitRe (i : Nat) (m : Nat) (l r : CCert)
  | splitIm (i : Nat) (m : Nat) (l r : CCert)
  deriving Repr, Inhabited, BEq

/-- Left half of variable `i`, real part, at `m`. -/
def splitReL (env : List KCBox) (i m : Nat) : List KCBox :=
  env.set i ⟨⟨(env.getD i KCBox.whole).re.lo, m⟩, (env.getD i KCBox.whole).im⟩

/-- Right half of variable `i`, real part, at `m`. -/
def splitReR (env : List KCBox) (i m : Nat) : List KCBox :=
  env.set i ⟨⟨m, (env.getD i KCBox.whole).re.hi⟩, (env.getD i KCBox.whole).im⟩

/-- Left half of variable `i`, imaginary part, at `m`. -/
def splitImL (env : List KCBox) (i m : Nat) : List KCBox :=
  env.set i ⟨(env.getD i KCBox.whole).re, ⟨(env.getD i KCBox.whole).im.lo, m⟩⟩

/-- Right half of variable `i`, imaginary part, at `m`. -/
def splitImR (env : List KCBox) (i m : Nat) : List KCBox :=
  env.set i ⟨(env.getD i KCBox.whole).re, ⟨m, (env.getD i KCBox.whole).im.hi⟩⟩

/-- The bisection checker. -/
def checkC (g : CGoal) : CCert → List KCBox → Bool
  | .leaf, env => g.checkLeaf env
  | .splitRe i m l r, env =>
    !isNaN m && Nat.blt m (2 ^ 64) && checkC g l (splitReL env i m) && checkC g r (splitReR env i m)
  | .splitIm i m l r, env =>
    !isNaN m && Nat.blt m (2 ^ 64) && checkC g l (splitImL env i m) && checkC g r (splitImR env i m)

theorem isNaN_toF_false {m : Nat} (hm : m < 2 ^ 64) (h : isNaN m = false) :
    (toF m).isNaN = false := by
  rw [isNaN_toF hm]; exact h

theorem wf_splitL {b : KCBox} (hb : b.WF) {m : Nat} (hm : m < 2 ^ 64) :
    KCBox.WF ⟨⟨b.re.lo, m⟩, b.im⟩ := ⟨⟨hb.1.1, hm⟩, hb.2⟩

theorem wf_splitR {b : KCBox} (hb : b.WF) {m : Nat} (hm : m < 2 ^ 64) :
    KCBox.WF ⟨⟨m, b.re.hi⟩, b.im⟩ := ⟨⟨hm, hb.1.2⟩, hb.2⟩

theorem wf_splitImL {b : KCBox} (hb : b.WF) {m : Nat} (hm : m < 2 ^ 64) :
    KCBox.WF ⟨b.re, ⟨b.im.lo, m⟩⟩ := ⟨hb.1, ⟨hb.2.1, hm⟩⟩

theorem wf_splitImR {b : KCBox} (hb : b.WF) {m : Nat} (hm : m < 2 ^ 64) :
    KCBox.WF ⟨b.re, ⟨m, b.im.hi⟩⟩ := ⟨hb.1, ⟨hm, hb.2.2⟩⟩

/-- If `z` is in box `i`, it is in one of the two halves obtained by splitting the real part. -/
theorem splitRe_cover {env : List KCBox} {xs : List ℂ} (hmem : EnvMem env xs) (i : Nat) {m : Nat}
    (hm : m < 2 ^ 64) (hn : isNaN m = false) :
    EnvMem (splitReL env i m) xs ∨ EnvMem (splitReR env i m) xs := by
  have hz := envMem_getD hmem i
  set b := env.getD i KCBox.whole with hb
  have hre : (xs.getD i 0).re ∈ toI b.re := hz.1
  have hcov := split_cover hre (isNaN_toF_false hm hn)
  have key : ∀ (b' : KCBox), (xs.getD i 0 ∈ b'.toCBox) →
      ∀ j, j < (env.set i b').length → xs.getD j 0 ∈ ((env.set i b').getD j KCBox.whole).toCBox →
      True := fun _ _ _ _ _ => trivial
  rcases hcov with h | h
  · left
    intro j hj
    unfold splitReL
    by_cases hji : j = i
    · subst hji
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa [splitReL, splitReR, splitImL, splitImR] using hj)]
      exact ⟨h, hz.2⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]
      have hlen : j < env.length := by simpa [splitReL, splitReR, splitImL, splitImR] using hj
      exact hmem j hlen
  · right
    intro j hj
    unfold splitReR
    by_cases hji : j = i
    · subst hji
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa [splitReL, splitReR, splitImL, splitImR] using hj)]
      exact ⟨h, hz.2⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]
      have hlen : j < env.length := by simpa [splitReL, splitReR, splitImL, splitImR] using hj
      exact hmem j hlen

theorem splitIm_cover {env : List KCBox} {xs : List ℂ} (hmem : EnvMem env xs) (i : Nat) {m : Nat}
    (hm : m < 2 ^ 64) (hn : isNaN m = false) :
    EnvMem (splitImL env i m) xs ∨ EnvMem (splitImR env i m) xs := by
  have hz := envMem_getD hmem i
  set b := env.getD i KCBox.whole with hb
  have him : (xs.getD i 0).im ∈ toI b.im := hz.2
  have hcov := split_cover him (isNaN_toF_false hm hn)
  rcases hcov with h | h
  · left
    intro j hj
    unfold splitImL
    by_cases hji : j = i
    · subst hji
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa [splitReL, splitReR, splitImL, splitImR] using hj)]
      exact ⟨hz.1, h⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]
      exact hmem j (by simpa [splitReL, splitReR, splitImL, splitImR] using hj)
  · right
    intro j hj
    unfold splitImR
    by_cases hji : j = i
    · subst hji
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa [splitReL, splitReR, splitImL, splitImR] using hj)]
      exact ⟨hz.1, h⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]
      exact hmem j (by simpa [splitReL, splitReR, splitImL, splitImR] using hj)

/-- **Soundness.** If `checkC g cert env = true`, then `g` holds for every assignment whose
variables lie in `env`. -/
theorem checkC_sound (g : CGoal) : ∀ (cert : CCert) (env : List KCBox) (xs : List ℂ),
    EnvWF env → EnvMem env xs → checkC g cert env = true → g.holds xs := by
  intro cert
  induction cert with
  | leaf =>
    intro env xs hwf hmem h
    exact checkLeaf_sound g env xs hwf hmem h
  | splitRe i m l r ihl ihr =>
    intro env xs hwf hmem h
    simp only [checkC, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hn, hm⟩, hl⟩, hr⟩ := h
    have hm' : m < 2 ^ 64 := of_decide_eq_true hm
    have hb := envWF_getD hwf i
    rcases splitRe_cover hmem i hm' hn with hc | hc
    · exact ihl _ xs (envWF_set hwf i (wf_splitL hb hm')) hc hl
    · exact ihr _ xs (envWF_set hwf i (wf_splitR hb hm')) hc hr
  | splitIm i m l r ihl ihr =>
    intro env xs hwf hmem h
    simp only [checkC, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hn, hm⟩, hl⟩, hr⟩ := h
    have hm' : m < 2 ^ 64 := of_decide_eq_true hm
    have hb := envWF_getD hwf i
    rcases splitIm_cover hmem i hm' hn with hc | hc
    · exact ihl _ xs (envWF_set hwf i (wf_splitImL hb hm')) hc hl
    · exact ihr _ xs (envWF_set hwf i (wf_splitImR hb hm')) hc hr

/-- Initial boxes from rational rectangles `(rlo, rhi, ilo, ihi)`. -/
def boxesC : List (ℚ × ℚ × ℚ × ℚ) → List KCBox
  | [] => []
  | (a, b, c, d) :: t => KCBox.ofRatRect a b c d :: boxesC t

theorem boxesC_wf (bs : List (ℚ × ℚ × ℚ × ℚ)) : EnvWF (boxesC bs) := by
  induction bs with
  | nil => intro b hb; simp [boxesC] at hb
  | cons x t ih =>
    obtain ⟨a, b, c, d⟩ := x
    intro e he
    simp only [boxesC, List.mem_cons] at he
    rcases he with rfl | he
    · exact (ofRatRect_toCBox a b c d).2
    · exact ih e he

/-! ### Boxes with possibly infinite rational endpoints (initial boxes of the tactic) -/

open Interval64Proofs.Value in
/-- Lower endpoint bits: `none` = `-∞`. -/
def loBits : Option ℚ → Nat
  | none => KI.negInfBits
  | some q => (KI.ofRat q).lo

open Interval64Proofs.Value in
/-- Upper endpoint bits: `none` = `+∞`. -/
def hiBits : Option ℚ → Nat
  | none => infBits
  | some q => (KI.ofRat q).hi

/-- Box with optional rational endpoints (`none` = unbounded). -/
def optBox (lo hi : Option ℚ) : KI := ⟨loBits lo, hiBits hi⟩

/-- Complex box with optional rational endpoints. -/
def optCBox (rlo rhi ilo ihi : Option ℚ) : KCBox := ⟨optBox rlo rhi, optBox ilo ihi⟩

theorem loBits_lt (o : Option ℚ) : loBits o < 2 ^ 64 := by
  cases o with
  | none => decide
  | some q => exact (ofRat_toI q).2.1

theorem hiBits_lt (o : Option ℚ) : hiBits o < 2 ^ 64 := by
  cases o with
  | none => decide
  | some q => exact (ofRat_toI q).2.2

theorem optBox_wf (lo hi : Option ℚ) : Interval64.KF.WF (optBox lo hi) :=
  ⟨loBits_lt lo, hiBits_lt hi⟩

theorem optCBox_wf (a b c d : Option ℚ) : (optCBox a b c d).WF :=
  ⟨optBox_wf a b, optBox_wf c d⟩

open Interval64Proofs.Value in
theorem loBits_mem : ∀ (o : Option ℚ) (x : ℝ), (∀ q, o = some q → (q : ℝ) ≤ x) →
    loR (bitsToEVal (toF (loBits o)).toBits) x
  | none, x, _ => by
    show loR (bitsToEVal (toF KI.negInfBits).toBits) x
    rw [toF_negInf, show bitsToEVal (-Float.inf).toBits = some .negInf by decide +kernel]
    trivial
  | some q, x, h => by
    rw [show toF (loBits (some q)) = Float.ofBits (Spec.ofRatDown q) from toF_toNat _]
    exact Transc.loR_ofBits (Transc.ofRatDown_loR (h q rfl))

open Interval64Proofs.Value in
theorem hiBits_mem : ∀ (o : Option ℚ) (x : ℝ), (∀ q, o = some q → x ≤ (q : ℝ)) →
    hiR (bitsToEVal (toF (hiBits o)).toBits) x
  | none, x, _ => by
    show hiR (bitsToEVal (toF infBits).toBits) x
    rw [toF_inf, show bitsToEVal (Float.inf).toBits = some .posInf by decide +kernel]
    trivial
  | some q, x, h => by
    rw [show toF (hiBits (some q)) = Float.ofBits (Spec.ofRatUp q) from toF_toNat _]
    exact Transc.hiR_ofBits (Transc.ofRatUp_hiR (h q rfl))

/-- Membership in an optionally bounded box. -/
theorem mem_optBox {lo hi : Option ℚ} {x : ℝ} (h1 : ∀ q, lo = some q → (q : ℝ) ≤ x)
    (h2 : ∀ q, hi = some q → x ≤ (q : ℝ)) : x ∈ toI (optBox lo hi) := by
  show x ∈ (⟨toF (loBits lo), toF (hiBits hi)⟩ : Interval64).toSet
  exact ⟨loBits_mem lo x h1, hiBits_mem hi x h2⟩

/-- Membership in an optionally bounded complex box. -/
theorem mem_optCBox {a b c d : Option ℚ} {z : ℂ}
    (h1 : ∀ q, a = some q → (q : ℝ) ≤ z.re) (h2 : ∀ q, b = some q → z.re ≤ (q : ℝ))
    (h3 : ∀ q, c = some q → (q : ℝ) ≤ z.im) (h4 : ∀ q, d = some q → z.im ≤ (q : ℝ)) :
    z ∈ (optCBox a b c d).toCBox :=
  ⟨mem_optBox h1 h2, mem_optBox h3 h4⟩

/-- Initial boxes from optional rational rectangles. -/
def boxesO : List (Option ℚ × Option ℚ × Option ℚ × Option ℚ) → List KCBox
  | [] => []
  | (a, b, c, d) :: t => optCBox a b c d :: boxesO t

theorem boxesO_wf (bs : List (Option ℚ × Option ℚ × Option ℚ × Option ℚ)) : EnvWF (boxesO bs) := by
  induction bs with
  | nil => intro b hb; simp [boxesO] at hb
  | cons x t ih =>
    obtain ⟨a, b, c, d⟩ := x
    intro e he
    simp only [boxesO, List.mem_cons] at he
    rcases he with rfl | he
    · exact optCBox_wf a b c d
    · exact ih e he

/-- `EnvMem` from a pointwise condition on the indices. -/
theorem envMem_of_forall {env : List KCBox} {xs : List ℂ}
    (h : ∀ i, i < env.length → xs.getD i 0 ∈ (env.getD i KCBox.whole).toCBox) : EnvMem env xs := h

theorem holds_of_checkC {g : CGoal} {cert : CCert} {bs : List (Option ℚ × Option ℚ × Option ℚ × Option ℚ)}
    {xs : List ℂ} (hmem : EnvMem (boxesO bs) xs) (h : checkC g cert (boxesO bs) = true) :
    g.holds xs :=
  checkC_sound g cert _ xs (boxesO_wf bs) hmem h

/-! ### Building `EnvMem` from per-variable memberships (used by the tactic) -/

theorem envMem_nil (xs : List ℂ) : EnvMem [] xs := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem envMem_cons {b : KCBox} {env : List KCBox} {z : ℂ} {xs : List ℂ} (hz : z ∈ b.toCBox)
    (h : EnvMem env xs) : EnvMem (b :: env) (z :: xs) := by
  intro i hi
  cases i with
  | zero => exact hz
  | succ j => exact h j (Nat.lt_of_succ_lt_succ hi)


/-- `holds_of_checkC` for an arbitrary well-formed list of boxes (e.g. boxes taken from
hypotheses `z ∈ b`). -/
theorem holds_of_checkC_env {g : CGoal} {cert : CCert} {env : List KCBox} {xs : List ℂ}
    (hwf : EnvWF env) (hmem : EnvMem env xs) (h : checkC g cert env = true) : g.holds xs :=
  checkC_sound g cert env xs hwf hmem h

/-- A point `z` of a box `b` is in the kernel box `k` whenever `k.toCBox = b`. -/
theorem mem_toCBox_of_eq {k : KCBox} {b : CBox} (h : k.toCBox = b) {z : ℂ} (hz : z ∈ b) :
    z ∈ k.toCBox := h ▸ hz

theorem envWF_nil' : EnvWF [] := fun _b hb => nomatch hb

theorem envWF_cons' {b : KCBox} {env : List KCBox} (hb : b.WF) (h : EnvWF env) : EnvWF (b :: env) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact hb
  · exact h c hc

/-- `b.WF` from its two components. -/
theorem wf_of_parts {b : KCBox} (h1 : b.re.lo < 2 ^ 64) (h2 : b.re.hi < 2 ^ 64) (h3 : b.im.lo < 2 ^ 64)
    (h4 : b.im.hi < 2 ^ 64) : b.WF := ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

end CK


end

end RealFP
open Lean Meta Elab Tactic

namespace RealFP.CK.Tactic

open RealFP.CK

/-- Reification state: the complex values of the variables, and the keys identifying them
(a complex local variable `z`, or a real local variable `x`, standing for `(x : ℂ)`). -/
structure RState where
  xs : Array Expr := #[]
  keys : Array Expr := #[]

abbrev RM := StateRefT RState MetaM

/-- Index of a variable key, registering it if new. -/
def varIdx (key x : Expr) : RM Nat := do
  let s ← get
  for i in [0:s.keys.size] do
    if ← isDefEq s.keys[i]! key then return i
  set ({ xs := s.xs.push x, keys := s.keys.push key } : RState)
  return s.keys.size

/-- Is `e` a complex local variable, or `(x : ℂ)` for a real local variable `x`? -/
def varOf? (e : Expr) : RM (Option Nat) := do
  if e.isFVar then
    if (← whnf (← inferType e)).isConstOf ``Complex then
      return some (← varIdx e e)
    return none
  if e.isAppOfArity ``Complex.ofReal 1 then
    let x := e.appArg!
    if x.isFVar && (← whnf (← inferType x)).isConstOf ``Real then
      return some (← varIdx x e)
  return none

/-- Rational value of a closed complex constant that is real and rational. -/
def ratOfC? (e : Expr) : MetaM (Option ℚ) := do
  let e' ← withTransparency .all (whnf e)
  unless e'.getAppNumArgs == 2 && e'.isAppOf ``Complex.mk do return none
  let re ← instantiateMVars (Expr.getArg! e' 0)
  let im ← instantiateMVars (Expr.getArg! e' 1)
  let some q ← RealFP.IntervalTactic.ratOf? re | return none
  let some qi ← RealFP.IntervalTactic.ratOf? im | return none
  if qi == 0 then return some q else return none

/-- Integer value of a closed integer expression. -/
def intOf? (e : Expr) : MetaM (Option ℤ) := do
  if e.hasFVar || e.hasMVar then return none
  try
    let r ← Mathlib.Meta.NormNum.derive (u := Level.zero) (α := mkConst ``Int) e
    match r.toRat with
    | some q => if q.den == 1 then return some q.num else return none
    | none => return none
  catch _ => return none

/-- The real number `q` as an expression. -/
def mkRatReal (q : ℚ) : MetaM Expr := do
  let n := mkIntLit q.num
  if q.den == 1 then return n
  mkAppM ``HDiv.hDiv #[n, mkNatLit q.den]

mutual

/-- Reify a complex expression. -/
partial def reifyC (e0 : Expr) : RM CExpr := do
  let e ← instantiateMVars e0
  if let some i ← varOf? e then return .var i
  let ty ← whnf (← inferType e)
  unless ty.isConstOf ``Complex do
    throwError "realfp_complex: expected a complex expression, got{indentExpr e}"
  if e.isAppOfArity ``Complex.ofReal 1 then
    return ← reifyReal (e.appArg!)
  if e.isConstOf ``Complex.I then return .I
  let piC ← mkAppM ``Complex.ofReal #[mkConst ``Real.pi]
  if !e.hasFVar && (← isDefEq e piC) then return .pi
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← reifyC a) (← reifyC b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← reifyC a) (← reifyC b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← reifyC a) (← reifyC b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return .div (← reifyC a) (← reifyC b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← reifyC a)
  | (``Inv.inv, #[_, _, a]) => return .inv (← reifyC a)
  | (``star, #[_, _, a]) => return .conj (← reifyC a)
  | (``starRingEnd, #[_, _, a]) => return .conj (← reifyC a)
  | (``DFunLike.coe, _) =>
    -- `starRingEnd ℂ` is a bundled ring homomorphism, so `starRingEnd ℂ z` is `⇑(starRingEnd ℂ) z`
    if e.getUsedConstants.contains ``starRingEnd then return .conj (← reifyC e.appArg!)
  | (``Complex.exp, #[a]) => return .exp (← reifyC a)
  | (``Complex.sin, #[a]) => return .sin (← reifyC a)
  | (``Complex.cos, #[a]) => return .cos (← reifyC a)
  | (``Complex.tan, #[a]) => return .tan (← reifyC a)
  | (``Complex.sinh, #[a]) => return .sinh (← reifyC a)
  | (``Complex.cosh, #[a]) => return .cosh (← reifyC a)
  | (``Complex.tanh, #[a]) => return .tanh (← reifyC a)
  | (``Complex.log, #[a]) => return .log (← reifyC a)
  | (``HPow.hPow, #[_, β, _, _, a, n]) =>
    let β ← whnf β
    if β.isConstOf ``Nat then
      let some k ← RealFP.IntervalTactic.natOf? n |
        throwError "realfp_complex: exponent {n} is not a natural numeral"
      return .npow (← reifyC a) k
    if β.isConstOf ``Int then
      let some k ← intOf? n |
        throwError "realfp_complex: exponent {n} is not an integer numeral"
      return .zpow (← reifyC a) k
    if β.isConstOf ``Complex then
      let b ← reifyC n
      if b == .rat (1 / 2) then return .sqrt (← reifyC a)
      return .cpow (← reifyC a) b
    throwError "realfp_complex: unsupported exponent type{indentExpr β}"
  | _ => pure ()
  -- closed rational complex constant
  if !e.hasFVar then
    if let some q ← ratOfC? e then return .rat q
  throwError "realfp_complex: cannot reify the complex expression{indentExpr e}"

/-- Reify a real expression, as a complex expression (its coercion to `ℂ`). -/
partial def reifyReal (x0 : Expr) : RM CExpr := do
  let x ← instantiateMVars x0
  if x.isFVar && (← whnf (← inferType x)).isConstOf ``Real then
    return .var (← varIdx x (← mkAppM ``Complex.ofReal #[x]))
  if let some q ← RealFP.IntervalTactic.ratOf? x then return .rat q
  if x.isConstOf ``Real.pi then return .pi
  match x.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← reifyReal a) (← reifyReal b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← reifyReal a) (← reifyReal b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← reifyReal a) (← reifyReal b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return .div (← reifyReal a) (← reifyReal b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← reifyReal a)
  | (``Inv.inv, #[_, _, a]) => return .inv (← reifyReal a)
  | (``HPow.hPow, #[_, β, _, _, a, n]) =>
    let β ← whnf β
    if β.isConstOf ``Nat then
      let some k ← RealFP.IntervalTactic.natOf? n |
        throwError "realfp_complex: exponent {n} is not a natural numeral"
      return .npow (← reifyReal a) k
    if β.isConstOf ``Int then
      let some k ← intOf? n |
        throwError "realfp_complex: exponent {n} is not an integer numeral"
      return .zpow (← reifyReal a) k
    throwError "realfp_complex: unsupported real exponent type{indentExpr β}"
  | (``Real.exp, #[a]) => return .exp (← reifyReal a)
  | (``Real.sin, #[a]) => return .sin (← reifyReal a)
  | (``Real.cos, #[a]) => return .cos (← reifyReal a)
  | (``Real.tan, #[a]) => return .tan (← reifyReal a)
  | (``Real.sinh, #[a]) => return .sinh (← reifyReal a)
  | (``Real.cosh, #[a]) => return .cosh (← reifyReal a)
  | (``Real.tanh, #[a]) => return .tanh (← reifyReal a)
  | (``Real.log, #[a]) => return .log (← reifyReal a)
  | (``Real.sqrt, #[a]) => return .sqrt (← reifyReal a)
  | _ => throwError "realfp_complex: cannot reify the real expression{indentExpr x} (coerced to ℂ)"

end



/-! #### Bridge lemmas -/

theorem le_of_sub_nonpos {a b : ℝ} (h : a - b ≤ ((0 : ℚ) : ℝ)) : a ≤ b := by
  push_cast at h; linarith

theorem lt_of_sub_lt_zero {a b : ℝ} (h : a - b < ((0 : ℚ) : ℝ)) : a < b := by
  push_cast at h; linarith

/-- `e₁ - e₂ ≠ 0` gives `e₁ ≠ e₂`. -/
theorem ne_of_sub_ne_zero {a b : ℂ} (h : a - b ≠ 0) : a ≠ b :=
  sub_ne_zero.mp h

/-- Membership in a rational rectangle from the four bounds. -/
theorem mem_ofRatRect_of_bounds {z : ℂ} {a b c d : ℚ}
    (h : ((a : ℝ) ≤ z.re ∧ z.re ≤ (b : ℝ)) ∧ ((c : ℝ) ≤ z.im ∧ z.im ≤ (d : ℝ))) :
    z ∈ CBox.ofRatRect a b c d := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  exact CBox.mem_ofRatRect h1 h2 h3 h4

/-! #### Goal reification -/

/-- Is `e` a complex projection `z.re` / `Complex.re z` (resp. `im`)? -/
def projOf? (e : Expr) : Option (Expr × Bool) :=
  if e.isProj then
    if e.projIdx! == 0 then some (e.projExpr!, false)
    else if e.projIdx! == 1 then some (e.projExpr!, true) else none
  else if e.isAppOfArity ``Complex.re 1 then some (e.appArg!, false)
  else if e.isAppOfArity ``Complex.im 1 then some (e.appArg!, true)
  else none

/-- Reify a real-valued expression built from complex expressions. -/
partial def reifyObs (e0 : Expr) : RM RExpr := do
  let e ← instantiateMVars e0
  if let some q ← RealFP.IntervalTactic.ratOf? e then return .const q
  if let some (z, im) := projOf? e then
    if (← whnf (← inferType z)).isConstOf ``Complex then
      let c ← reifyC z
      return if im then .im c else .re c
  match e.getAppFnArgs with
  | (``Norm.norm, #[_, _, a]) =>
    if (← whnf (← inferType a)).isConstOf ``Complex then return .abs (← reifyC a)
  | (``Complex.normSq, #[a]) => return .normSq (← reifyC a)
  | (``DFunLike.coe, _) =>
    -- `Complex.normSq` is a bundled monoid homomorphism, so `Complex.normSq z` is `⇑Complex.normSq z`
    if e.getUsedConstants.contains ``Complex.normSq &&
        (← whnf (← inferType e.appArg!)).isConstOf ``Complex then
      return .normSq (← reifyC e.appArg!)
  | (``Complex.arg, #[a]) => return .arg (← reifyC a)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← reifyObs a) (← reifyObs b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← reifyObs a) (← reifyObs b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← reifyObs a) (← reifyObs b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← reifyObs a)
  | _ => pure ()
  -- a real expression coerced from complex functions of real arguments
  let c ← reifyReal e
  return .ofC c

/-- A reified goal, with the bridge lemma turning `g.holds xs` into the original goal
(applied to `h : g.holds xs`). -/
structure GReif where
  g : CGoal
  bridge : Expr → MetaM Expr

/-- Reify a goal proposition. -/
partial def reifyGoal (t0 : Expr) : RM GReif := do
  let t ← instantiateMVars t0
  let t ← whnfR t
  if t.isAppOfArity ``And 2 then
    let a ← reifyGoal t.appFn!.appArg!
    let b ← reifyGoal t.appArg!
    return { g := .and a.g b.g, bridge := fun h => do
      let h1 ← a.bridge (← mkAppM ``And.left #[h])
      let h2 ← b.bridge (← mkAppM ``And.right #[h])
      mkAppM ``And.intro #[h1, h2] }
  -- e₁ ≠ e₂ (in particular e ≠ 0), via e₁ - e₂ ≠ 0
  if t.isAppOfArity ``Ne 3 then
   if (← whnf (← inferType t.appFn!.appArg!)).isConstOf ``Complex then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let z0 ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Complex), some (mkRawNatLit 0), none]
    if ← isDefEq b z0 then
      return { g := .neZero (← reifyC a), bridge := fun h => pure h }
    if ← isDefEq a z0 then
      return { g := .neZero (← reifyC b), bridge := fun h => mkAppM ``Ne.symm #[h] }
    let d ← reifyC (← mkAppM ``HSub.hSub #[a, b])
    return { g := .neZero d, bridge := fun h => mkAppM ``ne_of_sub_ne_zero #[h] }
  if t.isAppOfArity ``Not 1 then
    let u := t.appArg!
    if u.isAppOfArity ``Eq 3 && (← whnf (← inferType u.appFn!.appArg!)).isConstOf ``Complex then
      let a := u.appFn!.appArg!
      let b := u.appArg!
      let z0 ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Complex), some (mkRawNatLit 0), none]
      if (← isDefEq b z0) || (← isDefEq a z0) then
        let e := if ← isDefEq b z0 then a else b
        return { g := .neZero (← reifyC e), bridge := fun h => pure h }
      let d ← reifyC (← mkAppM ``HSub.hSub #[a, b])
      return { g := .neZero d, bridge := fun h => mkAppM ``ne_of_sub_ne_zero #[h] }
  -- membership in a rational rectangle `CBox.ofRatRect`
  if t.isAppOfArity ``Membership.mem 5 then
    let b := t.appFn!.appArg!
    let z := t.appArg!
    if b.isAppOfArity ``CBox.ofRatRect 4 then
      let args := b.getAppArgs
      let mut qs : Array ℚ := #[]
      for a in args do
        let some q ← RealFP.IntervalTactic.ratOf? (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, a]) |
          throwError "realfp_complex: box endpoints must be rational numerals"
        qs := qs.push q
      let e ← reifyC z
      let g : CGoal := .and (.and (.ge (.re e) qs[0]!) (.le (.re e) qs[1]!))
        (.and (.ge (.im e) qs[2]!) (.le (.im e) qs[3]!))
      return { g, bridge := fun h => mkAppM ``mem_ofRatRect_of_bounds #[h] }
    throwError "realfp_complex: unsupported membership goal{indentExpr t}"
  -- comparisons
  let cmp? : Option (Name × Expr × Expr) :=
    if t.isAppOfArity ``LE.le 4 then some (``LE.le, t.appFn!.appArg!, t.appArg!)
    else if t.isAppOfArity ``LT.lt 4 then some (``LT.lt, t.appFn!.appArg!, t.appArg!)
    else if t.isAppOfArity ``GE.ge 4 then some (``LE.le, t.appArg!, t.appFn!.appArg!)
    else if t.isAppOfArity ``GT.gt 4 then some (``LT.lt, t.appArg!, t.appFn!.appArg!)
    else none
  let some (rel, a, b) := cmp? |
    throwError "realfp_complex: unsupported goal{indentExpr t}\n(expected a comparison of real observations `.re`, `.im`, `‖·‖`, `Complex.normSq`, `Complex.arg`, `e₁ ≠ e₂`, a conjunction, or `e ∈ CBox.ofRatRect …`)"
  unless (← whnf (← inferType a)).isConstOf ``Real do
    throwError "realfp_complex: unsupported comparison{indentExpr t}"
  let strict := rel == ``LT.lt
  let qa ← RealFP.IntervalTactic.ratOf? a
  let qb ← RealFP.IntervalTactic.ratOf? b
  match qa, qb with
  | _, some q =>
    -- a ≤ q  /  a < q
    let ra ← reifyObs a
    return { g := if strict then .lt ra q else .le ra q, bridge := fun h => pure h }
  | some q, none =>
    -- q ≤ b  /  q < b
    let rb ← reifyObs b
    return { g := if strict then .gt rb q else .ge rb q, bridge := fun h => pure h }
  | none, none =>
    -- a ≤ b  ⇔  a - b ≤ 0
    let ra ← reifyObs a
    let rb ← reifyObs b
    let lem := if strict then ``lt_of_sub_lt_zero else ``le_of_sub_nonpos
    return { g := if strict then .lt (.sub ra rb) 0 else .le (.sub ra rb) 0,
             bridge := fun h => mkAppM lem #[h] }


/-! #### Hypothesis extraction -/

/-- A rational endpoint bound on one part of one variable, with its proof. -/
structure Bound where
  /-- The variable key. -/
  v : Expr
  /-- `true` for the imaginary part. -/
  im : Bool
  /-- `true` for a lower bound. -/
  lower : Bool
  q : ℚ
  pf : Expr

/-- A hypothesis `z ∈ b` for a complex box `b`. -/
structure BoxHyp where
  v : Expr
  b : Expr
  pf : Expr

/-- Variable key of a complex expression: for `(x : ℂ)` with `x` real, `x`; otherwise `z`. -/
def keyOf (z : Expr) : Expr :=
  if z.isAppOfArity ``Complex.ofReal 1 then z.appArg! else z

/-- Recognize `z.re`, `Complex.re z`, `z.im`, `Complex.im z`, or a real local variable `x`
(read as `(x : ℂ).re`). Returns the complex expression and whether it is the imaginary part. -/
def partOf? (e0 : Expr) : MetaM (Option (Expr × Bool)) := do
  let e ← instantiateMVars e0
  if let some (z, im) := projOf? e then
    if (← whnf (← inferType z)).isConstOf ``Complex then return some (z, im)
  if e.isFVar && (← whnf (← inferType e)).isConstOf ``Real then
    return some (← mkAppM ``Complex.ofReal #[e], false)
  return none

/-- Bounds and box hypotheses extracted from one hypothesis `h`. -/
def extractHyp (h : Expr) : MetaM (Array Bound × Array BoxHyp) := do
  let t ← instantiateMVars (← inferType h)
  let mut out : Array Bound := #[]
  let mut boxes : Array BoxHyp := #[]
  -- comparisons, normalized to `a ≤ b` or `a < b`
  let cmp? : Option (Bool × Expr × Expr) :=
    if t.isAppOfArity ``LE.le 4 then some (false, t.appFn!.appArg!, t.appArg!)
    else if t.isAppOfArity ``LT.lt 4 then some (true, t.appFn!.appArg!, t.appArg!)
    else if t.isAppOfArity ``GE.ge 4 then some (false, t.appArg!, t.appFn!.appArg!)
    else if t.isAppOfArity ``GT.gt 4 then some (true, t.appArg!, t.appFn!.appArg!)
    else none
  if let some (strict, a, b) := cmp? then
    if (← whnf (← inferType b)).isConstOf ``Real then
      let pf ← if strict then mkAppM ``le_of_lt #[h] else pure h
      if let some q ← RealFP.IntervalTactic.ratOf? a then
        if let some (z, im) ← partOf? b then
          out := out.push { v := keyOf z, im, lower := true, q, pf }
      if let some q ← RealFP.IntervalTactic.ratOf? b then
        if let some (z, im) ← partOf? a then
          out := out.push { v := keyOf z, im, lower := false, q, pf }
    return (out, boxes)
  if t.isAppOfArity ``Membership.mem 5 then
    let s := t.appFn!.appArg!
    let x := t.appArg!
    if (← whnf (← inferType s)).isConstOf ``CBox then
      if (← whnf (← inferType x)).isConstOf ``Complex then
        boxes := boxes.push { v := keyOf x, b := s, pf := h }
      return (out, boxes)
    -- (set, mp lemma, lower endpoint closed, upper endpoint closed)
    let kinds := [(``Set.Icc, ``Set.mem_Icc, true, true), (``Set.Ioo, ``Set.mem_Ioo, false, false),
      (``Set.Ico, ``Set.mem_Ico, true, false), (``Set.Ioc, ``Set.mem_Ioc, false, true)]
    for (k, mp, lc, uc) in kinds do
      if s.isAppOfArity k 4 then
        if let some (z, im) ← partOf? x then
          let a := s.appFn!.appArg!
          let b := s.appArg!
          if let some qa ← RealFP.IntervalTactic.ratOf? a then
            if let some qb ← RealFP.IntervalTactic.ratOf? b then
              let lem0 ← mkConstWithFreshMVarLevels mp
              let lem1 := mkApp lem0 (mkConst ``Real)
              let (margs, _, _) ← forallMetaTelescope (← inferType lem1)
              let lemApp := mkAppN lem1 margs
              -- lemApp : lhs ↔ rhs; unify lhs with the hypothesis type
              let ity ← whnf (← inferType lemApp)
              unless ← isDefEq ity.appFn!.appArg! (← inferType h) do
                throwError "realfp_complex: cannot apply {mp} to hypothesis"
              let lemApp ← instantiateMVars lemApp
              let hh := mkApp4 (mkConst ``Iff.mp []) ity.appFn!.appArg! ity.appArg! lemApp h
              let h1 ← mkAppM ``And.left #[hh]
              let h2 ← mkAppM ``And.right #[hh]
              let p1 ← if lc then pure h1 else mkAppM ``le_of_lt #[h1]
              let p2 ← if uc then pure h2 else mkAppM ``le_of_lt #[h2]
              out := out.push { v := keyOf z, im, lower := true, q := qa, pf := p1 }
              out := out.push { v := keyOf z, im, lower := false, q := qb, pf := p2 }
  return (out, boxes)

/-! #### Initial boxes -/

/-- Optional rational endpoints of one variable: `(rlo, rhi, ilo, ihi)`. -/
structure VBox where
  rlo : Option ℚ := none
  rhi : Option ℚ := none
  ilo : Option ℚ := none
  ihi : Option ℚ := none
  /-- A box hypothesis `z ∈ b` whose box is used directly, if any. -/
  direct : Option Expr := none


/-! #### Certificate search (untrusted; the kernel re-checks the result) -/

/-- Float value of a bit pattern. -/
def toFl (n : Nat) : Float := Float.ofBits (UInt64.ofNat n)

/-- Midpoint bits of a real interval, if it can be split strictly inside. -/
def midBits? (X : KI) : Option Nat :=
  let lo := toFl X.lo
  let hi := toFl X.hi
  let mid := if (lo + hi).isInf then lo / 2 + hi / 2 else (lo + hi) / 2
  let mid := if mid == 0 then 0 else mid
  if lo < mid && mid < hi && !mid.isNaN then some mid.toBits.toNat else none

/-- Relative width of an interval (for choosing what to split). -/
def relWidth (X : KI) : Float :=
  let lo := toFl X.lo
  let hi := toFl X.hi
  let w := hi - lo
  if w.isNaN then 0 else if w.isInf then 1e300 else w

/-- Widest splittable component: `(i, imaginary?, midpoint bits)`. -/
def pickSplitC (env : List KCBox) : Option (Nat × Bool × Nat) := Id.run do
  let mut best : Option (Nat × Bool × Nat) := none
  let mut bestW : Float := -1
  for i in [0:env.length] do
    let b := env.getD i KCBox.whole
    for im in [false, true] do
      let X := if im then b.im else b.re
      if let some m := midBits? X then
        let w := relWidth X
        if w > bestW then
          bestW := w
          best := some (i, im, m)
  return best

/-- Search a bisection certificate of depth at most `depth`. -/
partial def searchC (g : CGoal) : Nat → List KCBox → Option CCert
  | depth, env =>
    if g.checkLeaf env then some .leaf
    else if depth == 0 then none
    else
      match pickSplitC env with
      | none => none
      | some (i, im, m) =>
        let (l, r) := if im then (splitImL env i m, splitImR env i m) else (splitReL env i m, splitReR env i m)
        match searchC g (depth - 1) l, searchC g (depth - 1) r with
        | some cl, some cr => some (if im then .splitIm i m cl cr else .splitRe i m cl cr)
        | _, _ => none

/-- Evaluate a closed expression of a given type with the compiled code. -/
unsafe def evalGoalImpl (e : Expr) : MetaM CGoal := evalExpr CGoal (mkConst ``CGoal) e

unsafe def evalEnvImpl (e : Expr) : MetaM (List KCBox) :=
  evalExpr (List KCBox) (mkApp (mkConst ``List [Level.zero]) (mkConst ``KCBox)) e

/-- Evaluate a closed `CGoal`. -/
@[implemented_by evalGoalImpl]
def evalGoal (e : Expr) : MetaM CGoal := throwError "evalGoal"

/-- Evaluate a closed list of boxes. -/
@[implemented_by evalEnvImpl]
def evalEnv (e : Expr) : MetaM (List KCBox) := throwError "evalEnv"



/-! #### Syntax to expressions -/

/-- A rational as a `ℚ` expression: `(n : ℚ)` or `(n : ℚ) / d`. -/
def ratToExpr (q : ℚ) : MetaM Expr := do
  let n ← mkAppOptM ``Int.cast #[some (mkConst ``Rat), none, toExpr q.num]
  if q.den == 1 then return n
  mkAppM ``HDiv.hDiv #[n, ← mkAppOptM ``Nat.cast #[some (mkConst ``Rat), none, mkNatLit q.den]]

def optRatToExpr : Option ℚ → MetaM Expr
  | none => pure (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Rat))
  | some q => return mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Rat) (← ratToExpr q)

partial def cexprToExpr : CExpr → MetaM Expr
  | .var i => return mkApp (mkConst ``CExpr.var) (toExpr i)
  | .rat q => return mkApp (mkConst ``CExpr.rat) (← ratToExpr q)
  | .I => return mkConst ``CExpr.I
  | .pi => return mkConst ``CExpr.pi
  | .add a b => return mkApp2 (mkConst ``CExpr.add) (← cexprToExpr a) (← cexprToExpr b)
  | .sub a b => return mkApp2 (mkConst ``CExpr.sub) (← cexprToExpr a) (← cexprToExpr b)
  | .mul a b => return mkApp2 (mkConst ``CExpr.mul) (← cexprToExpr a) (← cexprToExpr b)
  | .div a b => return mkApp2 (mkConst ``CExpr.div) (← cexprToExpr a) (← cexprToExpr b)
  | .cpow a b => return mkApp2 (mkConst ``CExpr.cpow) (← cexprToExpr a) (← cexprToExpr b)
  | .neg a => return mkApp (mkConst ``CExpr.neg) (← cexprToExpr a)
  | .inv a => return mkApp (mkConst ``CExpr.inv) (← cexprToExpr a)
  | .conj a => return mkApp (mkConst ``CExpr.conj) (← cexprToExpr a)
  | .exp a => return mkApp (mkConst ``CExpr.exp) (← cexprToExpr a)
  | .sin a => return mkApp (mkConst ``CExpr.sin) (← cexprToExpr a)
  | .cos a => return mkApp (mkConst ``CExpr.cos) (← cexprToExpr a)
  | .tan a => return mkApp (mkConst ``CExpr.tan) (← cexprToExpr a)
  | .sinh a => return mkApp (mkConst ``CExpr.sinh) (← cexprToExpr a)
  | .cosh a => return mkApp (mkConst ``CExpr.cosh) (← cexprToExpr a)
  | .tanh a => return mkApp (mkConst ``CExpr.tanh) (← cexprToExpr a)
  | .log a => return mkApp (mkConst ``CExpr.log) (← cexprToExpr a)
  | .sqrt a => return mkApp (mkConst ``CExpr.sqrt) (← cexprToExpr a)
  | .npow a n => return mkApp2 (mkConst ``CExpr.npow) (← cexprToExpr a) (toExpr n)
  | .zpow a k => return mkApp2 (mkConst ``CExpr.zpow) (← cexprToExpr a) (toExpr k)

partial def rexprToExpr : RExpr → MetaM Expr
  | .const q => return mkApp (mkConst ``RExpr.const) (← ratToExpr q)
  | .re a => return mkApp (mkConst ``RExpr.re) (← cexprToExpr a)
  | .im a => return mkApp (mkConst ``RExpr.im) (← cexprToExpr a)
  | .abs a => return mkApp (mkConst ``RExpr.abs) (← cexprToExpr a)
  | .normSq a => return mkApp (mkConst ``RExpr.normSq) (← cexprToExpr a)
  | .arg a => return mkApp (mkConst ``RExpr.arg) (← cexprToExpr a)
  | .ofC a => return mkApp (mkConst ``RExpr.ofC) (← cexprToExpr a)
  | .add a b => return mkApp2 (mkConst ``RExpr.add) (← rexprToExpr a) (← rexprToExpr b)
  | .sub a b => return mkApp2 (mkConst ``RExpr.sub) (← rexprToExpr a) (← rexprToExpr b)
  | .mul a b => return mkApp2 (mkConst ``RExpr.mul) (← rexprToExpr a) (← rexprToExpr b)
  | .neg a => return mkApp (mkConst ``RExpr.neg) (← rexprToExpr a)

partial def cgoalToExpr : CGoal → MetaM Expr
  | .le a c => return mkApp2 (mkConst ``CGoal.le) (← rexprToExpr a) (← ratToExpr c)
  | .lt a c => return mkApp2 (mkConst ``CGoal.lt) (← rexprToExpr a) (← ratToExpr c)
  | .ge a c => return mkApp2 (mkConst ``CGoal.ge) (← rexprToExpr a) (← ratToExpr c)
  | .gt a c => return mkApp2 (mkConst ``CGoal.gt) (← rexprToExpr a) (← ratToExpr c)
  | .neZero a => return mkApp (mkConst ``CGoal.neZero) (← cexprToExpr a)
  | .and g h => return mkApp2 (mkConst ``CGoal.and) (← cgoalToExpr g) (← cgoalToExpr h)

partial def ccertToExpr : CCert → Expr
  | .leaf => mkConst ``CCert.leaf
  | .splitRe i m l r => mkApp4 (mkConst ``CCert.splitRe) (toExpr i) (toExpr m) (ccertToExpr l) (ccertToExpr r)
  | .splitIm i m l r => mkApp4 (mkConst ``CCert.splitIm) (toExpr i) (toExpr m) (ccertToExpr l) (ccertToExpr r)

/-- List expression. -/
def listToExpr (ty : Expr) (es : List Expr) : Expr :=
  es.foldr (fun e acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty e acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-! #### The tactic -/

/-- Options of `realfp_complex`. -/
structure CCfg where
  /-- Maximum bisection depth. -/
  depth : Nat := 12
  /-- Trust mode: `inherit`, `kernel` or `native`. -/
  trust : Name := `inherit

/-- Prove `z ∈ (optCBox rlo rhi ilo ihi).toCBox` from endpoint bound proofs.
`bds` = (lower re, upper re, lower im, upper im). -/
def proveOptMem (z : Expr) (os : Array (Option ℚ)) (bds : Array (Option Bound)) : TermElabM Expr := do
  let args ← os.mapM fun o => (optRatToExpr o : MetaM Expr)
  let k ← mkAppM ``optCBox args
  let goal ← mkAppM ``Membership.mem #[← mkAppM ``KCBox.toCBox #[k], z]
  let mv ← mkFreshExprMVar goal
  let gs ← Tactic.run mv.mvarId! do
    evalTactic (← `(tactic| apply mem_optCBox))
    let gs ← getGoals
    let mut _rest : Array MVarId := #[]
    for (g, i) in gs.toArray.zipIdx do
      setGoals [g]
      evalTactic (← `(tactic| intro q hq))
      match bds[i]! with
      | none => evalTactic (← `(tactic| cases hq))
      | some bd =>
        evalTactic (← `(tactic| cases hq))
        for g2 in ← getGoals do
          if ← g2.isAssigned then continue
          if ← isDefEq (← g2.getType) (← inferType bd.pf) then
            g2.assign bd.pf
          else
            setGoals [g2]
            try
              evalTactic (← `(tactic| have hb := $(← Term.exprToSyntax bd.pf); exact_mod_cast hb))
            catch _ =>
              try evalTactic (← `(tactic| have hb := $(← Term.exprToSyntax bd.pf); linarith))
              catch _ => pure ()
    setGoals []
  let open_ ← (gs : List MVarId).toArray.filterM fun g => return !(← g.isAssigned)
  unless (open_ : Array MVarId).isEmpty do
    throwError "realfp_complex: could not prove membership of{indentExpr z} in its box"
  instantiateMVars mv


/-- Close a goal `n < 2 ^ 64` with the kernel. -/
def proveNatLt (g : Expr) : TermElabM Expr := do
  let mv ← mkFreshExprMVar g
  let _ ← Tactic.run mv.mvarId! do RealFP.closeCheck
  instantiateMVars mv

/-- Prove `b.WF` for a closed box. -/
def proveBoxWF (b : Expr) : TermElabM Expr := do
  let pw ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
  let lt (x : Expr) := mkAppM ``LT.lt #[x, pw]
  let re ← mkAppM ``KCBox.re #[b]
  let im ← mkAppM ``KCBox.im #[b]
  let p1 ← proveNatLt (← lt (← mkAppM ``KI.lo #[re]))
  let p2 ← proveNatLt (← lt (← mkAppM ``KI.hi #[re]))
  let p3 ← proveNatLt (← lt (← mkAppM ``KI.lo #[im]))
  let p4 ← proveNatLt (← lt (← mkAppM ``KI.hi #[im]))
  mkAppM ``wf_of_parts #[p1, p2, p3, p4]

/-- Prove `EnvWF env` for a closed list of boxes. -/
def proveEnvWF (boxes : Array Expr) : TermElabM Expr := do
  let mut pf ← mkAppM ``envWF_nil' #[]
  for b in boxes.reverse do
    pf ← mkAppM ``envWF_cons' #[← proveBoxWF b, pf]
  return pf

/-- A `KCBox` whose `toCBox` is the given `CBox`, when the box is a rational rectangle
`CBox.ofRatRect`. Other boxes are handled by evaluating their endpoints. -/
def kernelBoxOf? (b : Expr) : MetaM (Option Expr) := do
  let b ← whnfR (← instantiateMVars b)
  if b.isAppOfArity ``CBox.ofRatRect 4 then
    return some (← mkAppM ``KCBox.ofRatRect b.getAppArgs)
  return none


/-- Best bound among candidates: tightest (largest lower / smallest upper). -/
def bestBound (bs : Array Bound) : Option Bound := Id.run do
  let mut best : Option Bound := none
  for b in bs do
    match best with
    | none => best := some b
    | some c =>
      if (b.lower && b.q > c.q) || (!b.lower && b.q < c.q) then best := some b
  return best

/-- The main procedure of `realfp_complex`. -/
def realfpComplexCore (cfg : CCfg) : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  withMainContext do
  -- introduce binders and hypotheses
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  -- hypotheses
  let mut bounds : Array Bound := #[]
  let mut boxHyps : Array BoxHyp := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let (bs, bh) ← extractHyp d.toExpr
    bounds := bounds ++ bs
    boxHyps := boxHyps ++ bh
  -- reify the goal
  let ((gr, st)) ← (reifyGoal target).run {}
  let xs := st.xs
  let keys := st.keys
  -- initial boxes
  let mut boxExprs : Array Expr := #[]
  let mut memPfs : Array Expr := #[]
  for (key, x) in keys.zip xs do
    let bh? := boxHyps.find? (fun b => b.v == key)
    let mut used := false
    if let some bh := bh? then
      if let some k ← kernelBoxOf? bh.b then
        let eq ← mkEq (← mkAppM ``KCBox.toCBox #[k]) bh.b
        let eqPf ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``KCBox.toCBox #[k])) eq
        boxExprs := boxExprs.push k
        memPfs := memPfs.push (← mkAppM ``mem_toCBox_of_eq #[eqPf, bh.pf])
        used := true
    unless used do
      let mut os : Array (Option ℚ) := #[]
      let mut bds : Array (Option Bound) := #[]
      let isReal := (← whnf (← inferType key)).isConstOf ``Real
      for (im, lower) in [(false, true), (false, false), (true, true), (true, false)] do
        if isReal && im then
          os := os.push (some 0)
          let him ← mkAppM ``Complex.ofReal_im #[key]
          let pf ← if lower then mkAppM ``ge_of_eq #[him] else mkAppM ``le_of_eq #[him]
          bds := bds.push (some { v := key, im := true, lower, q := 0, pf })
        else
          let cands := bounds.filter fun b => b.v == key && b.im == im && b.lower == lower
          let bb := bestBound cands
          os := os.push (bb.map (·.q))
          bds := bds.push bb
      let args ← os.mapM fun o => (optRatToExpr o : MetaM Expr)
      boxExprs := boxExprs.push (← mkAppM ``optCBox args)
      memPfs := memPfs.push (← proveOptMem x os bds)
  -- EnvMem
  let mut hmem ← mkAppM ``envMem_nil #[listToExpr (mkConst ``Complex) xs.toList]
  for i in (List.range xs.size).reverse do
    hmem ← mkAppM ``envMem_cons #[memPfs[i]!, hmem]
  let envE := listToExpr (mkConst ``KCBox) boxExprs.toList
  let gE ← cgoalToExpr gr.g
  -- search
  let env ← evalEnv envE
  let cert ← match searchC gr.g cfg.depth env with
    | some c => pure c
    | none => throwError "realfp_complex: could not verify the goal by interval evaluation with bisection depth {cfg.depth}; try a larger (depth := _) or check the hypotheses"
  let certE := ccertToExpr cert
  let chk ← mkEq (← mkAppM ``checkC #[gE, certE, envE]) (mkConst ``Bool.true)
  let chkMv ← mkFreshExprMVar chk
  let _ ← Tactic.run chkMv.mvarId! do RealFP.closeCheck
  let chkPf ← instantiateMVars chkMv
  let wf ← proveEnvWF boxExprs
  let holds ← mkAppM ``holds_of_checkC_env #[wf, hmem, chkPf]
  let pf ← gr.bridge holds
  let pf ← instantiateMVars pf
  let tgt ← g.getType
  unless ← isDefEq (← inferType pf) tgt do
    -- unfold the denotation
    let mv ← mkFreshExprMVar tgt
    let _ ← Tactic.run mv.mvarId! do
      evalTactic (← `(tactic| apply Eq.mp _ $(← Term.exprToSyntax pf)))
      evalTactic (← `(tactic| (
        simp only [CGoal.holds, CExpr.denote, RExpr.denote, List.getD_cons_zero, List.getD_cons_succ] <;>
        first | rfl | (push_cast; norm_num) | (congr 1; push_cast; ring1) | simp)))
    g.assign (← instantiateMVars mv)
    replaceMainGoal []
    return
  g.assign pf
  replaceMainGoal []

syntax (name := realfpComplexTac) "realfp_complex" (ppSpace intervalOpt)* : tactic

@[tactic realfpComplexTac] def evalRealfpComplex : Tactic := fun stx => do
  let mut cfg : CCfg := {}
  for o in stx[1].getArgs do
    let k := o[1].getId
    let v := o[3]
    if k == `depth || k == `splits then cfg := { cfg with depth := v.isNatLit?.getD cfg.depth }
    else if k == `trust then cfg := { cfg with trust := v.getId }
    else if k == `native then
      cfg := { cfg with trust := if v.getId == `true then `native else `kernel }
    else throwErrorAt o "realfp_complex: unknown option {k} (expected depth, splits, trust, native)"
  RealFP.withTrust cfg.trust (realfpComplexCore cfg)

end RealFP.CK.Tactic
