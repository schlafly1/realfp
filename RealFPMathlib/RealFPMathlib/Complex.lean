/-
Sound complex interval arithmetic (`CBox`) and kernel-reducible bit-pattern mirror (`KCBox`)
over Mathlib's `ℂ`.

* `CBox`: rectangular complex box `{ re : Interval64, im : Interval64 }` with membership
  `z ∈ b ↔ z.re ∈ b.re ∧ z.im ∈ b.im`.
* Arithmetic: `add`, `sub`, `mul`, `sq` (tighter than `mul b b`), `inv`, `div`, `npow`, `zpow`,
  `conj`, `neg`, `normSq`, `abs`, `hull`, `intersect`.
* Elementary complex functions: `cexp`, `csin`, `ccos`, `ctan`, `csinh`, `ccosh`, `ctanh`,
  `carg` (slit-plane `atan2` across right/upper/lower half-planes, `[-π, π]` on the branch cut),
  `clog`, `csqrt` (principal `cpow z (1/2)`), `cpow`.
* `KCBox`: kernel-reducible `{ re : KI, im : KI }` mirror with `toCBox` reflection theorems
  and `decide +kernel` extraction lemmas (zero `native_decide`, standard axioms only).

Copyright Roger Schlafly.  Apache-2.0.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import RealFPMathlib.Pow
import RealFPMathlib.Ops
import RealFPMathlib.IntervalSound
import RealFPMathlib.Predicates

open Interval64 Interval64.Spec Interval64.KF

namespace RealFP

/-! ### Helper formulas for real and imaginary parts of complex trig / hyperbolic functions -/

private theorem complex_sin_re (z : ℂ) : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I]
  simp [Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im]

private theorem complex_sin_im (z : ℂ) : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I]
  simp [Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im]

private theorem complex_cos_re (z : ℂ) : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I]
  simp [Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im]

private theorem complex_cos_im (z : ℂ) : (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I]
  simp [Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im]

private theorem complex_sinh_re (z : ℂ) : (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp [Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im]

private theorem complex_sinh_im (z : ℂ) : (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp [Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im]

private theorem complex_cosh_re (z : ℂ) : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp [Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im]

private theorem complex_cosh_im (z : ℂ) : (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp [Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im]

/-! ### Complex interval box `CBox` -/

/-- A rectangular complex interval box `[re.lo, re.hi] + i [im.lo, im.hi]`. -/
structure CBox where
  re : Interval64
  im : Interval64

instance : Membership ℂ CBox := ⟨fun b z => z.re ∈ b.re ∧ z.im ∈ b.im⟩

@[simp] theorem mem_cbox_iff {b : CBox} {z : ℂ} : z ∈ b ↔ z.re ∈ b.re ∧ z.im ∈ b.im := Iff.rfl

namespace CBox

/-- Construct a box from real and imaginary intervals. -/
def ofReIm (re im : Interval64) : CBox := ⟨re, im⟩

/-- Embed a real interval on the real axis. -/
def ofReal (x : Interval64) : CBox := ⟨x, 0⟩

/-- Point box enclosing a rational number `(q : ℂ)`. -/
def ofRat (q : ℚ) : CBox := ⟨(q : Interval64), 0⟩

/-- Rectangular box `[rlo, rhi] + i [ilo, ihi]` from rational bounds. -/
def ofRatRect (rlo rhi ilo ihi : ℚ) : CBox :=
  ⟨ofRatInterval rlo rhi, ofRatInterval ilo ihi⟩

/-- Point box enclosing `0 : ℂ`. -/
def zero : CBox := ⟨0, 0⟩

/-- Point box enclosing `1 : ℂ`. -/
def one : CBox := ⟨1, 0⟩

/-- Point box enclosing `Complex.I`. -/
def I : CBox := ⟨0, 1⟩

/-- The whole complex plane `[-∞, ∞] + i [-∞, ∞]`. -/
def whole : CBox := ⟨Interval64.whole, Interval64.whole⟩

instance : Zero CBox := ⟨CBox.zero⟩
instance : One CBox := ⟨CBox.one⟩

/-- Complex conjugation `a.re - i a.im`. -/
def conj (a : CBox) : CBox := ⟨a.re, -a.im⟩

/-- Negation `-a`. -/
protected def neg (a : CBox) : CBox := ⟨-a.re, -a.im⟩
instance : Neg CBox := ⟨CBox.neg⟩

/-- Enclosure of `Complex.normSq z = z.re^2 + z.im^2`. -/
def normSq (a : CBox) : Interval64 := square a.re + square a.im

/-- Enclosure of `‖z‖ = √(Complex.normSq z)`. -/
def abs (a : CBox) : Interval64 := Interval64.sqrt a.normSq

/-- Box hull enclosing `a ∪ b`. -/
def hull (a b : CBox) : CBox := ⟨Interval64.hull a.re b.re, Interval64.hull a.im b.im⟩

/-- Box intersection `a ∩ b`. -/
def intersect (a b : CBox) : CBox :=
  ⟨Interval64.intersect a.re b.re, Interval64.intersect a.im b.im⟩

/-- Boolean subset test `a ⊆ b`. -/
def subset (a b : CBox) : Bool :=
  Interval64.subset a.re b.re && Interval64.subset a.im b.im

/-- Addition `a + b`. -/
protected def add (a b : CBox) : CBox := ⟨a.re + b.re, a.im + b.im⟩
instance : Add CBox := ⟨CBox.add⟩

/-- Subtraction `a - b`. -/
protected def sub (a b : CBox) : CBox := ⟨a.re - b.re, a.im - b.im⟩
instance : Sub CBox := ⟨CBox.sub⟩

/-- Multiplication `a * b`. -/
protected def mul (a b : CBox) : CBox :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
instance : Mul CBox := ⟨CBox.mul⟩

/-- Squaring `a^2` using `square` for tighter real-part enclosures. -/
def sq (a : CBox) : CBox :=
  ⟨square a.re - square a.im, (2 : Interval64) * (a.re * a.im)⟩

/-- Reciprocal `a⁻¹` (`whole` components if `0 ∈ a.normSq`). -/
protected def inv (a : CBox) : CBox :=
  let d := a.normSq
  ⟨a.re / d, (-a.im) / d⟩
instance : Inv CBox := ⟨CBox.inv⟩

/-- Division `a / b` (`whole` components if `0 ∈ b.normSq`). -/
protected def div (a b : CBox) : CBox :=
  let d := b.normSq
  ⟨(a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d⟩
instance : Div CBox := ⟨CBox.div⟩

/-- Natural power `a ^ n` by binary exponentiation using `sq`. -/
def npow (a : CBox) : ℕ → CBox
  | 0 => CBox.one
  | 1 => a
  | n + 2 =>
    have : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
    let half := npow a ((n + 2) / 2)
    let sqh := half.sq
    if (n + 2) % 2 == 0 then sqh else sqh * a

/-- Integer power `a ^ k`. -/
def zpow (a : CBox) : ℤ → CBox
  | .ofNat n => a.npow n
  | .negSucc n => (a.npow (n + 1))⁻¹

/-- Complex exponential `Complex.exp z`. -/
def cexp (a : CBox) : CBox :=
  let ex := Interval64.exp a.re
  ⟨ex * Interval64.cos a.im, ex * Interval64.sin a.im⟩

/-- Complex sine `Complex.sin z`. -/
def csin (a : CBox) : CBox :=
  ⟨Interval64.sin a.re * Interval64.cosh a.im, Interval64.cos a.re * Interval64.sinh a.im⟩

/-- Complex cosine `Complex.cos z`. -/
def ccos (a : CBox) : CBox :=
  ⟨Interval64.cos a.re * Interval64.cosh a.im, -(Interval64.sin a.re * Interval64.sinh a.im)⟩

/-- Complex tangent `Complex.tan z = sin z / cos z`. -/
def ctan (a : CBox) : CBox := csin a / ccos a

/-- Complex hyperbolic sine `Complex.sinh z`. -/
def csinh (a : CBox) : CBox :=
  ⟨Interval64.sinh a.re * Interval64.cos a.im, Interval64.cosh a.re * Interval64.sin a.im⟩

/-- Complex hyperbolic cosine `Complex.cosh z`. -/
def ccosh (a : CBox) : CBox :=
  ⟨Interval64.cosh a.re * Interval64.cos a.im, Interval64.sinh a.re * Interval64.sin a.im⟩

/-- Complex hyperbolic tangent `Complex.tanh z = sinh z / cosh z`. -/
def ctanh (a : CBox) : CBox := csinh a / ccosh a

/-- Principal argument `Complex.arg z ∈ (-π, π]`: tight on the right, upper, and lower
    half-planes and on the closed upper half-plane along the negative real axis
    (`re < 0, im ≥ 0`, including points on `(-∞, 0)` where `arg = π`), and `[-π, π]` on boxes
    strictly straddling the branch cut `(-∞, 0]`. -/
def carg (a : CBox) : Interval64 :=
  if anyNan a.im a.re then Interval64.invalid
  else if a.re.hi < (0 : Float) then
    if a.im.lo < (0 : Float) then atan2I a.im a.re
    else Interval64.atan (a.im * Interval64.inv a.re) + Interval64.pi
  else atan2I a.im a.re

/-- Principal complex logarithm `Complex.log z = (log (normSq z)) / 2 + i * arg z`. -/
def clog (a : CBox) : CBox :=
  ⟨Interval64.log a.normSq / (2 : Interval64), a.carg⟩

/-- Principal complex square root `z ^ (1 / 2 : ℂ)` via the algebraic half-angle formula
    `re = √((‖z‖ + z.re) / 2)`, `im = ±√((‖z‖ - z.re) / 2)`. Sound everywhere on `ℂ`
    (including `0`, the negative real axis, and boxes straddling the branch cut). -/
def csqrt (a : CBox) : CBox :=
  let r := a.abs
  let u := Interval64.sqrt ((r + a.re) / (2 : Interval64))
  let v := Interval64.sqrt ((r - a.re) / (2 : Interval64))
  if anyNan a.im a.re then CBox.whole
  else if a.im.lo < (0 : Float) then
    if a.im.hi < (0 : Float) then ⟨u, -v⟩
    else ⟨u, (-v).hull v⟩
  else ⟨u, v⟩

/-- Principal complex power `z ^ w = exp (w * log z)`. -/
def cpow (a b : CBox) : CBox := cexp (b * a.clog)

/-! ### Soundness theorems for `CBox` over `ℂ` -/

theorem mem_ofReIm {X Y : Interval64} {z : ℂ} (hx : z.re ∈ X) (hy : z.im ∈ Y) :
    z ∈ ofReIm X Y := ⟨hx, hy⟩

theorem mem_ofReal {X : Interval64} {x : ℝ} (hx : x ∈ X) : (x : ℂ) ∈ ofReal X :=
  ⟨by simpa [ofReal] using hx, by simpa [ofReal] using RealFP.zero_mem⟩

theorem mem_ofRat (q : ℚ) : (q : ℂ) ∈ ofRat q :=
  ⟨by simpa [ofRat] using ratCoe_mem q, by simpa [ofRat] using RealFP.zero_mem⟩

theorem mem_ofRatRect {rlo rhi ilo ihi : ℚ} {z : ℂ}
    (hr1 : (rlo : ℝ) ≤ z.re) (hr2 : z.re ≤ (rhi : ℝ))
    (hi1 : (ilo : ℝ) ≤ z.im) (hi2 : z.im ≤ (ihi : ℝ)) :
    z ∈ ofRatRect rlo rhi ilo ihi :=
  ⟨mem_toSet_ofRatInterval hr1 hr2, mem_toSet_ofRatInterval hi1 hi2⟩

theorem zero_mem : (0 : ℂ) ∈ (0 : CBox) := ⟨RealFP.zero_mem, RealFP.zero_mem⟩

theorem one_mem : (1 : ℂ) ∈ (1 : CBox) := ⟨RealFP.one_mem, RealFP.zero_mem⟩

theorem I_mem : Complex.I ∈ CBox.I := ⟨RealFP.zero_mem, RealFP.one_mem⟩

theorem mem_whole (z : ℂ) : z ∈ CBox.whole := ⟨mem_toSet_whole _, mem_toSet_whole _⟩

theorem conj_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : (starRingEnd ℂ) z ∈ a.conj :=
  ⟨hz.1, mem_neg hz.2⟩

theorem neg_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : -z ∈ -a :=
  ⟨mem_neg hz.1, mem_neg hz.2⟩

theorem normSq_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : Complex.normSq z ∈ a.normSq := by
  rw [Complex.normSq_apply, ← _root_.sq, ← _root_.sq]
  exact Iv.add_mem (mem_square hz.1) (mem_square hz.2)

theorem abs_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : ‖z‖ ∈ a.abs := by
  rw [Complex.norm_def]
  exact Iv.mem_sqrt (normSq_mem hz) (Complex.normSq_nonneg z)

theorem hull_mem_left {a b : CBox} {z : ℂ} (hz : z ∈ a) : z ∈ a.hull b :=
  ⟨mem_hull_left hz.1, mem_hull_left hz.2⟩

theorem hull_mem_right {a b : CBox} {z : ℂ} (hz : z ∈ b) : z ∈ a.hull b :=
  ⟨mem_hull_right hz.1, mem_hull_right hz.2⟩

theorem intersect_mem {a b : CBox} {z : ℂ} (ha : z ∈ a) (hb : z ∈ b) : z ∈ a.intersect b :=
  ⟨mem_intersect ha.1 hb.1, mem_intersect ha.2 hb.2⟩

theorem mem_of_subset {a b : CBox} {z : ℂ} (h : a.subset b = true) (hz : z ∈ a) : z ∈ b := by
  simp only [subset, Bool.and_eq_true] at h
  exact ⟨toSet_subset_of_subset h.1 hz.1, toSet_subset_of_subset h.2 hz.2⟩

theorem add_mem {a b : CBox} {z w : ℂ} (hz : z ∈ a) (hw : w ∈ b) : z + w ∈ a + b :=
  ⟨Iv.add_mem hz.1 hw.1, Iv.add_mem hz.2 hw.2⟩

theorem sub_mem {a b : CBox} {z w : ℂ} (hz : z ∈ a) (hw : w ∈ b) : z - w ∈ a - b :=
  ⟨Iv.sub_mem hz.1 hw.1, Iv.sub_mem hz.2 hw.2⟩

theorem mul_mem {a b : CBox} {z w : ℂ} (hz : z ∈ a) (hw : w ∈ b) : z * w ∈ a * b :=
  ⟨Iv.sub_mem (Iv.mem_mul hz.1 hw.1) (Iv.mem_mul hz.2 hw.2),
   Iv.add_mem (Iv.mem_mul hz.1 hw.2) (Iv.mem_mul hz.2 hw.1)⟩

theorem sq_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : z ^ 2 ∈ a.sq := by
  refine ⟨?_, ?_⟩
  · have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
      rw [_root_.sq, Complex.mul_re]; ring
    rw [hre]
    exact Iv.sub_mem (mem_square hz.1) (mem_square hz.2)
  · have him : (z ^ 2).im = (2 : ℝ) * (z.re * z.im) := by
      rw [_root_.sq, Complex.mul_im]; ring
    rw [him]
    exact Iv.mem_mul (ofNat_mem 2) (Iv.mem_mul hz.1 hz.2)

theorem inv_mem {a : CBox} {z : ℂ} (hz : z ∈ a) (hz0 : z ≠ 0) : z⁻¹ ∈ a⁻¹ := by
  have hd : Complex.normSq z ≠ 0 := (Complex.normSq_pos.2 hz0).ne'
  refine ⟨?_, ?_⟩
  · rw [Complex.inv_re]
    exact Iv.mem_div hz.1 (normSq_mem hz) hd
  · rw [Complex.inv_im]
    exact Iv.mem_div (mem_neg hz.2) (normSq_mem hz) hd

theorem div_mem {a b : CBox} {z w : ℂ} (hz : z ∈ a) (hw : w ∈ b) (hw0 : w ≠ 0) :
    z / w ∈ a / b := by
  have hd : Complex.normSq w ≠ 0 := (Complex.normSq_pos.2 hw0).ne'
  refine ⟨?_, ?_⟩
  · rw [Complex.div_re]
    have hre : z.re * w.re / Complex.normSq w + z.im * w.im / Complex.normSq w =
        (z.re * w.re + z.im * w.im) / Complex.normSq w := by ring
    rw [hre]
    exact Iv.mem_div (Iv.add_mem (Iv.mem_mul hz.1 hw.1) (Iv.mem_mul hz.2 hw.2)) (normSq_mem hw) hd
  · rw [Complex.div_im]
    have him : z.im * w.re / Complex.normSq w - z.re * w.im / Complex.normSq w =
        (z.im * w.re - z.re * w.im) / Complex.normSq w := by ring
    rw [him]
    exact Iv.mem_div (Iv.sub_mem (Iv.mem_mul hz.2 hw.1) (Iv.mem_mul hz.1 hw.2)) (normSq_mem hw) hd

theorem npow_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : ∀ n : ℕ, z ^ n ∈ a.npow n
  | 0 => by
    rw [pow_zero]
    unfold npow
    exact one_mem
  | 1 => by simpa [npow] using hz
  | n + 2 => by
    have hlt : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
    have ih := npow_mem hz ((n + 2) / 2)
    unfold npow
    have hsq : (z ^ ((n + 2) / 2)) ^ 2 ∈ (a.npow ((n + 2) / 2)).sq := sq_mem ih
    split
    · next h =>
      have hev : (n + 2) % 2 = 0 := by simpa using h
      have hpow : z ^ (n + 2) = (z ^ ((n + 2) / 2)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      rw [hpow]; exact hsq
    · next h =>
      have hodd : (n + 2) % 2 = 1 := by
        have : (n + 2) % 2 ≠ 0 := by simpa using h
        omega
      have hpow : z ^ (n + 2) = (z ^ ((n + 2) / 2)) ^ 2 * z := by
        rw [← pow_mul, ← pow_succ]; congr 1; omega
      rw [hpow]; exact mul_mem hsq hz

theorem zpow_mem {a : CBox} {z : ℂ} (hz : z ∈ a) :
    ∀ k : ℤ, (k < 0 → z ≠ 0) → z ^ k ∈ a.zpow k
  | .ofNat n, _ => by simpa [zpow] using npow_mem hz n
  | .negSucc n, hne => by
    have hz0 : z ≠ 0 := hne (Int.negSucc_lt_zero n)
    rw [zpow, zpow_negSucc]
    exact inv_mem (npow_mem hz (n + 1)) (pow_ne_zero _ hz0)

theorem cexp_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : Complex.exp z ∈ a.cexp :=
  ⟨by rw [Complex.exp_re]; exact Iv.mem_mul (Iv.exp_mem hz.1) (Iv.cos_mem hz.2),
   by rw [Complex.exp_im]; exact Iv.mem_mul (Iv.exp_mem hz.1) (Iv.sin_mem hz.2)⟩

theorem csin_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : Complex.sin z ∈ a.csin :=
  ⟨by rw [complex_sin_re]; exact Iv.mem_mul (Iv.sin_mem hz.1) (Iv.cosh_mem hz.2),
   by rw [complex_sin_im]; exact Iv.mem_mul (Iv.cos_mem hz.1) (Iv.sinh_mem hz.2)⟩

theorem ccos_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : Complex.cos z ∈ a.ccos :=
  ⟨by rw [complex_cos_re]; exact Iv.mem_mul (Iv.cos_mem hz.1) (Iv.cosh_mem hz.2),
   by rw [complex_cos_im]; exact mem_neg (Iv.mem_mul (Iv.sin_mem hz.1) (Iv.sinh_mem hz.2))⟩

theorem ctan_mem {a : CBox} {z : ℂ} (hz : z ∈ a) (hc : Complex.cos z ≠ 0) :
    Complex.tan z ∈ a.ctan := by
  rw [Complex.tan_eq_sin_div_cos]
  exact div_mem (csin_mem hz) (ccos_mem hz) hc

theorem csinh_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : Complex.sinh z ∈ a.csinh :=
  ⟨by rw [complex_sinh_re]; exact Iv.mem_mul (Iv.sinh_mem hz.1) (Iv.cos_mem hz.2),
   by rw [complex_sinh_im]; exact Iv.mem_mul (Iv.cosh_mem hz.1) (Iv.sin_mem hz.2)⟩

theorem ccosh_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : Complex.cosh z ∈ a.ccosh :=
  ⟨by rw [complex_cosh_re]; exact Iv.mem_mul (Iv.cosh_mem hz.1) (Iv.cos_mem hz.2),
   by rw [complex_cosh_im]; exact Iv.mem_mul (Iv.sinh_mem hz.1) (Iv.sin_mem hz.2)⟩

theorem ctanh_mem {a : CBox} {z : ℂ} (hz : z ∈ a) (hc : Complex.cosh z ≠ 0) :
    Complex.tanh z ∈ a.ctanh := by
  rw [Complex.tanh_eq_sinh_div_cosh]
  exact div_mem (csinh_mem hz) (ccosh_mem hz) hc

theorem carg_mem {a : CBox} {z : ℂ} (hz : z ∈ a) : Complex.arg z ∈ a.carg := by
  obtain ⟨⟨hXl, hXl'⟩, ⟨hXh, hXh'⟩⟩ := mem_toSet_iff_toE.1 hz.1
  obtain ⟨⟨hYl, hYl'⟩, ⟨hYh, hYh'⟩⟩ := mem_toSet_iff_toE.1 hz.2
  have hnan : anyNan a.im a.re = false := by simp [anyNan, hXl, hXh, hYl, hYh]
  unfold carg
  simp only [hnan, Bool.false_eq_true, ↓reduceIte]
  have h_atan2 : Complex.arg z ∈ atan2I a.im a.re := by
    unfold atan2I
    simp only [hnan, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (0 : Float) < a.re.lo
    · simp only [h1, decide_true, ↓reduceIte]
      have h0 : (0 : EReal) < a.re.lo.toE := (zero_lt_iff_toE hXl).1 h1
      have hxp : 0 < z.re := EReal.coe_pos.1 (lt_of_lt_of_le h0 hXl')
      have harg : Complex.arg z = Real.arctan (z.im * z.re⁻¹) := by
        have h := RealFP.InvTrig.arg_right (y := z.im) hxp
        rw [Complex.re_add_im z, div_eq_mul_inv] at h
        exact h
      rw [harg]
      exact Iv.atan_mem (Iv.mem_mul hz.2 (mem_inv hz.1 hxp.ne'))
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (0 : Float) < a.im.lo
      · simp only [h2, decide_true, ↓reduceIte]
        have h0 : (0 : EReal) < a.im.lo.toE := (zero_lt_iff_toE hYl).1 h2
        have hyp : 0 < z.im := EReal.coe_pos.1 (lt_of_lt_of_le h0 hYl')
        have harg : Complex.arg z = Real.pi / 2 - Real.arctan (z.re * z.im⁻¹) := by
          have h := RealFP.InvTrig.arg_upper (x := z.re) hyp
          rw [Complex.re_add_im z, div_eq_mul_inv] at h
          exact h
        rw [harg]
        exact Iv.sub_mem RealFP.InvTrig.halfPi_mem_toSet
          (Iv.atan_mem (Iv.mem_mul hz.1 (mem_inv hz.2 hyp.ne')))
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : a.im.hi < (0 : Float)
        · simp only [h3, decide_true, ↓reduceIte]
          have h0 : a.im.hi.toE < (0 : EReal) := (lt_zero_iff_toE hYh).1 h3
          have hyn : z.im < 0 := EReal.coe_neg'.1 (lt_of_le_of_lt hYh' h0)
          have harg : Complex.arg z = -(Real.pi / 2) - Real.arctan (z.re * z.im⁻¹) := by
            have h := RealFP.InvTrig.arg_lower (x := z.re) hyn
            rw [Complex.re_add_im z, div_eq_mul_inv] at h
            exact h
          rw [harg]
          exact Iv.sub_mem RealFP.InvTrig.negHalfPi_mem_toSet
            (Iv.atan_mem (Iv.mem_mul hz.1 (mem_inv hz.2 hyn.ne)))
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact RealFP.InvTrig.arg_mem_argHull z
  by_cases hre : a.re.hi < (0 : Float)
  · simp only [hre, ↓reduceIte]
    by_cases him : a.im.lo < (0 : Float)
    · simp only [him, ↓reduceIte]; exact h_atan2
    · simp only [him, ↓reduceIte]
      have hre0 : a.re.hi.toE < (0 : EReal) := (lt_zero_iff_toE hXh).1 hre
      have hxn : z.re < 0 := EReal.coe_neg'.1 (lt_of_le_of_lt hXh' hre0)
      have him0 : (0 : EReal) ≤ a.im.lo.toE := by
        by_contra hlt; push Not at hlt; exact him ((lt_zero_iff_toE hYl).2 hlt)
      have hyn : 0 ≤ z.im := EReal.coe_nonneg.1 (le_trans him0 hYl')
      have harg : Complex.arg z = Real.arctan (z.im * z.re⁻¹) + Real.pi := by
        rcases eq_or_lt_of_le hyn with him_eq | him_pos
        · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him_eq.symm)
          rw [hz_eq, Complex.arg_ofReal_of_neg hxn]; simp
        · rw [RealFP.InvTrig.arg_eq_arctan_add_pi hxn him_pos, div_eq_mul_inv]
      rw [harg]
      exact Iv.add_mem (Iv.atan_mem (Iv.mem_mul hz.2 (mem_inv hz.1 hxn.ne))) Iv.pi_mem
  · simp only [hre, ↓reduceIte]; exact h_atan2

theorem clog_mem {a : CBox} {z : ℂ} (hz : z ∈ a) (hz0 : z ≠ 0) :
    Complex.log z ∈ a.clog := by
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  refine ⟨?_, ?_⟩
  · rw [Complex.log_re, Complex.norm_def, Real.log_sqrt hns.le]
    exact Iv.mem_div (Iv.log_mem (normSq_mem hz) hns) (ofNat_mem 2) (by norm_num)
  · rw [Complex.log_im]
    exact carg_mem hz

private theorem csqrt_mul_half_eq (z : ℂ) :
    Complex.log z * (1 / 2 : ℂ) =
      (((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp [Complex.log_re, div_eq_mul_inv]
  · simp [Complex.log_im, div_eq_mul_inv]

private theorem csqrt_re_eq (z : ℂ) :
    (z ^ (1 / 2 : ℂ)).re = Real.sqrt ((‖z‖ + z.re) / 2) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [Complex.zero_cpow]
  · rw [Complex.cpow_def_of_ne_zero hz0, csqrt_mul_half_eq, Complex.exp_add, Complex.exp_mul_I]
    simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hexp : Real.exp (Real.log ‖z‖ / 2) = Real.sqrt ‖z‖ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnorm_pos]; congr 1; ring
    rw [hexp]
    have harg_le : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
    have harg_gt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
    have hcos_nn : 0 ≤ Real.cos (Complex.arg z / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hsq : (Real.sqrt ‖z‖ * Real.cos (Complex.arg z / 2)) ^ 2 = (‖z‖ + z.re) / 2 := by
      rw [mul_pow, Real.sq_sqrt hnorm_pos.le, Real.cos_sq]
      have h2 : 2 * (Complex.arg z / 2) = Complex.arg z := by ring
      rw [h2, Complex.cos_arg hz0]
      field_simp [hnorm_pos.ne']
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hcos_nn), hsq]

private theorem csqrt_im_eq_of_nonneg {z : ℂ} (him : 0 ≤ z.im) :
    (z ^ (1 / 2 : ℂ)).im = Real.sqrt ((‖z‖ - z.re) / 2) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [Complex.zero_cpow]
  · rw [Complex.cpow_def_of_ne_zero hz0, csqrt_mul_half_eq, Complex.exp_add, Complex.exp_mul_I]
    simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, zero_add, add_zero, mul_one]
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hexp : Real.exp (Real.log ‖z‖ / 2) = Real.sqrt ‖z‖ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnorm_pos]; congr 1; ring
    rw [hexp]
    have harg_nn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 him
    have harg_le : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
    have hsin_nn : 0 ≤ Real.sin (Complex.arg z / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsq : (Real.sqrt ‖z‖ * Real.sin (Complex.arg z / 2)) ^ 2 = (‖z‖ - z.re) / 2 := by
      rw [mul_pow, Real.sq_sqrt hnorm_pos.le, Real.sin_sq_eq_half_sub]
      have h2 : 2 * (Complex.arg z / 2) = Complex.arg z := by ring
      rw [h2, Complex.cos_arg hz0]
      field_simp [hnorm_pos.ne']
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hsin_nn), hsq]

private theorem csqrt_im_eq_of_neg {z : ℂ} (him : z.im < 0) :
    (z ^ (1 / 2 : ℂ)).im = -Real.sqrt ((‖z‖ - z.re) / 2) := by
  have hz0 : z ≠ 0 := fun h => by subst h; simp at him
  rw [Complex.cpow_def_of_ne_zero hz0, csqrt_mul_half_eq, Complex.exp_add, Complex.exp_mul_I]
  simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, zero_add, add_zero, mul_one]
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hexp : Real.exp (Real.log ‖z‖ / 2) = Real.sqrt ‖z‖ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnorm_pos]; congr 1; ring
  rw [hexp]
  have harg_neg : Complex.arg z < 0 := Complex.arg_neg_iff.2 him
  have harg_gt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have hsin_np : Real.sin (Complex.arg z / 2) ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(Complex.arg z / 2))
      (by linarith) (by linarith)
    rw [Real.sin_neg] at this; linarith
  have hsq : (-(Real.sqrt ‖z‖ * Real.sin (Complex.arg z / 2))) ^ 2 = (‖z‖ - z.re) / 2 := by
    rw [neg_sq, mul_pow, Real.sq_sqrt hnorm_pos.le, Real.sin_sq_eq_half_sub]
    have h2 : 2 * (Complex.arg z / 2) = Complex.arg z := by ring
    rw [h2, Complex.cos_arg hz0]
    field_simp [hnorm_pos.ne']
  have hnn : 0 ≤ -(Real.sqrt ‖z‖ * Real.sin (Complex.arg z / 2)) := by
    have := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg ‖z‖) hsin_np
    linarith
  have hrt := Real.sqrt_sq hnn
  rw [hsq] at hrt
  linarith

theorem csqrt_mem_all {a : CBox} {z : ℂ} (hz : z ∈ a) :
    z ^ (1 / 2 : ℂ) ∈ a.csqrt := by
  obtain ⟨⟨hXl, _⟩, ⟨hXh, _⟩⟩ := mem_toSet_iff_toE.1 hz.1
  obtain ⟨⟨hYl, hYl'⟩, ⟨hYh, hYh'⟩⟩ := mem_toSet_iff_toE.1 hz.2
  have hnan : anyNan a.im a.re = false := by simp [anyNan, hXl, hXh, hYl, hYh]
  have habs := abs_mem hz
  have hle : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hadd_nn : 0 ≤ (‖z‖ + z.re) / 2 := by
    have := neg_le_of_abs_le hle; linarith
  have hsub_nn : 0 ≤ (‖z‖ - z.re) / 2 := by
    have := le_of_abs_le hle; linarith
  have hu : Real.sqrt ((‖z‖ + z.re) / 2) ∈ Interval64.sqrt ((a.abs + a.re) / (2 : Interval64)) :=
    Iv.mem_sqrt (Iv.mem_div (Iv.add_mem habs hz.1) (ofNat_mem 2) (by norm_num)) hadd_nn
  have hv : Real.sqrt ((‖z‖ - z.re) / 2) ∈ Interval64.sqrt ((a.abs - a.re) / (2 : Interval64)) :=
    Iv.mem_sqrt (Iv.mem_div (Iv.sub_mem habs hz.1) (ofNat_mem 2) (by norm_num)) hsub_nn
  unfold csqrt
  simp only [hnan, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : a.im.lo < (0 : Float)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a.im.hi < (0 : Float)
    · simp only [h2, ↓reduceIte]
      have him0 : a.im.hi.toE < (0 : EReal) := (lt_zero_iff_toE hYh).1 h2
      have hyn : z.im < 0 := EReal.coe_neg'.1 (lt_of_le_of_lt hYh' him0)
      exact ⟨csqrt_re_eq z ▸ hu, csqrt_im_eq_of_neg hyn ▸ mem_neg hv⟩
    · simp only [h2, ↓reduceIte]
      refine ⟨csqrt_re_eq z ▸ hu, ?_⟩
      by_cases hyn : 0 ≤ z.im
      · rw [csqrt_im_eq_of_nonneg hyn]
        exact mem_hull_right hv
      · push Not at hyn
        rw [csqrt_im_eq_of_neg hyn]
        exact mem_hull_left (mem_neg hv)
  · simp only [h1, ↓reduceIte]
    have him0 : (0 : EReal) ≤ a.im.lo.toE := by
      by_contra hlt; push Not at hlt; exact h1 ((lt_zero_iff_toE hYl).2 hlt)
    have hyn : 0 ≤ z.im := EReal.coe_nonneg.1 (le_trans him0 hYl')
    exact ⟨csqrt_re_eq z ▸ hu, csqrt_im_eq_of_nonneg hyn ▸ hv⟩

theorem csqrt_mem {a : CBox} {z : ℂ} (hz : z ∈ a) (_hz0 : z ≠ 0) :
    z ^ (1 / 2 : ℂ) ∈ a.csqrt := csqrt_mem_all hz
theorem cpow_mem {a b : CBox} {z w : ℂ} (hz : z ∈ a) (hw : w ∈ b) (hz0 : z ≠ 0) :
    z ^ w ∈ a.cpow b := by
  rw [Complex.cpow_def_of_ne_zero hz0, mul_comm]
  exact cexp_mem (mul_mem hw (clog_mem hz hz0))

end CBox

/-! ### Principal-branch complex inverse trig and hyperbolic functions

Mathlib `v4.37.1` defines `Complex.arctan z = -I / 2 * log ((1 + z * I) / (1 - z * I))`,
while `arcsin`, `arccos`, `arsinh`, `arcosh`, and `artanh` are defined only on `ℝ`.
We provide their standard NIST DLMF / Kahan principal-branch extensions to `ℂ` via
`Complex.log` and `^(1 / 2 : ℂ)`, together with sound `CBox` enclosures for all six. -/

/-- Principal-branch complex arcsine: `-I * log (I * z + (1 - z ^ 2) ^ (1 / 2))`,
branch cuts `(-∞, -1]` and `[1, ∞)`. -/
noncomputable def carcsin (z : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * z + (1 - z ^ 2) ^ (1 / 2 : ℂ))

/-- Principal-branch complex arccosine: `π / 2 - carcsin z`,
branch cuts `(-∞, -1]` and `[1, ∞)`. -/
noncomputable def carccos (z : ℂ) : ℂ :=
  (Real.pi : ℂ) / 2 - carcsin z

/-- Principal-branch complex inverse hyperbolic sine: `log (z + (z ^ 2 + 1) ^ (1 / 2))`,
branch cuts `±I * [1, ∞)`. -/
noncomputable def carsinh (z : ℂ) : ℂ :=
  Complex.log (z + (z ^ 2 + 1) ^ (1 / 2 : ℂ))

/-- Principal-branch complex inverse hyperbolic cosine:
`log (z + (z + 1) ^ (1 / 2) * (z - 1) ^ (1 / 2))` (Kahan / DLMF principal branch,
single branch cut `(-∞, 1]`). -/
noncomputable def carcosh (z : ℂ) : ℂ :=
  Complex.log (z + (z + 1) ^ (1 / 2 : ℂ) * (z - 1) ^ (1 / 2 : ℂ))

/-- Principal-branch complex inverse hyperbolic tangent: `(1 / 2) * log ((1 + z) / (1 - z))`,
branch cuts `(-∞, -1]` and `[1, ∞)`. -/
noncomputable def cartanh (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))

namespace CBox

/-- Enclosure of `Complex.arctan z`. -/
def carctan (a : CBox) : CBox :=
  (-CBox.I / CBox.ofRat 2) * (((CBox.one + a * CBox.I) / (CBox.one - a * CBox.I)).clog)

/-- Enclosure of `RealFP.carcsin z`. -/
def carcsin (a : CBox) : CBox :=
  (-CBox.I) * (CBox.I * a + (CBox.one - a.sq).csqrt).clog

/-- Enclosure of `RealFP.carccos z`. -/
def carccos (a : CBox) : CBox :=
  (CBox.ofReal Interval64.pi / CBox.ofRat 2) - a.carcsin

/-- Enclosure of `RealFP.carsinh z`. -/
def carsinh (a : CBox) : CBox :=
  (a + (a.sq + CBox.one).csqrt).clog

/-- Enclosure of `RealFP.carcosh z`. -/
def carcosh (a : CBox) : CBox :=
  (a + (a + CBox.one).csqrt * (a - CBox.one).csqrt).clog

/-- Enclosure of `RealFP.cartanh z`. -/
def cartanh (a : CBox) : CBox :=
  (CBox.one / CBox.ofRat 2) * (((CBox.one + a) / (CBox.one - a)).clog)

theorem carctan_mem {a : CBox} {z : ℂ} (hz : z ∈ a)
    (h1 : 1 - z * Complex.I ≠ 0) (h2 : (1 + z * Complex.I) / (1 - z * Complex.I) ≠ 0) :
    Complex.arctan z ∈ a.carctan := by
  rw [Complex.arctan, carctan]
  have htwo : (2 : ℂ) ∈ CBox.ofRat 2 := by simpa using mem_ofRat 2
  have hc : -Complex.I / (2 : ℂ) ∈ -CBox.I / CBox.ofRat 2 :=
    div_mem (neg_mem I_mem) htwo (by norm_num)
  have hnum : 1 + z * Complex.I ∈ CBox.one + a * CBox.I :=
    add_mem one_mem (mul_mem hz I_mem)
  have hden : 1 - z * Complex.I ∈ CBox.one - a * CBox.I :=
    sub_mem one_mem (mul_mem hz I_mem)
  exact mul_mem hc (clog_mem (div_mem hnum hden h1) h2)

theorem carcsin_mem {a : CBox} {z : ℂ} (hz : z ∈ a)
    (h1 : 1 - z ^ 2 ≠ 0) (h2 : Complex.I * z + (1 - z ^ 2) ^ (1 / 2 : ℂ) ≠ 0) :
    RealFP.carcsin z ∈ a.carcsin := by
  rw [RealFP.carcsin, carcsin]
  have hs : (1 - z ^ 2) ^ (1 / 2 : ℂ) ∈ (CBox.one - a.sq).csqrt :=
    csqrt_mem (sub_mem one_mem (sq_mem hz)) h1
  exact mul_mem (neg_mem I_mem) (clog_mem (add_mem (mul_mem I_mem hz) hs) h2)

theorem carccos_mem {a : CBox} {z : ℂ} (hz : z ∈ a)
    (h1 : 1 - z ^ 2 ≠ 0) (h2 : Complex.I * z + (1 - z ^ 2) ^ (1 / 2 : ℂ) ≠ 0) :
    RealFP.carccos z ∈ a.carccos := by
  rw [RealFP.carccos, carccos]
  have hpi : (Real.pi : ℂ) ∈ CBox.ofReal Interval64.pi := mem_ofReal Iv.pi_mem
  have htwo : (2 : ℂ) ∈ CBox.ofRat 2 := by simpa using mem_ofRat 2
  exact sub_mem (div_mem hpi htwo (by norm_num)) (carcsin_mem hz h1 h2)

theorem carsinh_mem {a : CBox} {z : ℂ} (hz : z ∈ a)
    (h1 : z ^ 2 + 1 ≠ 0) (h2 : z + (z ^ 2 + 1) ^ (1 / 2 : ℂ) ≠ 0) :
    RealFP.carsinh z ∈ a.carsinh := by
  rw [RealFP.carsinh, carsinh]
  have hs : (z ^ 2 + 1) ^ (1 / 2 : ℂ) ∈ (a.sq + CBox.one).csqrt :=
    csqrt_mem (add_mem (sq_mem hz) one_mem) h1
  exact clog_mem (add_mem hz hs) h2

theorem carcosh_mem {a : CBox} {z : ℂ} (hz : z ∈ a)
    (h1 : z + 1 ≠ 0) (h2 : z - 1 ≠ 0)
    (h3 : z + (z + 1) ^ (1 / 2 : ℂ) * (z - 1) ^ (1 / 2 : ℂ) ≠ 0) :
    RealFP.carcosh z ∈ a.carcosh := by
  rw [RealFP.carcosh, carcosh]
  have hs1 : (z + 1) ^ (1 / 2 : ℂ) ∈ (a + CBox.one).csqrt :=
    csqrt_mem (add_mem hz one_mem) h1
  have hs2 : (z - 1) ^ (1 / 2 : ℂ) ∈ (a - CBox.one).csqrt :=
    csqrt_mem (sub_mem hz one_mem) h2
  exact clog_mem (add_mem hz (mul_mem hs1 hs2)) h3

theorem cartanh_mem {a : CBox} {z : ℂ} (hz : z ∈ a)
    (h1 : 1 - z ≠ 0) (h2 : (1 + z) / (1 - z) ≠ 0) :
    RealFP.cartanh z ∈ a.cartanh := by
  rw [RealFP.cartanh, cartanh]
  have htwo : (2 : ℂ) ∈ CBox.ofRat 2 := by simpa using mem_ofRat 2
  have hc : (1 / 2 : ℂ) ∈ CBox.one / CBox.ofRat 2 :=
    div_mem one_mem htwo (by norm_num)
  exact mul_mem hc (clog_mem (div_mem (add_mem one_mem hz) (sub_mem one_mem hz) h1) h2)

end CBox

/-! ### Kernel-reducible bit-pattern mirror `KCBox` -/

/-- Kernel-reducible complex box (`Nat` bit patterns via `KI`), for `decide +kernel` proofs. -/
structure KCBox where
  re : KI
  im : KI

namespace KCBox

/-- Interpret a kernel box as a `CBox`. -/
def toCBox (a : KCBox) : CBox := ⟨toI a.re, toI a.im⟩

/-- Well-formedness: all four bit-pattern endpoints are `< 2 ^ 64`. -/
def WF (a : KCBox) : Prop := Interval64.KF.WF a.re ∧ Interval64.KF.WF a.im

private def kZero : KI := zeroK
private def kOne : KI := KI.one
private def kTwo : KI := ⟨0x4000000000000000, 0x4000000000000000⟩

def ofReIm (re im : KI) : KCBox := ⟨re, im⟩
def ofReal (x : KI) : KCBox := ⟨x, kZero⟩
def ofRat (q : ℚ) : KCBox := ⟨KI.ofRat q, kZero⟩
def ofRatRect (rlo rhi ilo ihi : ℚ) : KCBox :=
  ⟨KI.ofRatInterval rlo rhi, KI.ofRatInterval ilo ihi⟩
def zero : KCBox := ⟨kZero, kZero⟩
def one : KCBox := ⟨kOne, kZero⟩
def I : KCBox := ⟨kZero, kOne⟩
def whole : KCBox := ⟨KI.whole, KI.whole⟩

def conj (a : KCBox) : KCBox := ⟨a.re, KI.neg a.im⟩
protected def neg (a : KCBox) : KCBox := ⟨KI.neg a.re, KI.neg a.im⟩
instance : Neg KCBox := ⟨KCBox.neg⟩

def normSq (a : KCBox) : KI := KI.add (KI.square a.re) (KI.square a.im)
def abs (a : KCBox) : KI := KI.sqrt a.normSq
def hull (a b : KCBox) : KCBox := ⟨KI.hull a.re b.re, KI.hull a.im b.im⟩

protected def add (a b : KCBox) : KCBox := ⟨KI.add a.re b.re, KI.add a.im b.im⟩
instance : Add KCBox := ⟨KCBox.add⟩

protected def sub (a b : KCBox) : KCBox := ⟨KI.sub a.re b.re, KI.sub a.im b.im⟩
instance : Sub KCBox := ⟨KCBox.sub⟩

protected def mul (a b : KCBox) : KCBox :=
  ⟨KI.sub (KI.mul a.re b.re) (KI.mul a.im b.im),
   KI.add (KI.mul a.re b.im) (KI.mul a.im b.re)⟩
instance : Mul KCBox := ⟨KCBox.mul⟩

def sq (a : KCBox) : KCBox :=
  ⟨KI.sub (KI.square a.re) (KI.square a.im),
   KI.mul kTwo (KI.mul a.re a.im)⟩

protected def inv (a : KCBox) : KCBox :=
  match a.normSq with
  | ⟨dlo, dhi⟩ => ⟨KI.div a.re ⟨dlo, dhi⟩, KI.div (KI.neg a.im) ⟨dlo, dhi⟩⟩
instance : Inv KCBox := ⟨KCBox.inv⟩

protected def div (a b : KCBox) : KCBox :=
  match b.normSq with
  | ⟨dlo, dhi⟩ =>
    ⟨KI.div (KI.add (KI.mul a.re b.re) (KI.mul a.im b.im)) ⟨dlo, dhi⟩,
     KI.div (KI.sub (KI.mul a.im b.re) (KI.mul a.re b.im)) ⟨dlo, dhi⟩⟩
instance : Div KCBox := ⟨KCBox.div⟩

def npow (a : KCBox) : ℕ → KCBox
  | 0 => KCBox.one
  | 1 => a
  | n + 2 =>
    have : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
    let half := npow a ((n + 2) / 2)
    let sqh := half.sq
    if (n + 2) % 2 == 0 then sqh else sqh * a

def zpow (a : KCBox) : ℤ → KCBox
  | .ofNat n => a.npow n
  | .negSucc n => (a.npow (n + 1))⁻¹

def cexp (a : KCBox) : KCBox :=
  match KI.exp a.re with
  | ⟨elo, ehi⟩ => ⟨KI.mul ⟨elo, ehi⟩ (KI.cos a.im), KI.mul ⟨elo, ehi⟩ (KI.sin a.im)⟩

def csin (a : KCBox) : KCBox :=
  ⟨KI.mul (KI.sin a.re) (KI.cosh a.im), KI.mul (KI.cos a.re) (KI.sinh a.im)⟩

def ccos (a : KCBox) : KCBox :=
  ⟨KI.mul (KI.cos a.re) (KI.cosh a.im), KI.neg (KI.mul (KI.sin a.re) (KI.sinh a.im))⟩

def ctan (a : KCBox) : KCBox := csin a / ccos a

def csinh (a : KCBox) : KCBox :=
  ⟨KI.mul (KI.sinh a.re) (KI.cos a.im), KI.mul (KI.cosh a.re) (KI.sin a.im)⟩

def ccosh (a : KCBox) : KCBox :=
  ⟨KI.mul (KI.cosh a.re) (KI.cos a.im), KI.mul (KI.sinh a.re) (KI.sin a.im)⟩

def ctanh (a : KCBox) : KCBox := csinh a / ccosh a

def carg (a : KCBox) : KI :=
  bif KI.anyNan a.im a.re then KI.invalid
  else bif lt a.re.hi 0 then
    bif lt a.im.lo 0 then atan2K a.im a.re
    else KI.add (KI.atan (KI.mul a.im (KI.inv a.re))) KI.pi
  else atan2K a.im a.re

def clog (a : KCBox) : KCBox :=
  ⟨KI.div (KI.log a.normSq) kTwo, a.carg⟩

def csqrt (a : KCBox) : KCBox :=
  let r := a.abs
  let u := KI.sqrt (KI.div (KI.add r a.re) kTwo)
  let v := KI.sqrt (KI.div (KI.sub r a.re) kTwo)
  bif KI.anyNan a.im a.re then KCBox.whole
  else bif lt a.im.lo 0 then
    bif lt a.im.hi 0 then ⟨u, KI.neg v⟩
    else ⟨u, KI.hull (KI.neg v) v⟩
  else ⟨u, v⟩

def cpow (a b : KCBox) : KCBox := cexp (b * a.clog)

/-! ### Reflection theorems `toCBox (KCBox.op ...) = CBox.op (toCBox ...) ∧ WF ...` -/

private theorem kZero_toI : toI kZero = (0 : Interval64) ∧ Interval64.KF.WF kZero := by
  have h : kZero = KI.ofRat 0 := by decide +kernel
  rw [h]; simpa using ofRat_toI 0

private theorem kOne_toI : toI kOne = (1 : Interval64) ∧ Interval64.KF.WF kOne := by
  have h : kOne = KI.ofRat 1 := by decide +kernel
  rw [h]; simpa using ofRat_toI 1

private theorem kTwo_toI : toI kTwo = (2 : Interval64) ∧ Interval64.KF.WF kTwo := by
  have h : kTwo = KI.ofRat 2 := by decide +kernel
  rw [h]; simpa using ofRat_toI 2

theorem ofReIm_toCBox {re im : KI} (hre : Interval64.KF.WF re) (him : Interval64.KF.WF im) :
    (ofReIm re im).toCBox = CBox.ofReIm (toI re) (toI im) ∧ (ofReIm re im).WF :=
  ⟨rfl, ⟨hre, him⟩⟩

theorem ofReal_toCBox {x : KI} (hx : Interval64.KF.WF x) :
    (ofReal x).toCBox = CBox.ofReal (toI x) ∧ (ofReal x).WF :=
  ⟨by simp [ofReal, toCBox, CBox.ofReal, kZero_toI.1], ⟨hx, kZero_toI.2⟩⟩

theorem ofRat_toCBox (q : ℚ) :
    (ofRat q).toCBox = CBox.ofRat q ∧ (ofRat q).WF :=
  ⟨by simp [ofRat, toCBox, CBox.ofRat, (ofRat_toI q).1, kZero_toI.1],
   ⟨(ofRat_toI q).2, kZero_toI.2⟩⟩

theorem ofRatRect_toCBox (rlo rhi ilo ihi : ℚ) :
    (ofRatRect rlo rhi ilo ihi).toCBox = CBox.ofRatRect rlo rhi ilo ihi ∧
    (ofRatRect rlo rhi ilo ihi).WF :=
  ⟨by simp [ofRatRect, toCBox, CBox.ofRatRect,
      (ofRatInterval_toI rlo rhi).1, (ofRatInterval_toI ilo ihi).1],
   ⟨(ofRatInterval_toI rlo rhi).2, (ofRatInterval_toI ilo ihi).2⟩⟩

theorem zero_toCBox : KCBox.zero.toCBox = CBox.zero ∧ KCBox.zero.WF :=
  ⟨by simp [zero, toCBox, CBox.zero, kZero_toI.1], ⟨kZero_toI.2, kZero_toI.2⟩⟩

theorem one_toCBox : KCBox.one.toCBox = CBox.one ∧ KCBox.one.WF :=
  ⟨by simp [one, toCBox, CBox.one, kOne_toI.1, kZero_toI.1], ⟨kOne_toI.2, kZero_toI.2⟩⟩

theorem I_toCBox : KCBox.I.toCBox = CBox.I ∧ KCBox.I.WF :=
  ⟨by simp [I, toCBox, CBox.I, kZero_toI.1, kOne_toI.1], ⟨kZero_toI.2, kOne_toI.2⟩⟩

theorem whole_toCBox : KCBox.whole.toCBox = CBox.whole ∧ KCBox.whole.WF :=
  ⟨by simp [whole, toCBox, CBox.whole, toI_whole], ⟨wf_whole, wf_whole⟩⟩

theorem conj_toCBox {a : KCBox} (ha : a.WF) :
    a.conj.toCBox = a.toCBox.conj ∧ a.conj.WF :=
  ⟨by simp [conj, toCBox, CBox.conj, neg_toI ha.2], ⟨ha.1, neg_wf ha.2⟩⟩

theorem neg_toCBox {a : KCBox} (ha : a.WF) :
    (-a).toCBox = -a.toCBox ∧ (-a).WF :=
  ⟨by show KCBox.toCBox (KCBox.neg a) = CBox.neg a.toCBox
      simp [KCBox.neg, toCBox, CBox.neg, neg_toI ha.1, neg_toI ha.2],
   ⟨neg_wf ha.1, neg_wf ha.2⟩⟩

theorem normSq_toI {a : KCBox} (ha : a.WF) :
    toI a.normSq = a.toCBox.normSq ∧ Interval64.KF.WF a.normSq := by
  have hr := square_wf ha.1
  have hi := square_wf ha.2
  exact ⟨by simp [normSq, CBox.normSq, toCBox, add_toI hr hi, square_toI ha.1, square_toI ha.2],
         add_wf hr hi⟩

theorem abs_toI {a : KCBox} (ha : a.WF) :
    toI a.abs = a.toCBox.abs ∧ Interval64.KF.WF a.abs := by
  obtain ⟨heq, hwf⟩ := normSq_toI ha
  exact ⟨by simp [abs, CBox.abs, sqrt_toI hwf, heq], sqrt_wf hwf⟩

theorem hull_toCBox {a b : KCBox} (ha : a.WF) (hb : b.WF) :
    (a.hull b).toCBox = a.toCBox.hull b.toCBox ∧ (a.hull b).WF :=
  ⟨by simp [hull, toCBox, CBox.hull, hull_toI ha.1 hb.1, hull_toI ha.2 hb.2],
   ⟨hull_wf ha.1 hb.1, hull_wf ha.2 hb.2⟩⟩

theorem add_toCBox {a b : KCBox} (ha : a.WF) (hb : b.WF) :
    (a + b).toCBox = a.toCBox + b.toCBox ∧ (a + b).WF :=
  ⟨by show KCBox.toCBox (KCBox.add a b) = CBox.add a.toCBox b.toCBox
      simp [KCBox.add, toCBox, CBox.add, add_toI ha.1 hb.1, add_toI ha.2 hb.2],
   ⟨add_wf ha.1 hb.1, add_wf ha.2 hb.2⟩⟩

theorem sub_toCBox {a b : KCBox} (ha : a.WF) (hb : b.WF) :
    (a - b).toCBox = a.toCBox - b.toCBox ∧ (a - b).WF :=
  ⟨by show KCBox.toCBox (KCBox.sub a b) = CBox.sub a.toCBox b.toCBox
      simp [KCBox.sub, toCBox, CBox.sub, sub_toI ha.1 hb.1, sub_toI ha.2 hb.2],
   ⟨sub_wf ha.1 hb.1, sub_wf ha.2 hb.2⟩⟩

theorem mul_toCBox {a b : KCBox} (ha : a.WF) (hb : b.WF) :
    (a * b).toCBox = a.toCBox * b.toCBox ∧ (a * b).WF := by
  have h1 := mul_wf ha.1 hb.1
  have h2 := mul_wf ha.2 hb.2
  have h3 := mul_wf ha.1 hb.2
  have h4 := mul_wf ha.2 hb.1
  refine ⟨?_, ⟨sub_wf h1 h2, add_wf h3 h4⟩⟩
  show KCBox.toCBox (KCBox.mul a b) = CBox.mul a.toCBox b.toCBox
  simp [KCBox.mul, toCBox, CBox.mul, sub_toI h1 h2, add_toI h3 h4,
    mul_toI ha.1 hb.1, mul_toI ha.2 hb.2, mul_toI ha.1 hb.2, mul_toI ha.2 hb.1]

theorem sq_toCBox {a : KCBox} (ha : a.WF) :
    a.sq.toCBox = a.toCBox.sq ∧ a.sq.WF := by
  have h1 := square_wf ha.1
  have h2 := square_wf ha.2
  have h3 := mul_wf ha.1 ha.2
  refine ⟨?_, ⟨sub_wf h1 h2, mul_wf kTwo_toI.2 h3⟩⟩
  simp [sq, toCBox, CBox.sq, sub_toI h1 h2, square_toI ha.1, square_toI ha.2,
    mul_toI kTwo_toI.2 h3, kTwo_toI.1, mul_toI ha.1 ha.2]

theorem inv_toCBox {a : KCBox} (ha : a.WF) :
    a⁻¹.toCBox = a.toCBox⁻¹ ∧ a⁻¹.WF := by
  obtain ⟨hd, hdw⟩ := normSq_toI ha
  have hni := neg_wf ha.2
  refine ⟨?_, ⟨div_wf ha.1 hdw, div_wf hni hdw⟩⟩
  show KCBox.toCBox (KCBox.inv a) = CBox.inv a.toCBox
  simp [KCBox.inv, toCBox, CBox.inv, div_toI ha.1 hdw, div_toI hni hdw, neg_toI ha.2, hd]

theorem div_toCBox {a b : KCBox} (ha : a.WF) (hb : b.WF) :
    (a / b).toCBox = a.toCBox / b.toCBox ∧ (a / b).WF := by
  obtain ⟨hd, hdw⟩ := normSq_toI hb
  have h1 := mul_wf ha.1 hb.1
  have h2 := mul_wf ha.2 hb.2
  have h3 := mul_wf ha.2 hb.1
  have h4 := mul_wf ha.1 hb.2
  have hnum1 := add_wf h1 h2
  have hnum2 := sub_wf h3 h4
  refine ⟨?_, ⟨div_wf hnum1 hdw, div_wf hnum2 hdw⟩⟩
  show KCBox.toCBox (KCBox.div a b) = CBox.div a.toCBox b.toCBox
  simp [KCBox.div, toCBox, CBox.div, div_toI hnum1 hdw, div_toI hnum2 hdw,
    add_toI h1 h2, sub_toI h3 h4,
    mul_toI ha.1 hb.1, mul_toI ha.2 hb.2, mul_toI ha.2 hb.1, mul_toI ha.1 hb.2, hd]

theorem npow_toCBox {a : KCBox} (ha : a.WF) :
    ∀ n : ℕ, (a.npow n).toCBox = a.toCBox.npow n ∧ (a.npow n).WF
  | 0 => by simpa [npow, CBox.npow] using one_toCBox
  | 1 => by unfold npow CBox.npow; exact ⟨rfl, ha⟩
  | n + 2 => by
    have hlt : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
    obtain ⟨ihEq, ihWf⟩ := npow_toCBox ha ((n + 2) / 2)
    obtain ⟨sqEq, sqWf⟩ := sq_toCBox ihWf
    unfold npow CBox.npow
    split
    · exact ⟨by rw [sqEq, ihEq], sqWf⟩
    · obtain ⟨mEq, mWf⟩ := mul_toCBox sqWf ha
      exact ⟨by rw [mEq, sqEq, ihEq], mWf⟩

theorem zpow_toCBox {a : KCBox} (ha : a.WF) :
    ∀ k : ℤ, (a.zpow k).toCBox = a.toCBox.zpow k ∧ (a.zpow k).WF
  | .ofNat n => npow_toCBox ha n
  | .negSucc n => by
    obtain ⟨pEq, pWf⟩ := npow_toCBox ha (n + 1)
    obtain ⟨iEq, iWf⟩ := inv_toCBox pWf
    exact ⟨by show (a.npow (n + 1))⁻¹.toCBox = (a.toCBox.npow (n + 1))⁻¹; rw [iEq, pEq], iWf⟩

theorem cexp_toCBox {a : KCBox} (ha : a.WF) :
    a.cexp.toCBox = a.toCBox.cexp ∧ a.cexp.WF := by
  obtain ⟨hex, hexw⟩ := exp_toI ha.1
  obtain ⟨hcos, hcosw⟩ := cos_toI ha.2
  obtain ⟨hsin, hsinw⟩ := sin_toI ha.2
  exact ⟨by simp [cexp, toCBox, CBox.cexp, mul_toI hexw hcosw, mul_toI hexw hsinw, hex, hcos, hsin],
         ⟨mul_wf hexw hcosw, mul_wf hexw hsinw⟩⟩

theorem csin_toCBox {a : KCBox} (ha : a.WF) :
    a.csin.toCBox = a.toCBox.csin ∧ a.csin.WF := by
  obtain ⟨hsin, hsinw⟩ := sin_toI ha.1
  obtain ⟨hcos, hcosw⟩ := cos_toI ha.1
  obtain ⟨hcosh, hcoshw⟩ := cosh_toI ha.2
  obtain ⟨hsinh, hsinhw⟩ := sinh_toI ha.2
  exact ⟨by simp [csin, toCBox, CBox.csin, mul_toI hsinw hcoshw, mul_toI hcosw hsinhw,
            hsin, hcos, hcosh, hsinh],
         ⟨mul_wf hsinw hcoshw, mul_wf hcosw hsinhw⟩⟩

theorem ccos_toCBox {a : KCBox} (ha : a.WF) :
    a.ccos.toCBox = a.toCBox.ccos ∧ a.ccos.WF := by
  obtain ⟨hsin, hsinw⟩ := sin_toI ha.1
  obtain ⟨hcos, hcosw⟩ := cos_toI ha.1
  obtain ⟨hcosh, hcoshw⟩ := cosh_toI ha.2
  obtain ⟨hsinh, hsinhw⟩ := sinh_toI ha.2
  have hmul := mul_wf hsinw hsinhw
  exact ⟨by simp [ccos, toCBox, CBox.ccos, mul_toI hcosw hcoshw, neg_toI hmul, mul_toI hsinw hsinhw,
            hsin, hcos, hcosh, hsinh],
         ⟨mul_wf hcosw hcoshw, neg_wf hmul⟩⟩

theorem ctan_toCBox {a : KCBox} (ha : a.WF) :
    a.ctan.toCBox = a.toCBox.ctan ∧ a.ctan.WF := by
  obtain ⟨hs, hsw⟩ := csin_toCBox ha
  obtain ⟨hc, hcw⟩ := ccos_toCBox ha
  obtain ⟨hd, hdw⟩ := div_toCBox hsw hcw
  exact ⟨by show (a.csin / a.ccos).toCBox = a.toCBox.csin / a.toCBox.ccos; rw [hd, hs, hc], hdw⟩

theorem csinh_toCBox {a : KCBox} (ha : a.WF) :
    a.csinh.toCBox = a.toCBox.csinh ∧ a.csinh.WF := by
  obtain ⟨hsinh, hsinhw⟩ := sinh_toI ha.1
  obtain ⟨hcosh, hcoshw⟩ := cosh_toI ha.1
  obtain ⟨hcos, hcosw⟩ := cos_toI ha.2
  obtain ⟨hsin, hsinw⟩ := sin_toI ha.2
  exact ⟨by simp [csinh, toCBox, CBox.csinh, mul_toI hsinhw hcosw, mul_toI hcoshw hsinw,
            hsinh, hcosh, hcos, hsin],
         ⟨mul_wf hsinhw hcosw, mul_wf hcoshw hsinw⟩⟩

theorem ccosh_toCBox {a : KCBox} (ha : a.WF) :
    a.ccosh.toCBox = a.toCBox.ccosh ∧ a.ccosh.WF := by
  obtain ⟨hsinh, hsinhw⟩ := sinh_toI ha.1
  obtain ⟨hcosh, hcoshw⟩ := cosh_toI ha.1
  obtain ⟨hcos, hcosw⟩ := cos_toI ha.2
  obtain ⟨hsin, hsinw⟩ := sin_toI ha.2
  exact ⟨by simp [ccosh, toCBox, CBox.ccosh, mul_toI hcoshw hcosw, mul_toI hsinhw hsinw,
            hsinh, hcosh, hcos, hsin],
         ⟨mul_wf hcoshw hcosw, mul_wf hsinhw hsinw⟩⟩

theorem ctanh_toCBox {a : KCBox} (ha : a.WF) :
    a.ctanh.toCBox = a.toCBox.ctanh ∧ a.ctanh.WF := by
  obtain ⟨hs, hsw⟩ := csinh_toCBox ha
  obtain ⟨hc, hcw⟩ := ccosh_toCBox ha
  obtain ⟨hd, hdw⟩ := div_toCBox hsw hcw
  exact ⟨by show (a.csinh / a.ccosh).toCBox = a.toCBox.csinh / a.toCBox.ccosh; rw [hd, hs, hc], hdw⟩

theorem carg_toI {a : KCBox} (ha : a.WF) :
    toI a.carg = a.toCBox.carg ∧ Interval64.KF.WF a.carg := by
  unfold carg CBox.carg
  have eNan : anyNan a.toCBox.im a.toCBox.re = KI.anyNan a.im a.re := anyNan_toI ha.2 ha.1
  have e1 : decide (a.toCBox.re.hi < 0) = lt a.re.hi 0 := by
    show decide (toF a.re.hi < 0) = _; rw [← toF_zero, lt_toF ha.1.2 zero_lt]
  have e2 : decide (a.toCBox.im.lo < 0) = lt a.im.lo 0 := by
    show decide (toF a.im.lo < 0) = _; rw [← toF_zero, lt_toF ha.2.1 zero_lt]
  rw [eNan]
  cases KI.anyNan a.im a.re
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    by_cases h1 : a.toCBox.re.hi < 0
    · have h1' : lt a.re.hi 0 = true := by rw [← e1]; exact decide_eq_true h1
      simp only [h1, h1', Bool.cond_true, ↓reduceIte]
      by_cases h2 : a.toCBox.im.lo < 0
      · have h2' : lt a.im.lo 0 = true := by rw [← e2]; exact decide_eq_true h2
        simp only [h2, h2', Bool.cond_true, ↓reduceIte]
        exact atan2K_toI ha.2 ha.1
      · have h2' : lt a.im.lo 0 = false := by rw [← e2]; exact decide_eq_false h2
        simp only [h2, h2', Bool.cond_false, ↓reduceIte]
        have hmul := mul_wf ha.2 (inv_wf ha.1)
        have hat := atan_toI hmul
        refine ⟨?_, add_wf hat.2 pi_toI.2⟩
        rw [add_toI hat.2 pi_toI.2, hat.1, mul_toI ha.2 (inv_wf ha.1), inv_toI ha.1, pi_toI.1]
        rfl
    · have h1' : lt a.re.hi 0 = false := by rw [← e1]; exact decide_eq_false h1
      simp only [h1, h1', Bool.cond_false, ↓reduceIte]
      exact atan2K_toI ha.2 ha.1
  · simp only [Bool.cond_true, ite_true]; exact ⟨toI_invalid, wf_invalid⟩
theorem clog_toCBox {a : KCBox} (ha : a.WF) :
    a.clog.toCBox = a.toCBox.clog ∧ a.clog.WF := by
  obtain ⟨hns, hnsw⟩ := normSq_toI ha
  obtain ⟨hl, hlw⟩ := log_toI hnsw
  obtain ⟨harg, hargw⟩ := carg_toI ha
  exact ⟨by simp [clog, toCBox, CBox.clog, div_toI hlw kTwo_toI.2, hl, hns, kTwo_toI.1, harg],
         ⟨div_wf hlw kTwo_toI.2, hargw⟩⟩

theorem csqrt_toCBox {a : KCBox} (ha : a.WF) :
    a.csqrt.toCBox = a.toCBox.csqrt ∧ a.csqrt.WF := by
  obtain ⟨hr, hrw⟩ := abs_toI ha
  have haddw := add_wf hrw ha.1
  have hsubw := sub_wf hrw ha.1
  have hduw := div_wf haddw kTwo_toI.2
  have hdvw := div_wf hsubw kTwo_toI.2
  have huw := sqrt_wf hduw
  have hvw := sqrt_wf hdvw
  have hu_eq : toI (KI.sqrt (KI.div (KI.add a.abs a.re) kTwo)) =
      Interval64.sqrt ((a.toCBox.abs + a.toCBox.re) / (2 : Interval64)) := by
    simp [toCBox, sqrt_toI hduw, div_toI haddw kTwo_toI.2, add_toI hrw ha.1, hr, kTwo_toI.1]
  have hv_eq : toI (KI.sqrt (KI.div (KI.sub a.abs a.re) kTwo)) =
      Interval64.sqrt ((a.toCBox.abs - a.toCBox.re) / (2 : Interval64)) := by
    simp [toCBox, sqrt_toI hdvw, div_toI hsubw kTwo_toI.2, sub_toI hrw ha.1, hr, kTwo_toI.1]
  unfold csqrt CBox.csqrt
  dsimp only
  have eNan : anyNan a.toCBox.im a.toCBox.re = KI.anyNan a.im a.re := anyNan_toI ha.2 ha.1
  have e1 : decide (a.toCBox.im.lo < 0) = lt a.im.lo 0 := by
    show decide (toF a.im.lo < 0) = _; rw [← toF_zero, lt_toF ha.2.1 zero_lt]
  have e2 : decide (a.toCBox.im.hi < 0) = lt a.im.hi 0 := by
    show decide (toF a.im.hi < 0) = _; rw [← toF_zero, lt_toF ha.2.2 zero_lt]
  rw [eNan]
  cases KI.anyNan a.im a.re
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    by_cases h1 : a.toCBox.im.lo < 0
    · have h1' : lt a.im.lo 0 = true := by rw [← e1]; exact decide_eq_true h1
      simp only [h1, h1', Bool.cond_true, ↓reduceIte]
      by_cases h2 : a.toCBox.im.hi < 0
      · have h2' : lt a.im.hi 0 = true := by rw [← e2]; exact decide_eq_true h2
        simp only [h2, h2', Bool.cond_true, ↓reduceIte]
        refine ⟨?_, ⟨huw, neg_wf hvw⟩⟩
        simp only [toCBox, hu_eq, neg_toI hvw, hv_eq]
      · have h2' : lt a.im.hi 0 = false := by rw [← e2]; exact decide_eq_false h2
        simp only [h2, h2', Bool.cond_false, ↓reduceIte]
        refine ⟨?_, ⟨huw, hull_wf (neg_wf hvw) hvw⟩⟩
        simp only [toCBox, hu_eq, hull_toI (neg_wf hvw) hvw, neg_toI hvw, hv_eq]
    · have h1' : lt a.im.lo 0 = false := by rw [← e1]; exact decide_eq_false h1
      simp only [h1, h1', Bool.cond_false, ↓reduceIte]
      refine ⟨?_, ⟨huw, hvw⟩⟩
      simp only [toCBox, hu_eq, hv_eq]
  · simp only [Bool.cond_true, ite_true]; exact whole_toCBox
theorem cpow_toCBox {a b : KCBox} (ha : a.WF) (hb : b.WF) :
    (a.cpow b).toCBox = a.toCBox.cpow b.toCBox ∧ (a.cpow b).WF := by
  obtain ⟨hl, hlw⟩ := clog_toCBox ha
  obtain ⟨hm, hmw⟩ := mul_toCBox hb hlw
  obtain ⟨he, hew⟩ := cexp_toCBox hmw
  exact ⟨by simp [cpow, CBox.cpow, he, hm, hl], hew⟩

/-! ### `decide +kernel` extraction helpers on `KCBox` -/

/-- Check `rlo < re < rhi ∧ ilo < im < ihi` on a kernel complex box. -/
def inOpenRect (b : KCBox) (rlo rhi ilo ihi : ℚ) : Bool :=
  match b with
  | ⟨⟨brlo, brhi⟩, ⟨bilo, bihi⟩⟩ =>
    gGt (KI.ofRat rlo).hi ⟨brlo, brhi⟩ && gLt (KI.ofRat rhi).lo ⟨brlo, brhi⟩ &&
    gGt (KI.ofRat ilo).hi ⟨bilo, bihi⟩ && gLt (KI.ofRat ihi).lo ⟨bilo, bihi⟩

/-- Check `rlo ≤ re ≤ rhi ∧ ilo ≤ im ≤ ihi` on a kernel complex box. -/
def inClosedRect (b : KCBox) (rlo rhi ilo ihi : ℚ) : Bool :=
  match b with
  | ⟨⟨brlo, brhi⟩, ⟨bilo, bihi⟩⟩ =>
    gGe (KI.ofRat rlo).hi ⟨brlo, brhi⟩ && gLe (KI.ofRat rhi).lo ⟨brlo, brhi⟩ &&
    gGe (KI.ofRat ilo).hi ⟨bilo, bihi⟩ && gLe (KI.ofRat ihi).lo ⟨bilo, bihi⟩

theorem re_lt_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gLt (KI.ofRat c).lo b.re = true) : z.re < (c : ℝ) :=
  gLt_sound c b.re hb.1 h z.re hz.1

theorem re_le_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gLe (KI.ofRat c).lo b.re = true) : z.re ≤ (c : ℝ) :=
  gLe_sound c b.re hb.1 h z.re hz.1

theorem re_gt_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gGt (KI.ofRat c).hi b.re = true) : (c : ℝ) < z.re :=
  gGt_sound c b.re hb.1 h z.re hz.1

theorem re_ge_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gGe (KI.ofRat c).hi b.re = true) : (c : ℝ) ≤ z.re :=
  gGe_sound c b.re hb.1 h z.re hz.1

theorem im_lt_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gLt (KI.ofRat c).lo b.im = true) : z.im < (c : ℝ) :=
  gLt_sound c b.im hb.2 h z.im hz.2

theorem im_le_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gLe (KI.ofRat c).lo b.im = true) : z.im ≤ (c : ℝ) :=
  gLe_sound c b.im hb.2 h z.im hz.2

theorem im_gt_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gGt (KI.ofRat c).hi b.im = true) : (c : ℝ) < z.im :=
  gGt_sound c b.im hb.2 h z.im hz.2

theorem im_ge_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gGe (KI.ofRat c).hi b.im = true) : (c : ℝ) ≤ z.im :=
  gGe_sound c b.im hb.2 h z.im hz.2

theorem openRect_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox)
    {rlo rhi ilo ihi : ℚ} (h : b.inOpenRect rlo rhi ilo ihi = true) :
    (rlo : ℝ) < z.re ∧ z.re < (rhi : ℝ) ∧ (ilo : ℝ) < z.im ∧ z.im < (ihi : ℝ) := by
  rcases b with ⟨⟨brlo, brhi⟩, ⟨bilo, bihi⟩⟩
  simp only [inOpenRect, Bool.and_eq_true] at h
  exact ⟨re_gt_of_K hb hz h.1.1.1, re_lt_of_K hb hz h.1.1.2,
         im_gt_of_K hb hz h.1.2, im_lt_of_K hb hz h.2⟩

theorem closedRect_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox)
    {rlo rhi ilo ihi : ℚ} (h : b.inClosedRect rlo rhi ilo ihi = true) :
    (rlo : ℝ) ≤ z.re ∧ z.re ≤ (rhi : ℝ) ∧ (ilo : ℝ) ≤ z.im ∧ z.im ≤ (ihi : ℝ) := by
  rcases b with ⟨⟨brlo, brhi⟩, ⟨bilo, bihi⟩⟩
  simp only [inClosedRect, Bool.and_eq_true] at h
  exact ⟨re_ge_of_K hb hz h.1.1.1, re_le_of_K hb hz h.1.1.2,
         im_ge_of_K hb hz h.1.2, im_le_of_K hb hz h.2⟩

theorem abs_lt_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gLt (KI.ofRat c).lo b.abs = true) : ‖z‖ < (c : ℝ) := by
  obtain ⟨heq, hwf⟩ := abs_toI hb
  exact gLt_sound c b.abs hwf h ‖z‖ (heq ▸ CBox.abs_mem hz)

theorem abs_gt_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gGt (KI.ofRat c).hi b.abs = true) : (c : ℝ) < ‖z‖ := by
  obtain ⟨heq, hwf⟩ := abs_toI hb
  exact gGt_sound c b.abs hwf h ‖z‖ (heq ▸ CBox.abs_mem hz)

theorem ne_zero_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox)
    (h : kiIsPos b.normSq = true) : z ≠ 0 := by
  obtain ⟨heq, hwf⟩ := normSq_toI hb
  have hpos : 0 < Complex.normSq z := pos_of_kiIsPos hwf (heq ▸ CBox.normSq_mem hz) h
  exact (Complex.normSq_pos).1 hpos


/-- Point box enclosing `(Real.pi : ℂ)`. -/
def pi : KCBox := ofReal KI.pi

theorem pi_toCBox : KCBox.pi.toCBox = CBox.ofReal Interval64.pi ∧ KCBox.pi.WF := by
  have hpi := pi_toI
  obtain ⟨heq, hwf⟩ := ofReal_toCBox hpi.2
  exact ⟨by rwa [hpi.1] at heq, hwf⟩

theorem abs_le_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gLe (KI.ofRat c).lo b.abs = true) : ‖z‖ ≤ (c : ℝ) := by
  obtain ⟨heq, hwf⟩ := abs_toI hb
  exact gLe_sound c b.abs hwf h ‖z‖ (heq ▸ CBox.abs_mem hz)

theorem abs_ge_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gGe (KI.ofRat c).hi b.abs = true) : (c : ℝ) ≤ ‖z‖ := by
  obtain ⟨heq, hwf⟩ := abs_toI hb
  exact gGe_sound c b.abs hwf h ‖z‖ (heq ▸ CBox.abs_mem hz)

theorem carg_lt_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gLt (KI.ofRat c).lo b.carg = true) : Complex.arg z < (c : ℝ) := by
  obtain ⟨heq, hwf⟩ := carg_toI hb
  exact gLt_sound c b.carg hwf h (Complex.arg z) (heq ▸ CBox.carg_mem hz)

theorem carg_gt_of_K {b : KCBox} (hb : b.WF) {z : ℂ} (hz : z ∈ b.toCBox) {c : ℚ}
    (h : gGt (KI.ofRat c).hi b.carg = true) : (c : ℝ) < Complex.arg z := by
  obtain ⟨heq, hwf⟩ := carg_toI hb
  exact gGt_sound c b.carg hwf h (Complex.arg z) (heq ▸ CBox.carg_mem hz)

end KCBox

end RealFP
