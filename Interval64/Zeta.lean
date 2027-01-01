/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Directed-rounding enclosures for the Riemann zeta function `ζ(s)` for real `s > 1`
(binary64), Mathlib-free core.

Logical model (kernel-visible):
* For `1 < s < 25`: Euler–Maclaurin sandwich `EM_4(s, N) ≤ ζ(s) ≤ EM_5(s, N)` with `N = 24`,
  proved against Mathlib's `riemannZeta` in `RealFPMathlib/Extensions/Zeta.lean`.
* For `25 ≤ s < 64`: integral comparison `∑_{n=1}^{7} n^{-s} + 8^{1-s}/(s-1) ≤ ζ(s) ≤ ... + 8^{-s}`.
* For `s ≥ 64`: `1 ≤ ζ(s) ≤ 1 + 2^{-60}`.
* Interval evaluation `zetaK` uses exact antitonicity on `(1, ∞)` and returns `KI.whole`
  if the interval touches or crosses `s ≤ 1` (including the pole at `s = 1`).

Runtime: directed-rounding C kernels in `c/iv64_transc.c`, attached with `@[iv64_by]`.
-/
import Interval64.Transc
import Interval64.Gamma
import Interval64.Kernel.Interval

namespace Interval64.Zeta

open Interval64.Spec Interval64.Transc Interval64.Gamma Interval64.KF

/-! ## Rational enclosures for `n^(-s)` and Euler–Maclaurin bounds for `ζ(s)` -/

/-- Rigorous rational enclosure `(lo, hi)` with `0 ≤ lo ≤ n^(-q) ≤ hi` for `n ≥ 1`, `q > 0`. -/
def rpowNegBounds (n : Nat) (q : Rat) (p : Nat) : Rat × Rat :=
  if n ≤ 1 then (1, 1)
  else
    let (lLo, lHi) := logBounds (n : Rat) p
    let pExp := max p 96
    let eLo := (expSplitBounds (-q * lHi) pExp).1
    let eHi := (expSplitBounds (-q * lLo) pExp).2
    (if eLo < 0 then 0 else eLo, if eHi < 0 then 0 else eHi)

/-- Sum of lower and upper bounds for `∑_{n=1}^{N-1} n^(-q)`. -/
def partialSumBounds (q : Rat) (p : Nat) : Nat → Rat × Rat
  | 0 => (0, 0)
  | 1 => (1, 1)
  | k + 1 =>
    let (sLo, sHi) := partialSumBounds q p k
    let (tLo, tHi) := rpowNegBounds (k + 1) q p
    (sLo + tLo, sHi + tHi)

/-- Exact rational Euler–Maclaurin correction `C_4(q, N)` (lower bound, `k = 1..4`)
and `C_5(q, N)` (upper bound, `k = 1..5`), factored by `N^(-q)`. -/
def emCorrection (q : Rat) (N : Nat) : Rat × Rat :=
  let nr : Rat := (N : Rat)
  let invN := 1 / nr
  let invN2 := invN * invN
  let p1 := q * invN
  let p3 := p1 * (q + 1) * (q + 2) * invN2
  let p5 := p3 * (q + 3) * (q + 4) * invN2
  let p7 := p5 * (q + 5) * (q + 6) * invN2
  let p9 := p7 * (q + 7) * (q + 8) * invN2
  let c4 := p1 / 12 - p3 / 720 + p5 / 30240 - p7 / 1209600
  let c5 := c4 + p9 / 47900160
  (c4, c5)

/-- Rigorous rational enclosure `(lo, hi)` with `lo ≤ ζ(q) ≤ hi` for `q > 1`. -/
def zetaPosBounds (q : Rat) (p : Nat) : Rat × Rat :=
  if q ≤ 1 then (0, 0)
  else if (64 : Rat) ≤ q then
    (1, 1 + mkDyadic 1 60)
  else if (25 : Rat) ≤ q then
    let N : Nat := 8
    let (sLo, sHi) := partialSumBounds q p (N - 1)
    let (vLo, vHi) := rpowNegBounds N q p
    let tailLo := ((N : Rat) * vLo) / (q - 1)
    let tailHi := ((N : Rat) * vHi) / (q - 1)
    (sLo + tailLo, sHi + vHi + tailHi)
  else
    let N : Nat := 24
    let (sLo, sHi) := partialSumBounds q p (N - 1)
    let (vLo, vHi) := rpowNegBounds N q p
    let tailLo := ((N : Rat) * vLo) / (q - 1)
    let tailHi := ((N : Rat) * vHi) / (q - 1)
    let (c4, c5) := emCorrection q N
    let emLo := if 0 ≤ c4 then vLo * c4 else vHi * c4
    let emHi := if 0 ≤ c5 then vHi * c5 else vLo * c5
    (sLo + tailLo + vLo / 2 + emLo, sHi + tailHi + vHi / 2 + emHi)

/-! ## Binary64 point bounds (kernel spec + C fast path via `@[iv64_by]`) -/

/-- Kernel-reducible lower bound of `ζ(b)` as binary64 bits. -/
def zetaDownBitsSpec (b : UInt64) : UInt64 :=
  match bitsToRat? b with
  | none => qNaNBits
  | some q =>
    if q ≤ 1 then qNaNBits
    else
      let (lo, _) := zetaPosBounds q 64
      let r := ofRatDown lo
      if r == posInfBits then maxFiniteBits else r

/-- Kernel-reducible upper bound of `ζ(b)` as binary64 bits. -/
def zetaUpBitsSpec (b : UInt64) : UInt64 :=
  match bitsToRat? b with
  | none => qNaNBits
  | some q =>
    if q ≤ 1 then qNaNBits
    else
      let (_, hi) := zetaPosBounds q 64
      ofRatUp hi

@[extern "iv64_dir_zeta_down_bits"] opaque zetaDownBitsImpl (b : UInt64) : UInt64
@[extern "iv64_dir_zeta_up_bits"]   opaque zetaUpBitsImpl   (b : UInt64) : UInt64

/-- Directed lower bound of `ζ(b)` (kernel: Euler–Maclaurin; runtime: C RD kernel). -/
@[iv64_by zetaDownBitsImpl] def zetaDownBits (b : UInt64) : UInt64 := zetaDownBitsSpec b
/-- Directed upper bound of `ζ(b)` (kernel: Euler–Maclaurin; runtime: C RU kernel). -/
@[iv64_by zetaUpBitsImpl]   def zetaUpBits   (b : UInt64) : UInt64 := zetaUpBitsSpec b

/-! ## Kernel interval enclosure `zetaK` -/

/-- Kernel interval enclosure for `ζ` on `X = [a, b] ⊂ (1, ∞)`.
Uses exact antitonicity on `(1, ∞)`. Returns `KI.whole` if `X` is not strictly
above `1` (including the pole at `s = 1`, `NaN`, or `±∞`). -/
def zetaK (X : KI) : KI :=
  let a := UInt64.ofNat X.lo
  let b := UInt64.ofNat X.hi
  match bitsToRat? a, bitsToRat? b with
  | some qa, some qb =>
    if !(1 < qa && qa ≤ qb) then KI.whole
    else if qa == qb then
      ⟨(zetaDownBits a).toNat, (zetaUpBits a).toNat⟩
    else
      ⟨(zetaDownBits b).toNat, (zetaUpBits a).toNat⟩
  | _, _ => KI.whole

end Interval64.Zeta

namespace Interval64.Directed

/-- Directed lower bound of `ζ(a)` (C RD kernel at runtime). -/
def zetaDown (a : Float) : Float := Float.ofBits (Zeta.zetaDownBits a.toBits)
/-- Directed upper bound of `ζ(a)` (C RU kernel at runtime). -/
def zetaUp   (a : Float) : Float := Float.ofBits (Zeta.zetaUpBits a.toBits)

end Interval64.Directed

namespace Interval64

/-- Interval enclosure for `ζ` on `X ⊂ (1, ∞)` (`whole` otherwise). -/
def zeta (X : Interval64) : Interval64 :=
  if X.lo.isNaN || X.hi.isNaN then whole
  else
    let Y := Zeta.zetaK ⟨X.lo.toBits.toNat, X.hi.toBits.toNat⟩
    ⟨Float.ofBits (UInt64.ofNat Y.lo), Float.ofBits (UInt64.ofNat Y.hi)⟩

end Interval64
