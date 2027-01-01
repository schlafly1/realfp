/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Directed-rounding enclosures for Bessel functions of the first kind `J_0(x)`, `J_1(x)`,
and general integer order `J_n(x)` (binary64), Mathlib-free core.

Logical model (kernel-visible):
* Alternating power series
    `J_n(x) = (x / 2)^n * ∑_{k=0}^∞ (-1)^k (x^2 / 4)^k / (k! (n + k)!)`
  evaluated in `p`-bit fixed-point arithmetic (zero denominator growth) with an explicit
  Leibniz alternating-series tail bound for `|x| ≤ 32`, and clamped to `[-1, 1]`.
* For `|x| > 32`, returns the globally sound bound `[-1, 1]`.
* Interval enclosures `besselJ0K` / `besselJ1K` use the midpoint + Mean Value Theorem
  with the global derivative bounds `|J_0'(x)| = |J_1(x)| ≤ 1` and `|J_1'(x)| ≤ 1/2`,
  proved against Mathlib's `Complex.besselJ` in `RealFPMathlib/Extensions/Bessel.lean`.

Runtime: directed-rounding C kernels in `c/iv64_transc.c`, attached with `@[iv64_by]`.
-/
import Interval64.Gamma
import Interval64.Kernel.Interval

namespace Interval64.Bessel

open Interval64.Spec Interval64.Transc Interval64.Gamma Interval64.KF

/-! ## Fixed-point alternating series for `J_n(q)` -/

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Fixed-point alternating series loop computing `(sumLo, sumHi, tailHi)` scaled by `2^p`
for `∑_{k=0}^{K} (-1)^k (u^k / (k! (n+k)!))` and upper bound `tailHi` on `a_{K+1} * 2^p`.
Here `uLo / 2^p ≤ u ≤ uHi / 2^p` with `u = q^2 / 4`. -/
def seriesLoop (n p uLo uHi : Nat) : Nat → Nat → Nat → Nat → Int → Int → Int × Int × Nat
  | 0, _, _, tHi, sLo, sHi => (sLo, sHi, tHi)
  | fuel + 1, k, tLo, tHi, sLo, sHi =>
    let sLo' := if k % 2 == 0 then sLo + (tLo : Int) else sLo - (tHi : Int)
    let sHi' := if k % 2 == 0 then sHi + (tHi : Int) else sHi - (tLo : Int)
    let denom := (k + 1) * (n + k + 1)
    let tLo' := natDivLo (fpMulLo tLo uLo p) denom
    let tHi' := natDivHi (fpMulHi tHi uHi p) denom
    seriesLoop n p uLo uHi fuel (k + 1) tLo' tHi' sLo' sHi'

/-- Number of even-parity terms `K` (returns `K + 1`, an odd step count so last included term
has even index `K`), ensuring `(K + 1) * (n + K + 1) ≥ q^2 / 4`. -/
def besselSteps (q : Rat) : Nat :=
  let a := if q < 0 then -q else q
  let m : Nat := a.ceil.toNat
  let halfK := max 10 (m + 8)
  2 * halfK + 1

/-- Rigorous rational enclosure `(lo, hi)` with `lo ≤ J_n(q) ≤ hi` for any `n : Nat` and `q : Rat`
with `|q| ≤ 32` (returns `(-1, 1)` outside `[-32, 32]`). -/
def besselJnBounds (n : Nat) (q : Rat) (p : Nat := 64) : Rat × Rat :=
  let qa := if q < 0 then -q else q
  if (32 : Rat) < qa then (-1, 1)
  else
    let m : Nat := qa.ceil.toNat
    let p' := p + 4 * m
    let scale := 2 ^ p'
    let u := (q * q) / 4
    let uLo := natDivLo (u.num.toNat * scale) u.den
    let uHi := natDivHi (u.num.toNat * scale) u.den
    let nf := fact n
    let t0Lo := natDivLo scale nf
    let t0Hi := natDivHi scale nf
    let steps := besselSteps q
    let (sLo, sHi, tailHi) := seriesLoop n p' uLo uHi steps 0 t0Lo t0Hi 0 0
    -- Last included index is K = steps - 1 (even); remainder is in [-a_{K+1}, 0].
    let rawLo : Rat := mkDyadic (sLo - (tailHi : Int)) p'
    let rawHi : Rat := mkDyadic sHi p'
    let pref : Rat := (q / 2) ^ n
    let (lo, hi) :=
      if 0 ≤ pref then (pref * rawLo, pref * rawHi)
      else (pref * rawHi, pref * rawLo)
    (max (-1 : Rat) lo, min (1 : Rat) hi)

/-! ## Binary64 point bounds (kernel spec + C fast path via `@[iv64_by]`) -/

def negOneBits : UInt64 := 0xbff0000000000000
def posOneBits : UInt64 := 0x3ff0000000000000

/-- Kernel-reducible lower bound of `J_0(b)` as binary64 bits. -/
def besselJ0DownBitsSpec (b : UInt64) : UInt64 :=
  match bitsToRat? b with
  | none => qNaNBits
  | some q =>
    let qa := if q < 0 then -q else q
    if (32 : Rat) < qa then negOneBits
    else
      let (lo, _) := besselJnBounds 0 q 64
      ofRatDown lo

/-- Kernel-reducible upper bound of `J_0(b)` as binary64 bits. -/
def besselJ0UpBitsSpec (b : UInt64) : UInt64 :=
  match bitsToRat? b with
  | none => qNaNBits
  | some q =>
    let qa := if q < 0 then -q else q
    if (32 : Rat) < qa then posOneBits
    else
      let (_, hi) := besselJnBounds 0 q 64
      ofRatUp hi

/-- Kernel-reducible lower bound of `J_1(b)` as binary64 bits. -/
def besselJ1DownBitsSpec (b : UInt64) : UInt64 :=
  match bitsToRat? b with
  | none => qNaNBits
  | some q =>
    let qa := if q < 0 then -q else q
    if (32 : Rat) < qa then negOneBits
    else
      let (lo, _) := besselJnBounds 1 q 64
      ofRatDown lo

/-- Kernel-reducible upper bound of `J_1(b)` as binary64 bits. -/
def besselJ1UpBitsSpec (b : UInt64) : UInt64 :=
  match bitsToRat? b with
  | none => qNaNBits
  | some q =>
    let qa := if q < 0 then -q else q
    if (32 : Rat) < qa then posOneBits
    else
      let (_, hi) := besselJnBounds 1 q 64
      ofRatUp hi

@[extern "iv64_dir_bessel_j0_down_bits"] opaque besselJ0DownBitsImpl (b : UInt64) : UInt64
@[extern "iv64_dir_bessel_j0_up_bits"]   opaque besselJ0UpBitsImpl   (b : UInt64) : UInt64
@[extern "iv64_dir_bessel_j1_down_bits"] opaque besselJ1DownBitsImpl (b : UInt64) : UInt64
@[extern "iv64_dir_bessel_j1_up_bits"]   opaque besselJ1UpBitsImpl   (b : UInt64) : UInt64

/-- Directed lower bound of `J_0(b)` (kernel: alternating series; runtime: C fixed-point kernel). -/
@[iv64_by besselJ0DownBitsImpl] def besselJ0DownBits (b : UInt64) : UInt64 := besselJ0DownBitsSpec b
/-- Directed upper bound of `J_0(b)` (kernel: alternating series; runtime: C fixed-point kernel). -/
@[iv64_by besselJ0UpBitsImpl]   def besselJ0UpBits   (b : UInt64) : UInt64 := besselJ0UpBitsSpec b
/-- Directed lower bound of `J_1(b)` (kernel: alternating series; runtime: C fixed-point kernel). -/
@[iv64_by besselJ1DownBitsImpl] def besselJ1DownBits (b : UInt64) : UInt64 := besselJ1DownBitsSpec b
/-- Directed upper bound of `J_1(b)` (kernel: alternating series; runtime: C fixed-point kernel). -/
@[iv64_by besselJ1UpBitsImpl]   def besselJ1UpBits   (b : UInt64) : UInt64 := besselJ1UpBitsSpec b

/-! ## Kernel interval enclosures `besselJ0K` and `besselJ1K` -/

/-- `[-1, 1]` as a `KI`. -/
def unitKI : KI := ⟨negOneBits.toNat, posOneBits.toNat⟩

/-- Kernel interval enclosure for `J_0` on `X = [a, b]`.
Uses exact point evaluation when `a = b`, midpoint + MVT with `|J_0'| ≤ 1` on `[-32, 32]`,
and the globally sound bound `[-1, 1]` outside `[-32, 32]`. -/
def besselJ0K (X : KI) : KI :=
  let a := UInt64.ofNat X.lo
  let b := UInt64.ofNat X.hi
  match bitsToRat? a, bitsToRat? b with
  | some qa, some qb =>
    if !(qa ≤ qb) then KI.whole
    else if qa == qb then
      ⟨(besselJ0DownBits a).toNat, (besselJ0UpBits a).toNat⟩
    else if qa < (-32 : Rat) || (32 : Rat) < qb then
      unitKI
    else
      let mb := ofRatDown ((qa + qb) / 2)
      match bitsToRat? mb, bitsToRat? (besselJ0DownBits mb), bitsToRat? (besselJ0UpBits mb) with
      | some qm, some jLo, some jHi =>
        let rad := max (qm - qa) (qb - qm)
        let lo := max (-1 : Rat) (jLo - rad)
        let hi := min (1 : Rat) (jHi + rad)
        ⟨(ofRatDown lo).toNat, (ofRatUp hi).toNat⟩
      | _, _, _ => unitKI
  | _, _ => KI.whole

/-- Kernel interval enclosure for `J_1` on `X = [a, b]`.
Uses exact point evaluation when `a = b`, midpoint + MVT with `|J_1'| ≤ 1/2` on `[-32, 32]`,
and the globally sound bound `[-1, 1]` outside `[-32, 32]`. -/
def besselJ1K (X : KI) : KI :=
  let a := UInt64.ofNat X.lo
  let b := UInt64.ofNat X.hi
  match bitsToRat? a, bitsToRat? b with
  | some qa, some qb =>
    if !(qa ≤ qb) then KI.whole
    else if qa == qb then
      ⟨(besselJ1DownBits a).toNat, (besselJ1UpBits a).toNat⟩
    else if qa < (-32 : Rat) || (32 : Rat) < qb then
      unitKI
    else
      let mb := ofRatDown ((qa + qb) / 2)
      match bitsToRat? mb, bitsToRat? (besselJ1DownBits mb), bitsToRat? (besselJ1UpBits mb) with
      | some qm, some jLo, some jHi =>
        let rad := max (qm - qa) (qb - qm) / 2
        let lo := max (-1 : Rat) (jLo - rad)
        let hi := min (1 : Rat) (jHi + rad)
        ⟨(ofRatDown lo).toNat, (ofRatUp hi).toNat⟩
      | _, _, _ => unitKI
  | _, _ => KI.whole

end Interval64.Bessel

namespace Interval64.Directed

/-- Directed lower bound of `J_0(a)` (C kernel at runtime). -/
def besselJ0Down (a : Float) : Float := Float.ofBits (Bessel.besselJ0DownBits a.toBits)
/-- Directed upper bound of `J_0(a)` (C kernel at runtime). -/
def besselJ0Up   (a : Float) : Float := Float.ofBits (Bessel.besselJ0UpBits a.toBits)
/-- Directed lower bound of `J_1(a)` (C kernel at runtime). -/
def besselJ1Down (a : Float) : Float := Float.ofBits (Bessel.besselJ1DownBits a.toBits)
/-- Directed upper bound of `J_1(a)` (C kernel at runtime). -/
def besselJ1Up   (a : Float) : Float := Float.ofBits (Bessel.besselJ1UpBits a.toBits)

end Interval64.Directed

namespace Interval64

/-- Interval enclosure for `J_0` on `X`. -/
def besselJ0 (X : Interval64) : Interval64 :=
  if X.lo.isNaN || X.hi.isNaN then whole
  else
    let Y := Bessel.besselJ0K ⟨X.lo.toBits.toNat, X.hi.toBits.toNat⟩
    ⟨Float.ofBits (UInt64.ofNat Y.lo), Float.ofBits (UInt64.ofNat Y.hi)⟩

/-- Interval enclosure for `J_1` on `X`. -/
def besselJ1 (X : Interval64) : Interval64 :=
  if X.lo.isNaN || X.hi.isNaN then whole
  else
    let Y := Bessel.besselJ1K ⟨X.lo.toBits.toNat, X.hi.toBits.toNat⟩
    ⟨Float.ofBits (UInt64.ofNat Y.lo), Float.ofBits (UInt64.ofNat Y.hi)⟩

end Interval64
