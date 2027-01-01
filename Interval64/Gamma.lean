/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Directed-rounding enclosures for the Gamma function `Γ(x)` and log-Gamma `log Γ(x)`
(binary64), Mathlib-free core.

Logical model (kernel-visible):
* Exact Stirling series bounds `S_6(y) ≤ g(y) ≤ S_7(y)` for `y > 0`, where
  `g(y) = log Γ(y) - ((y - 1/2) log y - y + (1/2) log(2π))`, proved against Mathlib's
  `Real.Gamma` in `RealFPMathlib/Extensions/Gamma.lean`.
* Argument shift `Γ(x) = Γ(x + k) / ∏_{j<k} (x + j)` to `y = x + k ≥ 16` (for `x > 0`)
  and to `(0, 1)` for negative non-integers `x < 0, x ∉ ℤ`.
* Interval evaluation `lgammaK` / `gammaK` uses exact monotonicity on `(0, 1]` and `[2, ∞)`,
  convexity + secant-slope tangent bounds across the minimum in `(1, 2)`, and recurrence
  avoiding integer poles for negative non-integer intervals.

Runtime: directed-rounding C kernels in `c/iv64_transc.c`, attached with `@[iv64_by]`.
-/
import Interval64.Transc
import Interval64.Kernel.Interval

namespace Interval64.Gamma

open Interval64.Spec Interval64.Transc Interval64.KF

/-! ## Dyadic constants and Stirling series bounds -/

/-- Lower bound of `(1/2) * log (2π)` (64-bit dyadic). -/
def halfLogTwoPiLo : Rat := mkDyadic 16951423941496644916 64

/-- Upper bound of `(1/2) * log (2π)` (64-bit dyadic). -/
def halfLogTwoPiHi : Rat := mkDyadic 16951423941496644917 64

/-- Fixed-point product lower bound for nonnegative integers scaled by `2^p`. -/
def fpMulLo (a b : Nat) (p : Nat) : Nat := (a * b) / (2 ^ p)

/-- Fixed-point product upper bound for nonnegative integers scaled by `2^p`. -/
def fpMulHi (a b : Nat) (p : Nat) : Nat := (a * b + (2 ^ p - 1)) / (2 ^ p)

/-- Fixed-point `⌊num / den⌋` for `num, den : Nat`. -/
def natDivLo (a b : Nat) : Nat := a / b

/-- Fixed-point `⌈num / den⌉` for `num, den : Nat` (`b > 0`). -/
def natDivHi (a b : Nat) : Nat := (a + b - 1) / b

/-- Rigorous rational enclosure `(sLo, sHi)` with `sLo ≤ S_6(y)` and `S_7(y) ≤ sHi`
for `y > 0`, computed in `p`-bit fixed-point arithmetic (zero denominator growth). -/
def stirlingBounds (y : Rat) (p : Nat) : Rat × Rat :=
  if y ≤ 0 then (0, 0)  else
    let scale := 2 ^ p
    let yNum := y.num.toNat
    let yDen := y.den
    -- u = 1/y = yDen / yNum in [uLo, uHi] / 2^p
    let uLo := natDivLo (yDen * scale) yNum
    let uHi := natDivHi (yDen * scale) yNum
    let u2Lo := fpMulLo uLo uLo p
    let u2Hi := fpMulHi uHi uHi p
    let u3Lo := fpMulLo u2Lo uLo p
    let u3Hi := fpMulHi u2Hi uHi p
    let u5Lo := fpMulLo u3Lo u2Lo p
    let u5Hi := fpMulHi u3Hi u2Hi p
    let u7Lo := fpMulLo u5Lo u2Lo p
    let u7Hi := fpMulHi u5Hi u2Hi p
    let u9Lo := fpMulLo u7Lo u2Lo p
    let u9Hi := fpMulHi u7Hi u2Hi p
    let u11Lo := fpMulLo u9Lo u2Lo p
    let u11Hi := fpMulHi u9Hi u2Hi p
    let u13Hi := fpMulHi u11Hi u2Hi p
    -- S_6 lower: +u/12 - u^3/360 + u^5/1260 - u^7/1680 + u^9/1188 - 691*u^11/360360
    let sLoInt : Int :=
      (natDivLo uLo 12 : Int)
      - (natDivHi u3Hi 360 : Int)
      + (natDivLo u5Lo 1260 : Int)
      - (natDivHi u7Hi 1680 : Int)
      + (natDivLo u9Lo 1188 : Int)
      - (natDivHi (691 * u11Hi) 360360 : Int)
    -- S_7 upper: +u/12 - u^3/360 + u^5/1260 - u^7/1680 + u^9/1188 - 691*u^11/360360 + u^13/156
    let sHiInt : Int :=
      (natDivHi uHi 12 : Int)
      - (natDivLo u3Lo 360 : Int)
      + (natDivHi u5Hi 1260 : Int)
      - (natDivLo u7Lo 1680 : Int)
      + (natDivHi u9Hi 1188 : Int)
      - (natDivLo (691 * u11Lo) 360360 : Int)
      + (natDivHi u13Hi 156 : Int)
    (mkDyadic sLoInt p, mkDyadic sHiInt p)

/-- Rising product `∏_{j=0}^{k-1} (q + j)`. -/
def risingProd (q : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => risingProd q k * (q + k)

/-- Shift count `k` so that `q + k ≥ ymin`. -/
def shiftCount (q : Rat) (ymin : Nat := 16) : Nat :=
  if q < ymin then (ymin - q.floor).toNat else 0

/-- Fast rational enclosure of `exp q` for any rational `q`, splitting
`q = m₀ + m₁ / 2^20 + r` with `m₀ : ℤ`, `0 ≤ m₁ < 2^20`, `0 ≤ r < 2^-20`
so `Transc.expBounds` never sees a large numerator and `r` hits the `s = 0` fast path. -/
def expSplitBounds (q : Rat) (p : Nat) : Rat × Rat :=
  let m0 : Int := q.floor
  let f : Rat := q - (m0 : Rat)
  let m1 : Int := (f * (2 ^ 20 : Rat)).floor
  let q1 : Rat := (m1 : Rat) / (2 ^ 20 : Rat)
  let r : Rat := f - q1
  let (aLo, aHi) := expBounds (m0 : Rat) p
  let (bLo, bHi) := expBounds q1 p
  let (cLo, cHi) := expBounds r p
  let lo0 := if aLo < 0 then 0 else aLo
  let lo1 := if bLo < 0 then 0 else bLo
  let lo2 := if cLo < 0 then 0 else cLo
  let hi0 := if aHi < 0 then 0 else aHi
  let hi1 := if bHi < 0 then 0 else bHi
  let hi2 := if cHi < 0 then 0 else cHi
  (lo0 * lo1 * lo2, hi0 * hi1 * hi2)

/-- Rational enclosure `(lo, hi)` with `lo ≤ log Γ(y) ≤ hi` for `y ≥ 1` using Stirling `S_6/S_7`. -/
def lgammaStirlingBounds (y : Rat) (p : Nat) : Rat × Rat :=
  let (lyLo, lyHi) := logBounds y p
  let (sLo, sHi) := stirlingBounds y p
  let ym := y - (1 : Rat) / 2
  let lo := ym * lyLo - y + halfLogTwoPiLo + sLo
  let hi := ym * lyHi - y + halfLogTwoPiHi + sHi
  (lo, hi)

/-- Rational enclosure `(lo, hi)` with `lo ≤ log Γ(q) ≤ hi` for `q > 0`. -/
def lgammaPosBounds (q : Rat) (p : Nat) : Rat × Rat :=
  let ymin := if p ≤ 64 then 16 else 16 + p / 2
  let k := shiftCount q ymin
  let y := q + k
  let (lgyLo, lgyHi) := lgammaStirlingBounds y p
  if k = 0 then (lgyLo, lgyHi)
  else
    let prod := risingProd q k
    let (lpLo, lpHi) := logBounds prod p
    (lgyLo - lpHi, lgyHi - lpLo)

/-- Rational enclosure `(lo, hi)` with `lo ≤ Γ(q) ≤ hi` for `q > 0`. -/
def gammaPosBounds (q : Rat) (p : Nat) : Rat × Rat :=
  let ymin := if p ≤ 64 then 16 else 16 + p / 2
  let k := shiftCount q ymin
  let y := q + k
  let (lgyLo, lgyHi) := lgammaStirlingBounds y p
  let pExp := max p 96
  let gyLo := (expSplitBounds lgyLo pExp).1
  let gyHi := (expSplitBounds lgyHi pExp).2
  if k = 0 then (gyLo, gyHi)
  else
    let prod := risingProd q k
    (gyLo / prod, gyHi / prod)

/-- Rational enclosure `(lo, hi)` with `lo ≤ Γ(q) ≤ hi` for negative non-integer `q < 0`.
Returns `none` if `q` is an integer or `q ≥ 0`. -/
def gammaNegBounds (q : Rat) (p : Nat) : Option (Rat × Rat) :=
  if 0 ≤ q then none
  else
    let m : Nat := (-q).ceil.toNat
    let z := q + m
    if z ≤ 0 then none
    else
      let prod := risingProd q m
      if prod = 0 then none
      else
        let (gzLo, gzHi) := gammaPosBounds z p
        if 0 < prod then some (gzLo / prod, gzHi / prod)
        else some (gzHi / prod, gzLo / prod)

/-! ## Binary64 point bounds (kernel spec + C fast path via `@[iv64_by]`) -/

def maxFiniteBits : UInt64 := 0x7fefffffffffffff
def posInfBits : UInt64 := 0x7ff0000000000000
def negInfBits : UInt64 := 0xfff0000000000000
def qNaNBits : UInt64 := 0x7ff8000000000000

/-- Kernel-reducible lower bound of `log Γ(b)` as binary64 bits. -/
def lgammaDownBitsSpec (b : UInt64) : UInt64 :=
  if b == posInfBits then posInfBits
  else match bitsToRat? b with
  | none => qNaNBits
  | some q =>
    if q ≤ 0 then qNaNBits
    else
      let (lo, _) := lgammaPosBounds q 64
      ofRatDown lo

/-- Kernel-reducible upper bound of `log Γ(b)` as binary64 bits. -/
def lgammaUpBitsSpec (b : UInt64) : UInt64 :=
  if b == posInfBits then posInfBits
  else match bitsToRat? b with
  | none => qNaNBits
  | some q =>
    if q ≤ 0 then qNaNBits
    else
      let (_, hi) := lgammaPosBounds q 64
      ofRatUp hi

/-- Kernel-reducible lower bound of `Γ(b)` as binary64 bits. -/
def gammaDownBitsSpec (b : UInt64) : UInt64 :=
  if b == posInfBits then posInfBits
  else match bitsToRat? b with
  | none => qNaNBits
  | some q =>
    if 0 < q then
      if (172 : Rat) ≤ q then maxFiniteBits
      else
        let (lo, _) := gammaPosBounds q 64
        ofRatDown lo
    else if q < (-172 : Rat) then
      if q == (q.floor : Rat) then qNaNBits else negInfBits
    else match gammaNegBounds q 64 with
    | none => qNaNBits
    | some (lo, _) =>
      let r := ofRatDown lo
      if r == posInfBits then maxFiniteBits else r

/-- Kernel-reducible upper bound of `Γ(b)` as binary64 bits. -/
def gammaUpBitsSpec (b : UInt64) : UInt64 :=
  if b == posInfBits then posInfBits
  else match bitsToRat? b with
  | none => qNaNBits
  | some q =>
    if 0 < q then
      if (172 : Rat) ≤ q then posInfBits
      else
        let (_, hi) := gammaPosBounds q 64
        ofRatUp hi
    else if q < (-172 : Rat) then
      if q == (q.floor : Rat) then qNaNBits else posInfBits
    else match gammaNegBounds q 64 with
    | none => qNaNBits
    | some (_, hi) => ofRatUp hi

@[extern "iv64_dir_lgamma_down_bits"] opaque lgammaDownBitsImpl (b : UInt64) : UInt64
@[extern "iv64_dir_lgamma_up_bits"]   opaque lgammaUpBitsImpl   (b : UInt64) : UInt64
@[extern "iv64_dir_tgamma_down_bits"] opaque gammaDownBitsImpl  (b : UInt64) : UInt64
@[extern "iv64_dir_tgamma_up_bits"]   opaque gammaUpBitsImpl    (b : UInt64) : UInt64

/-- Directed lower bound of `log Γ(b)` (kernel: rational Stirling; runtime: C RD kernel). -/
@[iv64_by lgammaDownBitsImpl] def lgammaDownBits (b : UInt64) : UInt64 := lgammaDownBitsSpec b
/-- Directed upper bound of `log Γ(b)` (kernel: rational Stirling; runtime: C RU kernel). -/
@[iv64_by lgammaUpBitsImpl]   def lgammaUpBits   (b : UInt64) : UInt64 := lgammaUpBitsSpec b
/-- Directed lower bound of `Γ(b)` (kernel: rational Stirling; runtime: C RD kernel). -/
@[iv64_by gammaDownBitsImpl]  def gammaDownBits  (b : UInt64) : UInt64 := gammaDownBitsSpec b
/-- Directed upper bound of `Γ(b)` (kernel: rational Stirling; runtime: C RU kernel). -/
@[iv64_by gammaUpBitsImpl]    def gammaUpBits    (b : UInt64) : UInt64 := gammaUpBitsSpec b

/-! ## Kernel interval enclosures `lgammaK` and `gammaK` -/

/-- Pick the larger upper-bound bit pattern (both finite or `+∞`). -/
def maxUpBits (b1 b2 : UInt64) : UInt64 :=
  if b1 == posInfBits || b2 == posInfBits then posInfBits
  else match bitsToRat? b1, bitsToRat? b2 with
  | some q1, some q2 => if q1 ≤ q2 then b2 else b1
  | _, _ => posInfBits

/-- Kernel interval enclosure for `log Γ` on `X = [a, b] ⊂ (0, ∞)`.
Uses exact monotonicity on `(0, 1]` and `[2, ∞)`, and convexity + secant-slope
lower bounds when `X` overlaps `(1, 2)`. Returns `KI.whole` if `X` is not strictly positive. -/
def lgammaK (X : KI) : KI :=
  let a := UInt64.ofNat X.lo
  let b := UInt64.ofNat X.hi
  match bitsToRat? a, bitsToRat? b with
  | some qa, some qb =>
    if !(0 < qa && qa ≤ qb) then KI.whole
    else if qa == qb then
      ⟨(lgammaDownBits a).toNat, (lgammaUpBits a).toNat⟩
    else if (2 : Rat) ≤ qa then
      ⟨(lgammaDownBits a).toNat, (lgammaUpBits b).toNat⟩
    else if qb ≤ (1 : Rat) then
      ⟨(lgammaDownBits b).toNat, (lgammaUpBits a).toNat⟩
    else
      -- [qa, qb] overlaps (1, 2): convex on (0, ∞).
      let hiB := maxUpBits (lgammaUpBits a) (lgammaUpBits b)
      let h := min ((qb - qa) / 4) (qa / 2)
      let a0 := ofRatDown (qa - h)
      let b0 := ofRatUp (qb + h)
      match bitsToRat? a0, bitsToRat? b0,
            bitsToRat? (lgammaDownBits a), bitsToRat? (lgammaUpBits a0),
            bitsToRat? (lgammaDownBits b), bitsToRat? (lgammaUpBits b0) with
      | some qa0, some qb0, some la, some ha0, some lb, some hb0 =>
        if 0 < qa0 && qa0 < qa && qb < qb0 then
          let sL := (la - ha0) / (qa - qa0)
          let sR := (hb0 - lb) / (qb0 - qb)
          let lo1 := la + min 0 sL * (qb - qa)
          let lo2 := lb - max 0 sR * (qb - qa)
          ⟨(ofRatDown (max lo1 lo2)).toNat, hiB.toNat⟩
        else KI.whole
      | _, _, _, _, _, _ => KI.whole
  | _, _ => KI.whole

/-- Product `∏_{j=0}^{m-1} (X + j)` in `KI` arithmetic. -/
def risingProdK (X : KI) : Nat → KI
  | 0 => KI.ofRat 1
  | m + 1 => KI.mul (risingProdK X m) (KI.add X (KI.ofRat m))

/-- Kernel interval enclosure for `Γ` on `X = [a, b]`.
* `0 < a ≤ b`: exact on `(0, 1]` and `[2, ∞)`; `KI.exp (lgammaK X)` across `(1, 2)`.
* `a ≤ b < 0` with `[a, b] ⊂ (-m, -m+1)` (no integer pole, `m ≤ 170`):
  `Γ(X) = Γ(X + m) / ∏_{j<m} (X + j)`.
* Otherwise (contains `0`, negative integer pole, `NaN`, or `±∞`): `KI.whole`. -/
def gammaK (X : KI) : KI :=
  let a := UInt64.ofNat X.lo
  let b := UInt64.ofNat X.hi
  match bitsToRat? a, bitsToRat? b with
  | some qa, some qb =>
    if !(qa ≤ qb) then KI.whole
    else if 0 < qa then
      if qa == qb then
        ⟨(gammaDownBits a).toNat, (gammaUpBits a).toNat⟩
      else if (2 : Rat) ≤ qa then
        ⟨(gammaDownBits a).toNat, (gammaUpBits b).toNat⟩
      else if qb ≤ (1 : Rat) then
        ⟨(gammaDownBits b).toNat, (gammaUpBits a).toNat⟩
      else
        KI.exp (lgammaK X)
    else if qb < 0 then
      let fa := qa.floor
      let fb := qb.floor
      if fa == fb && (fa : Rat) < qa then
        let m : Nat := (-fa).toNat
        if m == 0 || 170 < m then KI.whole
        else
          let zaBits := ofRatDown (qa + m)
          let zbBits := ofRatUp (qb + m)
          match bitsToRat? zaBits, bitsToRat? zbBits with
          | some qza, some qzb =>
            if 0 < qza && qzb ≤ (1 : Rat) then
              let G := ⟨(gammaDownBits zbBits).toNat, (gammaUpBits zaBits).toNat⟩
              let P := risingProdK X m
              if isNaN P.lo || isNaN P.hi then KI.whole
              else
                match bitsToRat? (UInt64.ofNat P.lo), bitsToRat? (UInt64.ofNat P.hi) with
                | some plo, some phi =>
                  if 0 < plo || phi < 0 then KI.div G P else KI.whole
                | _, _ => KI.whole
            else KI.whole
          | _, _ => KI.whole
      else KI.whole
    else KI.whole
  | _, _ => KI.whole

end Interval64.Gamma

namespace Interval64.Directed

/-- Directed lower bound of `log Γ(a)` (C RD kernel at runtime). -/
def lgammaDown (a : Float) : Float := Float.ofBits (Gamma.lgammaDownBits a.toBits)
/-- Directed upper bound of `log Γ(a)` (C RU kernel at runtime). -/
def lgammaUp   (a : Float) : Float := Float.ofBits (Gamma.lgammaUpBits a.toBits)
/-- Directed lower bound of `Γ(a)` (C RD kernel at runtime). -/
def gammaDown  (a : Float) : Float := Float.ofBits (Gamma.gammaDownBits a.toBits)
/-- Directed upper bound of `Γ(a)` (C RU kernel at runtime). -/
def gammaUp    (a : Float) : Float := Float.ofBits (Gamma.gammaUpBits a.toBits)

end Interval64.Directed

namespace Interval64

/-- Interval enclosure for `log Γ` on `X ⊂ (0, ∞)` (`whole` otherwise). -/
def lgamma (X : Interval64) : Interval64 :=
  if X.lo.isNaN || X.hi.isNaN then whole
  else let Y := Gamma.lgammaK ⟨X.lo.toBits.toNat, X.hi.toBits.toNat⟩; ⟨Float.ofBits (UInt64.ofNat Y.lo), Float.ofBits (UInt64.ofNat Y.hi)⟩

/-- Interval enclosure for `Γ` on `X` (`whole` if `X` contains a pole or NaN). -/
def gamma (X : Interval64) : Interval64 :=
  if X.lo.isNaN || X.hi.isNaN then whole
  else let Y := Gamma.gammaK ⟨X.lo.toBits.toNat, X.hi.toBits.toNat⟩; ⟨Float.ofBits (UInt64.ofNat Y.lo), Float.ofBits (UInt64.ofNat Y.hi)⟩

end Interval64
