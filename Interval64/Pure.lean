/-
Pure-Lean directed rounding (`+ - * / sqrt`, both directions) on hardware round-to-nearest `Float`.

No C code and no `fenv`: each result is the round-to-nearest value `s` of the operation, an exact
error term `r` (so that the exact result is `s + r`) obtained with an error-free transformation
(TwoSum for `+`; Dekker/Veltkamp TwoProduct for `*`; residuals `a - q*b` and `x - s*s` for `/` and
`sqrt`), and a one-ulp nudge (`nextUp` / `nextDown` on the bit pattern) in the direction of `r`.

The error-free transformations are exact only in a range of exponents (no overflow in the
Veltkamp split, no underflow of the error term). Outside that range (`|p| < 2^-900`, or an operand
`≥ 2^995`, or `|p| ≥ 2^1020`) the operations fall back to the logical specification
(`Interval64.Directed.*Spec`, software IEEE rounding), which is slow but exact. So every function
here is *equal* to its `*Spec` (checked differentially by `Interval64PureTest`); it is not
merely an enclosure.

These functions are what `@[implemented_by]` uses when the library is built without C
(`lake build -Kbackend=pure`, selected automatically when there is no working C compiler).
-/
import Interval64.Spec

namespace Interval64.Pure

/-- The kernel-visible specifications (copies of `Interval64.Directed.*Spec`, defined here so that
    `Pure` does not depend on `Directed`, which declares the C externs). -/
def addDownS (a b : Float) : Float := Float.ofBits (Spec.addDown a.toBits b.toBits)
def addUpS   (a b : Float) : Float := Float.ofBits (Spec.addUp   a.toBits b.toBits)
def mulDownS (a b : Float) : Float := Float.ofBits (Spec.mulDown a.toBits b.toBits)
def mulUpS   (a b : Float) : Float := Float.ofBits (Spec.mulUp   a.toBits b.toBits)
def divDownS (a b : Float) : Float := Float.ofBits (Spec.divDown a.toBits b.toBits)
def divUpS   (a b : Float) : Float := Float.ofBits (Spec.divUp   a.toBits b.toBits)
def sqrtDownS (a : Float) : Float := Float.ofBits (Spec.sqrtDown a.toBits)
def sqrtUpS   (a : Float) : Float := Float.ofBits (Spec.sqrtUp   a.toBits)

/-- Largest finite binary64. -/
def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF
/-- `2^-900`. -/
def lowThr : Float := Float.ofBits 0x07B0000000000000
/-- `2^995`. -/
def opThr : Float := Float.ofBits 0x7E20000000000000
/-- `2^1020`. -/
def hiThr : Float := Float.ofBits 0x7FB0000000000000
/-- `2^27 + 1` (Veltkamp splitter). -/
def splitter : Float := 134217729.0

/-- `nextUp x` on the bit pattern (NaN and `+∞` are fixed points). -/
@[inline] def nextUp (x : Float) : Float :=
  let b := x.toBits
  if x.isNaN || b == 0x7FF0000000000000 then x
  else if b &&& 0x7FFFFFFFFFFFFFFF == 0 then Float.ofBits 1
  else if b >>> 63 == 0 then Float.ofBits (b + 1) else Float.ofBits (b - 1)

/-- `nextDown x` on the bit pattern (NaN and `-∞` are fixed points). -/
@[inline] def nextDown (x : Float) : Float :=
  let b := x.toBits
  if x.isNaN || b == 0xFFF0000000000000 then x
  else if b &&& 0x7FFFFFFFFFFFFFFF == 0 then Float.ofBits 0x8000000000000001
  else if b >>> 63 == 0 then Float.ofBits (b - 1) else Float.ofBits (b + 1)

/-- Result of an overflowed operation (round-to-nearest gave `s = ±∞` from finite operands):
    toward `-∞` a positive overflow gives `maxF`, toward `+∞` a negative one gives `-maxF`. -/
@[inline] def ovfDown (s : Float) : Float := if s > 0 then maxF else s
@[inline] def ovfUp (s : Float) : Float := if s < 0 then -maxF else s

/-! ### addition -/

/-- Exact error `a + b - s` of `s = RN(a+b)` (Knuth TwoSum). Exact when `|s| < 2^1020`; for larger `|s|`
    the intermediate `s - a` can overflow, so `addDown` / `addUp` use the specification there. -/
@[inline] def twoSumErr (a b s : Float) : Float :=
  let bb := s - a
  (a - (s - bb)) + (b - bb)

def addDown (a b : Float) : Float :=
  let s := a + b
  if s.isNaN || s.isInf then
    if a.isInf || b.isInf || s.isNaN then s else ovfDown s
  else if decide (hiThr ≤ Float.abs s) then addDownS a b
  else
    let e := twoSumErr a b s
    if e < 0 then nextDown s
    else if s == 0 && e == 0 && s.toBits == 0 && !(a.toBits == 0 && b.toBits == 0) then
      Float.ofBits 0x8000000000000000
    else s

def addUp (a b : Float) : Float :=
  let s := a + b
  if s.isNaN || s.isInf then
    if a.isInf || b.isInf || s.isNaN then s else ovfUp s
  else if decide (hiThr ≤ Float.abs s) then addUpS a b
  else
    let e := twoSumErr a b s
    if e > 0 then nextUp s else s

def subDown (a b : Float) : Float := addDown a (-b)
def subUp (a b : Float) : Float := addUp a (-b)

/-! ### multiplication -/

@[inline] def splitHi (a : Float) : Float := let c := splitter * a; c - (c - a)

/-- Exact error `a*b - p` of `p = RN(a*b)` (Dekker; exact when no overflow / underflow). -/
@[inline] def twoProdErr (a b p : Float) : Float :=
  let ah := splitHi a
  let al := a - ah
  let bh := splitHi b
  let bl := b - bh
  ((ah * bh - p) + ah * bl + al * bh) + al * bl

/-- The operand/product range in which `twoProdErr` is exact. -/
@[inline] def mulSafe (a b p : Float) : Bool :=
  let ap := Float.abs p
  decide (lowThr ≤ ap) && decide (ap < hiThr) && decide (Float.abs a < opThr) && decide (Float.abs b < opThr)

/-- Directed multiplication, `up = true` toward `+∞`. -/
@[inline] def mulDir (up : Bool) (a b : Float) : Float :=
  let p := a * b
  if p.isNaN then p
  else if p.isInf then
    if a.isInf || b.isInf then p else (if up then ovfUp p else ovfDown p)
  else if mulSafe a b p then
    let e := twoProdErr a b p
    if up then (if e > 0 then nextUp p else p) else (if e < 0 then nextDown p else p)
  else if a == 0 || b == 0 then p
  else if up then mulUpS a b else mulDownS a b

def mulDown (a b : Float) : Float := mulDir false a b
def mulUp (a b : Float) : Float := mulDir true a b

/-! ### division -/

/-- Directed division. With `q = RN(a/b)`, `p + e = q*b` exactly, the residual `r = (a - p) - e`
    is exact and the exact quotient is `q + r/b`. -/
@[inline] def divDir (up : Bool) (a b : Float) : Float :=
  let q := a / b
  if q.isNaN then q
  else if q.isInf then
    if a.isInf || b == 0 then q else (if up then ovfUp q else ovfDown q)
  else if b.isInf || a == 0 then q
  else
    let p := q * b
    if mulSafe q b p && decide (Float.abs a < hiThr) && decide (lowThr ≤ Float.abs a) then
      let e := twoProdErr q b p
      let r := (a - p) - e
      if r == 0 then q
      else
        -- sign of the exact quotient error: sign r * sign b
        let pos := (r > 0) == (b > 0)
        if up then (if pos then nextUp q else q) else (if pos then q else nextDown q)
    else if up then divUpS a b else divDownS a b

def divDown (a b : Float) : Float := divDir false a b
def divUp (a b : Float) : Float := divDir true a b

/-! ### square root -/

@[inline] def sqrtDir (up : Bool) (x : Float) : Float :=
  let s := Float.sqrt x
  if s.isNaN || s.isInf || x == 0 then s
  else
    let p := s * s
    if mulSafe s s p && decide (lowThr ≤ x) && decide (x < hiThr) then
      let e := twoProdErr s s p
      let r := (x - p) - e
      if r == 0 then s
      else if up then (if r > 0 then nextUp s else s) else (if r < 0 then nextDown s else s)
    else if up then sqrtUpS x else sqrtDownS x

def sqrtDown (x : Float) : Float := sqrtDir false x
def sqrtUp (x : Float) : Float := sqrtDir true x

end Interval64.Pure
