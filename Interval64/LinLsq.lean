/-
Verified least squares and rectangular systems (`docs/LINALG.md`), by Rump's augmented system.

For an interval `p × q` matrix `A` and the scale `α > 0` (a binary64), let
`K = [[α I_p, A], [Aᵀ, 0]]` (`(p+q) × (p+q)`, `augMat α A`). The augmented system
`K [s; x] = [b; 0]` says `α s + A x = b`, `Aᵀ s = 0`: `x` solves the normal equations
`Aᵀ A x = Aᵀ b` (least squares) and `r = b - A x = α s` is the residual. Likewise, for
`A` `m × n` and `K = augMat α Aᵀ = [[α I_n, Aᵀ], [A, 0]]`, the system `K [s; y] = [0; b]` says
`α s + Aᵀ y = 0`, `A s = b`: `s` is the minimum-norm solution of `A s = b`.

Both are one `linCheck` of the square system `K` (no new trusted kernel: `linCheck` and its
C kernel, GPU path and 128-bit variant are reused unchanged). If the check passes, then for every
real `A' ∈ A`, `b' ∈ b`: `K'` is invertible (so `A'` has full column rank, resp. row rank), and the
enclosures contain the (unique) least-squares / minimum-norm solution and the residual.

Untrusted: the scale `α` (an estimate of `σ_min(A) / √2`, rounded to a power of two), the
approximate inverse `R ≈ mid(K)⁻¹` and `Xt` (`mkLinCert`). A poor choice only makes the check fail.

Also here: `gramI A` (an interval enclosure of `A'ᵀ A'`) and `sigMinGt A s` (`σ_min(A') ≥ s`
by positive definiteness of `Gram - t I`, `t ≥ s²`), which bounds `‖A'⁺‖₂ ≤ 1 / s`. The Gram
route squares the condition number (it works to about `cond(A) ≈ 10⁷` in binary64); the
augmented-system check (`lsqCheck`) reaches `cond(A) ≈ 10¹⁵`. Rank certification itself uses
the augmented system (`fullColRankCheck`, `fullRowRankCheck`).
-/
import Interval64.LinSolve


namespace Interval64

namespace IRect

/-- Transpose (entrywise the same intervals). -/
def transpose (A : IRect) : IRect := ofFn A.cols A.rows fun i j => A.get j i

/-- An `m × 1` column from an array of intervals (missing entries are `[0,0]`). -/
def col (v : Array Interval64) : IRect := ofVec v

end IRect

namespace Lin

open Mat

/-- Rump's augmented matrix `[[α I_p, A], [Aᵀ, 0]]` of the `p × q` interval matrix `A`
    (`(p + q) × (p + q)`). -/
def augMat (alpha : Float) (A : IRect) : IMat :=
  IMat.ofFn (A.rows + A.cols) fun i j =>
    if i < A.rows then
      (if j < A.rows then (if i = j then point alpha else zeroI) else A.get i (j - A.rows))
    else
      (if j < A.rows then A.get j (i - A.rows) else zeroI)

/-- Right-hand side `[b; 0_q]` (`(p + q) × 1`) for least squares; `b` is `p × 1`
    (only column `0`, rows `< p`, are read). -/
def lsRhs (p q : Nat) (b : IRect) : IRect :=
  IRect.ofFn (p + q) 1 fun i _ => if i < p then b.get i 0 else zeroI

/-- Right-hand side `[0_n; b]` (`(n + m) × 1`) for the minimum-norm problem of an `m × n`
    matrix; `b` is `m × 1`. -/
def mnRhs (n m : Nat) (b : IRect) : IRect :=
  IRect.ofFn (n + m) 1 fun i _ => if i < n then zeroI else b.get (i - n) 0

/-- The scale is a positive finite float. -/
def alphaOK (alpha : Float) : Bool := decide (0 < alpha) && !alpha.isNaN && !alpha.isInf

/-- **Least-squares check**: `A` is `m × n`, `b` is `m × 1`; the certificate is
    `(R, Xt, D)` for the `(m + n)`-square system `augMat α A`. -/
def lsqCheck (alpha : Float) (A b : IRect) (R Xt D : FloatArray) : Bool :=
  alphaOK alpha && linCheck (augMat alpha A) (lsRhs A.rows A.cols b) R Xt D

/-- **Minimum-norm check**: `A` is `m × n`, `b` is `m × 1`; the system is `augMat α Aᵀ`. -/
def mnCheck (alpha : Float) (A b : IRect) (R Xt D : FloatArray) : Bool :=
  alphaOK alpha && linCheck (augMat alpha A.transpose) (mnRhs A.cols A.rows b) R Xt D

/-- Output of the underlying `linOut` for least squares. -/
def lsqOut (alpha : Float) (A b : IRect) (R Xt D : FloatArray) : FloatArray :=
  linOut (augMat alpha A) (lsRhs A.rows A.cols b) R Xt D

/-- Output of the underlying `linOut` for minimum norm. -/
def mnOut (alpha : Float) (A b : IRect) (R Xt D : FloatArray) : FloatArray :=
  linOut (augMat alpha A.transpose) (mnRhs A.cols A.rows b) R Xt D

/-- Enclosure of the `j`-th least-squares coordinate `x_j` (entry `m + j` of the augmented
    solution). -/
def lsqXEncl (A : IRect) (out : FloatArray) (j : Nat) : Interval64 := enclOf 1 out (A.rows + j) 0

/-- Enclosure of the `i`-th residual `r_i = b_i - (A x)_i = α s_i`. -/
def lsqREncl (alpha : Float) (out : FloatArray) (i : Nat) : Interval64 :=
  point alpha * enclOf 1 out i 0

/-- Enclosure of the `j`-th coordinate of the minimum-norm solution (entry `j` of the
    augmented solution). -/
def mnXEncl (out : FloatArray) (j : Nat) : Interval64 := enclOf 1 out j 0

/-! ### Untrusted: scale, certificate -/

/-- Float Gram matrix `Aᵀ A` of the midpoint (`n × n`, row-major; untrusted). -/
def gramF (A : IRect) : FloatArray :=
  let a := A.midF
  FloatArray.ofFn (A.cols * A.cols) fun p =>
    let i := p / A.cols
    let j := p % A.cols
    (List.range A.rows).foldl (fun s k => s + fget a (k * A.cols + i) * fget a (k * A.cols + j)) 0

/-- Estimated `σ_min(mid A)`, from `‖(AᵀA)⁻¹‖_∞` (untrusted; `0` if it fails). -/
def sigMinEst (A : IRect) : Float :=
  let n := A.cols
  let gi := approxInvF n (gramF A)
  let c := (List.range n).foldl (fun mx i =>
    max mx ((List.range n).foldl (fun s j => s + Float.abs (fget gi (i * n + j))) 0)) 0
  if c.isNaN || c.isInf || c ≤ 0 then 0 else 1 / Float.sqrt c

/-- The power of two nearest to `σ_min / √2` (Rump's choice of scale), or `1`. -/
def chooseAlpha (A : IRect) : Float :=
  let s := sigMinEst A
  if s ≤ 0 then 1
  else
    let k := (Float.log2 (s / 1.4142135623730951)).round
    if k.isNaN || k.isInf then 1
    else Float.scaleB 1 (max (-300 : Int) (min 300 (Float.toInt64 k).toInt))

/-- A certificate for `augMat α A` with right-hand side `rhs`. -/
def lsqCert (alpha : Float) (A : IRect) (rhs : IRect) : LinCert :=
  mkLinCert (augMat alpha A) rhs

/-- Result of a least-squares or minimum-norm solve. -/
structure LsqResult where
  ok : Bool
  alpha : Float
  /-- Enclosures of the solution coordinates. -/
  x : Array Interval64
  /-- Enclosures of the residual `b - A x` (least squares; empty for minimum norm). -/
  r : Array Interval64
  deriving Inhabited

/-- Verified least squares with a fresh certificate and scale `alpha`
    (`ok` ⇒ `lsqCheck` holds). -/
def lsqSolveWith (alpha : Float) (A b : IRect) : LsqResult :=
  let c := lsqCert alpha A (lsRhs A.rows A.cols b)
  let ok := lsqCheck alpha A b c.R c.Xt c.D
  let out := lsqOut alpha A b c.R c.Xt c.D
  ⟨ok, alpha, (Array.range A.cols).map (lsqXEncl A out), (Array.range A.rows).map (lsqREncl alpha out)⟩

/-- Verified least squares: the estimated scale first, then `α = 1`. -/
def lsqSolve (A b : IRect) : LsqResult :=
  let r1 := lsqSolveWith (chooseAlpha A) A b
  if r1.ok then r1 else lsqSolveWith 1 A b

/-- Verified minimum-norm solution with scale `alpha`. -/
def mnSolveWith (alpha : Float) (A b : IRect) : LsqResult :=
  let c := lsqCert alpha A.transpose (mnRhs A.cols A.rows b)
  let ok := mnCheck alpha A b c.R c.Xt c.D
  let out := mnOut alpha A b c.R c.Xt c.D
  ⟨ok, alpha, (Array.range A.cols).map (mnXEncl out), #[]⟩

/-- Verified minimum-norm solution of `A s = b` (`A` is `m × n`, full row rank). -/
def mnSolve (A b : IRect) : LsqResult :=
  let r1 := mnSolveWith (chooseAlpha A.transpose) A b
  if r1.ok then r1 else mnSolveWith 1 A b

/-! ### Rational bounds (for `native_decide` examples) -/

/-- Requested bounds `(j, 0, lo, hi)` on `x_j` hold for the least-squares enclosure. -/
def lsqBoundsOK (A : IRect) (out : FloatArray) (bnds : List Bound) : Bool :=
  boundsOK (A.rows + A.cols) 1 out (bnds.map fun b => (A.rows + b.1, b.2.1, b.2.2.1, b.2.2.2))

/-- `lsqCheck` and rational bounds on `x`, for a given certificate. -/
def lsqCertWithin (alpha : Float) (A b : IRect) (c : LinCert) (bnds : List Bound) : Bool :=
  lsqCheck alpha A b c.R c.Xt c.D && lsqBoundsOK A (lsqOut alpha A b c.R c.Xt c.D) bnds

/-- Bounds on every least-squares solution of every `A' ∈ A`, `b' ∈ b`, with a fresh
    certificate (use with `native_decide`). -/
def lsqWithin (A b : IRect) (bnds : List Bound) : Bool :=
  let alpha := chooseAlpha A
  let c := lsqCert alpha A (lsRhs A.rows A.cols b)
  if lsqCheck alpha A b c.R c.Xt c.D then lsqCertWithin alpha A b c bnds
  else
    let c1 := lsqCert 1 A (lsRhs A.rows A.cols b)
    lsqCertWithin 1 A b c1 bnds

/-- Suggested bounds (outward rationals) for `lsqWithin`. -/
def lsqSuggestBounds (A b : IRect) : List Bound :=
  let r := lsqSolve A b
  (List.range A.cols).map fun j =>
    let e := r.x.getD j ⟨0, 0⟩
    (j, 0, (Spec.bitsToRat? e.lo.toBits).getD 0, (Spec.bitsToRat? e.hi.toBits).getD 0)

/-- Requested bounds `(j, 0, lo, hi)` on `s_j` hold for the minimum-norm enclosure. -/
def mnBoundsOK (A : IRect) (out : FloatArray) (bnds : List Bound) : Bool :=
  boundsOK (A.cols + A.rows) 1 out bnds

/-- `mnCheck` and rational bounds on the minimum-norm solution, for a given certificate. -/
def mnCertWithin (alpha : Float) (A b : IRect) (c : LinCert) (bnds : List Bound) : Bool :=
  mnCheck alpha A b c.R c.Xt c.D && mnBoundsOK A (mnOut alpha A b c.R c.Xt c.D) bnds

/-- Bounds on the minimum-norm solution of `A' z = b'` for every `A' ∈ A`, `b' ∈ b`, with a
    fresh certificate (use with `native_decide`). -/
def mnWithin (A b : IRect) (bnds : List Bound) : Bool :=
  let alpha := chooseAlpha A.transpose
  let c := lsqCert alpha A.transpose (mnRhs A.cols A.rows b)
  if mnCheck alpha A b c.R c.Xt c.D then mnCertWithin alpha A b c bnds
  else
    let c1 := lsqCert 1 A.transpose (mnRhs A.cols A.rows b)
    mnCertWithin 1 A b c1 bnds

/-- Suggested bounds (outward rationals) for `mnWithin`. -/
def mnSuggestBounds (A b : IRect) : List Bound :=
  let r := mnSolve A b
  (List.range A.cols).map fun j =>
    let e := r.x.getD j ⟨0, 0⟩
    (j, 0, (Spec.bitsToRat? e.lo.toBits).getD 0, (Spec.bitsToRat? e.hi.toBits).getD 0)

/-- The zero right-hand side (`m × 1`). -/
def zeroRhs (m : Nat) : IRect := IRect.ofFn m 1 fun _ _ => zeroI

/-- **Full column rank** of every `A' ∈ A` (`m × n`; the least-squares check with `b = 0`;
    use with `native_decide`). -/
def fullColRankCheck (A : IRect) : Bool := lsqWithin A (zeroRhs A.rows) []

/-- **Full row rank** of every `A' ∈ A` (the minimum-norm check with `b = 0`). -/
def fullRowRankCheck (A : IRect) : Bool := mnWithin A (zeroRhs A.rows) []

/-! ### `σ_min` and the pseudo-inverse norm: the Gram matrix -/

/-- Interval enclosure of `A'ᵀ A'` (`n × n`) for every `A' ∈ A`. -/
def gramI (A : IRect) : IMat :=
  IMat.ofFn A.cols fun i j => idot (fun k => A.get k i) (fun k => A.get k j) A.rows

/-- `‖A' v‖² > t ‖v‖²` for every `v ≠ 0` and every `A' ∈ A`: `Gram - t I` is positive definite
    (`t ≥ 0` a binary64). -/
def sigSqGt (A : IRect) (t : Float) : Bool := decide (0 ≤ t) && lamMinGt (gramI A) t

/-- `σ_min(A') ≥ s` for every `A' ∈ A` (`s ≥ 0` rational): `sigSqGt` with `t ≥ s²` the upper
    binary64 bound of `s²`. Then `‖A'⁺‖₂ ≤ 1 / s` (for full column rank `A'`). -/
def sigMinGt (A : IRect) (s : Rat) : Bool :=
  decide (0 ≤ s) && sigSqGt A ((s * s : Rat) : Interval64).hi

/-- `σ_min` bound for the transpose: `‖A'ᵀ y‖ ≥ s ‖y‖` (full row rank; bounds the minimum-norm
    solution by `‖z‖ ≤ ‖b‖ / s`). -/
def sigMinGtT (A : IRect) (s : Rat) : Bool := sigMinGt A.transpose s

end Lin
end Interval64
