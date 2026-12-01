/-
Verified linear systems: certified enclosures of `A X = B` for interval `A`, `B`.

Untrusted input (any floats; a poor choice only makes the check fail):
* `R ≈ mid(A)⁻¹` (`n × n`, row-major),
* `Xt ≈ R mid(B)` (`n × m`, row-major),
* `D`, one radius `δ_l` per column (`m` floats).

Trusted computation (`linSpec`, directed rounding; C kernel `iv64_lin_check` attached with
`@[implemented_by]`, bit-identical):
* `C = I - R A` (interval `n × n`) and its absolute row sums `ρ_i = Σ_j |C_ij|`,
* `Z = R (B - A Xt)` (interval `n × m`),
* `t_il = |Z_il| + ρ_i · δ_l` and the enclosure `E_il = Xt_il + (Z_il + Σ_j C_ij · [-δ_l, δ_l])`.

`linCheck` asks `0 < δ_l` and `t_il.hi < δ_l` for every `i, l` (and finite inputs). Then for every real
`A' ∈ A`, `B' ∈ B`: `A'` is invertible and `(A'⁻¹ B')_il ∈ E_il`, with
`|(A'⁻¹ B')_il - Xt_il| < δ_l` (`RealFP.Lin` in the Mathlib layer). Taking `B = I` gives
enclosures of `A'⁻¹`.
-/
import Interval64.Matrix

namespace Interval64

/-- An interval matrix with `rows × cols` entries, row-major (missing entries read as `0`). -/
structure IRect where
  rows : Nat
  cols : Nat
  lo : FloatArray
  hi : FloatArray
  deriving Inhabited

namespace IRect

/-- Entry `(i, j)`. -/
def get (M : IRect) (i j : Nat) : Interval64 :=
  ⟨fget M.lo (i * M.cols + j), fget M.hi (i * M.cols + j)⟩

/-- Build from an entry function. -/
def ofFn (r c : Nat) (f : Nat → Nat → Interval64) : IRect :=
  ⟨r, c, FloatArray.ofFn (r * c) (fun k => (f (k / c) (k % c)).lo),
      FloatArray.ofFn (r * c) (fun k => (f (k / c) (k % c)).hi)⟩

/-- Point matrix of a row-major `Float` array. -/
def ofFloats (r c : Nat) (a : FloatArray) : IRect := ⟨r, c, a, a⟩

/-- A column vector (`n × 1`). -/
def ofVec (v : Array Interval64) : IRect :=
  ofFn v.size 1 fun i _ => v.getD i ⟨0, 0⟩

/-- Midpoint (round to nearest; untrusted helper). -/
def midF (M : IRect) : FloatArray :=
  FloatArray.ofFn (M.rows * M.cols) fun k => 0.5 * fget M.lo k + 0.5 * fget M.hi k

/-- The `n × n` identity as an `IRect`. -/
def eye (n : Nat) : IRect := ofFn n n fun i j => if i = j then ⟨1, 1⟩ else ⟨0, 0⟩

end IRect

namespace Lin

open Mat

/-- Interval sum `Σ_{k < len} f k`, left to right from `[0, 0]`. -/
def isum (f : Nat → Interval64) : Nat → Interval64
  | 0 => zeroI
  | k + 1 => isum f k + f k

/-- `[-δ, δ]`. -/
def dI (d : Float) : Interval64 := ⟨-d, d⟩

/-- `C i j = δ_ij - Σ_k R i k * A k j`. -/
def cEnt (A : IMat) (R : FloatArray) (i j : Nat) : Interval64 :=
  (if i = j then point 1 else zeroI) - idot (fun k => xent A.n R i k) (fun k => A.get k j) A.n

/-- All of `C`, row-major. -/
def cArr (A : IMat) (R : FloatArray) : Array Interval64 :=
  Array.ofFn (n := A.n * A.n) fun k => cEnt A R (k.val / A.n) (k.val % A.n)

/-- `C i j` read from the array. -/
def cget (n : Nat) (C : Array Interval64) (i j : Nat) : Interval64 := C.getD (i * n + j) zeroI

/-- `ρ i = Σ_j |C i j|`. -/
def rho (n : Nat) (C : Array Interval64) (i : Nat) : Interval64 :=
  isum (fun j => Interval64.abs (cget n C i j)) n

/-- Point interval of `Xt[j, l]` (`n × m` row-major). -/
def xtI (m : Nat) (Xt : FloatArray) (j l : Nat) : Interval64 := point (fget Xt (j * m + l))

/-- Residual `B k l - Σ_j A k j * Xt j l`. -/
def resEnt (A : IMat) (B : IRect) (Xt : FloatArray) (k l : Nat) : Interval64 :=
  B.get k l - idot (fun j => A.get k j) (fun j => xtI B.cols Xt j l) A.n

/-- All residuals, row-major `n × m`. -/
def resArr (A : IMat) (B : IRect) (Xt : FloatArray) : Array Interval64 :=
  Array.ofFn (n := A.n * B.cols) fun k => resEnt A B Xt (k.val / B.cols) (k.val % B.cols)

/-- `Z i l = Σ_k R i k * res k l`. -/
def zEnt (n m : Nat) (R : FloatArray) (res : Array Interval64) (i l : Nat) : Interval64 :=
  idot (fun k => xent n R i k) (fun k => res.getD (k * m + l) zeroI) n

/-- `t i l = |Z i l| + ρ i * δ_l`. -/
def tEnt (z r : Interval64) (d : Float) : Interval64 := Interval64.abs z + r * point d

/-- `E i l = Xt i l + (Z i l + Σ_j C i j * [-δ_l, δ_l])`. -/
def eEnt (n : Nat) (C : Array Interval64) (z : Interval64) (xt d : Float) (i : Nat) : Interval64 :=
  point xt + (z + idot (fun j => cget n C i j) (fun _ => dI d) n)

/-- Output layout: for each `(i, l)` (index `p = i * m + l`) the entries `3p, 3p+1, 3p+2` are
    `t.hi`, `E.lo`, `E.hi`; then `ρ_i.hi` for each row `i` at `3nm + i` (an untrusted hint
    for choosing `δ`). -/
def linSpec (A : IMat) (B : IRect) (R Xt D : FloatArray) : FloatArray :=
  let n := A.n
  let m := B.cols
  let C := cArr A R
  let res := resArr A B Xt
  FloatArray.ofFn (3 * (n * m) + n) fun k =>
    if k < 3 * (n * m) then
      let p := k / 3
      let i := p / m
      let l := p % m
      let z := zEnt n m R res i l
      let d := fget D l
      if k % 3 = 0 then (tEnt z (rho n C i) d).hi
      else
        let e := eEnt n C z (fget Xt (i * m + l)) d i
        if k % 3 = 1 then e.lo else e.hi
    else (rho n C (k - 3 * (n * m))).hi

/-- C implementation of `linSpec` (`c/iv64_matrix.c`). -/
@[extern "iv64_lin_check"]
opaque linImpl (A : @& IMat) (B : @& IRect) (R Xt D : @& FloatArray) : FloatArray

/-- The linear-system computation (Lean spec; C at runtime). -/
@[iv64_by linImpl]
def linOut (A : @& IMat) (B : @& IRect) (R Xt D : @& FloatArray) : FloatArray :=
  linSpec A B R Xt D

/-- The first `len` entries of `a` are finite. -/
def allFinite (a : FloatArray) (len : Nat) : Bool :=
  (List.range len).all fun k => let x := fget a k; !x.isNaN && !x.isInf

/-- Every `δ_l > 0` and every `t_il.hi < δ_l`. -/
def tOK (n m : Nat) (out D : FloatArray) : Bool :=
  (List.range m).all (fun l => decide (0 < fget D l)) &&
  (List.range n).all fun i => (List.range m).all fun l =>
    decide (fget out (3 * (i * m + l)) < fget D l)

/-- **The certificate check.** -/
def linCheck (A : IMat) (B : IRect) (R Xt D : FloatArray) : Bool :=
  decide (0 < B.cols) && B.rows == A.n &&
    allFinite R (A.n * A.n) && allFinite Xt (A.n * B.cols) && allFinite D B.cols &&
    tOK A.n B.cols (linOut A B R Xt D) D

/-- Enclosure of `X i l` read from the output (meaningful when `linCheck` passed). -/
def enclOf (m : Nat) (out : FloatArray) (i l : Nat) : Interval64 :=
  ⟨fget out (3 * (i * m + l) + 1), fget out (3 * (i * m + l) + 2)⟩

/-! ### Untrusted helpers -/

/-- Approximate inverse by Gauss–Jordan elimination with partial pivoting, round to nearest
    (`c/iv64_matrix.c`; untrusted: its result is only an input to `linCheck`). -/
@[extern "iv64_approx_inv"]
opaque approxInvImpl (n : @& Nat) (a : @& FloatArray) : FloatArray

/-- `approxInvImpl` behind a compiled definition (so interpreted code finds it). In the pure-Lean
    build it is `PureK.approxInv`. -/
@[iv64_pure PureK.approxInv]
def approxInvF (n : Nat) (a : FloatArray) : FloatArray := approxInvImpl n a

/-- `Xt = R * b` in round to nearest (untrusted). `R` is `n × n`, `b` is `n × m`. -/
def mulF (n m : Nat) (R b : FloatArray) : FloatArray :=
  FloatArray.ofFn (n * m) fun p =>
    let i := p / m
    let l := p % m
    (List.range n).foldl (fun s k => s + fget R (i * n + k) * fget b (k * m + l)) 0

/-- One refinement step `Xt + R (mid B - mid A Xt)` (round to nearest, untrusted). -/
def refineF (n m : Nat) (a R b Xt : FloatArray) : FloatArray :=
  let r := FloatArray.ofFn (n * m) fun p =>
    let k := p / m
    let l := p % m
    (List.range n).foldl (fun s j => s - fget a (k * n + j) * fget Xt (j * m + l)) (fget b p)
  let d := mulF n m R r
  FloatArray.ofFn (n * m) fun p => fget Xt p + fget d p

/-- Next float above `x > 0`, roughly (`x * (1 + 2⁻⁴⁰)` plus the smallest normal). -/
def bumpUp (x : Float) : Float := x * (1 + 2.0 ^ (-40 : Float)) + 2.2250738585072014e-308

/-- Radii from a first pass with `δ = 0`: `δ_l ≈ max_i |Z_il| / (1 - max_i ρ_i)`, inflated.
    Returns all zeros' `D` if `max ρ ≥ 1` (the check will then fail). -/
def chooseD (A : IMat) (B : IRect) (R Xt : FloatArray) : FloatArray :=
  let n := A.n
  let m := B.cols
  let out := linOut A B R Xt (FloatArray.ofFn m fun _ => 0)
  let alpha := (List.range n).foldl (fun s i => max s (fget out (3 * (n * m) + i))) 0
  FloatArray.ofFn m fun l =>
    let beta := (List.range n).foldl (fun s i => max s (fget out (3 * (i * m + l)))) 0
    if alpha < 1 then bumpUp (2 * beta / (1 - alpha)) else 0

/-- A full certificate: `R`, `Xt`, `D`. -/
structure LinCert where
  R : FloatArray
  Xt : FloatArray
  D : FloatArray
  deriving Inhabited

/-- Compute a certificate (untrusted): `R = mid(A)⁻¹`, `Xt = R mid(B)` refined twice,
    `D` from `chooseD`. -/
def mkLinCert (A : IMat) (B : IRect) : LinCert :=
  let n := A.n
  let m := B.cols
  let a := A.midF
  let b := B.midF
  let R := approxInvF n a
  let x0 := mulF n m R b
  let x1 := refineF n m a R b x0
  let Xt := refineF n m a R b x1
  ⟨R, Xt, chooseD A B R Xt⟩

/-- `linCheck` with a freshly computed certificate. -/
def solveCheck (A : IMat) (B : IRect) : Bool :=
  let c := mkLinCert A B
  linCheck A B c.R c.Xt c.D

/-- The enclosure matrix for `A X = B` (`n × m` intervals, row-major), from a fresh
    certificate. Only meaningful when `solveCheck A B = true`. -/
def solveEncl (A : IMat) (B : IRect) : Array Interval64 :=
  let c := mkLinCert A B
  let out := linOut A B c.R c.Xt c.D
  Array.ofFn (n := A.n * B.cols) fun p => enclOf B.cols out (p.val / B.cols) (p.val % B.cols)


/-! ### Rational bounds on the solution -/

/-- A requested bound: entry `(i, l)` of the solution lies in `[lo, hi]`. -/
abbrev Bound := Nat × Nat × Rat × Rat

/-- Every requested bound holds for the computed enclosure (`loGe`, `hiLe`: exact rational
    comparisons of the endpoints). -/
def boundsOK (n m : Nat) (out : FloatArray) (bnds : List Bound) : Bool :=
  bnds.all fun b => decide (b.1 < n) && decide (b.2.1 < m) &&
    (enclOf m out b.1 b.2.1).loGe b.2.2.1 && (enclOf m out b.1 b.2.1).hiLe b.2.2.2

/-- `linCheck` plus rational bounds, for a given certificate. -/
def certWithin (A : IMat) (B : IRect) (c : LinCert) (bnds : List Bound) : Bool :=
  linCheck A B c.R c.Xt c.D && boundsOK A.n B.cols (linOut A B c.R c.Xt c.D) bnds

/-- `certWithin` with a freshly computed certificate (use with `native_decide`). -/
def solveWithin (A : IMat) (B : IRect) (bnds : List Bound) : Bool :=
  certWithin A B (mkLinCert A B) bnds

/-- Bounds `[lo, hi]` for every entry from a fresh certificate, rounded outward to rationals
    with denominators `2^k` (an untrusted helper for writing `solveWithin` goals). -/
def suggestBounds (A : IMat) (B : IRect) : List Bound :=
  let c := mkLinCert A B
  let out := linOut A B c.R c.Xt c.D
  (List.range A.n).flatMap fun i => (List.range B.cols).map fun l =>
    let e := enclOf B.cols out i l
    (i, l, (Spec.bitsToRat? e.lo.toBits).getD 0, (Spec.bitsToRat? e.hi.toBits).getD 0)


/-! ### Building interval data from rationals -/

/-- `[lo, hi]` rounded outward from rationals. -/
def ratIv (lo hi : Rat) : Interval64 := ⟨(lo : Interval64).lo, (hi : Interval64).hi⟩

/-- Interval matrix with entries `[lo i j, hi i j]` (rational, rounded outward). -/
def boxMat (n : Nat) (lo hi : Nat → Nat → Rat) : IMat := IMat.ofFn n fun i j => ratIv (lo i j) (hi i j)

/-- Interval matrix with rational entries `q i j` (rounded outward). -/
def ratMat (n : Nat) (q : Nat → Nat → Rat) : IMat := IMat.ofFn n fun i j => (q i j : Interval64)

/-- Interval `rows × cols` matrix with entries `[lo i j, hi i j]`. -/
def boxRect (r c : Nat) (lo hi : Nat → Nat → Rat) : IRect :=
  IRect.ofFn r c fun i j => ratIv (lo i j) (hi i j)

/-- Interval `rows × cols` matrix with rational entries `q i j`. -/
def ratRect (r c : Nat) (q : Nat → Nat → Rat) : IRect := IRect.ofFn r c fun i j => (q i j : Interval64)

/-- Outward rounding of the enclosure to multiples of `1 / den` (untrusted helper):
    `(i, l, ⌊lo·den⌋/den, ⌈hi·den⌉/den)`. -/
def roundBounds (den : Nat) (bs : List Bound) : List Bound :=
  bs.map fun (i, l, lo, hi) => (i, l, ((lo * den).floor : Rat) / den, ((hi * den).ceil : Rat) / den)


/-! ### Comparison only: naive interval Gaussian elimination -/

/-- Naive interval Gaussian elimination (`c/iv64_matrix.c`), **not verified and not used by any
    certificate**: for benchmarks against `linCheck`. Returns `[lo, hi]` per entry (row-major,
    `2nm` floats); NaN if a pivot interval contains `0`. -/
@[extern "iv64_ige"]
opaque igeImpl (A : @& IMat) (B : @& IRect) : FloatArray

/-- Lean version of `igeImpl` (naive interval Gaussian elimination with pivoting on the largest
    mignitude, then interval back substitution; the pure-Lean build). -/
def igeLean (A : IMat) (B : IRect) : FloatArray := Id.run do
  let n := A.n
  let m := B.cols
  let w := n + m
  let mig (a : Interval64) : Float :=
    if a.lo > 0.0 then a.lo else if a.hi < 0.0 then -a.hi else 0.0
  let mut W : Array Interval64 := Array.replicate (n * w) ⟨0.0, 0.0⟩
  for i in [0:n] do
    for j in [0:n] do W := W.set! (i * w + j) (A.get i j)
    for l in [0:m] do W := W.set! (i * w + n + l) (B.get i l)
  let nanOut : FloatArray := FloatArray.ofFn (2 * n * m) fun _ => 0.0 / 0.0
  for c in [0:n] do
    let mut p := c
    let mut best := mig W[c * w + c]!
    for i in [c + 1:n] do
      let v := mig W[i * w + c]!
      if v > best then
        best := v
        p := i
    if !(best > 0.0) then return nanOut
    if p != c then
      for j in [0:w] do
        let t := W[c * w + j]!
        W := W.set! (c * w + j) W[p * w + j]!
        W := W.set! (p * w + j) t
    let piv := W[c * w + c]!
    for i in [c + 1:n] do
      let f := W[i * w + c]! / piv
      for j in [c + 1:w] do
        W := W.set! (i * w + j) (W[i * w + j]! - f * W[c * w + j]!)
      W := W.set! (i * w + c) ⟨0.0, 0.0⟩
  let mut out : FloatArray := FloatArray.ofFn (2 * n * m) fun _ => 0.0
  for l in [0:m] do
    for t in [0:n] do
      let ii := n - 1 - t
      let mut acc := W[ii * w + n + l]!
      for j in [ii + 1:n] do
        let xj : Interval64 := ⟨out.get! (2 * (j * m + l)), out.get! (2 * (j * m + l) + 1)⟩
        acc := acc - W[ii * w + j]! * xj
      let x := acc / W[ii * w + ii]!
      out := out.set! (2 * (ii * m + l)) x.lo
      out := out.set! (2 * (ii * m + l) + 1) x.hi
  return out

/-- Naive interval Gaussian elimination (the C kernel `igeImpl`; `igeLean` in the pure-Lean build). -/
@[iv64_pure igeLean]
def igeSolve (A : IMat) (B : IRect) : FloatArray := igeImpl A B

end Lin
end Interval64
