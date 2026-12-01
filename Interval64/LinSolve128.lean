/-
Verified linear systems with a double-double residual.

Same certificate as `linCheck` (`Interval64/LinSolve.lean`), but the residual
`C = I - R A`, the defect `Z = R (B - A Xt)` and the enclosure of the solution
are computed in `Interval128` (about 106-bit endpoints). The output is the
outward binary64 hull, in the same `3 n m + n` layout as `linSpec`, so `enclOf`
and `tOK` apply unchanged.

Untrusted input:
* `R ≈ mid(A)⁻¹` as a double-double matrix (`DDRect`; a binary64 inverse
  embeds as `lo = 0`),
* `Xt ≈ R mid(B)` as a double-double matrix,
* `D`, one radius `δ_l` per column (binary64).

`R` and `Xt` may be any finite double-doubles; a poor choice only makes the
check fail. `mkLinCert128` computes a binary64 inverse and refines it (and
`Xt`) in double-double arithmetic.

The binary64 path (`linCheck`, `linOut`, `mkLinCert`) is unchanged.
-/
import Interval64.LinSolve
import Interval64.LinDD
import Interval128.Interval

namespace Interval64

open Interval128


/-- An `n × n` interval matrix with `Interval128` entries, row-major (missing
    entries read as `0`). -/
structure IMat128 where
  n : Nat
  lh : FloatArray
  ll : FloatArray
  uh : FloatArray
  ul : FloatArray
  deriving Inhabited

/-- A `rows × cols` interval matrix with `Interval128` entries, row-major. -/
structure IRect128 where
  rows : Nat
  cols : Nat
  lh : FloatArray
  ll : FloatArray
  uh : FloatArray
  ul : FloatArray
  deriving Inhabited

/-- A `rows × cols` double-double point matrix, row-major (`hi`, `lo` words). -/
structure DDRect where
  rows : Nat
  cols : Nat
  hi : FloatArray
  lo : FloatArray
  deriving Inhabited

namespace IMat128

/-- Entry `(i, j)`. -/
def get (M : IMat128) (i j : Nat) : Interval128 :=
  let k := i * M.n + j
  ⟨fget M.lh k, fget M.ll k, fget M.uh k, fget M.ul k⟩

/-- Build from an entry function. -/
def ofFn (n : Nat) (f : Nat → Nat → Interval128) : IMat128 :=
  ⟨n,
    FloatArray.ofFn (n * n) (fun k => (f (k / n) (k % n)).lh),
    FloatArray.ofFn (n * n) (fun k => (f (k / n) (k % n)).ll),
    FloatArray.ofFn (n * n) (fun k => (f (k / n) (k % n)).uh),
    FloatArray.ofFn (n * n) (fun k => (f (k / n) (k % n)).ul)⟩

/-- Exact embedding of a binary64 interval matrix. -/
def ofIMat (A : IMat) : IMat128 := ofFn A.n fun i j => Interval128.ofInterval64 (A.get i j)

/-- Midpoint as a double-double (`(lo + hi) / 2` in RN dd; untrusted). -/
def midDD (M : IMat128) : DDRect :=
  let a := Lin.midDDF (M.n * M.n) M.lh M.ll M.uh M.ul
  ⟨M.n, M.n,
    FloatArray.ofFn (M.n * M.n) fun k => fget a (2 * k),
    FloatArray.ofFn (M.n * M.n) fun k => fget a (2 * k + 1)⟩

end IMat128

namespace IRect128

/-- Entry `(i, j)`. -/
def get (M : IRect128) (i j : Nat) : Interval128 :=
  let k := i * M.cols + j
  ⟨fget M.lh k, fget M.ll k, fget M.uh k, fget M.ul k⟩

/-- Build from an entry function. -/
def ofFn (r c : Nat) (f : Nat → Nat → Interval128) : IRect128 :=
  ⟨r, c,
    FloatArray.ofFn (r * c) (fun k => (f (k / c) (k % c)).lh),
    FloatArray.ofFn (r * c) (fun k => (f (k / c) (k % c)).ll),
    FloatArray.ofFn (r * c) (fun k => (f (k / c) (k % c)).uh),
    FloatArray.ofFn (r * c) (fun k => (f (k / c) (k % c)).ul)⟩

/-- Exact embedding of a binary64 interval matrix. -/
def ofIRect (B : IRect) : IRect128 := ofFn B.rows B.cols fun i j => Interval128.ofInterval64 (B.get i j)

/-- The `n × n` identity. -/
def eye (n : Nat) : IRect128 := ofFn n n fun i j => if i = j then Interval128.point 1 else Interval128.point 0

/-- Midpoint as a double-double (`(lo + hi) / 2` in RN dd; untrusted). -/
def midDD (M : IRect128) : DDRect :=
  let a := Lin.midDDF (M.rows * M.cols) M.lh M.ll M.uh M.ul
  ⟨M.rows, M.cols,
    FloatArray.ofFn (M.rows * M.cols) fun k => fget a (2 * k),
    FloatArray.ofFn (M.rows * M.cols) fun k => fget a (2 * k + 1)⟩

end IRect128

namespace DDRect

/-- Entry `(i, j)` as a point `Interval128`. -/
def get (M : DDRect) (i j : Nat) : Interval128 :=
  let k := i * M.cols + j
  let h := fget M.hi k
  let l := fget M.lo k
  ⟨h, l, h, l⟩

/-- Entry `(i, j)` with a given row stride (the trusted residual uses
    `A.n` / `B.cols`, matching the C kernel; `M.cols` is ignored). -/
def ent (stride : Nat) (M : DDRect) (i j : Nat) : Interval128 :=
  let k := i * stride + j
  let h := fget M.hi k
  let l := fget M.lo k
  ⟨h, l, h, l⟩

/-- High word of entry `(i, j)`. -/
def hiEnt (M : DDRect) (i j : Nat) : Float := fget M.hi (i * M.cols + j)

/-- Low word of entry `(i, j)`. -/
def loEnt (M : DDRect) (i j : Nat) : Float := fget M.lo (i * M.cols + j)

/-- Embed a binary64 point matrix (`lo = 0`). -/
def ofFloats (r c : Nat) (a : FloatArray) : DDRect :=
  ⟨r, c, a, FloatArray.ofFn (r * c) fun _ => 0⟩

/-- Build from an entry function returning `(hi, lo)`. -/
def ofFn (r c : Nat) (f : Nat → Nat → Float × Float) : DDRect :=
  ⟨r, c,
    FloatArray.ofFn (r * c) (fun k => (f (k / c) (k % c)).1),
    FloatArray.ofFn (r * c) (fun k => (f (k / c) (k % c)).2)⟩

end DDRect

namespace IMat128
/-- Point interval matrix of a double-double matrix. -/
def ofDD (n : Nat) (X : DDRect) : IMat128 := IMat128.ofFn n fun i j => X.ent n i j
end IMat128

namespace Lin

/-- `[0, 0]` as an `Interval128`. -/
def zero128 : Interval128 := Interval128.point 0

/-- Interval-128 sum `Σ_{k < len} f k`, left to right from `[0, 0]`. -/
def isum128 (f : Nat → Interval128) : Nat → Interval128
  | 0 => zero128
  | k + 1 => isum128 f k + f k

/-- Interval-128 dot product `Σ_{k < len} f k * g k`. -/
def idot128 (f g : Nat → Interval128) : Nat → Interval128
  | 0 => zero128
  | k + 1 => idot128 f g k + f k * g k

/-- Interval-128 sum skipping index `skip`. -/
def isumSkip128 (f : Nat → Interval128) (skip : Nat) : Nat → Interval128
  | 0 => zero128
  | k + 1 => if k = skip then isumSkip128 f skip k else isumSkip128 f skip k + f k

/-- `[-δ, δ]` as an `Interval128`. -/
def dI128 (d : Float) : Interval128 := ⟨-d, 0, d, 0⟩

/-- `C i j = δ_ij - Σ_k R i k * A k j`. -/
def cEnt128 (A : IMat128) (R : DDRect) (i j : Nat) : Interval128 :=
  (if i = j then Interval128.point 1 else zero128) -
    idot128 (fun k => R.ent A.n i k) (fun k => A.get k j) A.n

/-- All of `C`, row-major. -/
def cArr128 (A : IMat128) (R : DDRect) : Array Interval128 :=
  Array.ofFn (n := A.n * A.n) fun k => cEnt128 A R (k.val / A.n) (k.val % A.n)

/-- `C i j` read from the array. -/
def cget128 (n : Nat) (C : Array Interval128) (i j : Nat) : Interval128 :=
  C.getD (i * n + j) zero128

/-- `ρ i = Σ_j |C i j|`. -/
def rho128 (n : Nat) (C : Array Interval128) (i : Nat) : Interval128 :=
  isum128 (fun j => Interval128.abs (cget128 n C i j)) n

/-- Residual `B k l - Σ_j A k j * Xt j l`. -/
def resEnt128 (A : IMat128) (B : IRect128) (Xt : DDRect) (k l : Nat) : Interval128 :=
  B.get k l - idot128 (fun j => A.get k j) (fun j => Xt.ent B.cols j l) A.n

/-- All residuals, row-major `n × m`. -/
def resArr128 (A : IMat128) (B : IRect128) (Xt : DDRect) : Array Interval128 :=
  Array.ofFn (n := A.n * B.cols) fun k =>
    resEnt128 A B Xt (k.val / B.cols) (k.val % B.cols)

/-- `Z i l = Σ_k R i k * res k l`. -/
def zEnt128 (n m : Nat) (R : DDRect) (res : Array Interval128) (i l : Nat) : Interval128 :=
  idot128 (fun k => R.ent n i k) (fun k => res.getD (k * m + l) zero128) n

/-- `t i l = |Z i l| + ρ i * δ_l`. -/
def tEnt128 (z r : Interval128) (d : Float) : Interval128 :=
  Interval128.abs z + r * Interval128.point d

/-- `E i l = Xt i l + (Z i l + Σ_j C i j * [-δ_l, δ_l])`. -/
def eEnt128 (n : Nat) (C : Array Interval128) (z : Interval128) (xt : Interval128)
    (d : Float) (i : Nat) : Interval128 :=
  xt + (z + idot128 (fun j => cget128 n C i j) (fun _ => dI128 d) n)

/-- Output layout (same as `linSpec`): for each `(i, l)` (index `p = i * m + l`)
    the entries `3p, 3p+1, 3p+2` are the outward binary64 hull of `t.hi`, `E.lo`,
    `E.hi`; then `ρ_i.hi` (hull) for each row `i` at `3nm + i`. -/
def linSpec128 (A : IMat128) (B : IRect128) (R Xt : DDRect) (D : FloatArray) : FloatArray :=
  let n := A.n
  let m := B.cols
  let C := cArr128 A R
  let res := resArr128 A B Xt
  FloatArray.ofFn (3 * (n * m) + n) fun k =>
    if k < 3 * (n * m) then
      let p := k / 3
      let i := p / m
      let l := p % m
      let z := zEnt128 n m R res i l
      let d := fget D l
      if k % 3 = 0 then (Interval128.toInterval64 (tEnt128 z (rho128 n C i) d)).hi
      else
        let e := Interval128.toInterval64 (eEnt128 n C z (Xt.ent m i l) d i)
        if k % 3 = 1 then e.lo else e.hi
    else (Interval128.toInterval64 (rho128 n C (k - 3 * (n * m)))).hi

/-- C implementation of `linSpec128` (`c/iv64_matrix.c`). -/
@[extern "iv64_lin_check128"]
opaque linImpl128 (A : @& IMat128) (B : @& IRect128) (R Xt : @& DDRect) (D : @& FloatArray) :
    FloatArray

/-- Lean specification of the double-double residual (used by `linCheck128`
    and by `native_decide`). This module is not part of `Interval64:shared`, so
    `@[implemented_by]` would be invisible to `native_decide`. Compiled tests
    compare `linOut128C` against this spec. -/
def linOut128 (A : IMat128) (B : IRect128) (R Xt : DDRect) (D : FloatArray) :
    FloatArray :=
  linSpec128 A B R Xt D

/-- C implementation of `linSpec128`, for compiled differential tests. -/
@[iv64_pure linOut128]
def linOut128C (A : IMat128) (B : IRect128) (R Xt : DDRect) (D : FloatArray) :
    FloatArray :=
  linImpl128 A B R Xt D

/-- The first `len` double-double entries are finite (both words). -/
def allFiniteDD (a : DDRect) (len : Nat) : Bool :=
  (List.range len).all fun k =>
    let h := fget a.hi k
    let l := fget a.lo k
    !h.isNaN && !h.isInf && !l.isNaN && !l.isInf

/-- **The certificate check**, with a double-double residual. -/
def linCheck128 (A : IMat128) (B : IRect128) (R Xt : DDRect) (D : FloatArray) : Bool :=
  decide (0 < B.cols) && B.rows == A.n &&
    allFiniteDD R (A.n * A.n) && allFiniteDD Xt (A.n * B.cols) && allFinite D B.cols &&
    tOK A.n B.cols (linOut128 A B R Xt D) D

/-- `linCheck128` on a binary64 interval matrix, with a binary64 (embedded)
    approximate inverse. Useful for comparing against `linCheck`. -/
def linCheck128of64 (A : IMat) (B : IRect) (R Xt D : FloatArray) : Bool :=
  linCheck128 (IMat128.ofIMat A) (IRect128.ofIRect B)
    (DDRect.ofFloats A.n A.n R) (DDRect.ofFloats A.n B.cols Xt) D

/-- Enclosure of `X i l` from a `linOut128` output (same layout as `linOut`). -/
def enclOf128 (m : Nat) (out : FloatArray) (i l : Nat) : Interval64 := enclOf m out i l


/-! ### Untrusted helpers (double-double inverse and residual iteration) -/

/-- Unpack a flat `2 n m` array (`hi`, `lo` per entry) into a `DDRect`. -/
def ddOfFlat (r c : Nat) (a : FloatArray) : DDRect :=
  ⟨r, c,
    FloatArray.ofFn (r * c) fun k => fget a (2 * k),
    FloatArray.ofFn (r * c) fun k => fget a (2 * k + 1)⟩

/-- Approximate inverse of a double-double point matrix (untrusted). -/
def approxInvDD (A : DDRect) : DDRect :=
  ddOfFlat A.rows A.rows (approxInvDDF A.rows A.hi A.lo)

/-- `Xt = R * b` in round-to-nearest double-double (untrusted C). `R` is
    `n × n`, `b` is `n × m`. Output packed as `2 n m` (`hi`, `lo` per entry). -/
def mulDDF (n m : Nat) (R b : DDRect) : DDRect :=
  ddOfFlat n m (mulDDFRaw n m R.hi R.lo b.hi b.lo)

/-- One residual-iteration step `Xt + R (mid B - mid A Xt)` in double-double
    (untrusted C). -/
def refineDDF (n m : Nat) (A R b Xt : DDRect) : DDRect :=
  ddOfFlat n m (refineDDFRaw n m A.hi A.lo R.hi R.lo b.hi b.lo Xt.hi Xt.lo)

/-- Radii from a first pass with `δ = 0`, same formula as `chooseD`. -/
def chooseD128 (A : IMat128) (B : IRect128) (R Xt : DDRect) : FloatArray :=
  let n := A.n
  let m := B.cols
  let out := linOut128 A B R Xt (FloatArray.ofFn m fun _ => 0)
  let alpha := (List.range n).foldl (fun s i => max s (fget out (3 * (n * m) + i))) 0
  FloatArray.ofFn m fun l =>
    let beta := (List.range n).foldl (fun s i => max s (fget out (3 * (i * m + l)))) 0
    if alpha < 1 then bumpUp (2 * beta / (1 - alpha)) else 0

/-- A full double-double certificate: `R`, `Xt`, `D`. -/
structure LinCert128 where
  R : DDRect
  Xt : DDRect
  D : FloatArray
  deriving Inhabited

/-- Compute a certificate (untrusted): `R` is a double-double inverse of
    `mid(A)`, `Xt = R mid(B)` refined twice, `D` from `chooseD128`. -/
def mkLinCert128 (A : IMat128) (B : IRect128) : LinCert128 :=
  let n := A.n
  let m := B.cols
  let a := A.midDD
  let b := B.midDD
  let R := approxInvDD a
  let x0 := mulDDF n m R b
  let x1 := refineDDF n m a R b x0
  let Xt := refineDDF n m a R b x1
  ⟨R, Xt, chooseD128 A B R Xt⟩

/-- `linCheck128` with a freshly computed certificate. -/
def solveCheck128 (A : IMat128) (B : IRect128) : Bool :=
  let c := mkLinCert128 A B
  linCheck128 A B c.R c.Xt c.D

/-- The enclosure matrix for `A X = B` (`n × m` binary64 intervals, row-major),
    from a fresh certificate. Only meaningful when `solveCheck128 A B = true`. -/
def solveEncl128 (A : IMat128) (B : IRect128) : Array Interval64 :=
  let c := mkLinCert128 A B
  let out := linOut128 A B c.R c.Xt c.D
  Array.ofFn (n := A.n * B.cols) fun p => enclOf B.cols out (p.val / B.cols) (p.val % B.cols)

/-- `linCheck128` plus rational bounds, for a given certificate. -/
def certWithin128 (A : IMat128) (B : IRect128) (c : LinCert128) (bnds : List Bound) : Bool :=
  linCheck128 A B c.R c.Xt c.D && boundsOK A.n B.cols (linOut128 A B c.R c.Xt c.D) bnds

/-- `certWithin128` with a freshly computed certificate (use with `native_decide`). -/
def solveWithin128 (A : IMat128) (B : IRect128) (bnds : List Bound) : Bool :=
  certWithin128 A B (mkLinCert128 A B) bnds

/-- Bounds `[lo, hi]` for every entry from a fresh certificate, as exact
    binary64 rationals (an untrusted helper for writing `solveWithin128` goals). -/
def suggestBounds128 (A : IMat128) (B : IRect128) : List Bound :=
  let c := mkLinCert128 A B
  let out := linOut128 A B c.R c.Xt c.D
  (List.range A.n).flatMap fun i => (List.range B.cols).map fun l =>
    let e := enclOf B.cols out i l
    (i, l, (Spec.bitsToRat? e.lo.toBits).getD 0, (Spec.bitsToRat? e.hi.toBits).getD 0)


/-! ### Building interval data from rationals (tight `Interval128` rounding) -/

/-- Interval matrix with entries `[lo i j, hi i j]` (rational, rounded outward
    to about `2⁻¹⁰⁶`). -/
def boxMat128 (n : Nat) (lo hi : Nat → Nat → Rat) : IMat128 :=
  IMat128.ofFn n fun i j =>
    Interval128.ofDD (Interval128.ddOfRatDown (lo i j)) (Interval128.ddOfRatUp (hi i j))

/-- Interval matrix with rational entries `q i j` (tight outward rounding). -/
def ratMat128 (n : Nat) (q : Nat → Nat → Rat) : IMat128 :=
  IMat128.ofFn n fun i j => (q i j : Interval128)

/-- Interval `rows × cols` matrix with entries `[lo i j, hi i j]`. -/
def boxRect128 (r c : Nat) (lo hi : Nat → Nat → Rat) : IRect128 :=
  IRect128.ofFn r c fun i j =>
    Interval128.ofDD (Interval128.ddOfRatDown (lo i j)) (Interval128.ddOfRatUp (hi i j))

/-- Interval `rows × cols` matrix with rational entries `q i j`. -/
def ratRect128 (r c : Nat) (q : Nat → Nat → Rat) : IRect128 :=
  IRect128.ofFn r c fun i j => (q i j : Interval128)

end Lin
end Interval64
