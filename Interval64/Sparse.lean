/-
Sparse and structured interval matrices (CSR) with certified products, residuals and
linear-system checks.

`ISparse` is a `rows × cols` interval matrix in compressed sparse row form: row `i` holds the
positions `k ∈ [rowPtr[i], rowPtr[i+1])`, column `colIdx[k]` and value `[lo[k], hi[k]]`; every
other entry is `[0, 0]`. `wf` checks the layout (`rowPtr` monotone from `0`, columns
`< cols` and strictly increasing within each row, arrays long enough). Banded, diagonal,
triangular and dense matrices are built with `band`, `diag`, `ofIMat`, `ofRows`, `ofRatCSR`.

Trusted computations (directed rounding; C kernels attached with `@[iv64_by]`, bit-identical
to the Lean specifications, which are also the pure-Lean fallback):
* `spmv S X` : `S X` for an interval `cols × m` matrix `X`, `O(nnz · m)` (`iv64_spmv`);
* `spResidual S B Xt` : `B - S Xt`, `O(nnz · m)`;
* `lowerSolve` / `upperSolve` : interval forward / back substitution for triangular `S`
  (`O(nnz · m)`; `iv64_sp_lower`, `iv64_sp_upper`);
* `spLinCheck S B R Xt D` : the `linCheck` contraction test with `I - R S` and `B - S Xt`
  computed from the sparse `S` (`O(n · nnz + n² m)` instead of `O(n³)`; `iv64_sp_lin`).

Soundness (Mathlib layer, `RealFP.Sparse`): every real `A'` in `S` (`S.Mem A'`) and `B'` in
`B` satisfy the enclosures. A matrix in `S` has zeros outside the pattern.
-/
import Interval64.LinSolve

namespace Interval64

/-- A `rows × cols` interval matrix in CSR form (see the module documentation). -/
structure ISparse where
  rows : Nat
  cols : Nat
  rowPtr : Array Nat
  colIdx : Array Nat
  lo : FloatArray
  hi : FloatArray
  deriving Inhabited

namespace ISparse

open Mat

/-- `rowPtr[i]` (`0` if missing). -/
def rp (S : ISparse) (i : Nat) : Nat := S.rowPtr.getD i 0
/-- `colIdx[k]` (`0` if missing). -/
def ci (S : ISparse) (k : Nat) : Nat := S.colIdx.getD k 0
/-- Value at position `k`. -/
def val (S : ISparse) (k : Nat) : Interval64 := ⟨fget S.lo k, fget S.hi k⟩
/-- Number of stored entries of row `i`. -/
def rlen (S : ISparse) (i : Nat) : Nat := S.rp (i + 1) - S.rp i
/-- Number of stored entries. -/
def nnz (S : ISparse) : Nat := S.rp S.rows

/-- Position of column `j` among the positions `[p, p + len)`, if any. -/
def findAux (S : ISparse) (j : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | p, len + 1 => if S.ci p = j then some p else findAux S j (p + 1) len

/-- Position of entry `(i, j)`, if stored. -/
def findK (S : ISparse) (i j : Nat) : Option Nat := S.findAux j (S.rp i) (S.rlen i)

/-- Entry `(i, j)` (`[0, 0]` if not stored). -/
def get (S : ISparse) (i j : Nat) : Interval64 :=
  match S.findK i j with
  | some k => S.val k
  | none => zeroI

/-- Row `i` is well formed: `rp i ≤ rp (i+1)`, columns `< cols`, strictly increasing. -/
def rowOK (S : ISparse) (i : Nat) : Bool :=
  decide (S.rp i ≤ S.rp (i + 1)) &&
  (List.range (S.rlen i)).all fun t =>
    decide (S.ci (S.rp i + t) < S.cols) &&
      (t == 0 || decide (S.ci (S.rp i + t - 1) < S.ci (S.rp i + t)))

/-- The CSR layout is well formed. -/
def wf (S : ISparse) : Bool :=
  S.rowPtr.size == S.rows + 1 && S.rp 0 == 0 && (List.range S.rows).all S.rowOK &&
    decide (S.nnz ≤ S.colIdx.size) && decide (S.nnz ≤ S.lo.size) && decide (S.nnz ≤ S.hi.size)

/-! ### Constructors (untrusted: `wf` is checked where it matters) -/

/-- From rows of `(column, value)` pairs (columns should be increasing). -/
def ofRows (nr nc : Nat) (rs : Array (Array (Nat × Interval64))) : ISparse := Id.run do
  let mut rp : Array Nat := #[0]
  let mut cidx : Array Nat := #[]
  let mut lo : Array Float := #[]
  let mut hi : Array Float := #[]
  for i in [0:nr] do
    for (j, v) in rs.getD i #[] do
      cidx := cidx.push j
      lo := lo.push v.lo
      hi := hi.push v.hi
    rp := rp.push cidx.size
  return ⟨nr, nc, rp, cidx, ⟨lo⟩, ⟨hi⟩⟩

/-- `n × n` band matrix: entries `f i j` for `i - kl ≤ j ≤ i + ku` (diagonal: `kl = ku = 0`;
    lower triangular: `ku = 0`, `kl = n`; upper: `kl = 0`, `ku = n`). -/
def band (n kl ku : Nat) (f : Nat → Nat → Interval64) : ISparse :=
  ofRows n n <| Array.ofFn (n := n) fun i =>
    let j0 := i.val - kl
    let j1 := min n (i.val + ku + 1)
    (Array.range (j1 - j0)).map fun t => (j0 + t, f i.val (j0 + t))

/-- Diagonal matrix. -/
def diag (n : Nat) (f : Nat → Interval64) : ISparse := band n 0 0 fun i _ => f i

/-- Sparse copy of a dense `IMat`, dropping entries that are exactly `[0, 0]`. -/
def ofIMat (M : IMat) : ISparse :=
  ofRows M.n M.n <| Array.ofFn (n := M.n) fun i =>
    ((Array.range M.n).filter fun j =>
      let e := M.get i.val j
      !(e.lo == 0 && e.hi == 0)).map fun j => (j, M.get i.val j)

/-- Exact rational CSR data `q` (values rounded outward to intervals). -/
def ofRatCSR (nr nc : Nat) (rowPtr colIdx : Array Nat) (q : Array Rat) : ISparse :=
  ⟨nr, nc, rowPtr, colIdx, FloatArray.ofFn q.size fun k => (q.getD k 0 : Interval64).lo,
    FloatArray.ofFn q.size fun k => (q.getD k 0 : Interval64).hi⟩

/-- Dense copy (`n × n` with `n = rows`). -/
def toIMat (S : ISparse) : IMat := IMat.ofFn S.rows fun i j => S.get i j

/-- Midpoint as a dense row-major float matrix (untrusted helper). -/
def midDense (S : ISparse) : FloatArray :=
  FloatArray.ofFn (S.rows * S.cols) fun p =>
    let e := S.get (p / S.cols) (p % S.cols)
    0.5 * e.lo + 0.5 * e.hi

end ISparse

namespace Lin

open Mat ISparse

/-! ### Sparse × interval matrix product -/

/-- `(S X) i l = Σ_{k ∈ row i} S.val k * X (ci k) l` (stored order, from `[0, 0]`). -/
def spEnt (S : ISparse) (X : IRect) (i l : Nat) : Interval64 :=
  isum (fun t => S.val (S.rp i + t) * X.get (S.ci (S.rp i + t)) l) (S.rlen i)

/-- Packed `S X` (`rows × m`, `lo, hi` pairs). Specification. -/
def spmvSpec (S : ISparse) (X : IRect) : FloatArray :=
  let m := X.cols
  FloatArray.ofFn (2 * (S.rows * m)) fun k =>
    let p := k / 2
    let e := spEnt S X (p / m) (p % m)
    if k % 2 = 0 then e.lo else e.hi

/-- C implementation of `spmvSpec` (`c/iv64_matrix.c`). -/
@[extern "iv64_spmv"]
opaque spmvImpl (S : @& ISparse) (X : @& IRect) : FloatArray

/-- `S X` packed (Lean spec; C at runtime). -/
@[iv64_by spmvImpl]
def spmvOut (S : @& ISparse) (X : @& IRect) : FloatArray := spmvSpec S X

/-- Unpack `lo, hi` pairs into an `r × c` interval matrix. -/
def unpackRect (r c : Nat) (o : FloatArray) : IRect :=
  { rows := r, cols := c
    lo := FloatArray.ofFn (r * c) fun k => fget o (2 * k)
    hi := FloatArray.ofFn (r * c) fun k => fget o (2 * k + 1) }

/-- **Certified sparse product** `S X` (`rows × X.cols`). -/
def spmv (S : ISparse) (X : IRect) : IRect := unpackRect S.rows X.cols (spmvOut S X)

/-- **Certified residual** `B - S Xt` (`rows × B.cols`; `Xt` an interval `cols × m` matrix). -/
def spResidual (S : ISparse) (B Xt : IRect) : IRect :=
  let P := spmv S Xt
  IRect.ofFn S.rows B.cols fun i l => B.get i l - P.get i l

/-! ### Triangular solves (interval substitution) -/

/-- Row `i` is lower triangular with the diagonal stored last and `0 ∉` the diagonal. -/
def lowerRowOK (S : ISparse) (i : Nat) : Bool :=
  decide (0 < S.rlen i) && S.ci (S.rp (i + 1) - 1) == i &&
    (let d := S.val (S.rp (i + 1) - 1); decide (0 < d.lo) || decide (d.hi < 0))

/-- `S` is square, well formed, lower triangular with an invertible diagonal. -/
def lowerOK (S : ISparse) : Bool :=
  S.wf && S.rows == S.cols && (List.range S.rows).all (lowerRowOK S)

/-- `x_il = (B_il - Σ_{stored j < i} S_ij x_jl) / S_ii`, with `X` the rows `< i`. -/
def lowRow (S : ISparse) (B : IRect) (X : Array Interval64) (i l : Nat) : Interval64 :=
  let m := B.cols
  let p := S.rp i
  let s := isum (fun t => S.val (p + t) * X.getD (S.ci (p + t) * m + l) zeroI) (S.rlen i - 1)
  (B.get i l - s) / S.val (S.rp (i + 1) - 1)

/-- Rows `0 … i-1` of the forward substitution, row-major. -/
def lowerArr (S : ISparse) (B : IRect) : Nat → Array Interval64
  | 0 => #[]
  | i + 1 =>
    let X := lowerArr S B i
    X ++ Array.ofFn (n := B.cols) fun l => lowRow S B X i l.val

/-- Packed forward substitution (`rows × m`, `lo, hi` pairs). Specification. -/
def lowerSpec (S : ISparse) (B : IRect) : FloatArray :=
  let X := lowerArr S B S.rows
  FloatArray.ofFn (2 * (S.rows * B.cols)) fun k =>
    let e := X.getD (k / 2) zeroI
    if k % 2 = 0 then e.lo else e.hi

/-- C implementation of `lowerSpec`. -/
@[extern "iv64_sp_lower"]
opaque lowerImpl (S : @& ISparse) (B : @& IRect) : FloatArray

/-- Forward substitution (Lean spec; C at runtime). -/
@[iv64_by lowerImpl]
def lowerOut (S : @& ISparse) (B : @& IRect) : FloatArray := lowerSpec S B

/-- **Certified lower-triangular solve**: meaningful when `lowerOK S` and `B.rows = S.rows`. -/
def lowerSolve (S : ISparse) (B : IRect) : IRect := unpackRect S.rows B.cols (lowerOut S B)

/-- Row `i` is upper triangular with the diagonal stored first and `0 ∉` the diagonal. -/
def upperRowOK (S : ISparse) (i : Nat) : Bool :=
  decide (0 < S.rlen i) && S.ci (S.rp i) == i &&
    (let d := S.val (S.rp i); decide (0 < d.lo) || decide (d.hi < 0))

/-- `S` is square, well formed, upper triangular with an invertible diagonal. -/
def upperOK (S : ISparse) : Bool :=
  S.wf && S.rows == S.cols && (List.range S.rows).all (upperRowOK S)

/-- `x_il = (B_il - Σ_{stored j > i} S_ij x_jl) / S_ii`; `X` holds rows `n-1, n-2, …` (row `r`
    at block `n-1-r`). -/
def upRow (S : ISparse) (B : IRect) (X : Array Interval64) (i l : Nat) : Interval64 :=
  let m := B.cols
  let n := S.rows
  let p := S.rp i
  let s := isum (fun t => S.val (p + 1 + t) *
      X.getD ((n - 1 - S.ci (p + 1 + t)) * m + l) zeroI) (S.rlen i - 1)
  (B.get i l - s) / S.val p

/-- Rows `n-1, …, n-c` of the back substitution (block `b` is row `n-1-b`). -/
def upperArr (S : ISparse) (B : IRect) : Nat → Array Interval64
  | 0 => #[]
  | c + 1 =>
    let X := upperArr S B c
    X ++ Array.ofFn (n := B.cols) fun l => upRow S B X (S.rows - 1 - c) l.val

/-- Packed back substitution (`rows × m`, row-major `lo, hi` pairs). Specification. -/
def upperSpec (S : ISparse) (B : IRect) : FloatArray :=
  let n := S.rows
  let m := B.cols
  let X := upperArr S B n
  FloatArray.ofFn (2 * (n * m)) fun k =>
    let p := k / 2
    let e := X.getD ((n - 1 - p / m) * m + p % m) zeroI
    if k % 2 = 0 then e.lo else e.hi

/-- C implementation of `upperSpec`. -/
@[extern "iv64_sp_upper"]
opaque upperImpl (S : @& ISparse) (B : @& IRect) : FloatArray

/-- Back substitution (Lean spec; C at runtime). -/
@[iv64_by upperImpl]
def upperOut (S : @& ISparse) (B : @& IRect) : FloatArray := upperSpec S B

/-- **Certified upper-triangular solve**: meaningful when `upperOK S` and `B.rows = S.rows`. -/
def upperSolve (S : ISparse) (B : IRect) : IRect := unpackRect S.rows B.cols (upperOut S B)

/-! ### Sparse `linCheck` -/

/-- `Σ_{k < len, c k} f k`, left to right from `[0, 0]`, skipping `k` with `c k = false`. -/
def isumIf (f : Nat → Interval64) (c : Nat → Bool) : Nat → Interval64
  | 0 => zeroI
  | k + 1 => if c k then isumIf f c k + f k else isumIf f c k

/-- `C i j = δ_ij - Σ_{k : (k, j) stored} R i k * S k j` (increasing `k`). -/
def spCEnt (S : ISparse) (R : FloatArray) (i j : Nat) : Interval64 :=
  (if i = j then point 1 else zeroI) -
    isumIf (fun k => match S.findK k j with
        | some p => xent S.rows R i k * S.val p
        | none => zeroI)
      (fun k => (S.findK k j).isSome) S.rows

/-- All of `C`, row-major. -/
def spCArr (S : ISparse) (R : FloatArray) : Array Interval64 :=
  Array.ofFn (n := S.rows * S.rows) fun k => spCEnt S R (k.val / S.rows) (k.val % S.rows)

/-- Residual `B k l - Σ_{p ∈ row k} S.val p * Xt (ci p) l`. -/
def spResEnt (S : ISparse) (B : IRect) (Xt : FloatArray) (k l : Nat) : Interval64 :=
  B.get k l - isum (fun t => S.val (S.rp k + t) * xtI B.cols Xt (S.ci (S.rp k + t)) l) (S.rlen k)

/-- All residuals, row-major `n × m`. -/
def spResArr (S : ISparse) (B : IRect) (Xt : FloatArray) : Array Interval64 :=
  Array.ofFn (n := S.rows * B.cols) fun k => spResEnt S B Xt (k.val / B.cols) (k.val % B.cols)

/-- `linSpec` with the matrices `C ∋ I - R A` and `res ∋ B - A Xt` given (same layout:
    `t.hi, E.lo, E.hi` per entry, then `ρ_i.hi`). -/
def linSpecOf (n m : Nat) (C res : Array Interval64) (R Xt D : FloatArray) : FloatArray :=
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

/-- The sparse linear-system computation. Specification. -/
def spLinSpec (S : ISparse) (B : IRect) (R Xt D : FloatArray) : FloatArray :=
  linSpecOf S.rows B.cols (spCArr S R) (spResArr S B Xt) R Xt D

/-- C implementation of `spLinSpec`. -/
@[extern "iv64_sp_lin"]
opaque spLinImpl (S : @& ISparse) (B : @& IRect) (R Xt D : @& FloatArray) : FloatArray

/-- Sparse linear-system computation (Lean spec; C at runtime). -/
@[iv64_by spLinImpl]
def spLinOut (S : @& ISparse) (B : @& IRect) (R Xt D : @& FloatArray) : FloatArray :=
  spLinSpec S B R Xt D

/-- **The sparse certificate check** (same certificate as `linCheck`). -/
def spLinCheck (S : ISparse) (B : IRect) (R Xt D : FloatArray) : Bool :=
  S.wf && S.rows == S.cols && decide (0 < B.cols) && B.rows == S.rows &&
    allFinite R (S.rows * S.rows) && allFinite Xt (S.rows * B.cols) && allFinite D B.cols &&
    tOK S.rows B.cols (spLinOut S B R Xt D) D

/-- Certificate (untrusted): `R = mid(S)⁻¹` (dense), `Xt` refined twice, radii as `chooseD`. -/
def mkSpLinCert (S : ISparse) (B : IRect) : LinCert :=
  let n := S.rows
  let m := B.cols
  let a := S.midDense
  let b := B.midF
  let R := approxInvF n a
  let x0 := mulF n m R b
  let x1 := refineF n m a R b x0
  let Xt := refineF n m a R b x1
  let out := spLinOut S B R Xt (FloatArray.ofFn m fun _ => 0)
  let alpha := (List.range n).foldl (fun s i => max s (fget out (3 * (n * m) + i))) 0
  let D := FloatArray.ofFn m fun l =>
    let beta := (List.range n).foldl (fun s i => max s (fget out (3 * (i * m + l)))) 0
    if alpha < 1 then bumpUp (2 * beta / (1 - alpha)) else 0
  ⟨R, Xt, D⟩

/-- `spLinCheck` with a fresh certificate. -/
def spSolveCheck (S : ISparse) (B : IRect) : Bool :=
  let c := mkSpLinCert S B
  spLinCheck S B c.R c.Xt c.D

/-- `spLinCheck` plus rational bounds on the solution (use with `native_decide`). -/
def spSolveWithin (S : ISparse) (B : IRect) (bnds : List Bound) : Bool :=
  let c := mkSpLinCert S B
  spLinCheck S B c.R c.Xt c.D && boundsOK S.rows B.cols (spLinOut S B c.R c.Xt c.D) bnds

/-- Rational bounds for a triangular solve. -/
def rectBoundsOK (X : IRect) (bnds : List Bound) : Bool :=
  bnds.all fun b => decide (b.1 < X.rows) && decide (b.2.1 < X.cols) &&
    (X.get b.1 b.2.1).loGe b.2.2.1 && (X.get b.1 b.2.1).hiLe b.2.2.2

/-- `lowerOK` plus rational bounds on `S⁻¹ B`. -/
def lowerWithin (S : ISparse) (B : IRect) (bnds : List Bound) : Bool :=
  lowerOK S && B.rows == S.rows && rectBoundsOK (lowerSolve S B) bnds

/-- `upperOK` plus rational bounds on `S⁻¹ B`. -/
def upperWithin (S : ISparse) (B : IRect) (bnds : List Bound) : Bool :=
  upperOK S && B.rows == S.rows && rectBoundsOK (upperSolve S B) bnds

end Lin
end Interval64
