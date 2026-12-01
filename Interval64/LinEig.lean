/-
Verified eigenvalue enclosures for real symmetric (interval) matrices.

Untrusted input: an approximate eigenvector matrix `X` (`n × n`, row-major; any
floats — a poor choice only makes the check fail). Typically the columns of a
binary64 eigendecomposition of `mid(A)`, already sorted by increasing
approximate eigenvalue (`approxEig` / `mkEigCert`).

Trusted computation:
* `B = A X` (interval matrix–point matrix product, `mulXPSpec`; C kernel
  `iv64_mul_xp`, bit-identical),
* a linear-system certificate for `X C = B`, giving an enclosure of
  `C = X⁻¹ A X` (`linCheck`, already proved sound),
* Gershgorin intervals `g_i = C_ii + [-r_i, r_i]`, `r_i = Σ_{j≠i} |C_ij|`.

`eigCheck` asks that the linear-system check pass and that every `g_i` be
finite. Then for every real symmetric `A' ∈ A`: the eigenvalues of `A'` all lie
in the union of the `g_i`, so `λ_min(A') ≥ min_i g_i.lo` and
`λ_max(A') ≤ max_i g_i.hi`. If every `g_i.lo > 0` then `A'` is positive
definite (`RealFP.Lin` in the Mathlib layer).
-/
import Interval64.LinSolve

namespace Interval64
namespace Lin

open Mat

/-- `(A X) i l = Σ_k A i k * X k l` (`X` an `n × n` point matrix, row-major). -/
def axEnt (A : IMat) (X : FloatArray) (i l : Nat) : Interval64 :=
  idot (fun k => A.get i k) (fun k => xent A.n X k l) A.n

/-- Packed `A X`: entry `(i, l)` (index `p = i * n + l`) occupies `2p, 2p+1`
    (`lo`, `hi`). Specification. -/
def mulXPSpec (A : IMat) (X : FloatArray) : FloatArray :=
  let n := A.n
  FloatArray.ofFn (2 * (n * n)) fun k =>
    let p := k / 2
    let e := axEnt A X (p / n) (p % n)
    if k % 2 = 0 then e.lo else e.hi

/-- C implementation of `mulXPSpec` (`c/iv64_matrix.c`). -/
@[extern "iv64_mul_xp"]
opaque mulXPImpl (A : @& IMat) (X : @& FloatArray) : FloatArray

/-- `A X` packed as `lo, hi` pairs (Lean spec; C at runtime). -/
@[iv64_by mulXPImpl]
def mulXPOut (A : @& IMat) (X : @& FloatArray) : FloatArray := mulXPSpec A X

/-- Interval matrix `A X` (`rows` and `cols` are definitionally `A.n`). -/
def mulXP (A : IMat) (X : FloatArray) : IRect :=
  let o := mulXPOut A X
  { rows := A.n, cols := A.n
    lo := FloatArray.ofFn (A.n * A.n) fun k => fget o (2 * k)
    hi := FloatArray.ofFn (A.n * A.n) fun k => fget o (2 * k + 1) }

/-- Radius `Σ_{j ≠ i} |C i j|` as an interval (left-to-right `isumSkip`). -/
def gRadI (n : Nat) (C : Array Interval64) (i : Nat) : Interval64 :=
  isumSkip (fun j => Interval64.abs (C.getD (i * n + j) zeroI)) i n

/-- Gershgorin interval for row `i` of the enclosure of `C`. -/
def gEncl (n : Nat) (C : Array Interval64) (i : Nat) : Interval64 :=
  let r := (gRadI n C i).hi
  C.getD (i * n + i) zeroI + dI r

/-- A certificate for the eigenvalue check. -/
structure EigCert where
  X : FloatArray
  R : FloatArray
  Xt : FloatArray
  D : FloatArray
  deriving Inhabited

/-- Enclosure of `C = X⁻¹ (A X)`, as an `n × n` row-major array of intervals. -/
def eigC (A : IMat) (c : EigCert) : Array Interval64 :=
  let n := A.n
  let out := linOut (IMat.ofFloats n c.X) (mulXP A c.X) c.R c.Xt c.D
  Array.ofFn (n := n * n) fun p => enclOf n out (p.val / n) (p.val % n)

/-- The `n` Gershgorin intervals (meaningful when `eigCheck` passed). -/
def eigEncl (A : IMat) (c : EigCert) : Array Interval64 :=
  let n := A.n
  let C := eigC A c
  Array.ofFn (n := n) fun i => gEncl n C i.val

/-- Every Gershgorin interval is finite. -/
def gFinite (n : Nat) (C : Array Interval64) : Bool :=
  (List.range n).all fun i =>
    let g := gEncl n C i
    !g.lo.isNaN && !g.lo.isInf && !g.hi.isNaN && !g.hi.isInf &&
      !(gRadI n C i).hi.isNaN && !(gRadI n C i).hi.isInf &&
      decide (0 ≤ (gRadI n C i).hi)

/-- **The certificate check.** `n = 0` holds vacuously. -/
def eigCheck (A : IMat) (c : EigCert) : Bool :=
  let n := A.n
  n == 0 ||
    (allFinite c.X (n * n) &&
      linCheck (IMat.ofFloats n c.X) (mulXP A c.X) c.R c.Xt c.D &&
      gFinite n (eigC A c))

/-- The intervals are pairwise disjoint (`g_i` to the left of `g_j` or vice versa). -/
def eigDisjoint (gs : Array Interval64) : Bool :=
  (List.range gs.size).all fun i => (List.range gs.size).all fun j =>
    i == j ||
      decide ((gs.getD i zeroI).hi < (gs.getD j zeroI).lo) ||
      decide ((gs.getD j zeroI).hi < (gs.getD i zeroI).lo)

/-- Lower bound on `λ_min` read from the intervals (`+∞` if there are none). -/
def lamMinLo (gs : Array Interval64) : Float :=
  (List.range gs.size).foldl (fun s i => min s (gs.getD i zeroI).lo) Float.inf

/-- Upper bound on `λ_max` (`−∞` if there are none). -/
def lamMaxHi (gs : Array Interval64) : Float :=
  (List.range gs.size).foldl (fun s i => max s (gs.getD i zeroI).hi) (-Float.inf)

/-- Every interval has `0 < lo` (a sufficient check for positive-definiteness). -/
def eigPos (gs : Array Interval64) : Bool :=
  (List.range gs.size).all fun i => decide (0 < (gs.getD i zeroI).lo)


/-! ### Untrusted helpers -/

/-- Approximate eigendecomposition of a row-major `n × n` float matrix
    (`c/iv64_matrix.c`; untrusted: its result is only an input to `eigCheck`).
    The input is symmetrised. The output is `n` eigenvalues (ascending) followed
    by `n × n` eigenvectors (row-major, column `j` for eigenvalue `j`). -/
@[extern "iv64_approx_eig"]
opaque approxEigImpl (n : @& Nat) (a : @& FloatArray) : FloatArray

/-- `approxEigImpl` behind a compiled definition (so interpreted code finds it). In the pure-Lean
    build it is `PureK.approxEig`. -/
@[iv64_pure PureK.approxEig]
def approxEigF (n : Nat) (a : FloatArray) : FloatArray := approxEigImpl n a

/-- Symmetrised midpoint of an interval matrix (round to nearest; untrusted). -/
def midSym (A : IMat) : FloatArray :=
  let m := A.midF
  FloatArray.ofFn (A.n * A.n) fun p =>
    let i := p / A.n
    let j := p % A.n
    0.5 * fget m (i * A.n + j) + 0.5 * fget m (j * A.n + i)

/-- Eigenvector matrix (row-major) from `approxEigF` output. -/
def eigVecs (n : Nat) (raw : FloatArray) : FloatArray :=
  FloatArray.ofFn (n * n) fun k => fget raw (n + k)

/-- Approximate eigenvalues from `approxEigF` output. -/
def eigVals (n : Nat) (raw : FloatArray) : FloatArray :=
  FloatArray.ofFn n fun k => fget raw k

/-- A full certificate: `X` from `approxEig`, then a linear-system certificate
    for `X C = A X`. -/
def mkEigCert (A : IMat) : EigCert :=
  let n := A.n
  let X := eigVecs n (approxEigF n (midSym A))
  let lc := mkLinCert (IMat.ofFloats n X) (mulXP A X)
  ⟨X, lc.R, lc.Xt, lc.D⟩

/-- `eigCheck` with a freshly computed certificate. -/
def eigOK (A : IMat) : Bool := eigCheck A (mkEigCert A)

/-- The Gershgorin intervals from a fresh certificate. Only meaningful when
    `eigOK A = true`. -/
def eigI (A : IMat) : Array Interval64 := eigEncl A (mkEigCert A)


/-! ### Rational bounds -/

/-- A requested bound: Gershgorin interval `i` (and thus the eigenvalue it
    contains, when the intervals are disjoint) lies in `[lo, hi]`. -/
abbrev EigBound := Nat × Rat × Rat

/-- Every requested bound holds for the computed intervals. -/
def eigBoundsOK (n : Nat) (gs : Array Interval64) (bnds : List EigBound) : Bool :=
  bnds.all fun b =>
    decide (b.1 < n) && (gs.getD b.1 zeroI).loGe b.2.1 && (gs.getD b.1 zeroI).hiLe b.2.2

/-- `eigCheck` plus rational bounds, for a given certificate. -/
def eigCertWithin (A : IMat) (c : EigCert) (bnds : List EigBound) : Bool :=
  eigCheck A c && eigBoundsOK A.n (eigEncl A c) bnds

/-- `eigCertWithin` with a freshly computed certificate (use with `native_decide`). -/
def eigWithin (A : IMat) (bnds : List EigBound) : Bool :=
  eigCertWithin A (mkEigCert A) bnds

/-- `λ_min ≥ s`: the check passes and every interval lies on `[s, +∞)`. -/
def lamMinGe (A : IMat) (s : Rat) : Bool :=
  let c := mkEigCert A
  eigCheck A c && (List.range A.n).all fun i => (eigEncl A c).getD i zeroI |>.loGe s

/-- `λ_max ≤ s`. -/
def lamMaxLe (A : IMat) (s : Rat) : Bool :=
  let c := mkEigCert A
  eigCheck A c && (List.range A.n).all fun i => (eigEncl A c).getD i zeroI |>.hiLe s

/-- Every symmetric `A' ∈ A` is positive definite (`0 < lo` of every interval). -/
def eigIsPD (A : IMat) : Bool :=
  let c := mkEigCert A
  eigCheck A c && eigPos (eigEncl A c)

/-- Bounds `[lo, hi]` for every interval from a fresh certificate, as rationals
    with the exact binary64 endpoints (an untrusted helper for writing
    `eigWithin` goals). -/
def suggestEigBounds (A : IMat) : List EigBound :=
  let c := mkEigCert A
  let gs := eigEncl A c
  (List.range A.n).map fun i =>
    let e := gs.getD i zeroI
    (i, (Spec.bitsToRat? e.lo.toBits).getD 0, (Spec.bitsToRat? e.hi.toBits).getD 0)

/-- Outward rounding of suggested bounds to multiples of `1 / den`. -/
def roundEigBounds (den : Nat) (bs : List EigBound) : List EigBound :=
  bs.map fun (i, lo, hi) =>
    (i, ((lo * den).floor : Rat) / den, ((hi * den).ceil : Rat) / den)


/-! ### Comparison only: Gershgorin on `A` itself -/

/-- Naive Gershgorin disks of `A` (no similarity). Comparison only; not used by
    any certificate. -/
def naiveGersh (A : IMat) : Array Interval64 :=
  Array.ofFn (n := A.n) fun i =>
    let r := (isumSkip (fun j => Interval64.abs (A.get i.val j)) i.val A.n).hi
    A.get i.val i.val + dI r

end Lin
end Interval64
