/-
Verified eigenvalue enclosures with a double-double residual.

Same method as `eigCheck` (`Interval64/LinEig.lean`): an untrusted almost-
orthogonal `X`, the trusted product `B = A X` and a linear-system certificate
for `X C = B`, then Gershgorin disks of the enclosure of `C = X⁻¹ A X`. The
product and the residual `I - R X` (and `Z`) are computed in `Interval128`.

`A` is an `IMat128`, so a tight outward rounding of a rational matrix (for
example a Hilbert matrix) can be certified well past the binary64 limit of
`eigIsPD` (`H₁₁`). `X` may be a binary64 eigenvector matrix (`lo = 0`) or a
double-double refinement; `mkEigCert128` uses the same Jacobi sweep as
`mkEigCert` and embeds `X` as a double-double.

The binary64 path (`eigCheck`, `eigOK`, `eigIsPD`) is unchanged.
-/
import Interval64.LinEig
import Interval64.LinDD
import Interval64.LinSolve128

namespace Interval64
namespace Lin

open Interval128
open Mat

/-- `(A X) i l = Σ_k A i k * X k l` (`X` an `n × n` double-double point matrix). -/
def axEnt128 (A : IMat128) (X : DDRect) (i l : Nat) : Interval128 :=
  idot128 (fun k => A.get i k) (fun k => X.ent A.n k l) A.n

/-- Packed `A X`: entry `(i, l)` (index `p = i * n + l`) occupies `4p .. 4p+3`
    (`lh, ll, uh, ul`). Specification. -/
def mulXPSpec128 (A : IMat128) (X : DDRect) : FloatArray :=
  let n := A.n
  FloatArray.ofFn (4 * (n * n)) fun k =>
    let p := k / 4
    let e := axEnt128 A X (p / n) (p % n)
    let r := k % 4
    if r = 0 then e.lh else if r = 1 then e.ll else if r = 2 then e.uh else e.ul

/-- C implementation of `mulXPSpec128` (`c/iv64_matrix.c`). -/
@[extern "iv64_mul_xp128"]
opaque mulXPImpl128 (A : @& IMat128) (X : @& DDRect) : FloatArray

/-- Lean specification of `A X`. See `linOut128` for why this is not
    `@[implemented_by]`. Compiled tests compare `mulXPOut128C` against the spec. -/
def mulXPOut128 (A : IMat128) (X : DDRect) : FloatArray := mulXPSpec128 A X

/-- C implementation of `mulXPSpec128`, for compiled differential tests. -/
@[iv64_pure mulXPOut128]
def mulXPOut128C (A : IMat128) (X : DDRect) : FloatArray := mulXPImpl128 A X

/-- Interval matrix `A X` (`rows` and `cols` are definitionally `A.n`). -/
def mulXP128 (A : IMat128) (X : DDRect) : IRect128 :=
  let o := mulXPOut128 A X
  IRect128.ofFn A.n A.n fun i l =>
    let p := 4 * (i * A.n + l)
    ⟨fget o p, fget o (p + 1), fget o (p + 2), fget o (p + 3)⟩

/-- A certificate for the double-double eigenvalue check. -/
structure EigCert128 where
  X : DDRect
  R : DDRect
  Xt : DDRect
  D : FloatArray
  deriving Inhabited

/-- Enclosure of `C = X⁻¹ (A X)`, as an `n × n` row-major array of binary64
    intervals (hulls of the `Interval128` enclosures). -/
def eigC128 (A : IMat128) (c : EigCert128) : Array Interval64 :=
  let n := A.n
  let out := linOut128 (IMat128.ofDD n c.X) (mulXP128 A c.X) c.R c.Xt c.D
  Array.ofFn (n := n * n) fun p => enclOf n out (p.val / n) (p.val % n)

/-- The `n` Gershgorin intervals (binary64 hulls; meaningful when
    `eigCheck128` passed). -/
def eigEncl128 (A : IMat128) (c : EigCert128) : Array Interval64 :=
  let n := A.n
  let C := eigC128 A c
  Array.ofFn (n := n) fun i => gEncl n C i.val

/-- **The certificate check.** `n = 0` holds vacuously. -/
def eigCheck128 (A : IMat128) (c : EigCert128) : Bool :=
  let n := A.n
  n == 0 ||
    (allFiniteDD c.X (n * n) &&
      linCheck128 (IMat128.ofDD n c.X) (mulXP128 A c.X) c.R c.Xt c.D &&
      gFinite n (eigC128 A c))

/-- Eigenvector matrix from `approxEigDDF` output. -/
def eigVecsDD (n : Nat) (raw : FloatArray) : DDRect :=
  ⟨n, n,
    FloatArray.ofFn (n * n) fun k => fget raw (2 * (n + k)),
    FloatArray.ofFn (n * n) fun k => fget raw (2 * (n + k) + 1)⟩

/-- A full certificate: `X` from a double-double Jacobi sweep of `mid(A)`,
    then a linear-system certificate for `X C = A X`. -/
def mkEigCert128 (A : IMat128) : EigCert128 :=
  let n := A.n
  let m := A.midDD
  let X := eigVecsDD n (approxEigDDF n m.hi m.lo)
  let lc := mkLinCert128 (IMat128.ofDD n X) (mulXP128 A X)
  ⟨X, lc.R, lc.Xt, lc.D⟩

/-- `eigCheck128` with a freshly computed certificate. -/
def eigOK128 (A : IMat128) : Bool := eigCheck128 A (mkEigCert128 A)

/-- The Gershgorin intervals from a fresh certificate. Only meaningful when
    `eigOK128 A = true`. -/
def eigI128 (A : IMat128) : Array Interval64 := eigEncl128 A (mkEigCert128 A)

/-- `eigCheck128` plus rational bounds, for a given certificate. -/
def eigCertWithin128 (A : IMat128) (c : EigCert128) (bnds : List EigBound) : Bool :=
  eigCheck128 A c && eigBoundsOK A.n (eigEncl128 A c) bnds

/-- `eigCertWithin128` with a freshly computed certificate. -/
def eigWithin128 (A : IMat128) (bnds : List EigBound) : Bool :=
  eigCertWithin128 A (mkEigCert128 A) bnds

/-- `λ_min ≥ s`. -/
def lamMinGe128 (A : IMat128) (s : Rat) : Bool :=
  let c := mkEigCert128 A
  eigCheck128 A c && (List.range A.n).all fun i => (eigEncl128 A c).getD i zeroI |>.loGe s

/-- `λ_max ≤ s`. -/
def lamMaxLe128 (A : IMat128) (s : Rat) : Bool :=
  let c := mkEigCert128 A
  eigCheck128 A c && (List.range A.n).all fun i => (eigEncl128 A c).getD i zeroI |>.hiLe s

/-- Every symmetric `A' ∈ A` is positive definite (`0 < lo` of every interval). -/
def eigIsPD128 (A : IMat128) : Bool :=
  let c := mkEigCert128 A
  eigCheck128 A c && eigPos (eigEncl128 A c)

/-- Suggested rational bounds from a fresh certificate. -/
def suggestEigBounds128 (A : IMat128) : List EigBound :=
  let c := mkEigCert128 A
  let gs := eigEncl128 A c
  (List.range A.n).map fun i =>
    let e := gs.getD i zeroI
    (i, (Spec.bitsToRat? e.lo.toBits).getD 0, (Spec.bitsToRat? e.hi.toBits).getD 0)

end Lin
end Interval64
