/-
Nonsymmetric / complex eigenvalue enclosures with a double-double residual.

Same method as `nsCheck` (`Interval64/LinEigNs.lean`): the real `2n × 2n` embedding of the
binary64 eigenvector matrix `X = Xr + i Xi`, the right-hand side `[A Xr; A Xi]`, and a
linear-system certificate, but with the trusted residual `I - R X̂` (and `A X`, `Z`) computed in
`Interval128` (`linCheck128`, `mulXP128`). `A` is an `IMat128`. The approximate inverse is a
double-double matrix. The binary64 path is unchanged. The disks are the same `NsDisk` values
(binary64 hulls of the `Interval128` enclosures), so `rhoLe`-style applications are shared
(`modLeD`, `reLeD`, `reNegD`, `modLtOneD`).
-/
import Interval64.LinEigNs
import Interval64.LinEig128

namespace Interval64
namespace Lin

open Interval128
open Mat

/-- The embedding `X̂` as a double-double point matrix (`lo = 0`). -/
def embDD (n : Nat) (Xr Xi : FloatArray) : DDRect :=
  DDRect.ofFloats (2 * n) (2 * n) (embX n Xr Xi)

/-- The right-hand side `[A Xr; A Xi]` (`2n × n`) in `Interval128`. -/
def nsB128 (A : IMat128) (Xr Xi : FloatArray) : IRect128 :=
  let P := mulXP128 A (DDRect.ofFloats A.n A.n Xr)
  let Q := mulXP128 A (DDRect.ofFloats A.n A.n Xi)
  IRect128.ofFn (2 * A.n) A.n fun i l =>
    if i < A.n then P.get i l else Q.get (i - A.n) l

/-- A certificate for the double-double nonsymmetric eigenvalue check. -/
structure NsCert128 where
  Xr : FloatArray
  Xi : FloatArray
  R : DDRect
  Xt : DDRect
  D : FloatArray
  deriving Inhabited

/-- Output of `linOut128` for `X̂ W = [A Xr; A Xi]`. -/
def nsOut128 (A : IMat128) (c : NsCert128) : FloatArray :=
  linOut128 (IMat128.ofDD (2 * A.n) (embDD A.n c.Xr c.Xi)) (nsB128 A c.Xr c.Xi) c.R c.Xt c.D

/-- The `n` disks (meaningful when `nsCheck128` passed). -/
def nsDisks128 (A : IMat128) (c : NsCert128) : Array NsDisk :=
  let out := nsOut128 A c
  Array.ofFn (n := A.n) fun i => nsDisk A.n out i.val

/-- **The certificate check** with a double-double residual. `n = 0` holds vacuously. -/
def nsCheck128 (A : IMat128) (c : NsCert128) : Bool :=
  let n := A.n
  n == 0 ||
    (allFinite c.Xr (n * n) && allFinite c.Xi (n * n) &&
      allFinite (embX n c.Xr c.Xi) ((2 * n) * (2 * n)) &&
      linCheck128 (IMat128.ofDD (2 * n) (embDD n c.Xr c.Xi)) (nsB128 A c.Xr c.Xi) c.R c.Xt c.D &&
      nsFinite n (nsOut128 A c))

/-- A full certificate (untrusted construction): `X` from the binary64 solver on the high
    words of `mid(A)`, then a double-double linear-system certificate. -/
def mkNsCert128 (A : IMat128) : NsCert128 :=
  let n := A.n
  let raw := approxEigNsF n A.midDD.hi
  let Xr := nsXr n raw
  let Xi := nsXi n raw
  let lc := mkLinCert128 (IMat128.ofDD (2 * n) (embDD n Xr Xi)) (nsB128 A Xr Xi)
  ⟨Xr, Xi, lc.R, lc.Xt, lc.D⟩

/-- `nsCheck128` with a freshly computed certificate. -/
def nsOK128 (A : IMat128) : Bool := nsCheck128 A (mkNsCert128 A)

/-- The disks from a fresh certificate (meaningful when `nsOK128 A = true`). -/
def nsI128 (A : IMat128) : Array NsDisk := nsDisks128 A (mkNsCert128 A)

/-- Spectral radius bound `|λ| ≤ s` for every real `A' ∈ A`. -/
def rhoLe128 (A : IMat128) (s : Rat) : Bool :=
  let c := mkNsCert128 A
  nsCheck128 A c && modLeD (nsDisks128 A c) s

/-- `Re λ ≤ s` for every eigenvalue of every real `A' ∈ A`. -/
def reLe128 (A : IMat128) (s : Rat) : Bool :=
  let c := mkNsCert128 A
  nsCheck128 A c && reLeD (nsDisks128 A c) s

/-- Hurwitz: `Re λ < 0` for every eigenvalue of every real `A' ∈ A`. -/
def hurwitzCheck128 (A : IMat128) : Bool :=
  let c := mkNsCert128 A
  nsCheck128 A c && reNegD (nsDisks128 A c)

/-- Schur: `|λ| < 1` for every eigenvalue of every real `A' ∈ A`. -/
def schurCheck128 (A : IMat128) : Bool :=
  let c := mkNsCert128 A
  nsCheck128 A c && modLtOneD (nsDisks128 A c)

end Lin
end Interval64
