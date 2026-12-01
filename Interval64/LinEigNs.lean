/-
Verified eigenvalue enclosures for general (nonsymmetric) real matrices, complex
eigenvalues included, for a real matrix `A` or every real matrix in an interval box.

Untrusted input: an approximate complex eigenvector matrix `X = Xr + i Xi` (`n × n`
each, row-major; any floats: a poor choice only makes the check fail), typically from
`approxEigNsF` (complex Hessenberg + shifted QR in binary64).

No complex interval type is needed. The complex matrix `X` is replaced by the real
`2n × 2n` embedding `X̂ = [[Xr, -Xi], [Xi, Xr]]`. For a real `A`, `X̂ Ŵ = diag(A, A) X̂`
has the first block column `[A Xr; A Xi]` on the right, so a real linear-system check
(`linCheck`, already proved) with point matrix `X̂` and right-hand side
`B = [A Xr; A Xi]` (`2n × n`, computed with the proved `mulXP`) gives an enclosure of
`W = [P; Q] = X̂⁻¹ B`, and `P + i Q = X⁻¹ A X` as a complex matrix.

Trusted check `nsCheck`: `Xr`, `Xi`, `X̂` finite, `linCheck` passes, and every complex
Gershgorin disk is finite. The disk `i` has centre box `Re ∈ (P_ii enclosure)`,
`Im ∈ (Q_ii enclosure)` and radius `r_i ≥ Σ_{j≠i} (|P_ij| + |Q_ij|)` (an upper bound of
`Σ_{j ≠ i} |C_ij|`). Then every complex eigenvalue of every real `A' ∈ A` lies in the
union of the disks (`RealFP.Lin.nsCheck_sound`, Mathlib layer).

Applications: `rhoLe` (spectral radius bound), `reLe` / `hurwitzCheck` (all `Re λ < 0`),
`schurCheck` (all `|λ| < 1`).
-/
import Interval64.LinEig

namespace Interval64
namespace Lin

open Mat

/-- The real `2n × 2n` embedding `[[Xr, -Xi], [Xi, Xr]]` (row-major, row length `2n`). -/
def embX (n : Nat) (Xr Xi : FloatArray) : FloatArray :=
  FloatArray.ofFn ((2 * n) * (2 * n)) fun p =>
    let i := p / (2 * n)
    let j := p % (2 * n)
    if i < n then
      (if j < n then fget Xr (i * n + j) else -(fget Xi (i * n + (j - n))))
    else
      (if j < n then fget Xi ((i - n) * n + j) else fget Xr ((i - n) * n + (j - n)))

/-- The right-hand side `[A Xr; A Xi]` (`2n × n`). -/
def nsB (A : IMat) (Xr Xi : FloatArray) : IRect :=
  let P := mulXP A Xr
  let Q := mulXP A Xi
  IRect.ofFn (2 * A.n) A.n fun i l =>
    if i < A.n then P.get i l else Q.get (i - A.n) l

/-- A certificate for the nonsymmetric eigenvalue check: the eigenvector matrix
    `X = Xr + i Xi` and a linear-system certificate for `X̂ W = B`. -/
structure NsCert where
  Xr : FloatArray
  Xi : FloatArray
  R : FloatArray
  Xt : FloatArray
  D : FloatArray
  deriving Inhabited

/-- Output of the linear-system computation (`linOut`) for `X̂ W = [A Xr; A Xi]`. -/
def nsOut (A : IMat) (c : NsCert) : FloatArray :=
  linOut (IMat.ofFloats (2 * A.n) (embX A.n c.Xr c.Xi)) (nsB A c.Xr c.Xi) c.R c.Xt c.D

/-- A complex Gershgorin disk: centre in the box `re × im`, closed radius `r`. -/
structure NsDisk where
  re : Interval64
  im : Interval64
  r : Float
  deriving Inhabited

/-- Radius `Σ_{j ≠ i} (|P_ij| + |Q_ij|)` as an interval (left-to-right). -/
def nsRadI (n : Nat) (out : FloatArray) (i : Nat) : Interval64 :=
  isumSkip (fun j => Interval64.abs (enclOf n out i j) + Interval64.abs (enclOf n out (n + i) j)) i n

/-- Disk `i`, read from the output of `nsOut`. -/
def nsDisk (n : Nat) (out : FloatArray) (i : Nat) : NsDisk :=
  ⟨enclOf n out i i, enclOf n out (n + i) i, (nsRadI n out i).hi⟩

/-- The `n` disks (meaningful when `nsCheck` passed). -/
def nsDisks (A : IMat) (c : NsCert) : Array NsDisk :=
  let out := nsOut A c
  Array.ofFn (n := A.n) fun i => nsDisk A.n out i.val

/-- A float is neither NaN nor infinite. -/
def fin1 (x : Float) : Bool := !x.isNaN && !x.isInf

/-- The disk has finite centre box and finite radius `≥ 0`. -/
def dFinite (d : NsDisk) : Bool :=
  fin1 d.re.lo && fin1 d.re.hi && fin1 d.im.lo && fin1 d.im.hi && fin1 d.r && decide (0 ≤ d.r)

/-- Every disk is finite. -/
def nsFinite (n : Nat) (out : FloatArray) : Bool :=
  (List.range n).all fun i => dFinite (nsDisk n out i)

/-- **The certificate check.** `n = 0` holds vacuously. -/
def nsCheck (A : IMat) (c : NsCert) : Bool :=
  let n := A.n
  n == 0 ||
    (allFinite c.Xr (n * n) && allFinite c.Xi (n * n) &&
      allFinite (embX n c.Xr c.Xi) ((2 * n) * (2 * n)) &&
      linCheck (IMat.ofFloats (2 * n) (embX n c.Xr c.Xi)) (nsB A c.Xr c.Xi) c.R c.Xt c.D &&
      nsFinite n (nsOut A c))

/-- Interval for `Re λ` over the disk: `re + [-r, r]`. -/
def dRe (d : NsDisk) : Interval64 := d.re + dI d.r

/-- Interval for `Im λ` over the disk. -/
def dIm (d : NsDisk) : Interval64 := d.im + dI d.r

/-- Interval for `|λ|` over the disk: `√(|re|² + |im|²) + [-r, r]`. -/
def dMod (d : NsDisk) : Interval64 :=
  Interval64.sqrt (Interval64.abs d.re * Interval64.abs d.re +
    Interval64.abs d.im * Interval64.abs d.im) + dI d.r

/-! ### Untrusted helpers -/

/-- Approximate eigendecomposition of a general real matrix (`c/iv64_eigns.h`; untrusted).
    Output: `2n` floats (eigenvalues, re/im interleaved), then `Xr` and `Xi` (`n × n`). -/
@[extern "iv64_approx_eig_ns"]
opaque approxEigNsImpl (n : @& Nat) (a : @& FloatArray) : FloatArray

/-- `approxEigNsImpl` behind a compiled definition (so interpreted code finds it). In the pure-Lean
    build it is `PureK.approxEigNs`. -/
@[iv64_pure PureK.approxEigNs]
def approxEigNsF (n : Nat) (a : FloatArray) : FloatArray := approxEigNsImpl n a

/-- Approximate eigenvalues (re, im) from `approxEigNsF` output. -/
def nsEigVals (n : Nat) (raw : FloatArray) : Array (Float × Float) :=
  Array.ofFn (n := n) fun k => (fget raw (2 * k.val), fget raw (2 * k.val + 1))

/-- `Xr` from `approxEigNsF` output. -/
def nsXr (n : Nat) (raw : FloatArray) : FloatArray :=
  FloatArray.ofFn (n * n) fun k => fget raw (2 * n + k)

/-- `Xi` from `approxEigNsF` output. -/
def nsXi (n : Nat) (raw : FloatArray) : FloatArray :=
  FloatArray.ofFn (n * n) fun k => fget raw (2 * n + n * n + k)

/-- A full certificate (untrusted construction): `X` from `approxEigNsF` on `mid(A)`, then
    a linear-system certificate for `X̂ W = [A Xr; A Xi]`. -/
def mkNsCert (A : IMat) : NsCert :=
  let n := A.n
  let raw := approxEigNsF n A.midF
  let Xr := nsXr n raw
  let Xi := nsXi n raw
  let lc := mkLinCert (IMat.ofFloats (2 * n) (embX n Xr Xi)) (nsB A Xr Xi)
  ⟨Xr, Xi, lc.R, lc.Xt, lc.D⟩

/-- `nsCheck` with a freshly computed certificate. -/
def nsOK (A : IMat) : Bool := nsCheck A (mkNsCert A)

/-- The disks from a fresh certificate (meaningful when `nsOK A = true`). -/
def nsI (A : IMat) : Array NsDisk := nsDisks A (mkNsCert A)

/-! ### Applications -/

/-- Every disk has `|λ| ≤ s` over its extent. -/
def modLeD (ds : Array NsDisk) (s : Rat) : Bool := ds.all fun d => (dMod d).hiLe s

/-- Every disk has `Re λ ≤ s`. -/
def reLeD (ds : Array NsDisk) (s : Rat) : Bool := ds.all fun d => (dRe d).hiLe s

/-- Every disk lies in the open left half-plane. -/
def reNegD (ds : Array NsDisk) : Bool := ds.all fun d => decide ((dRe d).hi < 0)

/-- Every disk lies in the open unit disk. -/
def modLtOneD (ds : Array NsDisk) : Bool := ds.all fun d => decide ((dMod d).hi < 1)

/-- Spectral radius bound: every eigenvalue of every real `A' ∈ A` has `|λ| ≤ s`. -/
def rhoLe (A : IMat) (s : Rat) : Bool :=
  let c := mkNsCert A
  nsCheck A c && modLeD (nsDisks A c) s

/-- Every eigenvalue of every real `A' ∈ A` has `Re λ ≤ s`. -/
def reLe (A : IMat) (s : Rat) : Bool :=
  let c := mkNsCert A
  nsCheck A c && reLeD (nsDisks A c) s

/-- **Hurwitz check**: every eigenvalue of every real `A' ∈ A` has `Re λ < 0`
    (continuous-time asymptotic stability of `x' = A' x`). -/
def hurwitzCheck (A : IMat) : Bool :=
  let c := mkNsCert A
  nsCheck A c && reNegD (nsDisks A c)

/-- **Schur check**: every eigenvalue of every real `A' ∈ A` has `|λ| < 1`
    (discrete-time asymptotic stability of `x_{k+1} = A' x_k`). -/
def schurCheck (A : IMat) : Bool :=
  let c := mkNsCert A
  nsCheck A c && modLtOneD (nsDisks A c)

end Lin
end Interval64
