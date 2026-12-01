/-
Verified eigenvalue counting for real symmetric (interval) matrices.

Untrusted input: a matrix `X` (`n × n`, row-major; typically approximate eigenvectors of
`mid(A)`), and per threshold `q` a positive scaling vector `d`.

Trusted computation (directed rounding, reusing the `mulXP` kernel twice):
* `M ∋ Xᵀ A' X` (`mulXP ((A X)ᵀ) X`) and `G ∋ Xᵀ X` (`mulXP (Xᵀ) X`),
* for a rational threshold `q`: `N = M - q G ∋ Xᵀ (A' - q I) X`,
* row `i` is *positive* if `Σ_{j≠i} |N_ij| d_j < d_i N_ii` and *negative* if
  `Σ_{j≠i} |N_ij| d_j < -(d_i N_ii)`, all in interval arithmetic.

If every row is positive or negative, `countAt` returns the number `k` of negative rows. Then
for every real symmetric `A' ∈ A`: exactly `k` eigenvalues of `A'` are `< q`, exactly
`n - k` are `> q`, and none equals `q` (`RealFP.Lin.countAt_sound`; congruence / inertia
argument, no continuity). Counts at two thresholds give the exact number of eigenvalues in
between: isolated eigenvalues, clusters, and tight two-sided bounds.
-/
import Interval64.LinEig
import Interval64.OfRat

namespace Interval64
namespace Lin

open Mat

/-- Transpose of a row-major `n × n` float matrix. -/
def transF (n : Nat) (X : FloatArray) : FloatArray :=
  FloatArray.ofFn (n * n) fun p => fget X ((p % n) * n + p / n)

/-- Transpose of an `n × n` interval rectangle, as an `IMat`. -/
def rectT (n : Nat) (B : IRect) : IMat :=
  { n := n
    lo := FloatArray.ofFn (n * n) fun p => fget B.lo ((p % n) * B.cols + p / n)
    hi := FloatArray.ofFn (n * n) fun p => fget B.hi ((p % n) * B.cols + p / n) }

/-- Enclosures of `Xᵀ A X` and `Xᵀ X`. -/
structure CongrData where
  n : Nat
  M : IRect
  G : IRect
  deriving Inhabited

/-- `M = (A X)ᵀ X` and `G = Xᵀ X` (two `mulXP` products). -/
def congrData (A : IMat) (X : FloatArray) : CongrData :=
  ⟨A.n, mulXP (rectT A.n (mulXP A X)) X, mulXP (IMat.ofFloats A.n (transF A.n X)) X⟩

/-- `N i j = M i j - q G i j`, with `q` enclosed by `ofRat q`. -/
def nEnt (cd : CongrData) (q : Rat) (i j : Nat) : Interval64 :=
  cd.M.get i j - ofRat q * cd.G.get i j

/-- `d_i N_ii`. -/
def diagW (cd : CongrData) (q : Rat) (d : FloatArray) (i : Nat) : Interval64 :=
  point (fget d i) * nEnt cd q i i

/-- `Σ_{j≠i} |N_ij| d_j`. -/
def radW (cd : CongrData) (q : Rat) (d : FloatArray) (i : Nat) : Interval64 :=
  isumSkip (fun j => Interval64.abs (nEnt cd q i j) * point (fget d j)) i cd.n

/-- A float is finite. -/
def fin (x : Float) : Bool := !x.isNaN && !x.isInf

/-- Row sign: `some true` (positive), `some false` (negative), `none` (not dominant). -/
def rowSign (cd : CongrData) (q : Rat) (d : FloatArray) (i : Nat) : Option Bool :=
  let a := diagW cd q d i
  let r := (radW cd q d i).hi
  if fin a.lo && decide (r < a.lo) then some true
  else if fin (zeroI - a).lo && decide (r < (zeroI - a).lo) then some false
  else none

/-- Every scaling entry is finite and positive. -/
def dPos (n : Nat) (d : FloatArray) : Bool :=
  (List.range n).all fun i => fin (fget d i) && decide (0 < fget d i)

/-- Number of eigenvalues below `q`, if every row has a sign. -/
def countAt (cd : CongrData) (q : Rat) (d : FloatArray) : Option Nat :=
  if dPos cd.n d && (List.range cd.n).all (fun i => (rowSign cd q d i).isSome) then
    some ((List.range cd.n).countP fun i => rowSign cd q d i == some false)
  else none

/-- `X` and `Xᵀ` are finite. -/
def xOK (n : Nat) (X : FloatArray) : Bool :=
  allFinite X (n * n) && allFinite (transF n X) (n * n)

/-- A counting query: threshold `q`, scaling `d`, claimed count `k`. -/
abbrev CountQ := Rat × FloatArray × Nat

/-- **The counting check.** Every query `(q, d, k)` passes: exactly `k` eigenvalues of every
    symmetric `A' ∈ A` are below `q`, and none equals `q`. -/
def countsOK (A : IMat) (X : FloatArray) (qs : List CountQ) : Bool :=
  xOK A.n X &&
    let cd := congrData A X
    qs.all fun (q, d, k) => countAt cd q d == some k

/-! ### Untrusted helpers -/

/-- All-ones scaling. -/
def onesF (n : Nat) : FloatArray := FloatArray.ofFn n fun _ => 1

/-- Exact rational value of a finite float (`0` otherwise). -/
def fToQ (f : Float) : Rat := (Spec.bitsToRat? f.toBits).getD 0

/-- Approximate eigenvectors of `mid(A)` (columns, ascending eigenvalues). -/
def eigX (A : IMat) : FloatArray := eigVecs A.n (approxEigF A.n (midSym A))

/-- Approximate eigenvalues of `mid(A)` (ascending). -/
def eigMu (A : IMat) : FloatArray := eigVals A.n (approxEigF A.n (midSym A))

/-- Counts (untrusted evaluation) at given thresholds with unit scaling. -/
def countsAt (A : IMat) (X : FloatArray) (qs : List Rat) : List (Option Nat) :=
  let cd := congrData A X
  qs.map fun q => countAt cd q (onesF A.n)

/-- Separation thresholds from approximate eigenvalues `μ` (ascending): below `μ₀`, midpoints,
    above `μ_{n-1}`. -/
def sepPoints (n : Nat) (mu : FloatArray) : List Rat :=
  if n = 0 then [0] else
  let lo := fget mu 0
  let hi := fget mu (n - 1)
  let w := max 1 (max (Float.abs lo) (Float.abs hi))
  [fToQ (lo - w)] ++ (List.range (n - 1)).map (fun k =>
      (fToQ (fget mu k) + fToQ (fget mu (k + 1))) / 2) ++ [fToQ (hi + w)]

/-- Queries claiming `k` eigenvalues below the `k`-th separation point. -/
def sepQueries (n : Nat) (ts : List Rat) : List CountQ :=
  ts.zipIdx.map fun (t, k) => (t, onesF n, k)

/-- **Isolation check**: `ts` has `n + 1` thresholds and exactly `k` eigenvalues lie below
    `ts[k]`; then each open interval `(ts[k], ts[k+1])` contains exactly one eigenvalue. -/
def eigSepCheck (A : IMat) (X : FloatArray) (ts : List Rat) : Bool :=
  ts.length == A.n + 1 && countsOK A X (sepQueries A.n ts)

/-- `eigSepCheck` with `X` from `approxEig` and midpoint thresholds. -/
def eigSeparated (A : IMat) : Bool := eigSepCheck A (eigX A) (sepPoints A.n (eigMu A))

/-- The separation thresholds used by `eigSeparated`. -/
def eigSepPoints (A : IMat) : List Rat := sepPoints A.n (eigMu A)

end Lin
end Interval64
