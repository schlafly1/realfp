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

/-- `N i j = M i j - q G i j`, with `q` enclosed by `qI` (`ofRat q` in `countAt`). -/
def nEnt (cd : CongrData) (qI : Interval64) (i j : Nat) : Interval64 :=
  cd.M.get i j - qI * cd.G.get i j

/-- `d_i N_ii`. -/
def diagW (cd : CongrData) (qI : Interval64) (d : FloatArray) (i : Nat) : Interval64 :=
  point (fget d i) * nEnt cd qI i i

/-- `Σ_{j≠i} |N_ij| d_j`. -/
def radW (cd : CongrData) (qI : Interval64) (d : FloatArray) (i : Nat) : Interval64 :=
  isumSkip (fun j => Interval64.abs (nEnt cd qI i j) * point (fget d j)) i cd.n

/-- A float is finite. -/
def fin (x : Float) : Bool := !x.isNaN && !x.isInf

/-- Row sign: `some true` (positive), `some false` (negative), `none` (not dominant). -/
def rowSign (cd : CongrData) (qI : Interval64) (d : FloatArray) (i : Nat) : Option Bool :=
  let a := diagW cd qI d i
  let r := (radW cd qI d i).hi
  if fin a.lo && decide (r < a.lo) then some true
  else if fin (zeroI - a).lo && decide (r < (zeroI - a).lo) then some false
  else none

/-- Every scaling entry is finite and positive. -/
def dPos (n : Nat) (d : FloatArray) : Bool :=
  (List.range n).all fun i => fin (fget d i) && decide (0 < fget d i)

/-- Number of eigenvalues below `q`, if every row has a sign. -/
def countAtI (cd : CongrData) (qI : Interval64) (d : FloatArray) : Option Nat :=
  if dPos cd.n d && (List.range cd.n).all (fun i => (rowSign cd qI d i).isSome) then
    some ((List.range cd.n).countP fun i => rowSign cd qI d i == some false)
  else none

/-- `countAtI` at the enclosure `ofRat q` of a rational threshold. -/
def countAt (cd : CongrData) (q : Rat) (d : FloatArray) : Option Nat :=
  countAtI cd (ofRat q) d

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

namespace Interval64
namespace Lin

open Mat

/-! ### Two-sided bounds per eigenvalue (count `k` below `lo`, `k + 1` below `hi`) -/

/-- A two-sided bound for the `k`-th smallest eigenvalue (`k` = position in the list):
    `(lo, hi, d)`, scaling `d` used at both thresholds. -/
abbrev EigBnd := Rat × Rat × FloatArray

/-- Queries for a list of bounds. -/
def bndQueries (bs : List EigBnd) : List CountQ :=
  (bs.zipIdx.map fun ((lo, hi, d), k) => [(lo, d, k), (hi, d, k + 1)]).flatten

/-- **Tight-bounds check**: `n` bounds, and for each `k`, exactly `k` eigenvalues lie below
    `lo_k` and `k + 1` below `hi_k`. Then `(lo_k, hi_k)` contains exactly one eigenvalue, the
    `(k+1)`-th smallest (with multiplicity). -/
def eigBndCheck (A : IMat) (X : FloatArray) (bs : List EigBnd) : Bool :=
  bs.length == A.n && countsOK A X (bndQueries bs)

/-! #### Untrusted search for tight bounds -/

/-- Midpoint of an interval (round to nearest). -/
def midI (a : Interval64) : Float := 0.5 * a.lo + 0.5 * a.hi

/-- Scaling that favours row `k`: `d_k = 1`, `d_j = s` with `s` balancing the other rows
    (a second-order choice: the radius of row `k` becomes `s Σ_j |N_kj|`). -/
def tightScale (cd : CongrData) (q : Rat) (k : Nat) : FloatArray :=
  let n := cd.n
  let q := ofRat q
  let s := (List.range n).foldl (fun s j =>
    if j == k then s else
      let c := (Interval64.abs (nEnt cd q j k)).hi
      let w := (Interval64.abs (nEnt cd q j j)).lo -
        (isumSkip (fun l => if l == k then zeroI else Interval64.abs (nEnt cd q j l)) j n).hi
      if w > 0 then max s (4 * c / w) else 1) 1e-300
  let s := min 1 s
  FloatArray.ofFn n fun j => if j == k then 1 else s

/-- Try `(ρ - δ, ρ + δ)` with doubling `δ` (at most `iters` times). -/
def tightSearch (cd : CongrData) (k : Nat) (rho : Rat) (δ : Rat) : Nat → Option EigBnd
  | 0 => none
  | it + 1 =>
    let lo := rho - δ
    let hi := rho + δ
    let d := tightScale cd rho k
    if countAt cd lo d == some k && countAt cd hi d == some (k + 1) then some (lo, hi, d)
    else tightSearch cd k rho (2 * δ) it

/-- Tight bound for the `k`-th eigenvalue, centred at the Rayleigh quotient `M_kk / G_kk`. -/
def tightFor (cd : CongrData) (k : Nat) : Option EigBnd :=
  let m := cd.M.get k k
  let g := cd.G.get k k
  let rho := midI m / midI g
  let rad := (m.hi - m.lo) + Float.abs rho * (g.hi - g.lo)
  let d0 := tightScale cd (fToQ rho) k
  let r0 := (radW cd (ofRat (fToQ rho)) d0 k).hi
  let δ0 := max (rad + r0) (Float.abs rho * 1e-17 + 1e-300)
  tightSearch cd k (fToQ rho) (fToQ δ0) 80

/-- Tight bounds for all eigenvalues (`none` if any search fails). -/
def tightBnds (A : IMat) (X : FloatArray) : Option (List EigBnd) :=
  let cd := congrData A X
  (List.range A.n).mapM fun k => tightFor cd k

/-- Tight bounds with `X` from `approxEig`, checked (`none` if the search or check fails). -/
def eigBnds (A : IMat) : Option (List (Rat × Rat)) :=
  let X := eigX A
  match tightBnds A X with
  | some bs => if eigBndCheck A X bs then some (bs.map fun (lo, hi, _) => (lo, hi)) else none
  | none => none

/-- `λ_min > q` for every symmetric `A' ∈ A` (count `0` below `q`). -/
def eigMinGt (A : IMat) (q : Rat) : Bool := countsOK A (eigX A) [(q, onesF A.n, 0)]

/-- `λ_max < q` for every symmetric `A' ∈ A` (count `n` below `q`). -/
def eigMaxLt (A : IMat) (q : Rat) : Bool := countsOK A (eigX A) [(q, onesF A.n, A.n)]

/-- Every symmetric `A' ∈ A` is positive definite (count `0` below `0`). -/
def eigCountPD (A : IMat) : Bool := eigMinGt A 0

end Lin
end Interval64

namespace Interval64
namespace Lin

open Mat

/-! ### Eigenvector enclosures -/

/-- `(A x)_i - ρ x_i` for a point vector `x` (`ρ` enclosed by `rhoI`). -/
def vresEnt (A : IMat) (x : FloatArray) (rhoI : Interval64) (i : Nat) : Interval64 :=
  idot (fun k => A.get i k) (fun k => point (fget x k)) A.n - rhoI * point (fget x i)

/-- `Σ_i |r_i|²`. -/
def vres2 (A : IMat) (x : FloatArray) (rhoI : Interval64) : Interval64 :=
  isum (fun i => Interval64.abs (vresEnt A x rhoI i) * Interval64.abs (vresEnt A x rhoI i)) A.n

/-- **Eigenvector check.** Exactly `k` eigenvalues below `lo`, `k + 1` below `hi`,
    `lo < ρ < hi`, and `‖A x - ρ x‖² ≤ e² g²` with `g = min (ρ - lo) (hi - ρ)`. Then the
    eigenvalue `μ` in `(lo, hi)` has an eigenvector `v` with `‖x - v‖₂ ≤ e`. -/
def eigVecCheck (A : IMat) (X : FloatArray) (k : Nat) (lo rho hi : Rat) (x : FloatArray)
    (e : Rat) : Bool :=
  allFinite x A.n && decide (lo < rho) && decide (rho < hi) &&
    countsOK A X [(lo, onesF A.n, k), (hi, onesF A.n, k + 1)] &&
    (vres2 A x (ofRat rho)).hiLe (e ^ 2 * (min (rho - lo) (hi - rho)) ^ 2)

/-- Inputs of an eigenvector certificate. -/
structure EigVecCert where
  k : Nat
  lo : Rat
  rho : Rat
  hi : Rat
  x : FloatArray
  e : Rat
  deriving Inhabited

/-- Untrusted: certificate for eigenvector `k` (column `k` of `eigX`, Rayleigh quotient,
    separation points as the isolating interval, and the bound `e` from the residual). -/
def mkEigVec (A : IMat) (k : Nat) : EigVecCert :=
  let n := A.n
  let X := eigX A
  let cd := congrData A X
  let ts := eigSepPoints A
  let x := FloatArray.ofFn n fun i => fget X (i * n + k)
  let rho := fToQ (midI (cd.M.get k k) / midI (cd.G.get k k))
  let lo := ts.getD k 0
  let hi := ts.getD (k + 1) 0
  let g := min (rho - lo) (hi - rho)
  let r2 := (vres2 A x (ofRat rho)).hi
  let gF := Float.ofInt g.num / Float.ofNat g.den
  let e := fToQ (Float.sqrt r2 / gF * (1 + 1e-6) + 1e-300)
  ⟨k, lo, rho, hi, x, e⟩

/-- Run `eigVecCheck` on a certificate. -/
def eigVecCertOK (A : IMat) (X : FloatArray) (c : EigVecCert) : Bool :=
  eigVecCheck A X c.k c.lo c.rho c.hi c.x c.e

end Lin
end Interval64

namespace Interval64
namespace Lin

/-- Exactly `m` eigenvalues of every symmetric `A' ∈ A` lie in `(lo, hi)` (unit scaling). -/
def eigCountIn (A : IMat) (lo hi : Rat) (m : Nat) : Bool :=
  let X := eigX A
  let cd := congrData A X
  match countAt cd lo (onesF A.n), countAt cd hi (onesF A.n) with
  | some a, some b => xOK A.n X && b - a == m
  | _, _ => false

end Lin
end Interval64

namespace Interval64
namespace Lin

open Mat

/-! ### Singular values via the Jordan–Wielandt matrix `[[0, A], [Aᵀ, 0]]` -/

/-- `J = [[0, A], [Aᵀ, 0]]` (`2n × 2n`). Its eigenvalues are `±σ_i(A)`. -/
def jwI (A : IMat) : IMat :=
  IMat.ofFn (A.n + A.n) fun i j =>
    if i < A.n then (if j < A.n then zeroI else A.get i (j - A.n))
    else (if j < A.n then A.get j (i - A.n) else zeroI)

/-- `σ_max(A') < s` (so `‖A' v‖₂ ≤ s ‖v‖₂`) for every real `A' ∈ A`. -/
def svMaxLt (A : IMat) (s : Rat) : Bool :=
  decide (0 < s) && eigMaxLt (jwI A) s

/-- `σ_min(A') > s > 0` (so `‖A' v‖₂ ≥ s ‖v‖₂`, `A'` invertible) for every real `A' ∈ A`:
    exactly `n` eigenvalues of `J` below `-s` and `n` below `s`. -/
def svMinGt (A : IMat) (s : Rat) : Bool :=
  decide (0 < s) &&
    let J := jwI A
    countsOK J (eigX J) [(-s, onesF J.n, A.n), (s, onesF J.n, A.n)]

/-- `cond₂(A') ≤ c` via `σ_min > lo` and `σ_max < hi` with `hi ≤ c lo`. -/
def cond2Le (A : IMat) (lo hi c : Rat) : Bool :=
  svMinGt A lo && svMaxLt A hi && decide (hi ≤ c * lo)

/-- Untrusted: approximate singular values of `mid(A)` (ascending, from `J`). -/
def svApprox (A : IMat) : FloatArray :=
  let mu := eigMu (jwI A)
  FloatArray.ofFn A.n fun k => fget mu (A.n + k)

/-- Search `s = σ (1 ± 2^-k)` until `ok s` holds (`up`: increase). -/
def svSearch (ok : Rat → Bool) (sig : Rat) (up : Bool) : Nat → Nat → Option Rat
  | _, 0 => none
  | k, it + 1 =>
    let s := if up then sig * (1 + 1 / 2 ^ k) else sig * (1 - 1 / 2 ^ k)
    if ok s then some s else svSearch ok sig up (k - 1) it

/-- Certified bounds `(lo, hi)` with `lo < σ_min(A') ≤ σ_max(A') < hi` for every `A' ∈ A`
    (`lo = 0` when `σ_min` cannot be certified positive). Untrusted search on one
    certificate, then the result is re-checked by `svMinGt` / `svMaxLt`. -/
def svFind (A : IMat) : Option (Rat × Rat) :=
  let n := A.n
  let J := jwI A
  let X := eigX J
  let cd := congrData J X
  let mu := eigMu J
  let one := onesF J.n
  let smin := fToQ (fget mu n)
  let smax := fToQ (fget mu (2 * n - 1))
  let okHi := fun s : Rat => decide (0 < s) && countAt cd s one == some (2 * n)
  let okLo := fun s : Rat => decide (0 < s) && countAt cd (-s) one == some n &&
    countAt cd s one == some n
  let hi := svSearch okHi (if smax > 0 then smax else 1) true 52 53
  let lo := if smin > 0 then (svSearch okLo smin false 52 53).getD 0 else 0
  hi.map fun h => (lo, h)

/-- The check behind `svBounds`. -/
def svBoundsCheck (A : IMat) (lo hi : Rat) : Bool := svMaxLt A hi && (lo == 0 || svMinGt A lo)

/-- `svFind` re-checked by `svBoundsCheck`. -/
def svBounds (A : IMat) : Option (Rat × Rat) :=
  match svFind A with
  | some (lo, hi) => if svBoundsCheck A lo hi then some (lo, hi) else none
  | none => none

end Lin
end Interval64
