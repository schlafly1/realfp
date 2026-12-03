/-
Opt-in GPU paths for the eigenvalue-counting, singular-value, nonsymmetric-eigenvalue and
least-squares checks (`docs/LINALG.md`, "GPU"). The CPU functions are unchanged.

**Reused kernels (definitionally the CPU checks).** The interval matrix products of
`congrData` (counting), `nsB` / `linCheck` (nonsymmetric) and `linCheck` on the augmented
matrix (least squares) run on the existing GPU kernels `mulXPOutGpu` / `linOutGpu`
(`Interval64.LinGpu`). `nsCheckGpu`, `lsqCheckGpu`, `mnCheckGpu` and `congrDataGpu` are
equal to their CPU versions by `rfl`.

**New trusted kernels (proved equal to the CPU checks).**
* `countRowsOutGpu` is `countRowsSpec`: for a batch of thresholds `q_t` and scalings `d_t`,
  the row data `d_i N_ii` and `(Σ_{j≠i} |N_ij| d_j).hi` that `countAtI` reads (one
  `O(n)` loop per row and threshold, the cost that dominates counting in Lean).
  `countsAtGpu_getD` / `countsOKGpu_eq` (`RealFPMathlib/LinGpu2.lean`) prove that the
  results are those of `countAt` / `countsOK`.
* `gramOutGpu` is `gramSpec`, the entries of `gramI` (`Aᵀ A`, interval × interval);
  `gramIGpu_eq`.
Both run on the GPU (`c/iv64_gpu.c`, NVRTC), else on the multithreaded C kernel; the GPU,
multithreaded and single-thread C kernels execute the same operations in the same order
(bit-identical; `tests/gpulin/gpucount_test`, `Interval64Test`). In the pure-Lean build the
specifications run.

**Untrusted helpers.** `tightDataOutGpu` (data of `tightScale`), the batched searches
`tightBndsGpu` and `svFindGpu` give the same bounds as `tightBnds` / `svFind` (same
operations; checked by the tests, not proved); whatever they return is re-checked by
`eigBndCheckGpu` / `svBoundsCheckGpu`.
-/
import Interval64.LinGpu
import Interval64.LinCount
import Interval64.LinEigNs
import Interval64.LinLsq

namespace Interval64
namespace Lin

open Mat

/-! ## Eigenvalue counting -/

/-- `congrData` with the GPU products. -/
def congrDataGpu (A : IMat) (X : FloatArray) : CongrData :=
  ⟨A.n, mulXPGpu (rectT A.n (mulXPGpu A X)) X, mulXPGpu (IMat.ofFloats A.n (transF A.n X)) X⟩

theorem congrDataGpu_eq : congrDataGpu = congrData := rfl

/-- The scaling of query `t`: entries `t n, …, t n + n - 1` of `D`. -/
def dSlice (n : Nat) (D : FloatArray) (t : Nat) : FloatArray :=
  FloatArray.ofFn n fun j => fget D (t * n + j)

/-- Row data of `Q` counting queries (query `t`: threshold `[qlo t, qhi t]`, scaling
    `dSlice n D t`). Entry `3 (t n + i) + c`: `c = 0, 1`: `diagW` (`lo`, `hi`); `c = 2`:
    `(radW …).hi`. Specification. -/
def countRowsSpec (cd : CongrData) (Q : Nat) (qlo qhi D : FloatArray) : FloatArray :=
  let n := cd.n
  FloatArray.ofFn (3 * (Q * n)) fun k =>
    let p := k / 3
    let t := p / n
    let i := p % n
    let qI : Interval64 := ⟨fget qlo t, fget qhi t⟩
    let d := dSlice n D t
    if k % 3 = 0 then (diagW cd qI d i).lo
    else if k % 3 = 1 then (diagW cd qI d i).hi
    else (radW cd qI d i).hi

/-- GPU implementation of `countRowsSpec` (`c/iv64_gpu.c`; multithreaded C kernel if there is
    no usable GPU). -/
@[extern "iv64_count_rows_gpu"]
opaque countRowsImplGpu (cd : @& CongrData) (Q : @& Nat) (qlo qhi D : @& FloatArray) : FloatArray

/-- `countRowsSpec`, run on the GPU. -/
@[iv64_by countRowsImplGpu]
def countRowsOutGpu (cd : @& CongrData) (Q : @& Nat) (qlo qhi D : @& FloatArray) : FloatArray :=
  countRowsSpec cd Q qlo qhi D

/-- `rowSign` read from the row data at pair `p = t n + i`. -/
def rowSignR (out : FloatArray) (p : Nat) : Option Bool :=
  let a : Interval64 := ⟨fget out (3 * p), fget out (3 * p + 1)⟩
  let r := fget out (3 * p + 2)
  if fin a.lo && decide (r < a.lo) then some true
  else if fin (zeroI - a).lo && decide (r < (zeroI - a).lo) then some false
  else none

/-- `countAtI` read from the row data of query `t`. -/
def countAtR (n : Nat) (out : FloatArray) (t : Nat) (d : FloatArray) : Option Nat :=
  if dPos n d && (List.range n).all (fun i => (rowSignR out (t * n + i)).isSome) then
    some ((List.range n).countP fun i => rowSignR out (t * n + i) == some false)
  else none

/-- Thresholds and scalings of a batch of queries, packed for the kernel. -/
def qLoF (pa : Array (Rat × FloatArray)) : FloatArray :=
  FloatArray.ofFn pa.size fun t => (ofRat (pa.getD t default).1).lo
def qHiF (pa : Array (Rat × FloatArray)) : FloatArray :=
  FloatArray.ofFn pa.size fun t => (ofRat (pa.getD t default).1).hi
def qDF (n : Nat) (pa : Array (Rat × FloatArray)) : FloatArray :=
  FloatArray.ofFn (pa.size * n) fun k => fget (pa.getD (k / n) default).2 (k % n)

/-- `countAt cd q d` for a batch of queries `(q, d)`, in one kernel call
    (`countsAtGpu_getD`: entry `t` is `countAt cd q_t d_t`). -/
def countsAtGpu (cd : CongrData) (ps : List (Rat × FloatArray)) : Array (Option Nat) :=
  let n := cd.n
  let pa := ps.toArray
  let D := qDF n pa
  let out := countRowsOutGpu cd pa.size (qLoF pa) (qHiF pa) D
  Array.ofFn (n := pa.size) fun t => countAtR n out t.val (dSlice n D t.val)

/-- **`countsOK` with the GPU kernels** (`countsOKGpu_eq`). -/
def countsOKGpu (A : IMat) (X : FloatArray) (qs : List CountQ) : Bool :=
  xOK A.n X &&
    let r := countsAtGpu (congrDataGpu A X) (qs.map fun q => (q.1, q.2.1))
    (List.range qs.length).all fun t => r.getD t none == some (qs.getD t default).2.2

/-- `eigSepCheck` on the GPU. -/
def eigSepCheckGpu (A : IMat) (X : FloatArray) (ts : List Rat) : Bool :=
  ts.length == A.n + 1 && countsOKGpu A X (sepQueries A.n ts)

/-- `eigSeparated` on the GPU (one eigendecomposition for `X` and the thresholds). -/
def eigSeparatedGpu (A : IMat) : Bool :=
  let raw := approxEigF A.n (midSym A)
  eigSepCheckGpu A (eigVecs A.n raw) (sepPoints A.n (eigVals A.n raw))

/-- `eigBndCheck` on the GPU. -/
def eigBndCheckGpu (A : IMat) (X : FloatArray) (bs : List EigBnd) : Bool :=
  bs.length == A.n && countsOKGpu A X (bndQueries bs)

/-- `eigMinGt` on the GPU. -/
def eigMinGtGpu (A : IMat) (q : Rat) : Bool := countsOKGpu A (eigX A) [(q, onesF A.n, 0)]

/-- `eigMaxLt` on the GPU. -/
def eigMaxLtGpu (A : IMat) (q : Rat) : Bool := countsOKGpu A (eigX A) [(q, onesF A.n, A.n)]

/-- `eigCountPD` on the GPU. -/
def eigCountPDGpu (A : IMat) : Bool := eigMinGtGpu A 0

/-- `eigCountIn` on the GPU (both counts in one kernel call). -/
def eigCountInGpu (A : IMat) (lo hi : Rat) (m : Nat) : Bool :=
  let X := eigX A
  let r := countsAtGpu (congrDataGpu A X) [(lo, onesF A.n), (hi, onesF A.n)]
  match r.getD 0 none, r.getD 1 none with
  | some a, some b => xOK A.n X && b - a == m
  | _, _ => false

/-- `eigVecCheck` on the GPU (the counts; the residual stays a Lean `O(n²)` loop). -/
def eigVecCheckGpu (A : IMat) (X : FloatArray) (k : Nat) (lo rho hi : Rat) (x : FloatArray)
    (e : Rat) : Bool :=
  allFinite x A.n && decide (lo < rho) && decide (rho < hi) &&
    countsOKGpu A X [(lo, onesF A.n, k), (hi, onesF A.n, k + 1)] &&
    (vres2 A x (ofRat rho)).hiLe (e ^ 2 * (min (rho - lo) (hi - rho)) ^ 2)

/-- `eigVecCertOK` on the GPU. -/
def eigVecCertOKGpu (A : IMat) (X : FloatArray) (c : EigVecCert) : Bool :=
  eigVecCheckGpu A X c.k c.lo c.rho c.hi c.x c.e

/-! ### Untrusted: tight bounds, batched over all eigenvalues -/

/-- Data of `tightScale cd q_k k` for every target `k` (threshold `[qlo k, qhi k]`):
    entry `2 (k n + j)`: `|N_jk|.hi`; `2 (k n + j) + 1`: `|N_jj|.lo - (Σ_{l≠j, l≠k} |N_jl|).hi`
    (the sum with `[0, 0]` at `l = k`, as in `tightScale`). Specification (untrusted). -/
def tightDataSpec (cd : CongrData) (qlo qhi : FloatArray) : FloatArray :=
  let n := cd.n
  FloatArray.ofFn (2 * (n * n)) fun k' =>
    let p := k' / 2
    let k := p / n
    let j := p % n
    let q : Interval64 := ⟨fget qlo k, fget qhi k⟩
    if k' % 2 = 0 then (Interval64.abs (nEnt cd q j k)).hi
    else (Interval64.abs (nEnt cd q j j)).lo -
      (isumSkip (fun l => if l == k then zeroI else Interval64.abs (nEnt cd q j l)) j n).hi

/-- GPU implementation of `tightDataSpec` (untrusted; multithreaded C without a GPU). -/
@[extern "iv64_tight_data_gpu"]
opaque tightDataImplGpu (cd : @& CongrData) (qlo qhi : @& FloatArray) : FloatArray

@[iv64_by tightDataImplGpu]
def tightDataOutGpu (cd : @& CongrData) (qlo qhi : @& FloatArray) : FloatArray :=
  tightDataSpec cd qlo qhi

/-- `tightScale` from the precomputed data (the same fold as `tightScale`). -/
def tightScaleOf (n : Nat) (td : FloatArray) (k : Nat) : FloatArray :=
  let s := (List.range n).foldl (fun s j =>
    if j == k then s else
      let c := fget td (2 * (k * n + j))
      let w := fget td (2 * (k * n + j) + 1)
      if w > 0 then max s (4 * c / w) else 1) 1e-300
  let s := min 1 s
  FloatArray.ofFn n fun j => if j == k then 1 else s

/-- `tightBnds` with every eigenvalue searched at once: the scalings from one
    `tightDataOutGpu` call, the radii `r₀` and then every doubling round from one
    `countsAtGpu` call each. The same per-eigenvalue steps as `tightFor` / `tightSearch`
    (untrusted; the result is re-checked). -/
def tightBndsGpu (cd : CongrData) : Option (List EigBnd) := Id.run do
  let n := cd.n
  let rhoF : Array Float := Array.ofFn (n := n) fun k =>
    midI (cd.M.get k.val k.val) / midI (cd.G.get k.val k.val)
  let radF : Array Float := Array.ofFn (n := n) fun k =>
    let m := cd.M.get k.val k.val
    let g := cd.G.get k.val k.val
    (m.hi - m.lo) + Float.abs (rhoF.getD k.val 0) * (g.hi - g.lo)
  let rho : Array Rat := rhoF.map fToQ
  let qI := rho.map ofRat
  let td := tightDataOutGpu cd (FloatArray.mk (qI.map (·.lo))) (FloatArray.mk (qI.map (·.hi)))
  let ds : Array FloatArray := Array.ofFn (n := n) fun k => tightScaleOf n td k.val
  -- r₀ = (radW cd (ofRat ρ_k) d_k k).hi, all k in one call
  let r0s := Id.run do
    let pa := (Array.range n).map fun k => (rho.getD k 0, ds.getD k default)
    let D := qDF n pa
    let out := countRowsOutGpu cd n (qLoF pa) (qHiF pa) D
    pure (Array.ofFn (n := n) fun k => fget out (3 * (k.val * n + k.val) + 2))
  let mut delta : Array Rat := Array.ofFn (n := n) fun k =>
    fToQ (max (radF.getD k.val 0 + r0s.getD k.val 0)
      (Float.abs (rhoF.getD k.val 0) * 1e-17 + 1e-300))
  let mut res : Array (Option EigBnd) := Array.replicate n none
  let mut pending : List Nat := List.range n
  for _ in [0:80] do
    if pending.isEmpty then break
    let qs := pending.flatMap fun k =>
      let r := rho.getD k 0
      let δ := delta.getD k 0
      [(r - δ, ds.getD k default), (r + δ, ds.getD k default)]
    let cnt := countsAtGpu cd qs
    let mut still : List Nat := []
    let mut idx := 0
    for k in pending do
      let r := rho.getD k 0
      let δ := delta.getD k 0
      if cnt.getD idx none == some k && cnt.getD (idx + 1) none == some (k + 1) then
        res := res.set! k (some (r - δ, r + δ, ds.getD k default))
      else
        delta := delta.set! k (2 * δ)
        still := k :: still
      idx := idx + 2
    pending := still.reverse
  if pending.isEmpty then res.toList.mapM id else none

/-- `eigBnds` on the GPU: one eigendecomposition, the batched search, then
    `eigBndCheckGpu` (`eigBndsGpu_sound`). -/
def eigBndsGpu (A : IMat) : Option (List (Rat × Rat)) :=
  let X := eigX A
  match tightBndsGpu (congrDataGpu A X) with
  | some bs => if eigBndCheckGpu A X bs then some (bs.map fun (lo, hi, _) => (lo, hi)) else none
  | none => none

/-! ### Singular values -/

/-- `svMaxLt` on the GPU. -/
def svMaxLtGpu (A : IMat) (s : Rat) : Bool := decide (0 < s) && eigMaxLtGpu (jwI A) s

/-- `svMinGt` on the GPU. -/
def svMinGtGpu (A : IMat) (s : Rat) : Bool :=
  decide (0 < s) &&
    let J := jwI A
    countsOKGpu J (eigX J) [(-s, onesF J.n, A.n), (s, onesF J.n, A.n)]

/-- `cond2Le` on the GPU. -/
def cond2LeGpu (A : IMat) (lo hi c : Rat) : Bool :=
  svMinGtGpu A lo && svMaxLtGpu A hi && decide (hi ≤ c * lo)

/-- The check behind `svBoundsGpu`, for a given `X` (any `X`: `svBoundsCheckGpu_sound`):
    `σ_max < hi`, and `σ_min > lo` unless `lo = 0`, in one kernel call. -/
def svBoundsCheckGpu (A : IMat) (X : FloatArray) (lo hi : Rat) : Bool :=
  let J := jwI A
  let one := onesF J.n
  decide (0 < hi) && (lo == 0 || decide (0 < lo)) &&
    countsOKGpu J X ((hi, one, J.n) :: (if lo == 0 then [] else [(-lo, one, A.n), (lo, one, A.n)]))

/-- First `k` (in the order `52, 51, …, 0`) with `ok (s k)`, evaluating `ok` on blocks of
    `B` candidates at a time (`okB` maps a block to its results, in order). -/
def firstOkBlocks (cands : List Rat) (okB : List Rat → List Bool) (B : Nat) : Nat → List Rat → Option Rat
  | 0, _ => none
  | fuel + 1, cs =>
    match cs with
    | [] => none
    | _ =>
      let blk := cs.take B
      match (blk.zip (okB blk)).find? (·.2) with
      | some (s, _) => some s
      | none => firstOkBlocks cands okB B fuel (cs.drop B)

/-- `svFind` with `J`, `X`, `μ` given and the candidate searches batched (16 candidates per
    kernel call; the same candidates and the same first success as `svSearch`). Untrusted. -/
def svFindGpu (n : Nat) (cd : CongrData) (mu : FloatArray) : Option (Rat × Rat) :=
  let one := onesF (2 * n)
  let smin := fToQ (fget mu n)
  let smax := fToQ (fget mu (2 * n - 1))
  let cands (sig : Rat) (up : Bool) : List Rat :=
    (List.range 53).map fun i =>
      let k := 52 - i
      if up then sig * (1 + 1 / 2 ^ k) else sig * (1 - 1 / 2 ^ k)
  let okHiB (ss : List Rat) : List Bool :=
    let r := countsAtGpu cd (ss.map fun s => (s, one))
    (List.range ss.length).map fun t =>
      decide (0 < ss.getD t 0) && r.getD t none == some (2 * n)
  let okLoB (ss : List Rat) : List Bool :=
    let r := countsAtGpu cd ((ss.map fun s => (-s, one)) ++ (ss.map fun s => (s, one)))
    (List.range ss.length).map fun t =>
      decide (0 < ss.getD t 0) && r.getD t none == some n && r.getD (ss.length + t) none == some n
  let hc := cands (if smax > 0 then smax else 1) true
  let hi := firstOkBlocks hc okHiB 16 53 hc
  let lo := if smin > 0 then
      let lc := cands smin false
      (firstOkBlocks lc okLoB 16 53 lc).getD 0
    else 0
  hi.map fun h => (lo, h)

/-- `svBounds` on the GPU: one eigendecomposition of `J`, the batched search, then
    `svBoundsCheckGpu` (`svBoundsGpu_sound`). -/
def svBoundsGpu (A : IMat) : Option (Rat × Rat) :=
  let J := jwI A
  let raw := approxEigF J.n (midSym J)
  let X := eigVecs J.n raw
  let mu := eigVals J.n raw
  match svFindGpu A.n (congrDataGpu J X) mu with
  | some (lo, hi) => if svBoundsCheckGpu A X lo hi then some (lo, hi) else none
  | none => none

/-! ## Nonsymmetric eigenvalues (reuse of `linOutGpu` / `mulXPGpu`) -/

/-- `nsB` with the GPU products. -/
def nsBGpu (A : IMat) (Xr Xi : FloatArray) : IRect :=
  let P := mulXPGpu A Xr
  let Q := mulXPGpu A Xi
  IRect.ofFn (2 * A.n) A.n fun i l =>
    if i < A.n then P.get i l else Q.get (i - A.n) l

theorem nsBGpu_eq : nsBGpu = nsB := rfl

/-- `nsOut` on the GPU. -/
def nsOutGpu (A : IMat) (c : NsCert) : FloatArray :=
  linOutGpu (IMat.ofFloats (2 * A.n) (embX A.n c.Xr c.Xi)) (nsBGpu A c.Xr c.Xi) c.R c.Xt c.D

theorem nsOutGpu_eq : nsOutGpu = nsOut := rfl

/-- `nsCheck` on the GPU (the products and `linOut` computed once and shared). -/
def nsCheckGpu (A : IMat) (c : NsCert) : Bool :=
  let n := A.n
  n == 0 ||
    (let E := IMat.ofFloats (2 * n) (embX n c.Xr c.Xi)
     let B := nsBGpu A c.Xr c.Xi
     let out := linOutGpu E B c.R c.Xt c.D
     allFinite c.Xr (n * n) && allFinite c.Xi (n * n) &&
      allFinite (embX n c.Xr c.Xi) ((2 * n) * (2 * n)) &&
      (decide (0 < B.cols) && B.rows == E.n &&
        allFinite c.R (E.n * E.n) && allFinite c.Xt (E.n * B.cols) && allFinite c.D B.cols &&
        tOK E.n B.cols out c.D) &&
      nsFinite n out)

theorem nsCheckGpu_eq : nsCheckGpu = nsCheck := rfl

/-- `nsDisks` on the GPU. -/
def nsDisksGpu (A : IMat) (c : NsCert) : Array NsDisk :=
  let out := nsOutGpu A c
  Array.ofFn (n := A.n) fun i => nsDisk A.n out i.val

theorem nsDisksGpu_eq : nsDisksGpu = nsDisks := rfl

/-- A certificate like `mkNsCert`, with the products and refinement on the GPU (untrusted). -/
def mkNsCertGpu (A : IMat) : NsCert :=
  let n := A.n
  let raw := approxEigNsF n A.midF
  let Xr := nsXr n raw
  let Xi := nsXi n raw
  let lc := mkLinCertGpu (IMat.ofFloats (2 * n) (embX n Xr Xi)) (nsBGpu A Xr Xi)
  ⟨Xr, Xi, lc.R, lc.Xt, lc.D⟩

/-- `nsOK` on the GPU. -/
def nsOKGpu (A : IMat) : Bool := nsCheckGpu A (mkNsCertGpu A)

/-- Disks from a fresh GPU certificate (meaningful when `nsOKGpu A`). -/
def nsIGpu (A : IMat) : Array NsDisk := nsDisksGpu A (mkNsCertGpu A)

/-- `rhoLe` on the GPU. -/
def rhoLeGpu (A : IMat) (s : Rat) : Bool :=
  let c := mkNsCertGpu A
  nsCheckGpu A c && modLeD (nsDisksGpu A c) s

/-- `reLe` on the GPU. -/
def reLeGpu (A : IMat) (s : Rat) : Bool :=
  let c := mkNsCertGpu A
  nsCheckGpu A c && reLeD (nsDisksGpu A c) s

/-- `hurwitzCheck` on the GPU. -/
def hurwitzCheckGpu (A : IMat) : Bool :=
  let c := mkNsCertGpu A
  nsCheckGpu A c && reNegD (nsDisksGpu A c)

/-- `schurCheck` on the GPU. -/
def schurCheckGpu (A : IMat) : Bool :=
  let c := mkNsCertGpu A
  nsCheckGpu A c && modLtOneD (nsDisksGpu A c)

/-! ## Least squares, minimum norm, `σ_min` -/

/-- `lsqCheck` on the GPU. -/
def lsqCheckGpu (alpha : Float) (A b : IRect) (R Xt D : FloatArray) : Bool :=
  alphaOK alpha && linCheckGpu (augMat alpha A) (lsRhs A.rows A.cols b) R Xt D

theorem lsqCheckGpu_eq : lsqCheckGpu = lsqCheck := rfl

/-- `mnCheck` on the GPU. -/
def mnCheckGpu (alpha : Float) (A b : IRect) (R Xt D : FloatArray) : Bool :=
  alphaOK alpha && linCheckGpu (augMat alpha A.transpose) (mnRhs A.cols A.rows b) R Xt D

theorem mnCheckGpu_eq : mnCheckGpu = mnCheck := rfl

/-- `lsqOut` on the GPU. -/
def lsqOutGpu (alpha : Float) (A b : IRect) (R Xt D : FloatArray) : FloatArray :=
  linOutGpu (augMat alpha A) (lsRhs A.rows A.cols b) R Xt D

theorem lsqOutGpu_eq : lsqOutGpu = lsqOut := rfl

/-- `mnOut` on the GPU. -/
def mnOutGpu (alpha : Float) (A b : IRect) (R Xt D : FloatArray) : FloatArray :=
  linOutGpu (augMat alpha A.transpose) (mnRhs A.cols A.rows b) R Xt D

theorem mnOutGpu_eq : mnOutGpu = mnOut := rfl

/-- `linCheck` from a computed `linOut` (so that the output is computed once). -/
def linCheckOf (A : IMat) (B : IRect) (R Xt D out : FloatArray) : Bool :=
  decide (0 < B.cols) && B.rows == A.n &&
    allFinite R (A.n * A.n) && allFinite Xt (A.n * B.cols) && allFinite D B.cols &&
    tOK A.n B.cols out D

theorem linCheck_eq_of (A : IMat) (B : IRect) (R Xt D : FloatArray) :
    linCheck A B R Xt D = linCheckOf A B R Xt D (linOut A B R Xt D) := rfl

/-- `lsqSolveWith` on the GPU (certificate products on the GPU; one `linOutGpu`). -/
def lsqSolveWithGpu (alpha : Float) (A b : IRect) : LsqResult :=
  let rhs := lsRhs A.rows A.cols b
  let c := mkLinCertGpu (augMat alpha A) rhs
  let out := lsqOutGpu alpha A b c.R c.Xt c.D
  let ok := alphaOK alpha && linCheckOf (augMat alpha A) rhs c.R c.Xt c.D out
  ⟨ok, alpha, (Array.range A.cols).map (lsqXEncl A out), (Array.range A.rows).map (lsqREncl alpha out)⟩

/-- `lsqSolve` on the GPU. -/
def lsqSolveGpu (A b : IRect) : LsqResult :=
  let r1 := lsqSolveWithGpu (chooseAlpha A) A b
  if r1.ok then r1 else lsqSolveWithGpu 1 A b

/-- `mnSolveWith` on the GPU. -/
def mnSolveWithGpu (alpha : Float) (A b : IRect) : LsqResult :=
  let rhs := mnRhs A.cols A.rows b
  let c := mkLinCertGpu (augMat alpha A.transpose) rhs
  let out := mnOutGpu alpha A b c.R c.Xt c.D
  let ok := alphaOK alpha && linCheckOf (augMat alpha A.transpose) rhs c.R c.Xt c.D out
  ⟨ok, alpha, (Array.range A.cols).map (mnXEncl out), #[]⟩

/-- `mnSolve` on the GPU. -/
def mnSolveGpu (A b : IRect) : LsqResult :=
  let r1 := mnSolveWithGpu (chooseAlpha A.transpose) A b
  if r1.ok then r1 else mnSolveWithGpu 1 A b

/-- `lsqCertWithin` on the GPU. -/
def lsqCertWithinGpu (alpha : Float) (A b : IRect) (c : LinCert) (bnds : List Bound) : Bool :=
  let out := lsqOutGpu alpha A b c.R c.Xt c.D
  alphaOK alpha && linCheckOf (augMat alpha A) (lsRhs A.rows A.cols b) c.R c.Xt c.D out &&
    lsqBoundsOK A out bnds

theorem lsqCertWithinGpu_eq : lsqCertWithinGpu = lsqCertWithin := rfl

/-- `lsqWithin` on the GPU. -/
def lsqWithinGpu (A b : IRect) (bnds : List Bound) : Bool :=
  let alpha := chooseAlpha A
  let rhs := lsRhs A.rows A.cols b
  let c := mkLinCertGpu (augMat alpha A) rhs
  if lsqCheckGpu alpha A b c.R c.Xt c.D then lsqCertWithinGpu alpha A b c bnds
  else lsqCertWithinGpu 1 A b (mkLinCertGpu (augMat 1 A) rhs) bnds

/-- `mnCertWithin` on the GPU. -/
def mnCertWithinGpu (alpha : Float) (A b : IRect) (c : LinCert) (bnds : List Bound) : Bool :=
  let out := mnOutGpu alpha A b c.R c.Xt c.D
  alphaOK alpha && linCheckOf (augMat alpha A.transpose) (mnRhs A.cols A.rows b) c.R c.Xt c.D out &&
    mnBoundsOK A out bnds

theorem mnCertWithinGpu_eq : mnCertWithinGpu = mnCertWithin := rfl

/-- `mnWithin` on the GPU. -/
def mnWithinGpu (A b : IRect) (bnds : List Bound) : Bool :=
  let alpha := chooseAlpha A.transpose
  let rhs := mnRhs A.cols A.rows b
  let c := mkLinCertGpu (augMat alpha A.transpose) rhs
  if mnCheckGpu alpha A b c.R c.Xt c.D then mnCertWithinGpu alpha A b c bnds
  else mnCertWithinGpu 1 A b (mkLinCertGpu (augMat 1 A.transpose) rhs) bnds

/-- `fullColRankCheck` on the GPU. -/
def fullColRankCheckGpu (A : IRect) : Bool := lsqWithinGpu A (zeroRhs A.rows) []

/-- `fullRowRankCheck` on the GPU. -/
def fullRowRankCheckGpu (A : IRect) : Bool := mnWithinGpu A (zeroRhs A.rows) []

/-- Entries of `gramI A` packed as `lo, hi` pairs (entry `(i, j)` at `2 (i n + j)`,
    `n = A.cols`). Specification. -/
def gramSpec (A : IRect) : FloatArray :=
  let n := A.cols
  FloatArray.ofFn (2 * (n * n)) fun k =>
    let p := k / 2
    let e := idot (fun t => A.get t (p / n)) (fun t => A.get t (p % n)) A.rows
    if k % 2 = 0 then e.lo else e.hi

/-- GPU implementation of `gramSpec` (multithreaded C kernel if there is no usable GPU). -/
@[extern "iv64_gram_gpu"]
opaque gramImplGpu (A : @& IRect) : FloatArray

/-- `gramSpec`, run on the GPU. -/
@[iv64_by gramImplGpu]
def gramOutGpu (A : @& IRect) : FloatArray := gramSpec A

/-- `gramI` with the GPU kernel (`gramIGpu_eq`). -/
def gramIGpu (A : IRect) : IMat :=
  let o := gramOutGpu A
  { n := A.cols
    lo := FloatArray.ofFn (A.cols * A.cols) fun k => fget o (2 * k)
    hi := FloatArray.ofFn (A.cols * A.cols) fun k => fget o (2 * k + 1) }

/-- `sigSqGt` on the GPU. -/
def sigSqGtGpu (A : IRect) (t : Float) : Bool := decide (0 ≤ t) && lamMinGt (gramIGpu A) t

/-- `sigMinGt` on the GPU. -/
def sigMinGtGpu (A : IRect) (s : Rat) : Bool :=
  decide (0 ≤ s) && sigSqGtGpu A ((s * s : Rat) : Interval64).hi

/-- `sigMinGtT` on the GPU. -/
def sigMinGtTGpu (A : IRect) (s : Rat) : Bool := sigMinGtGpu A.transpose s

end Lin
end Interval64
