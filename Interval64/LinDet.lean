/-
Verified determinant enclosures for interval matrices.

Untrusted input (from an LU factorisation `P A ≈ L U` with partial pivoting):
* `sw`, the row swaps (`(a, b)` pairs, applied in order),
* `XL ≈ L⁻¹` (unit lower triangular: only the strict lower part is read, the diagonal is `1`),
* `XU ≈ U⁻¹` (upper triangular: only the upper part with the diagonal is read),
* a float `a < 1`.

Trusted computation (`detRhoSpec`, directed rounding; C kernel `iv64_det_rho`):
`C = I - XU (XL (P A))` and its absolute row sums `ρ_i`. `detCheck` asks `ρ_i.hi ≤ a < 1`.
Then for every real `A' ∈ A`, `det (I - C') ∈ [(1 - a)ⁿ, (1 + a)ⁿ]` and
`det A' = ± det (I - C') / ∏ XU_ii`, so `det A' ∈ detEncl` (`RealFP.Lin.det_mem_of_detCheck`).
-/
import Interval64.LinSolve

namespace Interval64.Lin

open Mat

/-- `swapIdx a b` exchanges `a` and `b`. -/
def swapIdx (a b i : Nat) : Nat := if i = a then b else if i = b then a else i

/-- Row `i` of `P A` is row `permIdx sw i` of `A` (swaps applied in list order). -/
def permIdx : List (Nat × Nat) → Nat → Nat
  | [], i => i
  | (a, b) :: l, i => swapIdx a b (permIdx l i)

/-- Number of nontrivial swaps (the sign of `P` is `(-1)^nSwaps`). -/
def nSwaps (sw : List (Nat × Nat)) : Nat := (sw.filter fun p => p.1 != p.2).length

/-- Unit lower `XL i k` (`k ≤ i`). -/
def xlI (n : Nat) (XL : FloatArray) (i k : Nat) : Interval64 :=
  if k = i then point 1 else point (fget XL (i * n + k))

/-- `T1 i j = Σ_{k ≤ i} XL i k * A (p k) j`. -/
def t1Ent (A : IMat) (p : Array Nat) (XL : FloatArray) (i j : Nat) : Interval64 :=
  idot (fun k => xlI A.n XL i k) (fun k => A.get (p.getD k 0) j) (i + 1)

def t1Arr (A : IMat) (p : Array Nat) (XL : FloatArray) : Array Interval64 :=
  Array.ofFn (n := A.n * A.n) fun k => t1Ent A p XL (k.val / A.n) (k.val % A.n)

/-- `T2 i j = Σ_{i ≤ k < n} XU i k * T1 k j` (summed over `t = k - i`). -/
def t2Ent (n : Nat) (XU : FloatArray) (T1 : Array Interval64) (i j : Nat) : Interval64 :=
  idot (fun t => point (fget XU (i * n + (i + t)))) (fun t => T1.getD ((i + t) * n + j) zeroI) (n - i)

/-- `C i j = δ_ij - T2 i j`. -/
def dcEnt (n : Nat) (XU : FloatArray) (T1 : Array Interval64) (i j : Nat) : Interval64 :=
  (if i = j then point 1 else zeroI) - t2Ent n XU T1 i j

/-- `ρ_i.hi` for each row (specification). -/
def detRhoSpec (A : IMat) (p : Array Nat) (XL XU : FloatArray) : FloatArray :=
  let T1 := t1Arr A p XL
  FloatArray.ofFn A.n fun i => (isum (fun j => Interval64.abs (dcEnt A.n XU T1 i j)) A.n).hi

/-- C implementation of `detRhoSpec` (`c/iv64_matrix.c`). -/
@[extern "iv64_det_rho"]
opaque detRhoImpl (A : @& IMat) (p : @& Array Nat) (XL XU : @& FloatArray) : FloatArray

/-- Row sums of `|I - XU XL P A|` (Lean spec; C at runtime). -/
@[iv64_by detRhoImpl]
def detRho (A : @& IMat) (p : @& Array Nat) (XL XU : @& FloatArray) : FloatArray :=
  detRhoSpec A p XL XU

/-- Interval product `∏_{k < len} f k`, left to right from `[1, 1]`. -/
def iprod (f : Nat → Interval64) : Nat → Interval64
  | 0 => point 1
  | k + 1 => iprod f k * f k

/-- A determinant certificate. -/
structure DetCert where
  sw : List (Nat × Nat)
  XL : FloatArray
  XU : FloatArray
  a : Float
  deriving Inhabited

/-- The index array `p k = permIdx sw k`. -/
def permArr (n : Nat) (sw : List (Nat × Nat)) : Array Nat :=
  Array.ofFn (n := n) fun k => permIdx sw k.val

/-- **The determinant certificate check.** -/
def detCheck (A : IMat) (c : DetCert) : Bool :=
  c.sw.all (fun p => decide (p.1 < A.n) && decide (p.2 < A.n)) &&
  allFinite c.XL (A.n * A.n) && allFinite c.XU (A.n * A.n) &&
  !c.a.isNaN && !c.a.isInf && decide (c.a < 1) &&
  (let r := detRho A (permArr A.n c.sw) c.XL c.XU
   (List.range A.n).all fun i => decide (fget r i ≤ c.a))

/-- The determinant enclosure `± [(1-a)ⁿ, (1+a)ⁿ] / ∏ XU_ii` (meaningful when `detCheck`
    passed). -/
def detEncl (A : IMat) (c : DetCert) : Interval64 :=
  let n := A.n
  let lo := (ipow (point 1 - point c.a) n).lo
  let hi := (ipow (point 1 + point c.a) n).hi
  let d := iprod (fun i => point (fget c.XU (i * n + i))) n
  let e : Interval64 := ⟨lo, hi⟩ / d
  if nSwaps c.sw % 2 = 0 then e else -e

/-! ### Untrusted certificate -/

/-- LU with partial pivoting and triangular inverses, round to nearest (`c/iv64_matrix.c`):
    returns `[piv_0, …, piv_{n-1}, XL (n²), XU (n²)]`, `piv_k` the row swapped with `k`. -/
@[extern "iv64_lu_inv"]
opaque luInvImpl (n : @& Nat) (a : @& FloatArray) : FloatArray

@[iv64_pure PureK.luInv]
def luInvF (n : Nat) (a : FloatArray) : FloatArray := luInvImpl n a

/-- Compute a determinant certificate (untrusted). -/
def mkDetCert (A : IMat) : DetCert :=
  let n := A.n
  let f := luInvF n A.midF
  let sw := (List.range n).map fun k => (k, (fget f k).toUInt64.toNat)
  let XL := FloatArray.ofFn (n * n) fun k => fget f (n + k)
  let XU := FloatArray.ofFn (n * n) fun k => fget f (n + n * n + k)
  let r := detRho A (permArr n sw) XL XU
  let m := (List.range n).foldl (fun s i => max s (fget r i)) 0
  ⟨sw, XL, XU, bumpUp m⟩

/-- `detCheck` with a fresh certificate (use with `native_decide`). -/
def detOK (A : IMat) : Bool := detCheck A (mkDetCert A)

/-- The determinant enclosure from a fresh certificate. -/
def detI (A : IMat) : Interval64 := detEncl A (mkDetCert A)

/-- `detOK` plus rational bounds `lo ≤ det ≤ hi`. -/
def detWithin (A : IMat) (lo hi : Rat) : Bool :=
  let c := mkDetCert A
  detCheck A c && (detEncl A c).loGe lo && (detEncl A c).hiLe hi

end Interval64.Lin
