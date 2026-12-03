/-
Verified matrix exponential: an interval enclosure of `exp A'` for every real `A'` in an
interval matrix `A` (`n × n`).

Method (scaling and squaring with a Taylor polynomial and a proved tail bound):
* `B = A · [2⁻ˢ]` (`expmScale`; `2⁻ˢ` is `ofRat (1 / 2^s)`, an exact point interval),
* the Taylor terms `T₀ = I`, `T_{k+1} = (T_k B) · [1/(k+1)]` and the partial sum
  `S_N = Σ_{k<N} T_k` (`expmTS`; interval × interval products `mulII`, C kernel
  `iv64_mul_ii`, bit-identical),
* the check (`expmOK`): every absolute row sum of `B` is `≤ q` (a rational, `q ≤ 1`, so
  `‖B'‖_∞ ≤ q`), `N > 0`, and the tail radius `r = (ofRat τ).hi` is finite, where
  `τ = q^N (N+1) / (N! N)` bounds `‖exp B' - Σ_{k<N} B'^k/k!‖_∞` (`Real.exp_bound`),
* `E₀ = S_N + [-r, r]` entrywise, then `s` interval squarings `E_{j+1} = E_j E_j`
  (`expmSq`), since `exp A' = (exp (2⁻ˢ A'))^(2^s)`.

`expmCheck A s N q = true` implies `exp A' i j ∈ (expmEncl A s N q).get i j` for every real
`A' ∈ A` (`RealFP.Lin.expm_mem` in the Mathlib layer, about Mathlib's `NormedSpace.exp`).
The parameters `s`, `N`, `q` are untrusted (`expmParams` picks them from a floating-point
norm estimate); bad choices only make the check fail or the enclosure wide.

Wide inputs or large `s` give wide enclosures (interval squaring overestimates; there is no
cancellation for stiff, non-normal matrices). See docs/LINALG.md.
-/
import Interval64.LinEig
import Interval64.LinSolve
import Interval64.OfRat

namespace Interval64
namespace Lin

open Mat

/-! ### Interval × interval matrix product -/

/-- `(P Q) i j = Σ_k P i k * Q k j` (left to right from `[0, 0]`, `k < P.n`). -/
def mmEnt (P Q : IMat) (i j : Nat) : Interval64 :=
  idot (fun k => P.get i k) (fun k => Q.get k j) P.n

/-- Packed `P Q`: entry `(i, j)` (index `p = i * n + j`, `n = P.n`) at `2p, 2p+1`. Spec. -/
def mulIISpec (P Q : IMat) : FloatArray :=
  let n := P.n
  FloatArray.ofFn (2 * (n * n)) fun k =>
    let p := k / 2
    let e := mmEnt P Q (p / n) (p % n)
    if k % 2 = 0 then e.lo else e.hi

/-- C implementation of `mulIISpec` (`c/iv64_matrix.c`). -/
@[extern "iv64_mul_ii"]
opaque mulIIImpl (P Q : @& IMat) : FloatArray

/-- `P Q` packed as `lo, hi` pairs (Lean spec; C at runtime). -/
@[iv64_by mulIIImpl]
def mulIIOut (P Q : @& IMat) : FloatArray := mulIISpec P Q

/-- Interval matrix product `P Q` (size `P.n`). -/
def mulII (P Q : IMat) : IMat :=
  let o := mulIIOut P Q
  { n := P.n
    lo := FloatArray.ofFn (P.n * P.n) fun k => fget o (2 * k)
    hi := FloatArray.ofFn (P.n * P.n) fun k => fget o (2 * k + 1) }

/-! ### Scaling, Taylor terms, squaring -/

/-- The identity as an `IMat`. -/
def eyeM (n : Nat) : IMat := IMat.ofFn n fun i j => if i = j then point 1 else zeroI

/-- `B = A · [2⁻ˢ]`. -/
def expmScale (A : IMat) (s : Nat) : IMat :=
  let c := ofRat (1 / 2 ^ s)
  IMat.ofFn A.n fun i j => A.get i j * c

/-- `T_{k+1} = (T_k B) · [1/(k+1)]`. -/
def expmNext (B T : IMat) (k : Nat) : IMat :=
  let P := mulII T B
  let c := ofRat (1 / ((k : Rat) + 1))
  IMat.ofFn B.n fun i j => P.get i j * c

/-- `(S_N, T_N)`: the partial sum `Σ_{k<N} T_k` and the term `T_N ∋ B'^N / N!`. -/
def expmTS (B : IMat) : Nat → IMat × IMat
  | 0 => (IMat.ofFn B.n fun _ _ => zeroI, eyeM B.n)
  | k + 1 =>
    let st := expmTS B k
    (IMat.ofFn B.n fun i j => st.1.get i j + st.2.get i j, expmNext B st.2 k)

/-- `N!` (core has no `Nat.factorial`). -/
def factN : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factN k

/-- Rational tail bound `τ = q^N (N+1) / (N! N)` (`Real.exp_bound`). -/
def expmTau (N : Nat) (q : Rat) : Rat := q ^ N * ((N : Rat) + 1) / ((factN N : Rat) * N)

/-- Tail radius (a float `≥ τ`). -/
def expmRad (N : Nat) (q : Rat) : Float := (ofRat (expmTau N q)).hi

/-- `E₀ = S_N + [-r, r]` entrywise. -/
def expmE0 (B : IMat) (N : Nat) (q : Rat) : IMat :=
  let S := (expmTS B N).1
  let r := expmRad N q
  IMat.ofFn B.n fun i j => S.get i j + dI r

/-- `j` interval squarings. -/
def expmSq : Nat → IMat → IMat
  | 0, E => E
  | j + 1, E => expmSq j (mulII E E)

/-- Absolute row sum `Σ_j |B i j|` as an interval. -/
def rowAbs (B : IMat) (i : Nat) : Interval64 := isum (fun j => Interval64.abs (B.get i j)) B.n

/-- The check on the scaled matrix `B`. -/
def expmOK (B : IMat) (N : Nat) (q : Rat) : Bool :=
  decide (0 < N) && decide (q ≤ 1) &&
    !(expmRad N q).isNaN && !(expmRad N q).isInf &&
    (List.range B.n).all fun i => (rowAbs B i).hiLe q

/-- **The check**: scaling `s`, Taylor degree `N - 1`, norm bound `q` for `A · 2⁻ˢ`. -/
def expmCheck (A : IMat) (s N : Nat) (q : Rat) : Bool := expmOK (expmScale A s) N q

/-- **The enclosure** (meaningful when `expmCheck A s N q = true`). -/
def expmEncl (A : IMat) (s N : Nat) (q : Rat) : IMat := expmSq s (expmE0 (expmScale A s) N q)

/-! ### Untrusted parameter choice and convenience API -/

/-- Rough `‖A‖_∞` upper estimate (round to nearest; untrusted). -/
def normInfF (A : IMat) : Float :=
  (List.range A.n).foldl (fun m i =>
    let r := (List.range A.n).foldl (fun s j =>
      s + max (Float.abs (fget A.lo (i * A.n + j))) (Float.abs (fget A.hi (i * A.n + j)))) 0
    if r > m then r else m) 0

/-- Default parameters: the smallest `s` with `‖A‖_∞ 2⁻ˢ ≤ 0.9` (estimate), `q = 1`,
    `N = 20` (`τ ≈ 4.3e-19`). Untrusted. -/
def expmParams (A : IMat) : Nat × Nat × Rat := Id.run do
  let nrm := normInfF A
  let mut s := 0
  let mut x := nrm
  while x > 0.9 && s < 1100 do
    x := x / 2
    s := s + 1
  return (s, 20, 1)

/-- Try `s, s+1, …` (`t` attempts) with fixed `N`, `q`. -/
def expmTry (A : IMat) (N : Nat) (q : Rat) : Nat → Nat → Option (Nat × Nat × Rat × IMat)
  | _, 0 => none
  | s, t + 1 => if expmCheck A s N q then some (s, N, q, expmEncl A s N q) else expmTry A N q (s + 1) t

/-- Enclosure of `exp A` with automatic parameters `(s, N, q, E)`, or `none` if the check
    fails (tries `s`, `s+1`, `s+2` from `expmParams`). -/
def expm? (A : IMat) : Option (Nat × Nat × Rat × IMat) :=
  let p := expmParams A
  expmTry A p.2.1 p.2.2 p.1 3

/-- Every requested bound `(i, j, lo, hi)` holds for an enclosure `E`. -/
def expmBoundsOK (n : Nat) (E : IMat) (bnds : List Bound) : Bool :=
  bnds.all fun b => decide (b.1 < n) && decide (b.2.1 < n) &&
    (E.get b.1 b.2.1).loGe b.2.2.1 && (E.get b.1 b.2.1).hiLe b.2.2.2

/-- `expm?` plus rational bounds `lo ≤ exp(A') i j ≤ hi` (use with `native_decide`). -/
def expmWithin (A : IMat) (bnds : List Bound) : Bool :=
  match expm? A with
  | some (_, _, _, E) => expmBoundsOK A.n E bnds
  | none => false

/-- Outward-rounded rational bounds (denominator `den`) for every entry (untrusted helper for
    writing `expmWithin` goals). -/
def expmSuggest (A : IMat) (den : Nat) : List Bound :=
  match expm? A with
  | some (_, _, _, E) =>
    (List.range A.n).flatMap fun i => (List.range A.n).map fun j =>
      let e := E.get i j
      let lo := (Spec.bitsToRat? e.lo.toBits).getD 0
      let hi := (Spec.bitsToRat? e.hi.toBits).getD 0
      (i, j, ((lo * den).floor : Rat) / den, ((hi * den).ceil : Rat) / den)
  | none => []

end Lin
end Interval64
