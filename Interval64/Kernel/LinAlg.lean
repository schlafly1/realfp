/-
Kernel fast paths for verified linear algebra:
* Linear systems (`Interval64.Lin.linCheck` / `certWithin`),
* Determinants (`Interval64.Lin.detCheck` / `detEncl`),
* Real symmetric eigenvalues (`Interval64.Lin.eigCheck` / `eigEncl`).

Every check uses pure-`Nat` bit-pattern interval arithmetic (`KI` / `KF`) with
precomputed intermediate arrays (computed natively at elaboration time by
`lin_cert%`, `det_cert%`, `eig_cert%`) so `decide +kernel` evaluates each
operation once and avoids `Float` / C FFI. Soundness: `RealFP.KLin` in the
Mathlib layer, proved by reflection (`toI` / `toF`) directly into `RealFP.Lin`.
-/
import Interval64.Kernel.Matrix
import Interval64.LinSolve
import Interval64.LinDet
import Interval64.LinEig

namespace Interval64.KF.KLin

open Interval64.KF Interval64.KF.KM Interval64.Lin

/-! ### Shared `KI` helpers -/

/-- Interval sum `Σ_{k < len} f k`, left to right from `[0, 0]`. -/
def isumK (f : Nat → KI) : Nat → KI
  | 0 => zeroK
  | k + 1 => KI.add (isumK f k) (f k)

/-- Interval product `∏_{k < len} f k`, left to right from `[1, 1]`. -/
def iprodK (f : Nat → KI) : Nat → KI
  | 0 => KI.one
  | k + 1 => KI.mul (iprodK f k) (f k)

/-- Point interval `[x, x]` from a bit pattern. -/
def ptK (x : Nat) : KI := ⟨x, x⟩

/-- Symmetric interval `[-d, d]` from a bit pattern. -/
def dIK (d : Nat) : KI := ⟨negBits d, d⟩

/-- Entry `(i, l)` of an `n × m` row-major `KI` array. -/
def rget (m : Nat) (B : Array KI) (i l : Nat) : KI := B.getD (i * m + l) zeroK

/-- The first `len` entries of `a` are finite 64-bit patterns. -/
def allFiniteK (a : Array Nat) (len : Nat) : Bool :=
  (List.range len).all fun k =>
    let x := a.getD k 0
    Nat.blt x (2 ^ 64) && !isNaN x && !isInf x

/-- `a.lo ≥ q` (exact rational check on the lower endpoint bit pattern). -/
def loGeK (a : KI) (q : Rat) : Bool :=
  Nat.blt a.lo (2 ^ 64) && !isNaN a.lo &&
  match Spec.bitsToRat? (UInt64.ofNat a.lo) with
  | some l => decide (q ≤ l)
  | none => false

/-- `a.hi ≤ q` (exact rational check on the upper endpoint bit pattern). -/
def hiLeK (a : KI) (q : Rat) : Bool :=
  Nat.blt a.hi (2 ^ 64) && !isNaN a.hi &&
  match Spec.bitsToRat? (UInt64.ofNat a.hi) with
  | some h => decide (h ≤ q)
  | none => false

/-- `[lo, hi] ⊆ a` checked through exact rational values of the endpoint bit patterns. -/
def boxEntryOK (lo hi : Rat) (a : KI) : Bool :=
  Nat.blt a.lo (2 ^ 64) && Nat.blt a.hi (2 ^ 64) && !isNaN a.lo && !isNaN a.hi &&
  match Spec.bitsToRat? (UInt64.ofNat a.lo), Spec.bitsToRat? (UInt64.ofNat a.hi) with
  | some l, some h => decide (l ≤ lo) && decide (hi ≤ h)
  | _, _ => false

/-- Every entry `(i, j)` of square `A` contains `[lo i j, hi i j]`. -/
def boxMatOK (n : Nat) (A : Array KI) (lo hi : Nat → Nat → Rat) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    boxEntryOK (lo i j) (hi i j) (aget n A i j)

/-- Every entry `(i, l)` of `n × m` `B` contains `f i l`. -/
def ratRectOK (n m : Nat) (B : Array KI) (f : Nat → Nat → Rat) : Bool :=
  (List.range n).all fun i => (List.range m).all fun l =>
    memQK (f i l) (rget m B i l)

/-- Every entry `(i, l)` of `n × m` `B` contains `[lo i l, hi i l]`. -/
def boxRectOK (n m : Nat) (B : Array KI) (lo hi : Nat → Nat → Rat) : Bool :=
  (List.range n).all fun i => (List.range m).all fun l =>
    boxEntryOK (lo i l) (hi i l) (rget m B i l)

/-- The `n × n` identity as an `Array KI`. -/
def eyeK (n : Nat) : Array KI :=
  Array.ofFn (n := n * n) fun k => if k.val / n = k.val % n then KI.one else zeroK

/-- The `IRect` read off `B : Array KI`. -/
def toIRect (n m : Nat) (B : Array KI) : IRect :=
  IRect.ofFn n m fun i l => let a := rget m B i l; ⟨toFl a.lo, toFl a.hi⟩

/-! ### 1. Kernel linear solve (`LinCertK`, `linCheckL`, `solveWithinL`) -/

/-- `C i j = δ_ij - Σ_k R i k * A k j`. -/
def cEntK (n : Nat) (A : Array KI) (R : Array Nat) (i j : Nat) : KI :=
  KI.sub (if i = j then KI.one else zeroK)
    (idotK (fun k => ptK (R.getD (i * n + k) 0)) (fun k => aget n A k j) n)

/-- `ρ i = Σ_j |C i j|`. -/
def rhoK (n : Nat) (C : Array KI) (i : Nat) : KI :=
  isumK (fun j => KI.abs (C.getD (i * n + j) zeroK)) n

/-- Residual `B k l - Σ_j A k j * Xt j l`. -/
def resEntK (n m : Nat) (A B : Array KI) (Xt : Array Nat) (k l : Nat) : KI :=
  KI.sub (rget m B k l)
    (idotK (fun j => aget n A k j) (fun j => ptK (Xt.getD (j * m + l) 0)) n)

/-- `Z i l = Σ_k R i k * res k l`. -/
def zEntK (n m : Nat) (R : Array Nat) (res : Array KI) (i l : Nat) : KI :=
  idotK (fun k => ptK (R.getD (i * n + k) 0)) (fun k => res.getD (k * m + l) zeroK) n

/-- `t i l = |Z i l| + ρ i * δ_l`. -/
def tEntK (z r : KI) (d : Nat) : KI :=
  KI.add (KI.abs z) (KI.mul r (ptK d))

/-- `E i l = Xt i l + (Z i l + Σ_j C i j * [-δ_l, δ_l])`. -/
def eEntK (n : Nat) (C : Array KI) (z : KI) (xt d : Nat) (i : Nat) : KI :=
  KI.add (ptK xt) (KI.add z (idotK (fun j => C.getD (i * n + j) zeroK) (fun _ => dIK d) n))

/-- Linear-system certificate with precomputed intermediate arrays `C`, `res`, `Z`, `rho`. -/
structure LinCertK where
  R : Array Nat
  Xt : Array Nat
  D : Array Nat
  C : Array KI
  res : Array KI
  Z : Array KI
  rho : Array KI

def cOK (n : Nat) (A : Array KI) (R : Array Nat) (C : Array KI) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    C.getD (i * n + j) zeroK == cEntK n A R i j

def resOK (n m : Nat) (A B : Array KI) (Xt : Array Nat) (res : Array KI) : Bool :=
  (List.range n).all fun k => (List.range m).all fun l =>
    res.getD (k * m + l) zeroK == resEntK n m A B Xt k l

def zOK (n m : Nat) (R : Array Nat) (res Z : Array KI) : Bool :=
  (List.range n).all fun i => (List.range m).all fun l =>
    Z.getD (i * m + l) zeroK == zEntK n m R res i l

def rhoOK (n : Nat) (C rho : Array KI) : Bool :=
  (List.range n).all fun i => rho.getD i zeroK == rhoK n C i

def tOKK (n m : Nat) (Z rho : Array KI) (D : Array Nat) : Bool :=
  (List.range m).all (fun l => lt 0 (D.getD l 0)) &&
  (List.range n).all fun i => (List.range m).all fun l =>
    lt (tEntK (Z.getD (i * m + l) zeroK) (rho.getD i zeroK) (D.getD l 0)).hi (D.getD l 0)

/-- **Kernel linear-system certificate check** (linear-time with precomputed intermediates). -/
def linCheckL (n m : Nat) (A B : Array KI) (c : LinCertK) : Bool :=
  decide (0 < m) && wfA A && wfA B &&
  allFiniteK c.R (n * n) && allFiniteK c.Xt (n * m) && allFiniteK c.D m &&
  cOK n A c.R c.C && resOK n m A B c.Xt c.res && zOK n m c.R c.res c.Z &&
  rhoOK n c.C c.rho && tOKK n m c.Z c.rho c.D

/-- Entry `(i, l)` of the solution enclosure from `c`. -/
def enclOfK (n m : Nat) (c : LinCertK) (i l : Nat) : KI :=
  eEntK n c.C (c.Z.getD (i * m + l) zeroK) (c.Xt.getD (i * m + l) 0) (c.D.getD l 0) i

/-- Every requested rational bound holds for the kernel enclosure. -/
def boundsOKK (n m : Nat) (c : LinCertK) (bnds : List Bound) : Bool :=
  bnds.all fun b =>
    decide (b.1 < n) && decide (b.2.1 < m) &&
    let e := enclOfK n m c b.1 b.2.1
    loGeK e b.2.2.1 && hiLeK e b.2.2.2

/-- **Kernel linear solve plus rational bounds** (use with `decide +kernel`). -/
def solveWithinL (n m : Nat) (A B : Array KI) (c : LinCertK) (bnds : List Bound) : Bool :=
  linCheckL n m A B c && boundsOKK n m c bnds

/-! ### 2. Kernel determinant (`DetCertK`, `detCheckL`, `detWithinL`) -/

/-- Unit lower `XL i k` (`k ≤ i`). -/
def xlIK (n : Nat) (XL : Array Nat) (i k : Nat) : KI :=
  if k = i then KI.one else ptK (XL.getD (i * n + k) 0)

/-- `T1 i j = Σ_{k ≤ i} XL i k * A (p k) j`. -/
def t1EntK (n : Nat) (A : Array KI) (p XL : Array Nat) (i j : Nat) : KI :=
  idotK (fun k => xlIK n XL i k) (fun k => aget n A (p.getD k 0) j) (i + 1)

/-- `T2 i j = Σ_{i ≤ k < n} XU i k * T1 k j`. -/
def t2EntK (n : Nat) (XU : Array Nat) (T1 : Array KI) (i j : Nat) : KI :=
  idotK (fun t => ptK (XU.getD (i * n + (i + t)) 0))
    (fun t => T1.getD ((i + t) * n + j) zeroK) (n - i)

/-- `C i j = δ_ij - T2 i j`. -/
def dcEntK (n : Nat) (XU : Array Nat) (T1 : Array KI) (i j : Nat) : KI :=
  KI.sub (if i = j then KI.one else zeroK) (t2EntK n XU T1 i j)

/-- Row sum `ρ_i = Σ_j |C i j|`. -/
def detRhoEntK (n : Nat) (XU : Array Nat) (T1 : Array KI) (i : Nat) : KI :=
  isumK (fun j => KI.abs (dcEntK n XU T1 i j)) n

/-- Determinant certificate with precomputed `T1 = XL (P A)`. -/
structure DetCertK where
  sw : List (Nat × Nat)
  XL : Array Nat
  XU : Array Nat
  a : Nat
  T1 : Array KI

def t1OK (n : Nat) (A : Array KI) (p XL : Array Nat) (T1 : Array KI) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    T1.getD (i * n + j) zeroK == t1EntK n A p XL i j

/-- **Kernel determinant certificate check.** -/
def detCheckL (n : Nat) (A : Array KI) (c : DetCertK) : Bool :=
  wfA A &&
  c.sw.all (fun p => decide (p.1 < n) && decide (p.2 < n)) &&
  allFiniteK c.XL (n * n) && allFiniteK c.XU (n * n) &&
  Nat.blt c.a (2 ^ 64) && !isNaN c.a && !isInf c.a && lt c.a KI.oneBits &&
  let p := permArr n c.sw
  t1OK n A p c.XL c.T1 &&
  (List.range n).all fun i => le (detRhoEntK n c.XU c.T1 i).hi c.a

/-- The determinant enclosure `± [(1 - a)ⁿ, (1 + a)ⁿ] / ∏ XU_ii` as a `KI`. -/
def detEnclK (n : Nat) (c : DetCertK) : KI :=
  let lo := (KI.ipow (KI.sub KI.one (ptK c.a)) n).lo
  let hi := (KI.ipow (KI.add KI.one (ptK c.a)) n).hi
  let d := iprodK (fun i => ptK (c.XU.getD (i * n + i) 0)) n
  let e := KI.div ⟨lo, hi⟩ d
  if nSwaps c.sw % 2 = 0 then e else KI.neg e

/-- **Kernel determinant check plus rational bounds `lo ≤ det ≤ hi`** (use with `decide +kernel`). -/
def detWithinL (n : Nat) (A : Array KI) (c : DetCertK) (lo hi : Rat) : Bool :=
  detCheckL n A c &&
  let e := detEnclK n c
  loGeK e lo && hiLeK e hi

/-! ### 3. Kernel symmetric eigenvalues (`EigCertK`, `eigCheckL`, `eigWithinL`, `eigIsPDL`) -/

/-- `(A X) i l = Σ_k A i k * X k l`. -/
def axEntK (n : Nat) (A : Array KI) (X : Array Nat) (i l : Nat) : KI :=
  idotK (fun k => aget n A i k) (fun k => ptK (X.getD (k * n + l) 0)) n

/-- Gershgorin radius `Σ_{j ≠ i} |C i j|`. -/
def gRadIK (n : Nat) (C : Array KI) (i : Nat) : KI :=
  isumSkipK (fun j => KI.abs (C.getD (i * n + j) zeroK)) i n

/-- Gershgorin interval for row `i` of `C`. -/
def gEnclK (n : Nat) (C : Array KI) (i : Nat) : KI :=
  let r := (gRadIK n C i).hi
  KI.add (C.getD (i * n + i) zeroK) (dIK r)

/-- Eigenvalue certificate with precomputed `XMat`, `AX`, `lin`, and enclosure `C`. -/
structure EigCertK where
  X : Array Nat
  XMat : Array KI
  AX : Array KI
  lin : LinCertK
  C : Array KI

def xMatOK (n : Nat) (X : Array Nat) (XMat : Array KI) : Bool :=
  (List.range (n * n)).all fun k => XMat.getD k zeroK == ptK (X.getD k 0)

def axOK (n : Nat) (A : Array KI) (X : Array Nat) (AX : Array KI) : Bool :=
  (List.range n).all fun i => (List.range n).all fun l =>
    AX.getD (i * n + l) zeroK == axEntK n A X i l

def eigCOK (n : Nat) (lin : LinCertK) (C : Array KI) : Bool :=
  (List.range n).all fun i => (List.range n).all fun l =>
    C.getD (i * n + l) zeroK == enclOfK n n lin i l

def gFiniteK (n : Nat) (C : Array KI) : Bool :=
  (List.range n).all fun i =>
    let r := (gRadIK n C i).hi
    let g := KI.add (C.getD (i * n + i) zeroK) (dIK r)
    !isNaN g.lo && !isInf g.lo && !isNaN g.hi && !isInf g.hi &&
      !isNaN r && !isInf r && le 0 r

/-- **Kernel eigenvalue certificate check.** `n = 0` holds vacuously. -/
def eigCheckL (n : Nat) (A : Array KI) (c : EigCertK) : Bool :=
  wfA A &&
  (n == 0 ||
    (allFiniteK c.X (n * n) && xMatOK n c.X c.XMat && axOK n A c.X c.AX &&
      linCheckL n n c.XMat c.AX c.lin && eigCOK n c.lin c.C && gFiniteK n c.C))

/-- `eigCheckL` plus rational bounds on the Gershgorin intervals. -/
def eigWithinL (n : Nat) (A : Array KI) (c : EigCertK) (bnds : List EigBound) : Bool :=
  eigCheckL n A c &&
  bnds.all fun b =>
    decide (b.1 < n) &&
    let g := gEnclK n c.C b.1
    loGeK g b.2.1 && hiLeK g b.2.2

/-- `λ_min ≥ s`: every Gershgorin interval lies in `[s, +∞)`. -/
def lamMinGeL (n : Nat) (A : Array KI) (c : EigCertK) (s : Rat) : Bool :=
  eigCheckL n A c && (List.range n).all fun i => loGeK (gEnclK n c.C i) s

/-- `λ_max ≤ s`: every Gershgorin interval lies in `(-∞, s]`. -/
def lamMaxLeL (n : Nat) (A : Array KI) (c : EigCertK) (s : Rat) : Bool :=
  eigCheckL n A c && (List.range n).all fun i => hiLeK (gEnclK n c.C i) s

/-- Positive definiteness via eigenvalues: every Gershgorin interval has `0 < lo`. -/
def eigIsPDL (n : Nat) (A : Array KI) (c : EigCertK) : Bool :=
  eigCheckL n A c && (List.range n).all fun i => lt 0 (gEnclK n c.C i).lo

/-! ### Untrusted helpers (native, for elaboration macros) -/

def faToNat (len : Nat) (a : FloatArray) : Array Nat :=
  Array.ofFn (n := len) fun k => (fget a k.val).toBits.toNat

/-- Row-major `n × m` `KI` matrix from rational entries. -/
def ofRatRectFn (n m : Nat) (f : Nat → Nat → Rat) : Array KI :=
  Array.ofFn (n := n * m) fun k => KI.ofRat (f (k.val / m) (k.val % m))

/-- Row-major `n × n` `KI` matrix from rational box `[lo i j, hi i j]`. -/
def ofBoxMatFn (n : Nat) (lo hi : Nat → Nat → Rat) : Array KI :=
  Array.ofFn (n := n * n) fun k => KI.ofRatInterval (lo (k.val / n) (k.val % n)) (hi (k.val / n) (k.val % n))

/-- Row-major `n × m` `KI` matrix from rational box `[lo i l, hi i l]`. -/
def ofBoxRectFn (n m : Nat) (lo hi : Nat → Nat → Rat) : Array KI :=
  Array.ofFn (n := n * m) fun k => KI.ofRatInterval (lo (k.val / m) (k.val % m)) (hi (k.val / m) (k.val % m))

/-- Build a `LinCertK` from `R, Xt, D` bit-pattern arrays. -/
def buildLinCertK (n m : Nat) (A B : Array KI) (R Xt D : Array Nat) : LinCertK :=
  let C := Array.ofFn (n := n * n) fun k => cEntK n A R (k.val / n) (k.val % n)
  let res := Array.ofFn (n := n * m) fun k => resEntK n m A B Xt (k.val / m) (k.val % m)
  let Z := Array.ofFn (n := n * m) fun k => zEntK n m R res (k.val / m) (k.val % m)
  let rho := Array.ofFn (n := n) fun i => rhoK n C i.val
  ⟨R, Xt, D, C, res, Z, rho⟩

/-- Compute a `LinCertK` natively (untrusted). -/
def mkLinCertK (n m : Nat) (A B : Array KI) : LinCertK :=
  let c := mkLinCert (toIMat n A) (toIRect n m B)
  buildLinCertK n m A B (faToNat (n * n) c.R) (faToNat (n * m) c.Xt) (faToNat m c.D)

/-- Compute a `DetCertK` natively (untrusted). -/
def mkDetCertK (n : Nat) (A : Array KI) : DetCertK :=
  let c := mkDetCert (toIMat n A)
  let XL := faToNat (n * n) c.XL
  let XU := faToNat (n * n) c.XU
  let a := c.a.toBits.toNat
  let p := permArr n c.sw
  let T1 := Array.ofFn (n := n * n) fun k => t1EntK n A p XL (k.val / n) (k.val % n)
  ⟨c.sw, XL, XU, a, T1⟩

/-- Compute an `EigCertK` natively (untrusted). -/
def mkEigCertK (n : Nat) (A : Array KI) : EigCertK :=
  let c := mkEigCert (toIMat n A)
  let X := faToNat (n * n) c.X
  let XMat := Array.ofFn (n := n * n) fun k => ptK (X.getD k.val 0)
  let AX := Array.ofFn (n := n * n) fun k => axEntK n A X (k.val / n) (k.val % n)
  let lin := buildLinCertK n n XMat AX (faToNat (n * n) c.R) (faToNat (n * n) c.Xt) (faToNat n c.D)
  let C := Array.ofFn (n := n * n) fun k => enclOfK n n lin (k.val / n) (k.val % n)
  ⟨X, XMat, AX, lin, C⟩

end Interval64.KF.KLin
