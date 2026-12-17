import RealFPGridX.Tab

/-! # Fine (refined) pair tables (FINE_SPEC.md, approved by Roger; docs/grid-refinement.md)

A refinement `XRef` of a pair table: each axis cell is split into `sub` fine cells (the fine axes
`ax0, ax1` have `sub·n` cells); the refined coarse cells carry `sub²` fine entries, every other fine
cell inherits its coarse entry `L(I div sub, J div sub)`.

* `XRef.D`: the refined cells as one hex string, record `k` = `i` (4 hex) `j` (4 hex) then the
  `sub²` entries (16 hex each, `a`-major: entry `a·sub + b` is fine cell `(sub·i + a, sub·j + b)`).
  Records are sorted by `(i, j)`; `XRef.find` is a binary search that returns `k` only if record
  `k` has exactly the key asked for (so soundness does not depend on the order).
* `fineBits Th L Rf I J`: the fine entry; `fineHdr Th Rf`: the header with the fine axes.
* `tabLeafCoreF Th E …`: the tab-leaf scan for an entry function `E` (`tabLeafCore Th L` is
  `tabLeafCoreF Th (entryBits Th L)`); the fine leaf is `tabLeafCoreF (fineHdr Th Rf) (fineBits Th L Rf)`.
* `checkRefRecs`: the certificate check of the refined cells (per fine cell a format-4c job on
  `cellI ax0 (sub·i+a) × cellI ax1 (sub·j+b) × [zlo, e]`, `-` for a vacuous cell). -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- A table refinement (FINE_SPEC.md; file format `realfp-grid-refine 1`). -/
structure XRef where
  sub : Nat
  ax0 : TabAxis
  ax1 : TabAxis
  /-- number of refined coarse cells (records) -/
  n : Nat
  D : String
  /-- the base table's sha256 and the witness problem's fnv (only copied into the refine text) -/
  base : String := ""
  qs : String := ""
  /-- the refine file's body sha256 (only copied into the problem text) -/
  sha : String := ""
  deriving Inhabited

namespace XRef

/-- Hex digits per record. -/
@[inline] def recLen (Rf : XRef) : Nat := 8 + 16 * (Rf.sub * Rf.sub)

/-- Coarse row index of record `k`. -/
@[inline] def recI (Rf : XRef) (k : Nat) : Nat := hexAcc Rf.D (Rf.recLen * k) 4 0

/-- Coarse column index of record `k`. -/
@[inline] def recJ (Rf : XRef) (k : Nat) : Nat := hexAcc Rf.D (Rf.recLen * k + 4) 4 0

/-- Fine entry `(a, b)` of record `k` (bits). -/
@[inline] def entry (Rf : XRef) (k a b : Nat) : Nat :=
  hexAcc Rf.D (Rf.recLen * k + 8 + 16 * (a * Rf.sub + b)) 16 0 % 2 ^ 64

/-- Binary search for the key `(ci, cj)` in records `[lo, hi)` (fuel `f`). -/
def findAux (Rf : XRef) (ci cj : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, lo, hi =>
    if lo < hi then
      let m := (lo + hi) / 2
      let a := Rf.recI m
      let b := Rf.recJ m
      if a == ci && b == cj then some m
      else if a < ci || (a == ci && b < cj) then Rf.findAux ci cj f (m + 1) hi
      else Rf.findAux ci cj f lo m
    else none

/-- The record of coarse cell `(ci, cj)`, if refined. -/
def find (Rf : XRef) (ci cj : Nat) : Option Nat := Rf.findAux ci cj 64 0 Rf.n

end XRef

/-- The header of the fine grid: the table's header with the fine axes. -/
def fineHdr (Th : TabHdr) (Rf : XRef) : TabHdr := { Th with ax0 := Rf.ax0, ax1 := Rf.ax1 }

/-- Fine entry `(I, J)` (bits): the refined entry, or the coarse `L(I div sub, J div sub)`. -/
def fineBits (Th : TabHdr) (L : String) (Rf : XRef) (I J : Nat) : Nat :=
  match Rf.find (I / Rf.sub) (J / Rf.sub) with
  | some k => Rf.entry k (I % Rf.sub) (J % Rf.sub)
  | none => entryBits Th L (I / Rf.sub) (J / Rf.sub)

/-- `tabCellOK` for an entry function. -/
def tabCellOKF (Th : TabHdr) (E : Nat → Nat → Nat) (whi : Float) (i j : Nat) : Bool :=
  !(fb (E i j)).isNaN && (whi ≤ fb Th.zlo || (fb Th.zlo < fb (E i j) && whi ≤ fb (E i j)))

/-- `tabScan` for an entry function. -/
def tabScanF (Th : TabHdr) (E : Nat → Nat → Nat) (whi : Float) (r0 r1 : Option (Int × Int)) : Bool :=
  (axisCells Th.ax0.n r0).all fun i => (axisCells Th.ax1.n r1).all fun j => tabCellOKF Th E whi i j

/-- `tabLeafCore` for an entry function. -/
def tabLeafCoreF (Th : TabHdr) (E : Nat → Nat → Nat) (W S0 Y0 X0 S1 Y1 X1 : Interval64) (g0 g1 : Bool) :
    Bool :=
  tabScanF Th E W.hi (axisU Th.ax0 S0 Y0 X0 g0) (axisU Th.ax1 S1 Y1 X1 g1)

theorem tabLeafCore_eq_F (Th : TabHdr) (L : String) (W S0 Y0 X0 S1 Y1 X1 : Interval64) (g0 g1 : Bool) :
    tabLeafCore Th L W S0 Y0 X0 S1 Y1 X1 g0 g1 =
      tabLeafCoreF Th (entryBits Th L) W S0 Y0 X0 S1 Y1 X1 g0 g1 :=
  rfl

/-! ### The certificate of the refined cells -/

/-- The job box of fine entry `(a, b)` of record `k` (fine header `Thf`). -/
def refBox (Thf : TabHdr) (Rf : XRef) (k a b : Nat) : List KI :=
  [cellI Thf.ax0 (Rf.sub * Rf.recI k + a), cellI Thf.ax1 (Rf.sub * Rf.recJ k + b), ⟨Thf.zlo, Rf.entry k a b⟩]

/-- Record `k` from entry `t` (`a = t / sub`, `b = t % sub`): each job passes (non-vacuous) or
is `-`; exactly `sub²` jobs. -/
def checkRefRecAux [ExtTbl] {qs : List GAtom} (T : TapesFor qs 3) (Thf : TabHdr) (Rf : XRef) (k : Nat) :
    Nat → List String → Bool
  | t, [] => t == Rf.sub * Rf.sub
  | t, hx :: rest =>
    (if fb Thf.zlo < fb (Rf.entry k (t / Rf.sub) (t % Rf.sub)) then
      checkGridVT T 3 0 hx none ((refBox Thf Rf k (t / Rf.sub) (t % Rf.sub)).map toIC) 1
     else hx == "-") && checkRefRecAux T Thf Rf k (t + 1) rest

/-- Records `k0, k0 + 1, …`: one line of `sub²` space-separated jobs each (`realfp-grid-finejobs 1`). -/
def checkRefRecs [ExtTbl] {qs : List GAtom} (T : TapesFor qs 3) (Thf : TabHdr) (Rf : XRef) :
    Nat → List String → Bool
  | _, [] => true
  | k, r :: t => checkRefRecAux T Thf Rf k 0 (r.splitOn " ") && checkRefRecs T Thf Rf (k + 1) t

end RealFP.Grid
