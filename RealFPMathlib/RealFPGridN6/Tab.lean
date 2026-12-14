import RealFPGridN6.Tapes
import RealFPGridN6.ArgMod2

/-! # Pair tables: header, cells, per-cell jobs, index ranges, the tab-leaf scan (DRAFT)

N=6 minimal build, docs/N6-draft.md §3.4, §4, §5. Everything here is the *checker* side
(Mathlib-free); the soundness theorems are in `RealFPGridN6Sound/Tab.lean`.

* `TabHdr` (period `p = π·num/den`, two axes `n, hlo, hhi`, `zlo`) and `TabHdr.ok` (§4.1).
* The L literal: a `String` of `n0·n1` entries, 16 hex digits each (bits), row-major
  (`tabEntry`).
* `cellBox`: the job box of cell `(i, j)` (§4.2), `checkTabRows` (§5): every non-vacuous cell's
  format-4c job (sr = 1) passes on its box (prebuilt tapes, `checkGridVT`).
* `idxRange` (§3.4.2), `axisU` (with `argMod2`, §3.4.1), `tabScan` / `tabLeafCore` (§3.4): the
  test a tab leaf makes once the enclosures `W, S_e, Y_e, X_e` are known. -/

open Interval64 Interval64.KF Interval64.Spec

namespace RealFP.Grid

/-- One axis: `n` cells, with `hlo ≤ p/n ≤ hhi` (`TabHdr.ok`); `hlo`, `hhi` as bits. -/
structure TabAxis where
  n : Nat
  hlo : Nat
  hhi : Nat
  deriving Inhabited

/-- Table header (the L data are separate). -/
structure TabHdr where
  num : Nat
  den : Nat
  ax0 : TabAxis
  ax1 : TabAxis
  zlo : Nat
  deriving Inhabited

/-- Point interval. -/
@[inline] def ptI (x : Float) : Interval64 := ⟨x, x⟩

/-- The period enclosure `P = (π · num) / den`. -/
def periodI (num den : Nat) : Interval64 := (pi * ofRat (num : Rat)) / ofRat (den : Rat)

/-- A finite double (not NaN, not ±∞). -/
def finF (x : Float) : Bool := (bitsToRat? x.toBits).isSome

/-- The double with bits `b < 2^64`. -/
@[inline] def fb (b : Nat) : Float := toFlC b

/-- Axis check: `0 < hlo`, `hhi` finite, `RU(n·hlo) ≤ P.lo`, `P.hi ≤ RD(n·hhi)`. -/
def TabAxis.ok (num den : Nat) (ax : TabAxis) : Bool :=
  0 < ax.n && ax.hlo < 2 ^ 64 && ax.hhi < 2 ^ 64 && (0 : Float) < fb ax.hlo && finF (fb ax.hlo) &&
    finF (fb ax.hhi) && (ofRat (ax.n : Rat) * ptI (fb ax.hlo)).hi ≤ (periodI num den).lo &&
    (periodI num den).hi ≤ (ofRat (ax.n : Rat) * ptI (fb ax.hhi)).lo

/-- Header check (§4.1). `num ∣ 2·den` makes `2π` a multiple of the period. -/
def TabHdr.ok (Th : TabHdr) : Bool :=
  0 < Th.num && 0 < Th.den && (2 * Th.den) % Th.num == 0 && Th.ax0.ok Th.num Th.den &&
    Th.ax1.ok Th.num Th.den && Th.zlo < 2 ^ 64 && finF (fb Th.zlo)

/-- Value of a lower-case hex digit (`0-9`, `a-f`). -/
@[inline] def hexDig (c : Char) : Nat := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- `t` hex digits of `s` from byte `b`, as a number. -/
def hexAcc (s : String) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | b, t + 1, acc => hexAcc s (b + 1) t (acc * 16 + hexDig (String.Pos.Raw.get s ⟨b⟩))

/-- Entry `L[i][j]`: hex digits `[16k, 16k + 16)` of the literal, `k = i·n1 + j`. -/
def entryBits (Th : TabHdr) (L : String) (i j : Nat) : Nat :=
  hexAcc L (16 * (i * Th.ax1.n + j)) 16 0 % 2 ^ 64

/-- `L[i][j]` as a double. -/
def tabEntry (Th : TabHdr) (L : String) (i j : Nat) : Float := fb (entryBits Th L i j)

/-- Axis interval of cell `i`, as bits: `[RD(i·hlo), RU((i+1)·hhi)]` (the kernel products
`KI.mul`, i.e. `Interval64` multiplication, of the point intervals). -/
def cellI (ax : TabAxis) (i : Nat) : KI :=
  ⟨(KI.mul (KI.ofRat (i : Rat)) ⟨ax.hlo, ax.hlo⟩).lo,
   (KI.mul (KI.ofRat ((i + 1 : Nat) : Rat)) ⟨ax.hhi, ax.hhi⟩).hi⟩

/-- The job box of cell `(i, j)`: `cellI ax0 i × cellI ax1 j × [zlo, L[i][j]]` (§4.2). -/
def cellBox (Th : TabHdr) (L : String) (i j : Nat) : List KI :=
  [cellI Th.ax0 i, cellI Th.ax1 j, ⟨Th.zlo, entryBits Th L i j⟩]

/-- Row `i` from column `j`: each job passes (non-vacuous cell, `zlo < L`) or is `-`; exactly
`n1` jobs. -/
def checkTabRowAux [ExtTbl] {qs : List GAtom} (T : TapesFor qs 3) (Th : TabHdr) (L : String)
    (i : Nat) : Nat → List String → Bool
  | j, [] => j == Th.ax1.n
  | j, hx :: t =>
    (if fb Th.zlo < tabEntry Th L i j then checkGridVT T 3 0 hx none ((cellBox Th L i j).map toIC) 1
     else hx == "-") && checkTabRowAux T Th L i (j + 1) t

/-- Rows `i0, i0 + 1, …`: one line of space-separated jobs per row (`realfp-grid-tabjobs 1`). -/
def checkTabRows [ExtTbl] {qs : List GAtom} (T : TapesFor qs 3) (Th : TabHdr) (L : String) :
    Nat → List String → Bool
  | _, [] => true
  | i, r :: t => checkTabRowAux T Th L i 0 (r.splitOn " ") && checkTabRows T Th L (i + 1) t

/-! ### Index ranges (§3.4.2) -/

/-- Bound on `|q|` beyond which an axis is taken whole. -/
def idxLim : Rat := 2 ^ 50

/-- `⌊RD(ulo / d)⌋`, `d = hhi` if `ulo ≥ 0` else `hlo`; `none` = whole axis. -/
def idxLo (ulo hlo hhi : Float) : Option Int :=
  match bitsToRat? ulo.toBits with
  | none => none
  | some ul =>
    match bitsToRat? (ptI ulo / ptI (if 0 ≤ ul then hhi else hlo)).lo.toBits with
    | none => none
    | some q => if q ≤ idxLim && -idxLim ≤ q then some q.floor else none

/-- `⌊RU(uhi / d)⌋`, `d = hlo` if `uhi ≥ 0` else `hhi`. -/
def idxHi (uhi hlo hhi : Float) : Option Int :=
  match bitsToRat? uhi.toBits with
  | none => none
  | some uh =>
    match bitsToRat? (ptI uhi / ptI (if 0 ≤ uh then hlo else hhi)).hi.toBits with
    | none => none
    | some q => if q ≤ idxLim && -idxLim ≤ q then some q.floor else none

/-- Cell index range `kmin..kmax` (unreduced) of `U` on an axis; `none` = whole axis. -/
def idxRange (ax : TabAxis) (U : Interval64) : Option (Int × Int) :=
  match idxLo U.lo (fb ax.hlo) (fb ax.hhi), idxHi U.hi (fb ax.hlo) (fb ax.hhi) with
  | some a, some b => if b - a + 1 < (ax.n : Int) then some (a, b) else none
  | _, _ => none

/-- The cells (reduced mod `n`) of a range. -/
def axisCells (n : Nat) : Option (Int × Int) → List Nat
  | none => List.range n
  | some (a, b) => (List.range (b - a + 1).toNat).map fun (t : Nat) => ((a + (t : Int)) % (n : Int)).toNat

/-- The range of an axis: `u = s − argMod2(Y, X)` (`arg`) or `u = s` (`plain`). -/
def axisU (ax : TabAxis) (S Y X : Interval64) (isArg : Bool) : Option (Int × Int) :=
  if isArg then
    match argMod2 Y X with
    | none => none
    | some A => idxRange ax (S - A)
  else idxRange ax S

/-- One cell (DRAFT 2, E3): `L` is not NaN and `W.hi ≤ max(L, zlo)`, i.e. `W.hi ≤ zlo` (the caps
disjunct `w ≤ zlo`) or the cell is non-vacuous (`zlo < L`) and `W.hi ≤ L`. -/
def tabCellOK (Th : TabHdr) (L : String) (whi : Float) (i j : Nat) : Bool :=
  !(tabEntry Th L i j).isNaN &&
    (whi ≤ fb Th.zlo || (fb Th.zlo < tabEntry Th L i j && whi ≤ tabEntry Th L i j))

/-- Every cell of the two ranges passes. -/
def tabScan (Th : TabHdr) (L : String) (whi : Float) (r0 r1 : Option (Int × Int)) : Bool :=
  (axisCells Th.ax0.n r0).all fun i => (axisCells Th.ax1.n r1).all fun j => tabCellOK Th L whi i j

/-- The tab-leaf test from the enclosures (`TabHdr.ok` is checked once per table, elsewhere). -/
def tabLeafCore (Th : TabHdr) (L : String) (W S0 Y0 X0 S1 Y1 X1 : Interval64) (g0 g1 : Bool) :
    Bool :=
  tabScan Th L W.hi (axisU Th.ax0 S0 Y0 X0 g0) (axisU Th.ax1 S1 Y1 X1 g1)

end RealFP.Grid
