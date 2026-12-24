import RealFPGridN6Tests.TabVectors
import RealFPGridN6Tests.Tab120.Rows0
import RealFPGridN6Tests.Tab120.Rows2
import RealFPGridN6Tests.Tab120.Rows60

/-! # Tests: pair tables (DRAFT, N=6 minimal build)

* `boxes_eq_python`, `idx_eq_python`: `cellI` and `idxRange` agree bit for bit with the Python
  reference (`sphere-packing/n6/realfp/gen_tab_tests.py`: exact directed products, `index_k`).
* `hdr1200_ok` / `hdr1200_tight`: the canonical N=6 header passes, and one ulp tighter fails.
* `Tab120.ok0`, `ok2`, `ok60` (in the row modules): `checkTabRows` on rows 0–3 and 60–61 of a
  120 × 120 test table (block minima of `rig_h01.npz`), jobs from `sphere-packing/n6/realfp/tab.py jobs`.
* `scan_*`: the tab-leaf scan on single cells, ranges, wrapped ranges and whole axes. -/

namespace RealFP.N6.TabTest
open RealFP.Grid Interval64 Interval64.KF RealFP.N6.TabVec

def hx (s : String) : Nat := s.foldl (fun n c => n * 16 + hexDig c) 0

def boxOK (s : String) : Bool :=
  match s.splitOn " " with
  | [n, i, j, hlo, hhi, l0, h0, l1, h1] =>
    let ax : TabAxis := { n := n.toNat!, hlo := hx hlo, hhi := hx hhi }
    (cellI ax i.toNat!).lo == hx l0 && (cellI ax i.toNat!).hi == hx h0 &&
      (cellI ax j.toNat!).lo == hx l1 && (cellI ax j.toNat!).hi == hx h1
  | _ => false

theorem boxes_eq_python : boxes.length = 68 ∧ boxes.all boxOK = true := by native_decide

def idxOK (s : String) : Bool :=
  match s.splitOn " " with
  | [n, hlo, hhi, ulo, uhi, "whole"] =>
    idxRange { n := n.toNat!, hlo := hx hlo, hhi := hx hhi } ⟨fb (hx ulo), fb (hx uhi)⟩ == none
  | [n, hlo, hhi, ulo, uhi, a, b] =>
    idxRange { n := n.toNat!, hlo := hx hlo, hhi := hx hhi } ⟨fb (hx ulo), fb (hx uhi)⟩ ==
      some (a.toInt!, b.toInt!)
  | _ => false

theorem idx_eq_python : idx.length = 360 ∧ idx.all idxOK = true := by native_decide

def ax1200 : TabAxis := { n := 1200, hlo := 0x3f5c987103b761f4, hhi := 0x3f5c987103b761f6 }
def Th1200 : TabHdr := { num := 2, den := 3, ax0 := ax1200, ax1 := ax1200, zlo := 0x3ff60277ac0364f1 }

theorem hdr1200_ok : Th1200.ok = true := by native_decide
theorem hdr1200_tight :
    ({ Th1200 with ax0 := { ax1200 with hlo := 0x3f5c987103b761f5 } } : TabHdr).ok = false ∧
    ({ Th1200 with ax1 := { ax1200 with hhi := 0x3f5c987103b761f5 } } : TabHdr).ok = false ∧
    ({ Th1200 with num := 4 } : TabHdr).ok = false := by native_decide

open RealFPGridN6Tests.Tab120

theorem hdr120_ok : Th.ok = true := by native_decide

/-- An interval strictly inside axis cells `i .. i + k` (unreduced `i` may be negative or ≥ n). -/
def inside (i : Int) (k : Nat) : Interval64 :=
  let h := fb Th.ax0.hlo
  ⟨(Float.ofInt i + 0.25) * h, (Float.ofInt (i + k) + 0.75) * h⟩

def Lmin (is js : List Nat) : Float :=
  is.foldl (fun m i => js.foldl (fun m j => if tabEntry Th tabL i j < m then tabEntry Th tabL i j else m) m)
    Float.inf

def pt0 : Interval64 := ⟨0, 0⟩
def one : Interval64 := ⟨1, 1⟩

/-- Plain axes: `u = S`. -/
def scanPlain (S0 S1 : Interval64) (whi : Float) : Bool :=
  tabLeafCore Th tabL ⟨0, whi⟩ S0 pt0 one S1 pt0 one false false

/-- Arg axes with `X = 1, Y = 0`: `argMod2 = atan 0 = 0`, so `u = S` again (through `argMod2`). -/
def scanArg (S0 S1 : Interval64) (whi : Float) : Bool :=
  tabLeafCore Th tabL ⟨0, whi⟩ S0 pt0 one S1 pt0 one true true

theorem scan_single :
    scanPlain (inside 5 0) (inside 7 0) (tabEntry Th tabL 5 7) = true ∧
    scanPlain (inside 5 0) (inside 7 0) (tabEntry Th tabL 5 7 + 1e-9) = false ∧
    scanArg (inside 5 0) (inside 7 0) (tabEntry Th tabL 5 7) = true := by native_decide

theorem scan_range :
    scanPlain (inside 10 2) (inside 20 3) (Lmin [10, 11, 12] [20, 21, 22, 23]) = true ∧
    scanPlain (inside 10 2) (inside 20 3) (Lmin [10, 11, 12] [20, 21, 22, 23] + 1e-9) = false := by
  native_decide

/-- Unreduced indices wrap: `u ∈ cells −1 .. 0` means cells 119 and 0; `+ 2π/3` is the same cell. -/
theorem scan_wrap :
    scanPlain (inside (-1) 1) (inside 121 0) (Lmin [119, 0] [1]) = true ∧
    scanPlain (inside (-1) 1) (inside 121 0) (Lmin [119, 0] [1] + 1e-9) = false := by native_decide

/-- The threshold a scan needs: `max(min L, zlo)` (DRAFT 2, E3). -/
def thr (m : Float) : Float := if m ≤ fb Th.zlo then fb Th.zlo else m

/-- Whole axes: a wide `S`, a box meeting the origin (`argMod2` "full"). -/
theorem scan_whole :
    scanPlain ⟨-100, 100⟩ (inside 3 0) (thr (Lmin (List.range 120) [3])) = true ∧
    scanPlain ⟨-100, 100⟩ (inside 3 0) (thr (Lmin (List.range 120) [3]) + 1e-9) = false ∧
    tabLeafCore Th tabL ⟨0, thr (Lmin [4] (List.range 120))⟩ (inside 4 0) pt0 one pt0 ⟨-1, 1⟩ ⟨-1, 1⟩
      false true = true ∧
    tabLeafCore Th tabL ⟨0, thr (Lmin [4] (List.range 120)) + 1e-9⟩ (inside 4 0) pt0 one pt0
      ⟨-1, 1⟩ ⟨-1, 1⟩ false true = false := by native_decide

/-- Vacuous cells (`L ≤ zlo`): they close exactly when `W.hi ≤ zlo` (the caps disjunct). -/
def vac : List (Nat × Nat) :=
  (List.range 120).flatMap fun i => ((List.range 120).filter fun j => !(fb Th.zlo < tabEntry Th tabL i j)).map (i, ·)

theorem vac_count : vac.length = 10 := by native_decide

theorem scan_vacuous :
    vac.all (fun (i, j) => scanPlain (inside i 0) (inside j 0) (fb Th.zlo) &&
      !scanPlain (inside i 0) (inside j 0) (fb Th.zlo + 1e-12)) = true := by native_decide

end RealFP.N6.TabTest
