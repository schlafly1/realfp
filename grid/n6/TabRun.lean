import RealFPGridN6.Problem6
import RealFPGridN6Tests.Tapes

/-! Full table-cell check driver (DRAFT, wip-n6mvs; IO only, not part of any proof).
Reads TAB (table file) and JOBS (a realfp-grid-tabjobs file) from the environment, checks the table
header against hdr6 (and TabHdr.ok), and runs the real Lean-backed checkTabRows on every row, one
row at a time (the same call as the generated Rows modules make). On a failed row it re-checks
cell by cell and prints each failing cell. Output lines: ROW <i> PASS|FAIL ..., BLOCK ... -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6.PairTab

namespace RealFP.N6.TabRun

def hexN (s : String) : Nat := s.foldl (fun n c => n * 16 + hexDig c) 0

def ms (a b : Nat) : Float := (b - a).toFloat / 1e6

structure Loaded where
  Th : TabHdr
  L : String
  cells : Nat

def loadTab (path : String) : IO Loaded := do
  let s ← IO.FS.readFile path
  let ls := s.splitOn "\n"
  let mut num := 0; let mut den := 0; let mut zlo := 0; let mut cells := 0
  let mut axes : Array TabAxis := #[]
  let mut parts : Array String := #[]
  for l in ls do
    match l.splitOn " " with
    | ["period", a, b] => num := a.toNat!; den := b.toNat!
    | ["axis", n, lo, hi] => axes := axes.push { n := n.toNat!, hlo := hexN lo, hhi := hexN hi }
    | ["zlo", z] => zlo := hexN z
    | ["cells", c] => cells := c.toNat!
    | ["L", h] => parts := parts.push h
    | _ => pure ()
  if axes.size != 2 then throw (IO.userError "table: need two axes")
  return { Th := { num := num, den := den, ax0 := axes[0]!, ax1 := axes[1]!, zlo := zlo },
           L := String.join parts.toList, cells := cells }

def hdrEq (a b : TabHdr) : Bool :=
  a.num == b.num && a.den == b.den && a.zlo == b.zlo &&
  a.ax0.n == b.ax0.n && a.ax0.hlo == b.ax0.hlo && a.ax0.hhi == b.ax0.hhi &&
  a.ax1.n == b.ax1.n && a.ax1.hlo == b.ax1.hlo && a.ax1.hhi == b.ax1.hhi

def hex16 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (16 - s.length) ++ s

def run : IO Unit := do
  let some tab ← IO.getEnv "TAB" | throw (IO.userError "TAB not set")
  let some jobs ← IO.getEnv "JOBS" | throw (IO.userError "JOBS not set")
  let t0 ← IO.monoNanosNow
  let ld ← loadTab tab
  let Th := ld.Th
  IO.println s!"HEADER file==hdr6: {hdrEq Th RealFP.N6.P6.hdr6}  TabHdr.ok: {Th.ok}  cells {ld.cells}  L chars {ld.L.length} (expect {16 * Th.ax0.n * Th.ax1.n})"
  if !(hdrEq Th RealFP.N6.P6.hdr6 && Th.ok && ld.L.length == 16 * Th.ax0.n * Th.ax1.n) then
    IO.println "BLOCK HEADER FAIL"; IO.Process.exit 2
  let js ← IO.FS.readFile jobs
  let t1 ← IO.monoNanosNow
  let tapes := T
  let t2 ← IO.monoNanosNow
  IO.println s!"LOAD table+jobs {ms t0 t1} ms, tapes {ms t1 t2} ms"
  let mut nrows := 0; let mut nfail := 0; let mut ncells := 0; let mut nvac := 0; let mut failCells := 0
  for l in js.splitOn "\n" do
    match l.splitOn " " with
    | "r" :: i :: row =>
      let i := i.toNat!
      let a ← IO.monoNanosNow
      let ok := checkTabRows tapes Th ld.L i [" ".intercalate row]
      let b ← IO.monoNanosNow
      let vac := ((List.range Th.ax1.n).filter (fun j => !(fb Th.zlo < tabEntry Th ld.L i j))).length
      nrows := nrows + 1; nvac := nvac + vac; ncells := ncells + Th.ax1.n - vac
      if ok && row.length == Th.ax1.n then
        IO.println s!"ROW {i} PASS cells {Th.ax1.n - vac} vacuous {vac} {ms a b} ms"
      else
        nfail := nfail + 1
        IO.println s!"ROW {i} FAIL (jobs {row.length}, expected {Th.ax1.n})"
        for j in List.range Th.ax1.n do
          let hx := row.getD j ""
          let e := entryBits Th ld.L i j
          let good := if fb Th.zlo < tabEntry Th ld.L i j
            then checkGridVT tapes 3 0 hx none ((cellBox Th ld.L i j).map toIC) 1 else hx == "-"
          if !good then
            failCells := failCells + 1
            IO.println s!"FAILCELL row {i} col {j} L {hex16 e} = {tabEntry Th ld.L i j} zlo {hex16 Th.zlo} job '{hx}' box {(cellBox Th ld.L i j).map fun X => (hex16 X.lo, hex16 X.hi)}"
    | _ => pure ()
  let t3 ← IO.monoNanosNow
  IO.println s!"BLOCK rows {nrows} fail {nfail} failcells {failCells} cells_checked {ncells} vacuous {nvac} check_ms {ms t2 t3}"

end RealFP.N6.TabRun

#eval RealFP.N6.TabRun.run
