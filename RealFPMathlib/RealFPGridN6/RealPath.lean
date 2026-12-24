import RealFPGridN6.Problem6
import RealFPGridX.Roots

/-! # DRAFT (wip-n6mvs): the real-path check (IO helpers; not part of any proof)

Loads math's `tab_d2.table` into `table6`, builds `XData` for `n6Prob` (optionally with the
**[D4]** auto flag) and runs the real Lean-backed `checkGridXT` (C walker, Lean `sin`/`cos`/`acos`
closures) on small samples of math's trees files and of the pass-0 chunk's job records, decoding
the chunk top here (`topTreeX`, `openRootsD`) and comparing the open roots and depths with math's
`cuts.open.f64` / `cuts.open.depth`. Run from RealFPMathlib/: `lake lean SP/n6/realfp/RealPath.lean`. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6.P6

namespace RealFP.N6.RealPath

def nowMs : IO Float := do return (← IO.monoNanosNow).toFloat / 1e6

/-- Little-endian 64-bit words. -/
def readU64 (path : String) : IO (Array UInt64) := do
  let b ← IO.FS.readBinFile path
  let n := b.size / 8
  let mut a := Array.mkEmpty n
  for k in [0:n] do
    let mut w : UInt64 := 0
    for t in [0:8] do
      w := w ||| ((b.get! (8 * k + t)).toUInt64 <<< (8 * t).toUInt64)
    a := a.push w
  return a

/-- Little-endian 32-bit words. -/
def readU32 (path : String) : IO (Array UInt32) := do
  let b ← IO.FS.readBinFile path
  let n := b.size / 4
  let mut a := Array.mkEmpty n
  for k in [0:n] do
    let mut w : UInt32 := 0
    for t in [0:4] do
      w := w ||| ((b.get! (4 * k + t)).toUInt32 <<< (8 * t).toUInt32)
    a := a.push w
  return a

def boxAt (ws : Array UInt64) (d k : Nat) : List Interval64 :=
  (List.range d).map fun i => ⟨Float.ofBits ws[2 * d * k + 2 * i]!, Float.ofBits ws[2 * d * k + 2 * i + 1]!⟩

/-- The table: header lines checked against `hdr6`, the `L` lines concatenated, the sha trailer. -/
def loadTable (path : String) : IO XTab := do
  let s ← IO.FS.readFile path
  let ls := s.splitOn "\n"
  for h in ["realfp-grid-table 1", "draft 1", "axes 2", "period 2 3",
            "axis 1200 3f5c987103b761f4 3f5c987103b761f6", "zlo 3ff60277ac037689", "cells 1440000"] do
    unless ls.contains h do throw (IO.userError s!"table header line missing: {h}")
  let L := String.join (ls.filterMap fun l => (l.dropPrefix? "L ").map (·.toString))
  let sha := (ls.findSome? fun l => (l.dropPrefix? "# sha256 ").map (·.toString)).getD ""
  return { table6 sha with L := L }

def field (ws : List String) (k : String) : Option String :=
  match ws.dropWhile (· ≠ k) with
  | _ :: v :: _ => some v
  | _ => none

def flipHex (h : String) (k : Nat) : String :=
  let cs := h.toList
  let c := cs.getD k '0'
  let d := (Nat.toDigits 16 (((String.singleton c).toNat?.getD (c.toNat - 'a'.toNat + 10)) ^^^ 1)).head!
  String.ofList (cs.set k d)

/-- Check the first `n` trees of each file; returns (accepted, total, nodes, ms). -/
def checkTrees {P : XProb} {Ts : List XTab} (D : XData P Ts) (roots : Array UInt64) (files : List String)
    (n : Nat) : IO (Nat × Nat × Nat × Float × Nat × Nat) := do
  let mut acc := 0; let mut tot := 0; let mut nodes := 0; let mut ms := 0.0
  let mut negRej := 0; let mut negTot := 0
  let mut specAgree := 0; let mut specTot := 0; let mut specMs := 0.0
  for f in files do
    let ls := ((← IO.FS.readFile f).splitOn "\n").filter (·.startsWith "open")
    for l in ls.take n do
      let ws := (l.splitOn " ").filter (· ≠ "")
      let some k := (field ws "root").bind String.toNat? | throw (IO.userError s!"bad line {l}")
      let some dep := (field ws "depth").bind String.toNat? | throw (IO.userError s!"bad line {l}")
      let some hex := field ws "hex" | throw (IO.userError s!"bad line {l}")
      let nd := ((field ws "nodes").bind String.toNat?).getD 0
      let box := boxAt roots P.d k
      let t0 ← nowMs
      let c := checkGridXT D dep hex box
      let t1 ← nowMs
      ms := ms + (t1 - t0); tot := tot + 1; nodes := nodes + nd
      if c then acc := acc + 1 else IO.println s!"  REJECTED {f} root {k}"
      if tot % 10 == 1 then
        let s0 ← nowMs
        let sp := checkGridX P Ts dep hex box
        let s1 ← nowMs
        specTot := specTot + 1; specMs := specMs + (s1 - s0)
        if sp == c then specAgree := specAgree + 1
      if tot % 10 == 1 && hex.length > 2 then
        negTot := negTot + 1
        if !checkGridXT D dep (flipHex hex (hex.length / 2)) box then negRej := negRej + 1
  IO.println s!"  specification checkGridX agrees with C on {specAgree}/{specTot} sampled trees ({specMs} ms)"
  return (acc, tot, nodes, ms, negRej, negTot)

/-- Chunk: box line, top hex, records. -/
def parseChunk (path : String) : IO (List Interval64 × String × Array CLeaf) := do
  let ls := (← IO.FS.readFile path).splitOn "\n"
  let some bl := ls.find? (·.startsWith "box ") | throw (IO.userError "no box line")
  let bw := ((bl.drop 4).toString.splitOn " ").filter (· ≠ "")
  let box := (List.range (bw.length / 2)).map fun i =>
    (⟨toFlC (hexVal (bw.getD (2 * i) "")), toFlC (hexVal (bw.getD (2 * i + 1) ""))⟩ : Interval64)
  let some tl := ls.find? (·.startsWith "top ") | throw (IO.userError "no top line")
  let mut recs : Array CLeaf := #[]
  for l in ls do
    if l.startsWith "job " then
      match (l.splitOn " ") with
      | [_, d, h] => recs := recs.push (.job (d.toNat?.getD 0) h)
      | _ => throw (IO.userError s!"bad record {l}")
    else if l.startsWith "open" then recs := recs.push .opn
  return (box, (tl.drop 4).toString, recs)
where
  hexVal (s : String) : Nat := s.foldl (fun a c => 16 * a + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def run (dir : String) (nTrees nRecs : Nat) (doAuto : Bool) : IO Unit := do
  let t0 ← nowMs
  let T ← loadTable (dir ++ "/data/tab_d2.table")
  let t1 ← nowMs
  IO.println s!"table: L {T.L.length} chars, sha {T.sha}, load {t1 - t0} ms"
  let roots ← readU64 (dir ++ "/data/sample200.f64")
  for auto in (if doAuto then [false, true] else [false]) do
    let P := n6Prob {} auto
    let ta ← nowMs
    let D := XData.build P [T]
    IO.println s!"auto {auto}: D.ok {D.ok}, tp {D.tp.isSome}, autoValid {P.autoValid}"
    let tb ← nowMs
    IO.println s!"  XData.build (tapes, table check incl. no-NaN): {tb - ta} ms"
    -- first call builds the C range-minimum cache for this L
    let w0 ← nowMs
    let cw := checkGridXT D 20 "7" (boxAt roots P.d 0)
    let w1 ← nowMs
    IO.println s!"  first call (one tab leaf; builds the C range-minimum cache): {w1 - w0} ms, verdict {cw}"
    let nm := if auto then "auto" else "cuts"
    let files := (List.range 4).map fun p => s!"{dir}/out/s200_d3_{nm}_{p}.trees"
    let (a, n, nodes, ms, nr, nt) ← checkTrees D roots files nTrees
    IO.println s!"  s200_d3_{nm}: accepted {a}/{n}, nodes {nodes}, {ms} ms, {ms * 1000 / nodes.toFloat} us/node; flips rejected {nr}/{nt}"
  -- pass-0 chunk
  let P := n6Prob {}
  let D := XData.build P [T]
  let c0 ← nowMs
  let (box0, top, recs) ← parseChunk (dir ++ "/out/top/cuts.chunk")
  let c1 ← nowMs
  IO.println s!"chunk: {recs.size} records, top {top.length} hex, parse {c1 - c0} ms"
  match topTreeX P [T] top recs.toList 0 (box0.map bitsOf) with
  | none => IO.println "topTreeX: none"
  | some t =>
    let c2 ← nowMs
    IO.println s!"topTreeX: ok, {c2 - c1} ms"
    match leavesD t 0 (box0.map bitsOf), openRootsD t 0 (box0.map bitsOf) with
    | some lv, some ors =>
      let c3 ← nowMs
      let od ← readU32 (dir ++ "/out/top/cuts.open.depth")
      let of ← readU64 (dir ++ "/out/top/cuts.open.f64")
      let mut same := ors.length == od.size
      let mut dmin := 1000; let mut dmax := 0
      for (k, (dep, b)) in (List.range ors.length).zip ors do
        dmin := min dmin dep; dmax := max dmax dep
        if od[k]?.map (·.toNat) != some dep then same := false
        for (i, X) in (List.range b.length).zip b do
          if of[2 * P.d * k + 2 * i]?.map (·.toNat) != some X.lo || of[2 * P.d * k + 2 * i + 1]?.map (·.toNat) != some X.hi then
            same := false
      IO.println s!"openRootsD: {ors.length} open roots, depths {dmin}-{dmax}, leaves+depths {c3 - c2} ms; == cuts.open.f64/.depth bit for bit: {same}"
      -- job records: depth field vs decoded depth, and the real checker on a sample
      let jobs := lv.filter fun p => !p.2.2.isOpen
      let mut dok := true
      for (dep, _, c) in jobs do
        match c with
        | .job l _ => if l != dep then dok := false
        | .opn => pure ()
      IO.println s!"job records: {jobs.length}; record depth == decoded depth for all: {dok}"
      let stride := max 1 (jobs.length / nRecs)
      let sample := (List.range nRecs).filterMap fun k => jobs[k * stride]?
      let mut acc := 0; let mut ms := 0.0; let mut nodes := 0
      for (_, b, c) in sample do
        match c with
        | .job l h =>
          let nd := nodeCount (decodeX P [T] l h (b.map toIC))
          let s0 ← nowMs
          let ok := checkGridXT D l h (b.map toIC)
          let s1 ← nowMs
          ms := ms + (s1 - s0); nodes := nodes + nd
          if ok then acc := acc + 1
        | .opn => pure ()
      IO.println s!"job sample (every {stride}th): accepted {acc}/{sample.length}, nodes {nodes}, {ms} ms, {ms * 1000 / nodes.toFloat} us/node"
    | _, _ => IO.println "leavesD/openRootsD: none"
where
  nodeCount : XCert → Nat
    | .split _ _ l r => 1 + nodeCount l + nodeCount r
    | _ => 1

end RealFP.N6.RealPath
