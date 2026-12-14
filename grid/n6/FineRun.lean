import RealFPGridN6.RefineIO
import RealFPGridN6.RealPath
import RealFPGridN6.ShardIO
import RealFPGridN6Tests.Tapes

/-! Full fine-cell check driver (DRAFT, wip-n6-fine; IO only, not part of any proof).
Reads REFINE (the refine file), JOBS (a directory of `realfp-grid-finejobs 1` files `fine_<k0>.jobs`) and
TABLE from the environment; checks the refine body sha256 (42be4b53…), attaches it to the table (base sha,
zlo, sub·n), checks the fine header (`TabHdr.ok`), and runs the real Lean-backed `checkRefRecs` on every
record, one record at a time (the same call as the generated Recs modules make). Failing records are
re-checked cell by cell. Output: FILE / FAILREC / FAILCELL lines and a final TOTAL line. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.ShardIO

namespace RealFP.N6.FineRun

def run : IO Unit := do
  let rp := (← IO.getEnv "REFINE").getD "/workspace/n6proto/producer/data/fine/tab_fine_v2.refine"
  let tp := (← IO.getEnv "TABLE").getD "/workspace/n6proto/producer/data/tab_d2.table"
  let some jd ← IO.getEnv "JOBS" | throw (IO.userError "JOBS not set")
  let t0 ← nowMs
  let T0 ← RealFP.N6.RealPath.loadTable tp
  let T : XTab := { T0 with qs := RealFP.N6.PairTab.qs }
  let (rb, _, be) ← match ← (readBound rp none).run with
    | .ok x => pure x
    | .error e => throw (IO.userError e)
  let bsha := Sha256.hexPrefix rb be
  unless bsha == "42be4b53b893f8972d5a7f0525b7605d9541e3ed7f674f8b435fca7c4a11a491" do
    throw (IO.userError s!"refine body sha {bsha}")
  let (Rf, H) ← match RefineIO.parseRefine ((String.fromUTF8? (rb.extract 0 be)).getD "") bsha with
    | .ok x => pure x
    | .error e => throw (IO.userError e)
  let Tf ← match RefineIO.refineTab T Rf H with
    | .ok x => pure x
    | .error e => throw (IO.userError e)
  let Thf := fineHdr Tf.hdr Rf
  IO.println s!"REFINE body sha256 {bsha}; {Rf.n} records, sub {Rf.sub}; fine header ok: {Thf.ok}; T.hdr = hdr6: {Tf.hdr.ax0.n == 1200} ({(← nowMs) - t0} ms)"
  unless Thf.ok do throw (IO.userError "fine header not ok")
  let tapes := RealFP.N6.PairTab.T
  let files := ((← System.FilePath.readDir jd).map (·.path.toString)).filter (·.endsWith ".jobs")
  let key (f : String) : Nat := ((((f.splitOn "_").getLast!).splitOn ".").head!).toNat!
  let files := files.qsort (fun a b => key a < key b)
  let mut seen : Array Bool := Array.replicate Rf.n false
  let mut nrec := 0; let mut nfail := 0; let mut ncells := 0; let mut nvac := 0; let mut failCells := 0
  let t1 ← nowMs
  for f in files do
    let s ← IO.FS.readFile f
    let ls := s.splitOn "\n"
    unless ls.take 2 == ["realfp-grid-finejobs 1", "draft 1"] && ls.contains s!"refine {bsha}" do
      throw (IO.userError s!"{f}: header")
    let a ← nowMs
    let mut fr := 0; let mut ff := 0
    for l in ls do
      match l.splitOn " " with
      | "c" :: k :: js =>
        let k := k.toNat!
        unless k < Rf.n && !seen[k]! do throw (IO.userError s!"{f}: record {k} out of range or twice")
        seen := seen.set! k true
        let ok := checkRefRecs tapes Thf Rf k [" ".intercalate js]
        let vac := ((List.range (Rf.sub * Rf.sub)).filter fun t => !(fb Thf.zlo < fb (Rf.entry k (t / Rf.sub) (t % Rf.sub)))).length
        nrec := nrec + 1; fr := fr + 1; nvac := nvac + vac; ncells := ncells + Rf.sub * Rf.sub - vac
        if !ok then
          nfail := nfail + 1; ff := ff + 1
          IO.println s!"FAILREC {k} (jobs {js.length})"
          for t in List.range (Rf.sub * Rf.sub) do
            let hx := js.getD t ""
            let e := Rf.entry k (t / Rf.sub) (t % Rf.sub)
            let good := if fb Thf.zlo < fb e
              then checkGridVT tapes 3 0 hx none ((refBox Thf Rf k (t / Rf.sub) (t % Rf.sub)).map toIC) 1 else hx == "-"
            if !good then
              failCells := failCells + 1
              IO.println s!"FAILCELL rec {k} ({Rf.recI k},{Rf.recJ k}) t {t} e {hex16 e} job '{hx}'"
      | _ => pure ()
    IO.println s!"FILE {f} records {fr} fail {ff} {(← nowMs) - a} ms"
  let missing := (seen.toList.filter (!·)).length
  IO.println s!"TOTAL records {nrec} of {Rf.n} (missing {missing}) fail {nfail} failcells {failCells} cells_checked {ncells} vacuous {nvac} check_ms {(← nowMs) - t1}"

end RealFP.N6.FineRun

#eval RealFP.N6.FineRun.run
