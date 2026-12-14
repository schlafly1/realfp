import RealFPGridX.ShardIO
import RealFPGridX.W
import RealFPGridN6.RealPath
import RealFPGridN6Tests.PairAtoms

/-! wip-wleaf: spot check of the extended checker on real N=6 chunks. For the first `n` pass-1 chunks of
each shard in `shards` (bulk stage, root depths and boxes from `pass0/cuts.roots`), every job leaf is checked
by the format-5 C checker `checkGridXT` and by the extended C checker `checkGridWT` on `WProb.ofX P`; the
first `spec` job leaves also by both specifications (`checkGridX`, `checkGridW`); every job leaf with one hex digit changed is checked by both C checkers too. From RealFPMathlib/:

  RFG_WSPOT_ARGS="shards=s000,s028 n=5 spec=3" lake lean ../grid/n6/WSpotCheck.lean -/

open RealFP.Grid RealFP.Grid.ShardIO RealFP.N6.P6 Interval64 Interval64.KF

#eval show IO Unit from do
  let s := (← IO.getEnv "RFG_WSPOT_ARGS").getD ""
  let a : List (String × String) := ((s.splitOn " ").filter (· ≠ "")).filterMap fun w =>
    match w.splitOn "=" with
    | [k, v] => some (k, v)
    | _ => none
  let get (k d : String) := (a.lookup k).getD d
  let bulk := get "bulk" "/workspace/n6proto/producer/bulk"
  let shards := ((get "shards" "s000").splitOn ",").filter (· ≠ "")
  let n := (get "n" "5").toNat?.getD 5
  let nspec := (get "spec" "3").toNat?.getD 3
  let T0 ← RealFP.N6.RealPath.loadTable (get "table" "/workspace/n6proto/producer/data/tab_d2.table")
  let T : XTab := { T0 with qs := RealFP.N6.PairTab.qs }
  let P := n6Prob {}
  let Ts := [T]
  let D := XData.build P Ts
  let PW := WProb.ofX P
  let DW := WData.build PW Ts
  IO.println s!"problemTextW (ofX P) = problemTextX P: {problemTextW PW Ts ((box0Bits6.map fun (lo, hi) => (⟨lo, hi⟩ : KI)).map toIC) == problemTextX P Ts ((box0Bits6.map fun (lo, hi) => (⟨lo, hi⟩ : KI)).map toIC)}; wData isSome: {(wData PW Ts).isSome}"
  let (rb, _, _) ← match ← (readBound s!"{bulk}/pass0/cuts.roots" none).run with
    | .ok v => pure v
    | .error e => throw (IO.userError e)
  let some (_, _, rr) := parseRootsD ((String.fromUTF8? rb).getD "") | throw (IO.userError "roots parse")
  let rA := rr.toArray
  let mut leaves := 0; let mut agree := 0; let mut acc := 0; let mut specN := 0; let mut specAgree := 0
  let mut mutN := 0; let mut mutAgree := 0; let mut mutAcc := 0
  let mut tx := 0.0; let mut tw := 0.0
  for sh in shards do
    let dir := s!"{bulk}/shards/{sh}"
    let txt ← IO.FS.readFile s!"{dir}/manifest.txt"
    let ms ← match parseManifestTxt dir sh txt with
      | .ok v => pure v
      | .error e => throw (IO.userError e)
    for me in (ms.filter (·.pass == 1)).toList.take n do
      let some r := rA[me.k]? | throw (IO.userError s!"root {me.k}")
      let (b, _, be) ← match ← (readBound s!"{dir}/{me.file}" (some me.sha)).run with
        | .ok v => pure v
        | .error e => throw (IO.userError e)
      let c ← match parseChunk b be with
        | .ok v => pure v
        | .error e => throw (IO.userError e)
      let some t := topTreeX P Ts c.top c.recs.toList r.1 r.2 | throw (IO.userError "topTreeX")
      let some lv := leavesD t r.1 r.2 | throw (IO.userError "leavesD")
      for (_, bx, lf) in lv do
        match lf with
        | .job l0 hex =>
          let env := bx.map toIC
          let t0 ← RealFP.N6.RealPath.nowMs
          let x := checkGridXT D l0 hex env
          let t1 ← RealFP.N6.RealPath.nowMs
          let w := checkGridWT DW l0 hex env
          let t2 ← RealFP.N6.RealPath.nowMs
          tx := tx + (t1 - t0); tw := tw + (t2 - t1)
          leaves := leaves + 1
          if x == w then agree := agree + 1
          if w then acc := acc + 1
          -- one mutated hex digit per leaf (negative cases: verdicts must still agree)
          let pos := (leaves * 7919) % (max 1 hex.length)
          let cs := hex.toList
          let ch := cs.getD pos '0'
          let ch' := if ch == '0' then '8' else if ch == 'f' then '7' else '0'
          let hm := String.ofList (cs.set pos ch')
          let xm := checkGridXT D l0 hm env
          let wm := checkGridWT DW l0 hm env
          mutN := mutN + 1
          if xm == wm then mutAgree := mutAgree + 1
          if xm then mutAcc := mutAcc + 1
          if specN < nspec then
            specN := specN + 1
            if checkGridX P Ts l0 hex env == x && checkGridW PW Ts l0 hex env == x then specAgree := specAgree + 1
        | _ => pure ()
    IO.println s!"{sh}: through {leaves} job leaves"
  IO.println s!"job leaves {leaves}; C verdicts equal (X vs W) {agree}; accepted {acc}; specs equal on {specAgree}/{specN}; C time X {tx} ms, W {tw} ms; mutated leaves {mutN}: verdicts equal {mutAgree}, accepted {mutAcc}"
