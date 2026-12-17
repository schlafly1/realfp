import RealFPGridX.ShardIO
import RealFPGridN6.RealPath
import RealFPGridX.RefineIO
import RealFPGridN6Tests.PairAtoms

/-! DRAFT (wip-n6-shards, wip-n6-fine): check a sharded N=6 stage with the generic driver
`RealFP.Grid.ShardIO.run` (docs/grid-shards.md, docs/grid-refinement.md). From RealFPMathlib/:

  RFG_SHARDS_ARGS="key=value ..." lake lean ../grid/n6/ShardCheck.lean

Keys: `stage` (`bulk`: the 2° collar problem, roots = pass-0 open leaves, MANIFESTS.txt + overrides;
`near`: the 2.5° collar problem on the root positions `rootkeys`, one chain manifest; `fine` (wip-n6-fine):
the 2.5° collar problem with the table refinement `refine` attached, so fine leaves are checked; chunks may
name either the refined problem's FNV (9fce1e5e73aa4a6b) or the unrefined one's (2189f55720b156f8), both
computed here from `problemTextX`), `bulk` (math's bulk dir), `table`, `out`, `jobs` (default 4),
`shards` / `keys` (sample selection; omit for all), `pass0check` (skip | full | sample:N), `manifests_sha`,
`override` / `base` (comma lists of `path:sha256`), `overridedir` (comma list of `path:dir`: the
directory an override's file names are relative to), `openmode` (stub | any), `allowopen` (root keys that
may stay open; `none` = no root), `rootkeys`, and (wip-n6-fine) `nomanifests=1`, `nopass0=1`, `roots=path:sha`
(relative to `bulk`), `keymap` (manifest keys of the root list's roots, in order), `expectopens=path:sha` (the
stage's opens must equal this root list), `problem=path:sha` (`problemTextX` must equal this file, relative to
`bulk`), `refine` (the refine file) and `refine_sha` (its whole-file sha256). The table is
`[tab_d2]` by value: math's file (sha-checked) with the witness atoms `PairTab.qs`, i.e.
`RealFP.N6.TabCertD2.tab_d2` (wip-n6-tabcert); for `stage=fine` with the refinement attached. -/

open RealFP.Grid RealFP.Grid.ShardIO RealFP.N6.P6 Interval64 Interval64.KF

def argMap : IO (List (String × String)) := do
  let s := (← IO.getEnv "RFG_SHARDS_ARGS").getD ""
  return ((s.splitOn " ").filter (· ≠ "")).filterMap fun w =>
    match w.splitOn "=" with
    | k :: v :: rest => some (k, "=".intercalate (v :: rest))
    | _ => none

def pairs (s : String) : List (String × String) :=
  ((s.splitOn ",").filter (· ≠ "")).map fun w =>
    match w.splitOn ":" with
    | [p, h] => (p, h)
    | _ => (w, "")

def pair? (s : Option String) : Option (String × String) := s.bind fun s => (pairs s).head?

def nats (s : String) : List Nat := ((s.splitOn ",").filter (· ≠ "")).filterMap String.toNat?

#eval show IO Unit from do
  let a ← argMap
  let get (k d : String) := (a.lookup k).getD d
  let bulk := get "bulk" "/workspace/n6proto/producer/bulk"
  let tablePath := get "table" "/workspace/n6proto/producer/data/tab_d2.table"
  let tableSha := "9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa"
  match ← (readBound tablePath none).run with
  | .error e => throw (IO.userError e)
  | .ok (tb, _, be) =>
    let h := RealFP.Grid.Sha256.hexPrefix tb be
    unless h == tableSha do throw (IO.userError s!"table digest {h} ≠ {tableSha}")
    IO.println s!"table {tablePath}: body sha256 {h} (= expected)"
  let T0 ← RealFP.N6.RealPath.loadTable tablePath
  let T : XTab := { T0 with qs := RealFP.N6.PairTab.qs }   -- = TabCertD2.tab_d2 by value
  let stage := get "stage" "bulk"
  let fine := stage == "fine"
  let near := stage == "near" || fine
  let g : Goals := if near then { collar := (Interval64.Spec.bitsToRat? (0x3feff833f9e64369 : UInt64)).getD 0 } else {}
  let P := n6Prob g
  let box0 : List KI := box0Bits6.map fun (lo, hi) => (⟨lo, hi⟩ : KI)
  -- wip-n6-fine: the refinement
  let mut Ts := [T]
  let mut alt : List String := []
  if fine then
    let rp := get "refine" "/workspace/n6proto/producer/data/fine/tab_fine_v2.refine"
    let rs := get "refine_sha" "0922e0aced5fdf56653326cecad86bd111122b1583b4584feb45a0ff4ff4ac7a"
    let t0 ← RealFP.N6.RealPath.nowMs
    match ← (readBound rp (some rs)).run with
    | .error e => throw (IO.userError e)
    | .ok (rb, _, be) =>
      let bsha := RealFP.Grid.Sha256.hexPrefix rb be
      let body := (String.fromUTF8? (rb.extract 0 be)).getD ""
      match RefineIO.parseRefine body bsha with
      | .error e => throw (IO.userError e)
      | .ok (Rf, H) =>
        match RefineIO.refineTab T Rf H with
        | .error e => throw (IO.userError e)
        | .ok Tf =>
          let back := RefineIO.refineText Tf.hdr Rf
          let rt := back == body
          IO.println s!"refine {rp}: file sha256 = expected; body sha256 {bsha}; sub {Rf.sub}, fine axes {Rf.ax0.n}×{Rf.ax1.n}, {Rf.n} refined cells; base = table sha, zlo = table zlo; okC {Rf.okC T.hdr}; emitted body = file body: {rt} ({(← RealFP.N6.RealPath.nowMs) - t0} ms)"
          unless rt && Rf.okC T.hdr do throw (IO.userError "refine: round trip or okC failed")
          Ts := [Tf]
    let some ptxt0 := problemTextX P [T] (box0.map toIC) | throw (IO.userError "problemTextX none")
    alt := [hex16 (fnv64 ptxt0).toNat]
    IO.println s!"unrefined problem: fnv {alt}"
    unless alt == ["2189f55720b156f8"] do throw (IO.userError "unrefined problem fnv ≠ 2189f55720b156f8")
  let D := XData.build P Ts
  let cfg : Config := {
    bulk, out := get "out" "/var/tmp/n6shards/run", jobs := (get "jobs" "4").toNat?.getD 4,
    manifests := if near || a.lookup "nomanifests" == some "1" then none else some ("MANIFESTS.txt", a.lookup "manifests_sha"),
    bases := pairs (get "base" ""), overrides := pairs (get "override" ""),
    overrideDirs := pairs (get "overridedir" ""),
    pass0 := if near || a.lookup "nopass0" == some "1" then none
      else some ("pass0/cuts.chunk", "a54d2a10c995f940d3b08ffdeba7cc7812d1348e3e6372214507f0810bbd1855"),
    roots := some ((pair? (a.lookup "roots")).getD
      ("pass0/cuts.roots", "eb028f278ce691c43ca498147511fc7fb524a49928dab2939f6406e07090d5f5")),
    rootKeys := (a.lookup "rootkeys").map nats,
    keyMap := (a.lookup "keymap").map nats,
    expectOpens := pair? (a.lookup "expectopens"),
    problemFile := pair? (a.lookup "problem"),
    pass0Check := get "pass0check" "skip",
    shards := (a.lookup "shards").map fun s => (s.splitOn ",").filter (· ≠ ""),
    keys := (a.lookup "keys").map nats,
    openMode := get "openmode" "stub",
    allowOpen := (a.lookup "allowopen").map fun s => if s == "none" then [] else nats s }
  let e : Expect := { fnv := if fine then "9fce1e5e73aa4a6b" else if near then "2189f55720b156f8" else "7f22e4c5bf7fbd96",
                      rows := rowsComment, alt }
  match ← (ShardIO.run D box0 e cfg).run with
  | .ok true => IO.println "STAGE ACCEPTED (selected roots)"
  | .ok false => IO.println "STAGE REJECTED"
  | .error err => IO.println s!"ERROR: {err}"
