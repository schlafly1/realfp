import RealFPGridN6.ShardIO
import RealFPGridN6.RealPath
import RealFPGridN6Tests.PairAtoms

/-! DRAFT (wip-n6-shards): check a sharded N=6 stage with the generic driver
`RealFP.Grid.ShardIO.run` (docs/N6-shards.md). From RealFPMathlib/:

  RFG_SHARDS_ARGS="key=value ..." lake lean ../grid/n6/ShardCheck.lean

Keys: `stage` (`bulk`: the 2° collar problem, roots = pass-0 open leaves, MANIFESTS.txt + overrides;
`near`: the 2.5° collar problem on the root positions `rootkeys`, one chain manifest), `bulk` (math's bulk
dir), `table`, `out`, `jobs` (default 4), `shards` / `keys` (sample selection; omit for all),
`pass0check` (skip | full | sample:N), `manifests_sha`, `override` / `base` (comma lists of
`path:sha256`), `openmode` (stub | any), `allowopen` (root keys that may stay open, e.g.
`7035,7042,7043,8643,8651`), `rootkeys`. The table is `[tab_d2]` by value: math's file
(sha-checked) with the witness atoms `PairTab.qs`, i.e. `RealFP.N6.TabCertD2.tab_d2` (wip-n6-tabcert). -/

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
  let near := stage == "near"
  let g : Goals := if near then { collar := (Interval64.Spec.bitsToRat? (0x3feff833f9e64369 : UInt64)).getD 0 } else {}
  let P := n6Prob g
  let D := XData.build P [T]
  let cfg : Config := {
    bulk, out := get "out" "/var/tmp/n6shards/run", jobs := (get "jobs" "4").toNat?.getD 4,
    manifests := if near then none else some ("MANIFESTS.txt", a.lookup "manifests_sha"),
    bases := pairs (get "base" ""), overrides := pairs (get "override" ""),
    pass0 := if near then none else some ("pass0/cuts.chunk", "a54d2a10c995f940d3b08ffdeba7cc7812d1348e3e6372214507f0810bbd1855"),
    roots := some ("pass0/cuts.roots", "eb028f278ce691c43ca498147511fc7fb524a49928dab2939f6406e07090d5f5"),
    rootKeys := (a.lookup "rootkeys").map nats,
    pass0Check := get "pass0check" "skip",
    shards := (a.lookup "shards").map fun s => (s.splitOn ",").filter (· ≠ ""),
    keys := (a.lookup "keys").map nats,
    openMode := get "openmode" "stub",
    allowOpen := (a.lookup "allowopen").map nats }
  let e : Expect := { fnv := if near then "2189f55720b156f8" else "7f22e4c5bf7fbd96", rows := rowsComment }
  match ← (ShardIO.run D (box0Bits6.map fun (lo, hi) => (⟨lo, hi⟩ : KI)) e cfg).run with
  | .ok true => IO.println "STAGE ACCEPTED (selected roots)"
  | .ok false => IO.println "STAGE REJECTED"
  | .error err => IO.println s!"ERROR: {err}"
