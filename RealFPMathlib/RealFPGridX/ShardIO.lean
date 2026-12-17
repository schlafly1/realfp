import Lean.Data.Json
import RealFPGridX.Shards
import RealFPGridX.Sha256
import Std.Data.HashMap

/-! # Sharded-campaign driver (IO, not part of any proof; docs/grid-shards.md)

Checks one sharded stage (docs/grid-shards.md) for any format-5 problem `P`, tables `Ts`
(`D : XData P Ts`) and box0:

1. **Bindings.** The problem text `problemTextX P Ts box0` has the expected FNV; the pass-0 chunk, the
   root list, `MANIFESTS.txt`, every shard `manifest.json` and `manifest.txt`, every override manifest
   and every chunk read have the expected sha256 (whole file; a `# sha256` trailer must also equal the
   digest of the bytes before it); every manifest and chunk header names the expected problem FNV and
   rows line; each chunk's `root`/`index`/`box` lines name its root, bit for bit.
2. **Roots (mode A).** The stage's roots are the open leaves of the pass-0 chunk's tree on box0
   (`rootOpens (0, box0) t0`, i.e. `stageOpens [(0, box0)] [t0]`); the root list file must equal them.
   Optionally (`pass0 := full`) pass 0's closed leaves are checked too (`rootOK`).
3. **Resolution.** `resolveKeys` (the Lean function of the spec) on the manifests' root keys: exactly
   one base entry per root, overrides win.
4. **Chunks.** For every selected root, its resolved chunk is decoded (`topTreeX` at the root's depth
   and box) and `rootOK D root tree` is evaluated: that is the C checker `checkGridXT` on every job
   (`= checkGridX` by `rfl`). Roots run in parallel on dedicated threads (the C checker is
   thread-safe). `stageOK D roots trees` is the conjunction of these (`stageOK_iff`), so when every root
   is selected and accepted, `shard_sound` applies. A chunk's manifest status must agree with it:
   `closed` iff it has no `open` record.
5. **Output.** The stage's open leaves (`stageOpens`, root order) as a `draft 2` root list
   (`opens.roots`) for the next stage, `opens.tsv` (provenance), `results.tsv` (per root) and
   `summary.txt`. With a shard selection (sample), files are marked PARTIAL. -/

open Interval64 Interval64.KF Lean

namespace RealFP.Grid.ShardIO

def nowMs : IO Float := do return (← IO.monoNanosNow).toFloat / 1e6

/-- Line spans `(start, stop)` of `b[0:n]` (`stop` excludes the newline). -/
def lineSpans (b : ByteArray) (n : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut s := 0
  for i in [0:n] do
    if b.get! i == 10 then
      out := out.push (s, i); s := i + 1
  if s < n then out := out.push (s, n)
  return out

def strOf (b : ByteArray) (sp : Nat × Nat) : String :=
  (String.fromUTF8? (b.extract sp.1 sp.2)).getD ""

/-- A sha-bound file: whole-file digest; the `# sha256 <hex>` trailer (if any) checked against the
digest of the bytes before it. Returns (bytes, whole digest, end of body). -/
def readBound (path : String) (expect : Option String) : ExceptT String IO (ByteArray × String × Nat) := do
  let b ← (IO.FS.readBinFile path : IO ByteArray)
  let h := Sha256.hex b
  if let some e := expect then
    unless h == e do throw s!"{path}: sha256 {h} ≠ expected {e}"
  -- trailer: the last line starting with "# sha256 "
  let sps := lineSpans b b.size
  let mut bodyEnd := b.size
  if let some sp := sps.back? then
    let l := strOf b sp
    if let some d := l.dropPrefix? "# sha256 " then
      let hb := Sha256.hexPrefix b sp.1
      unless hb == d.toString.trimAscii.toString do throw s!"{path}: trailer sha256 {d} ≠ body digest {hb}"
      bodyEnd := sp.1
  return (b, h, bodyEnd)

/-! ### Manifests -/

structure MEntry where
  pass : Nat := 1
  ref : String := ""
  k : Nat
  file : String
  sha : String
  status : String
  nodes : Nat
  bits : Nat
  dir : String
  shard : String
  deriving Inhabited

/-- `manifest.txt`: `<k> <file> <sha256> <status> <nodes> <bits>` (pass 1, ref `#k`), or with chain
references `<pass> <index> <ref> <file> <sha256> <status> <nodes> <bits>` (ref `#k` at pass 1; `@p:i/q` =
open leaf `q` of pass-`p` chunk `i`). -/
def parseManifestTxt (dir shard : String) (s : String) : Except String (Array MEntry) := do
  let mut out := #[]
  for l in s.splitOn "\n" do
    if l.isEmpty || l.startsWith "#" then continue
    match (l.splitOn " ").filter (· ≠ "") with
    | [k, f, h, st, n, bt] =>
      let some k := k.toNat? | throw s!"bad key: {l}"
      out := out.push { k, ref := s!"#{k}", file := f, sha := h, status := st, nodes := n.toNat?.getD 0,
                        bits := bt.toNat?.getD 0, dir, shard }
    | [k, f, h, st, dep] =>   -- refinement stage: `<k> <file> <sha256> <status> <depth>` (stage1_open)
      let some k := k.toNat? | throw s!"bad key: {l}"
      unless dep.toNat?.isSome do throw s!"bad depth: {l}"
      out := out.push { k, ref := s!"#{k}", file := f, sha := h, status := st, nodes := 0, bits := 0, dir, shard }
    | [p, k, r, f, h, st, n, bt] =>
      let some k := k.toNat? | throw s!"bad index: {l}"
      let some p := p.toNat? | throw s!"bad pass: {l}"
      out := out.push { pass := p, k, ref := r, file := f, sha := h, status := st, nodes := n.toNat?.getD 0,
                        bits := bt.toNat?.getD 0, dir, shard }
    | _ => throw s!"bad manifest line: {l}"
  return out

def jstr (j : Json) (k : String) : Except String String := (j.getObjValAs? String k)
def parentDir (p : String) : String :=
  match (p.splitOn "/").dropLast with
  | [] => "."
  | xs => "/".intercalate xs

/-! ### Chunks -/

structure Chunk where
  hdr : List String
  root : String
  box : List KI
  top : String
  recs : Array CLeaf
  depths : Array Nat
  endJ : Nat
  endO : Nat

def parseBox (s : String) : Option (List KI) := do
  let ws := (s.splitOn " ").filter (· ≠ "")
  guard (ws.length % 2 == 0)
  let ns ← ws.mapM hex16?
  return (List.range (ns.length / 2)).map fun i => ⟨ns.getD (2 * i) 0, ns.getD (2 * i + 1) 0⟩

def parseChunk (b : ByteArray) (bodyEnd : Nat) : Except String Chunk := do
  let sps := lineSpans b bodyEnd
  let mut hdr := #[]
  let mut root := ""; let mut box? : Option (List KI) := none; let mut top? : Option String := none
  let mut recs : Array CLeaf := #[]; let mut deps : Array Nat := #[]; let mut en : Option (Nat × Nat) := none
  for sp in sps do
    let l := strOf b sp
    if l.startsWith "# " then hdr := hdr.push l
    else if l.startsWith "root " then root := (l.drop 5).toString
    else if l.startsWith "box " then box? := parseBox (l.drop 4).toString
    else if l.startsWith "top " then top? := some (l.drop 4).toString
    else if l.startsWith "job " then
      match l.splitOn " " with
      | [_, d, h] =>
        let some d := d.toNat? | throw "bad job depth"
        recs := recs.push (.job d h); deps := deps.push d
      | _ => throw "bad job record"
    else if l.startsWith "open " then
      let some d := (l.drop 5).toString.toNat? | throw "bad open record"
      recs := recs.push .opn; deps := deps.push d
    else if l.startsWith "end " then
      match l.splitOn " " with
      | [_, a, c] => en := some (a.toNat?.getD 0, c.toNat?.getD 0)
      | _ => throw "bad end line"
    else if l.isEmpty then pure ()
    else throw s!"unknown chunk line: {l.take 40}"
  let some box := box? | throw "no box line"
  let some top := top? | throw "no top line"
  let some (j, o) := en | throw "no end line"
  return { hdr := hdr.toList, root, box, top, recs, depths := deps, endJ := j, endO := o }

structure Expect where
  fnv : String
  rows : String
  /-- refinement stage: further accepted problem FNVs (chunk headers, manifest.json), e.g. the same problem
  without the table refinement (checked by the caller to be `problemTextX` of that problem) -/
  alt : List String := []
  deriving Inhabited

def Expect.fnvOK (e : Expect) (f : String) : Bool := (e.fnv :: e.alt).contains f

def chunkHeader (e : Expect) (pass k : Nat) : List String :=
  ["# realfp-grid chunk v5", "# draft 2", s!"# problem fnv {e.fnv}", s!"# campaign pass {pass} index {k}", e.rows]

/-- One chunk on its box `r = (depth, box)`: header (`pass`, `idx`), `root` line `ref`, box bit for bit,
record depths = decoded depths, end counts. Returns (every closed leaf passes `leafOKX D`, the open
leaves (depth, box) in preorder, the chunk is a single `open` record). -/
def checkChunk [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (e : Expect) (pass idx : Nat)
    (ref : String) (r : Nat × List KI) (b : ByteArray) (bodyEnd : Nat) :
    Except String (Bool × List (Nat × List KI) × Bool) := do
  let c ← parseChunk b bodyEnd
  unless (e.fnv :: e.alt).any (fun f => c.hdr.take 5 == chunkHeader { e with fnv := f } pass idx) do
    throw s!"chunk header {c.hdr.take 5}"
  unless c.root == ref do throw s!"root line {c.root} ≠ {ref}"
  unless c.box == r.2 do throw "box line ≠ the chain's box"
  let nj := (c.recs.filter fun x => !x.isOpen).size
  unless c.endJ == nj && c.endO == c.recs.size - nj do throw "end counts"
  let some t := topTreeX P Ts c.top c.recs.toList r.1 r.2 | throw "topTreeX: bad top (bad cut or record count)"
  let some lv := leavesD t r.1 r.2 | throw "leavesD: bad split"
  unless lv.map (·.1) == c.depths.toList do throw "record depth ≠ decoded depth"
  let ok := lv.all fun p => p.2.2.isOpen || leafOKX D (p.2.1, p.2.2)
  let opens := lv.filterMap fun p => if p.2.2.isOpen then some (p.1, p.2.1) else none
  let stub := match t with | .leaf .opn => true | _ => false
  return (ok, opens, stub)

/-! ### The stage driver -/

structure Config where
  bulk : String                                  -- base directory for relative paths
  manifests : Option (String × Option String) := none   -- MANIFESTS.txt (list of shard manifest.json + sha256)
  bases : List (String × String) := []           -- further base manifest.txt files (path, sha256)
  overrides : List (String × String) := []       -- override manifest.txt files (path, sha256)
  overrideDirs : List (String × String) := []    -- refinement stage: (override path, directory its file names are relative to)
  keyMap : Option (List Nat) := none             -- refinement stage: root i of the root list has manifest key keyMap[i]
  expectOpens : Option (String × String) := none -- refinement stage: the stage's opens must equal this root list (depths, boxes)
  problemFile : Option (String × String) := none -- refinement stage: problemTextX must equal this file, byte for byte
  pass0 : Option (String × String) := none       -- mode A: roots = open leaves of this chunk on box0
  roots : Option (String × String) := none       -- root list (draft 2): cross-check, or the roots if no pass0
  rootKeys : Option (List Nat) := none           -- the stage's roots are these positions of the root list
  pass0Check : String := "skip"                  -- skip | full | sample:N
  shards : Option (List String) := none          -- sample: only roots of these shards
  keys : Option (List Nat) := none               -- sample: only these root keys
  openMode : String := "stub"                    -- stub: a root may be left open only by a single-open pass-1 chunk; any
  allowOpen : Option (List Nat) := none          -- if given: only these root keys may be left open
  jobs : Nat := 8
  out : String
  deriving Inhabited

structure RootRes where
  k : Nat
  ok : Bool
  opens : List (Nat × List KI)
  err : String
  nodes : Nat
  bytes : Nat
  chunks : Nat
  passes : Nat
  ms : Float
  deriving Inhabited

/-- Status vs chunk: `closed`: no open leaf; `open`: a single open record; `closed-above`: has open
leaves (continued by the next pass); any other status (`near`, `cap`): has open leaves. -/
def statusOK (st : String) (nOpen : Nat) (stub : Bool) : Bool :=
  if st == "closed" then nOpen == 0 else if st == "open" then stub else nOpen > 0

/-- One root's chain (`rootChainOK` / `rootChainOpens`, evaluated pass by pass, chunk by chunk):
pass 1 = `m`, pass `p+1` = the entries `@p:i/q` of `deeper` for every open leaf `q` of every pass-`p`
chunk `i`, in preorder (all of them or none: then the chain stops and the open leaves are left). -/
def checkRootChain [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (e : Expect) (openMode : String)
    (deeper : Std.HashMap String MEntry) (k : Nat) (r : Nat × List KI) (m : MEntry) : IO RootRes := do
  let t0 ← nowMs
  let mut cur : List (MEntry × (Nat × List KI)) := [(m, r)]
  let mut pass := 1
  let mut nodes := 0; let mut bytes := 0; let mut chunks := 0
  let mut last : List (Nat × List KI) := []
  let mut stub1 := false
  repeat
    let mut next : List (MEntry × (Nat × List KI)) := []
    let mut opensP : List (Nat × List KI) := []
    for (me, box) in cur do
      unless me.pass == pass do
        return { k, ok := false, opens := [], err := s!"entry {me.ref}: pass {me.pass} ≠ {pass}", nodes, bytes, chunks, passes := pass, ms := (← nowMs) - t0 }
      match ← (readBound s!"{me.dir}/{me.file}" (some me.sha)).run with
      | .error err => return { k, ok := false, opens := [], err, nodes, bytes, chunks, passes := pass, ms := (← nowMs) - t0 }
      | .ok (b, _, be) =>
        nodes := nodes + me.nodes; bytes := bytes + b.size; chunks := chunks + 1
        match checkChunk D e pass me.k me.ref box b be with
        | .error err => return { k, ok := false, opens := [], err := s!"{me.ref}: {err}", nodes, bytes, chunks, passes := pass, ms := (← nowMs) - t0 }
        | .ok (ok, ops, stub) =>
          if !ok then
            return { k, ok := false, opens := [], err := s!"{me.ref}: a closed leaf fails leafOKX", nodes, bytes, chunks, passes := pass, ms := (← nowMs) - t0 }
          if !statusOK me.status ops.length stub then
            return { k, ok := false, opens := [], err := s!"{me.ref}: status {me.status} vs {ops.length} open leaves", nodes, bytes, chunks, passes := pass, ms := (← nowMs) - t0 }
          if pass == 1 then stub1 := stub
          opensP := opensP ++ ops
          for (o, q) in ops.zipIdx do
            match deeper.get? s!"@{pass}:{me.k}/{q}" with
            | some me' => next := next ++ [(me', o)]
            | none => pure ()
    last := opensP
    if next.isEmpty then break
    if next.length != opensP.length then
      return { k, ok := false, opens := [], err := s!"pass {pass + 1}: {next.length} chunks for {opensP.length} open leaves", nodes, bytes, chunks, passes := pass, ms := (← nowMs) - t0 }
    cur := next; pass := pass + 1
  let modeOK := openMode != "stub" || last.isEmpty || (pass == 1 && stub1)
  let err := if modeOK then "" else s!"{last.length} open leaves other than a single-open pass-1 chunk (stub mode)"
  return { k, ok := modeOK, opens := last, err, nodes, bytes, chunks, passes := pass, ms := (← nowMs) - t0 }

/-- Longest-processing-time bins by `weight`. -/
def lptBins {α : Type} (w : α → Nat) (xs : Array α) (j : Nat) : Array (Array α) := Id.run do
  let sorted := xs.qsort (fun a b => w a > w b)
  let mut bins : Array (Array α) := Array.replicate j #[]
  let mut load : Array Nat := Array.replicate j 0
  for x in sorted do
    let mut bi := 0
    for i in [0:j] do
      if load[i]! < load[bi]! then bi := i
    bins := bins.modify bi (·.push x); load := load.modify bi (· + w x)
  return bins

def parallel {α β : Type} [Inhabited β] (j : Nat) (w : α → Nat) (xs : Array α) (f : α → IO β) : IO (Array β) := do
  let bins := lptBins w xs (max 1 j)
  let tasks ← bins.mapM fun bin => IO.asTask (prio := .dedicated) (bin.mapM f)
  let mut out := #[]
  for t in tasks do
    match ← IO.wait t with
    | .ok r => out := out ++ r
    | .error e => throw e
  return out

def withTrailer (s : String) : String := s ++ s!"# sha256 {Sha256.hex s.toUTF8}\n"

def fail {α : Type} (msg : String) : ExceptT String IO α := throw msg

def readManifest (e : Expect) (path sha shard : String) (fileDir : Option String := none) :
    ExceptT String IO (Array MEntry) := do
  let (ob, _, _) ← readBound path (some sha)
  let dir := parentDir path
  let es ← ExceptT.mk (pure (parseManifestTxt (fileDir.getD dir) shard ((String.fromUTF8? ob).getD "")))
  if ← System.FilePath.pathExists s!"{dir}/manifest.json" then
    let jb ← (IO.FS.readFile s!"{dir}/manifest.json" : IO String)
    let some j := (Json.parse jb).toOption | fail s!"{dir}/manifest.json: json"
    unless e.fnvOK ((jstr j "problem_fnv").toOption.getD "?") do fail s!"{dir}/manifest.json: problem_fnv"
    if let some rs := (jstr j "rows_sha256").toOption then
      unless e.rows.endsWith rs do fail s!"{dir}/manifest.json: rows_sha256"
  return es

/-- Check one sharded stage; `true` iff every selected root is accepted. -/
def run [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (box0 : List KI) (e : Expect)
    (cfg : Config) : ExceptT String IO Bool := do
  let log (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
  let T0 ← nowMs
  IO.FS.createDirAll cfg.out
  -- 1. problem binding
  let some ptxt := problemTextX P Ts (box0.map toIC) | fail "problemTextX: none"
  let pf := hex16 (fnv64 ptxt).toNat
  unless pf == e.fnv do fail s!"problem fnv {pf} ≠ expected {e.fnv}"
  if let some (pp, ps) := cfg.problemFile then
    let (pb, _, _) ← readBound s!"{cfg.bulk}/{pp}" (some ps)
    unless pb == ptxt.toUTF8 do fail s!"problem text ≠ {pp}"
    log s!"problem file {pp}: sha256 = expected; = problemTextX byte for byte"
  log s!"problem: fnv {pf} (= expected); D.ok {D.ok}, autoValid {P.autoValid}, d {P.d}"
  unless D.ok do fail "XData: D.ok = false (table check failed)"
  -- 2. the root list: mode A (pass-0 open leaves) and/or a root list file
  let mut rootsAll : List (Nat × List KI) := []
  if let some (p0p, p0s) := cfg.pass0 then
    let (b0, _, be0) ← readBound s!"{cfg.bulk}/{p0p}" (some p0s)
    let c0 ← ExceptT.mk (pure (parseChunk b0 be0))
    unless c0.hdr.take 5 == chunkHeader e 0 0 do fail "pass-0 chunk header"
    unless c0.box == box0 do fail "pass-0 box ≠ box0"
    let some t0 := topTreeX P Ts c0.top c0.recs.toList 0 box0 | fail "pass-0 topTreeX: none"
    let some lv0 := leavesD t0 0 box0 | fail "pass-0 leavesD: none"
    unless lv0.map (·.1) == c0.depths.toList do fail "pass-0 record depth ≠ decoded depth"
    rootsAll := lv0.filterMap fun p => if p.2.2.isOpen then some (p.1, p.2.1) else none
    log s!"pass 0: {c0.recs.size} records, {lv0.length} leaves, {rootsAll.length} open = the root list ({(← nowMs) - T0} ms)"
    let p0 := cfg.pass0Check
    if p0 != "skip" then
      let stride := if p0 == "full" then 1 else ((p0.dropPrefix? "sample:").bind (·.toString.toNat?)).getD 1000
      let leaves := (lv0.toArray.zipIdx.filter fun (_, i) => i % stride == 0).map (·.1)
      let s0 ← nowMs
      let oks ← parallel cfg.jobs (fun _ => 1) ((List.range cfg.jobs).toArray.map fun j =>
        (leaves.zipIdx.filter fun (_, i) => i % cfg.jobs == j).map (·.1)) fun sl =>
          pure (sl.all fun p => p.2.2.isOpen || leafOKX D (p.2.1, p.2.2))
      log s!"pass 0 leaf check ({p0}): {leaves.size} leaves, all accepted: {oks.all id} ({(← nowMs) - s0} ms){if stride == 1 then "" else " [sample only]"}"
      unless oks.all id do fail "pass-0 leaf rejected"
  if let some (rp, rs) := cfg.roots then
    let (rb, _, _) ← readBound s!"{cfg.bulk}/{rp}" (some rs)
    let some (_, rd, rr) := parseRootsD ((String.fromUTF8? rb).getD "") | fail "root list: parse"
    unless rd == P.d do fail "root list: d"
    if cfg.pass0.isSome then
      unless rr == rootsAll do fail "root list ≠ pass-0 open leaves"
      log s!"root list {rp}: sha256 = expected; = pass-0 open leaves (depths and boxes, bit for bit)"
    else
      rootsAll := rr
      log s!"root list {rp}: sha256 = expected; {rr.length} roots"
  -- refinement stage: key map (root i of the list has manifest key keyMap[i])
  let mut rootKeys := cfg.rootKeys
  if let some km := cfg.keyMap then
    unless km.length == rootsAll.length do fail s!"keymap: {km.length} keys for {rootsAll.length} roots"
    unless km.eraseDups.length == km.length do fail "keymap: duplicate key"
    let mut arr : Array (Nat × List KI) := Array.replicate (km.foldl max 0 + 1) (0, [])
    for (k, r) in km.zip rootsAll do arr := arr.set! k r
    rootsAll := arr.toList
    rootKeys := some km
    log s!"key map: roots {km}"
  let rootsA := rootsAll.toArray
  -- the stage's roots: all, or the positions rootKeys (keys in manifests are root-list positions)
  let keysOf : Array Nat := match rootKeys with
    | some ks => ks.toArray
    | none => Array.range rootsA.size
  for k in keysOf do
    unless k < rootsA.size do fail s!"root key {k} out of range"
  let mut posOf : Std.HashMap Nat Nat := {}
  for (k, i) in keysOf.zipIdx do posOf := posOf.insert k i
  let n := keysOf.size
  -- 3. manifests
  let mut base : Array MEntry := #[]
  let mut ovr : Array MEntry := #[]
  let mut deeper : Std.HashMap String MEntry := {}
  let mut mh := "-"
  let addDeeper (dm : Std.HashMap String MEntry) (es : Array MEntry) : ExceptT String IO (Std.HashMap String MEntry) := do
    let mut dm := dm
    for m in es.filter (·.pass ≥ 2) do
      if dm.contains m.ref then fail s!"duplicate chain entry {m.ref}"
      dm := dm.insert m.ref m
    return dm
  -- refinement stage: an override manifest's deeper entries replace the base entry with the same ref
  -- (each ref overridden at most once)
  let mut ovrRefs : Std.HashSet String := {}
  let mut nReplaced := 0
  if let some (mp, ms) := cfg.manifests then
    let (mb, h, _) ← readBound s!"{cfg.bulk}/{mp}" ms
    mh := h
    log s!"{mp}: sha256 {h}{if ms.isSome then " (= expected)" else " (no expected digest given; recorded)"}"
    let mut nShards := 0
    for l in ((String.fromUTF8? mb).getD "").splitOn "\n" do
      if l.isEmpty then continue
      let [jp, js] := (l.splitOn " ").filter (· ≠ "") | fail s!"bad MANIFESTS line {l}"
      let (jb, _, _) ← readBound s!"{cfg.bulk}/{jp}" (some js)
      let some j := (Json.parse ((String.fromUTF8? jb).getD "")).toOption | fail s!"{jp}: json"
      let dir := parentDir s!"{cfg.bulk}/{jp}"
      let shard := (dir.splitOn "/").getLast!
      unless (jstr j "problem_fnv").toOption == some e.fnv do fail s!"{jp}: problem_fnv"
      unless (e.rows.endsWith ((jstr j "rows_sha256").toOption.getD "?")) do fail s!"{jp}: rows_sha256"
      let some tsha := (jstr j "manifest_txt_sha256").toOption | fail s!"{jp}: no manifest_txt_sha256"
      let some rng := (j.getObjValAs? (Array Nat) "roots").toOption | fail s!"{jp}: roots"
      let (tb, _, _) ← readBound s!"{dir}/manifest.txt" (some tsha)
      let es ← ExceptT.mk (pure (parseManifestTxt dir shard ((String.fromUTF8? tb).getD "")))
      unless (es.filter (·.pass == 1)).map (·.k) == (Array.range (rng[1]! - rng[0]!)).map (· + rng[0]!) do
        fail s!"{jp}: keys ≠ roots range {rng}"
      base := base ++ es.filter (·.pass == 1); deeper ← addDeeper deeper es; nShards := nShards + 1
    log s!"manifests: {nShards} shards, {base.size} base entries (every manifest.json, manifest.txt sha256 checked; problem fnv, rows sha256, root ranges)"
  for (bp, bs) in cfg.bases do
    let es ← readManifest e bp bs (parentDir bp |>.splitOn "/" |>.getLast!)
    base := base ++ es.filter (·.pass == 1); deeper ← addDeeper deeper es
    log s!"base manifest {bp}: sha256 = expected; {es.size} entries ({(es.filter (·.pass == 1)).size} at pass 1)"
  for (op, os) in cfg.overrides do
    let es ← readManifest e op os "override" (cfg.overrideDirs.lookup op)
    ovr := ovr ++ es.filter (·.pass == 1)
    let mut rep := 0
    for m in es.filter (·.pass ≥ 2) do
      if ovrRefs.contains m.ref then fail s!"chain entry {m.ref} overridden twice"
      ovrRefs := ovrRefs.insert m.ref
      if deeper.contains m.ref then rep := rep + 1
      deeper := deeper.insert m.ref m
    nReplaced := nReplaced + rep
    log s!"override {op}: sha256 = expected, {es.size} entries (roots {(es.filter (·.pass == 1)).toList.map (·.k)}; {(es.filter (·.pass ≥ 2)).size} deeper, {rep} of them replace base entries)"
  -- 4. resolution (the spec's resolveKeys, on root positions)
  let pos (m : MEntry) : Nat := (posOf.get? m.k).getD n   -- n = out of range: resolveKeys fails
  let some sel := resolveKeys n (base.toList.map pos) (ovr.toList.map pos)
    | fail "resolveKeys: none (a root without exactly one base entry, a duplicate override, or a key not in the stage)"
  let mut baseOf : Array Nat := Array.replicate n 0
  for (m, i) in base.zipIdx do baseOf := baseOf.set! (pos m) i
  let work := (sel.zipIdx.filterMap fun ((o, i), p) =>
    let m := if o then ovr[i]! else base[i]!
    let bm := base[baseOf[p]!]!
    if cfg.shards.all (·.contains bm.shard) && cfg.keys.all (·.contains bm.k) then some (p, m) else none)
  log s!"resolution: {n} roots, exactly one entry each, {ovr.size} overridden, {deeper.size} deeper chain entries; selected {work.size} roots"
  -- 5. chains, in parallel
  let s1 ← nowMs
  let res ← parallel cfg.jobs (fun (_, m) => m.nodes + 1000) work fun (p, m) =>
    checkRootChain D e cfg.openMode deeper keysOf[p]! rootsA[keysOf[p]!]! m
  let res := res.qsort (fun a b => a.k < b.k)
  let res := res.map fun r =>
    if r.ok && !r.opens.isEmpty && !(cfg.allowOpen.all (·.contains r.k)) then
      { r with ok := false, err := s!"root left open but not in the allowed open list" }
    else r
  let wall := (← nowMs) - s1
  let bad := res.filter (!·.ok)
  let nodes := res.foldl (· + ·.nodes) 0
  let bytes := res.foldl (· + ·.bytes) 0
  let chunks := res.foldl (· + ·.chunks) 0
  let cpu := res.foldl (· + ·.ms) 0
  let full := work.size == n
  let tag := if full then "" else ".partial"
  -- 6. output
  let opens := res.toList.flatMap fun r => r.opens.map fun o => (r.k, o)
  let note := if full then "" else s!"# PARTIAL: only {work.size} of {n} roots were checked (shards {cfg.shards.getD []}, keys {cfg.keys.getD []})\n"
  let rootsTxt := note ++ s!"# stage opens; manifests sha256 {mh}\n" ++ e.rows ++ "\n" ++ rootsTextD e.fnv P.d (opens.map (·.2))
  IO.FS.writeFile s!"{cfg.out}/opens{tag}.roots" (withTrailer rootsTxt)
  IO.FS.writeFile s!"{cfg.out}/opens{tag}.tsv" (note ++ "index\troot\tdepth\n" ++ String.join
    ((opens.zipIdx).map fun ((k, o), i) => s!"{i}\t{k}\t{o.1}\n"))
  IO.FS.writeFile s!"{cfg.out}/results{tag}.tsv" ("root\tshard\tok\tpasses\tchunks\tnodes\tbytes\tms\terr\n" ++ String.join
    (res.toList.map fun r => s!"{r.k}\t{base[baseOf[(posOf.get? r.k).getD 0]!]!.shard}{if sel[(posOf.get? r.k).getD 0]!.1 then "+ovr" else ""}\t{r.ok}\t{r.passes}\t{r.chunks}\t{r.nodes}\t{r.bytes}\t{r.ms}\t{r.err}\n"))
  let summ := note ++ s!"roots checked {res.size} of {n}; accepted {res.size - bad.size}; rejected {bad.size}\n" ++
    s!"open boxes left: {opens.length} (roots {(opens.map (·.1)).eraseDups})\n" ++
    s!"chunks {chunks}, manifest nodes {nodes}, chunk bytes {bytes}, jobs {cfg.jobs}, wall {wall} ms, summed per-root time {cpu} ms\n" ++
    s!"us/node (per-root time) {cpu * 1000 / (max 1 nodes).toFloat}; MB/s per thread {bytes.toFloat / 1000 / (max 1 cpu)}\n" ++
    String.join ((bad.toList.take 20).map fun r => s!"REJECTED root {r.k}: {r.err}\n")
  IO.FS.writeFile s!"{cfg.out}/summary{tag}.txt" summ
  log summ
  -- refinement stage: the opens against an expected root list (e.g. stage 1's opens = stage 2's roots)
  let mut expOK := true
  if let some (xp, xs) := cfg.expectOpens then
    let (xb, _, _) ← readBound s!"{cfg.bulk}/{xp}" (some xs)
    let some (_, xd, xr) := parseRootsD ((String.fromUTF8? xb).getD "") | fail s!"{xp}: parse"
    expOK := xd == P.d && xr == opens.map (·.2)
    log s!"expected opens {xp}: sha256 = expected; {xr.length} roots; the stage's opens equal them (depths, boxes, order): {expOK}"
  return bad.isEmpty && expOK

end RealFP.Grid.ShardIO
