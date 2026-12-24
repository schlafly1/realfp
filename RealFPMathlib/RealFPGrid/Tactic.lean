import RealFPGrid.Sound
import RealFPGrid.TMSound
import RealFPGrid.TM2Sound
import RealFPGrid.DisjSound
import RealFPGrid.Kernel
import RealFPGrid.Options
import RealFPGridXSound.VPure
import RealFPGridXSound.VPureBatch

/-! # `interval_grid`: many-box proofs with an optional GPU search

```
example : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, x * y - x ^ 2 ≤ 1 / 4 := by
  interval_grid
```

Goal shapes: `f ≤ c`, `c ≤ f`, `f ≤ g` (as `f - g ≤ 0`), `f ≥ …`, conjunctions; the variables
bounded by rational numerals in the context (as for realfp's `interval`). The proof is
`RealFP.Grid.prove_le` / `prove_ge` with one `native_decide` (the C checker
`c/grid_tape.c`): plain bisection, no derivatives, so it suits problems that need very many boxes
of the same kind (see `docs/GPU.md` for when to use it instead of `interval`).

The certificate (untrusted) comes from, in order:
1. the cache file given by `(cert := "file")` if it exists and was made for the same problem;
2. the `realfp-grid` tool (`grid/`, CUDA or multithreaded CPU), if found: `$REALFP_GRID`, then
   `realfp-grid` on `PATH`, then `grid/build/realfp-grid` in the realfp checkout;
3. the built-in single-threaded search (`RealFP.Grid.searchGrid`).

Options: `(cert := "file")` (path relative to the current file; written after a search),
`(tool := auto | none | cpu | gpu | gpu32 | gpu64)` (`none`: built-in search only),
`(depth := n)` (levels; default 30 per variable), `(maxBoxes := n)` (default 10⁹ for the tool,
10⁷ built in), `(explore := true)` (do not prove: report an enclosure of the extremum, then fail),
`(export := "file")` (write the tool's problem file and stop, for the command-line workflow),
`(use := thm)` (close the goal with a theorem `∀ xs, InBoxes xs bs → e.denote xs ≤ c`, e.g. one
assembled from split certificates by `grid/gen_lean.py`), `(taylor := true)` (format-2
certificates: a box may also be proved by the nested mean-value form, a first-order Taylor model
with the gradient enclosed by interval arithmetic; usually 10–100× fewer boxes on smooth
functions; proof `RealFP.Grid.proveT_le` / `proveT_ge`, see `docs/TAYLOR.md`), `(taylor := 2)`
(format-3 certificates: additionally second-order leaves `f(p) + ∇f(p)·u + ½uᵀHu` with the
interval Hessian bounded by Gershgorin's theorem; fewer boxes near flat, well-conditioned minima;
proof `RealFP.Grid.proveQ_le` / `proveQ_ge`).

Disjunctions `P₁ ∨ … ∨ Pₖ` of such inequalities (and single inequalities with `(mono := true)`)
use format-4 certificates: a disjunct index per leaf, monotonicity nodes (worst face, mean value
theorem), per-disjunct leaf orders `(orders := "2 0 1")`, `(mono := false)`, `(faceCap := n)`,
`(par := k)`; built-in search only; proof `RealFP.Grid.proveV` (`docs/GPU.md`).
`(param := x)` (repeatable; format 4): `x` (a variable bounded in the context, or a constant with
its bounds in the context, generalized first) is a parameter: evaluated as its whole interval,
never split; the certificate's `d` counts the other variables (`docs/Flyspeck.md`).

`(check := gpu)` (format 4; a single inequality switches to format 4; `(check := auto)`: see fast
mode below) checks the certificate with
the opt-in GPU checker: proof `RealFP.Grid.proveVGpu` (`proveVGpuR` with `(split := widest)`), which uses the **axiom**
`RealFP.Grid.gpu_check_trusted` (GPU arithmetic is trusted; `#print axioms` shows it). Without a
usable GPU the same check runs on the CPU. Default `(check := cpu)`: `native_decide` only.

**Fast mode** (`(fast := true)`, `set_option realfp.grid.fast true`, `REALFP_GRID_FAST=1`;
`docs/Flyspeck.md`): format 4 for every goal, `realfp-grid prove --engine fast` (GPU breadth-first
search without monotonicity nodes on big problems, CPU depth-first search with monotonicity nodes
and work sharing otherwise or without a GPU), the certificate cache (`<cacheDir>/<key>.cert`,
default `.realfp-grid-cache` in the working directory), and `(check := auto)`: the GPU check for
certificates of at least `realfp.grid.gpuMinHex` (default 2·10⁶) hex digits when `realfp-grid`
sees a GPU, the CPU check (no GPU axiom) otherwise. `REALFP_GRID_CHECK=cpu` (or
`realfp.grid.check`) overrides every `(check := …)`, so a second run rechecks all certificates on
the CPU from the same cache, without edits; `#grid_trust_report` (`RealFPGrid/Trust.lean`) lists
the theorems that use the GPU axiom. `REALFP_GRID_COLLECT=1` writes uncached problems to the cache
for `realfp-grid batch` (`scripts/grid_project_batch.sh`). Options: `RealFPGrid/Options.lean`.

Strict goals and disjuncts `f < c`, `c < f`, `f < g` (and `>`) are proved as `f ≤ c - δ` etc. with
`δ = strictδ = 2⁻¹¹⁰⁰`, far below one ulp, so the leaf test is exactly `hi < c`; `linarith`
then gives the strict statement. -/

open Lean Meta Elab Tactic
open Interval64 Interval64.KF RealFP.IntervalTactic

namespace RealFP.Grid.Tac

structure GCfg where
  depth : Nat := 0
  maxBoxes : Nat := 0
  tool : Name := `auto
  cert : Option String := none
  explore : Bool := false
  export? : Option String := none
  use? : Option Name := none
  /-- Taylor order of the leaves: 0 (format 1), 1 (format 2), 2 (format 3). -/
  taylor : Nat := 0
  /-- Monotonicity (face) nodes: `none` = on for disjunctions only. Turning it on for a single
  inequality switches to format 4. -/
  mono : Option Bool := none
  /-- Per-disjunct leaf orders (format 4), e.g. `"2 0 1"`; default `taylor` (or 1 if 0). -/
  orders : Option String := none
  /-- Box budget of one face search below a monotonicity node (format 4). -/
  faceCap : Nat := 128
  /-- Format 4: levels searched in parallel after a short sequential try (0: default 5). -/
  par : Nat := 0
  /-- Checker of the certificate: `cpu` (default; `native_decide` only) or `gpu` (format 4, the
  opt-in GPU check `RealFP.Grid.gpuCheckV`, trusted through the axiom
  `RealFP.Grid.gpu_check_trusted`, which `#print axioms` then shows; see `docs/GPU.md`). -/
  check : Name := `default
  /-- `(check := lean)` was written: the pure-Lean checker is required to run on the pure-Lean
  interval backend (`checkLeanBackend`), unless an override (`realfp.grid.check`) replaces it. -/
  leanCheck : Bool := false
  /-- Fast mode (`(fast := true)`, `set_option realfp.grid.fast true`, `REALFP_GRID_FAST=1`). -/
  fast : Option Bool := none
  /-- Resolved by `resolveCfg`: use format 4 (disjunctions always). Decided before the global
  check override, so that `REALFP_GRID_CHECK=cpu` keeps the certificate format (and cache key). -/
  v4 : Bool := false
  /-- Resolved by `resolveCfg`: the certificate cache directory (used when no `(cert := …)`). -/
  cacheDir? : Option System.FilePath := none
  /-- Resolved by `resolveCfg`: `REALFP_GRID_COLLECT=1` (project batch): write the problem to the
  cache and stop when no certificate is cached. -/
  collect : Bool := false
  /-- Resolved: `realfp.grid.gpuMinHex`. -/
  gpuMinHex : Nat := 2000000
  /-- Resolved by `resolveCfg`: no GPU at all (`REALFP_NO_GPU`, `realfp.grid.noGpu`): the tool
  searches on the CPU only (`--engine cpu`, or `--engine fast` with `RFG_FAST_NO_GPU=1`) and
  `(check := auto)` uses the CPU check. -/
  noGpu : Bool := false
  /-- `(param := x)` (repeatable): variables (or, generalized first, global constants) bounded in
  the context that are **parameters**: their interval is used whole in every evaluation and never
  split. Format 4 only; they are placed after the search variables, and the certificate's `d` is
  the number of search variables (`splitVar d` never reaches them; `proveV` holds for any `d`). -/
  params : Array Name := #[]
  /-- `(split := widest)`: **format 4c**, the split variable of every split node is the widest
  one of the box (`RealFP.Grid.splitVarW`) instead of the rotation (`(split := rotate)`, the
  default); no bits are added to the certificate. Format 4 only. Proof `RealFP.Grid.proveVR`, or
  `RealFP.Grid.proveVGpuR` with the GPU check (`check`). -/
  split : Nat := 0
  /-- `(kernel := true)`: format 4 (or 4c) checked by the **kernel** (`decide +kernel` on
  `RealFP.Grid.checkVK`, `RealFPGrid/Kernel.lean`) instead of `native_decide`: standard axioms
  only. The certificate is the same; the tactic decodes it and puts the tree into the proof term,
  so this is for small trees. No second-order leaves (orders `≤ 1`), no GPU check. -/
  kernel : Bool := false

declare_syntax_cat gridOpt
syntax "(" ident " := " num ")" : gridOpt
syntax "(" ident " := " ident ")" : gridOpt
syntax "(" ident " := " ident "-" ident ")" : gridOpt
syntax "(" ident " := " str ")" : gridOpt
/-- `export` is a keyword, so `(export := "file")` needs its own rule. -/
syntax "(" "export" " := " str ")" : gridOpt

/-- FNV-1a 64 of a string (cache key; same as the tool's). -/
def fnv (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

def hexU64 (x : UInt64) : String := hex16 x.toNat

/-- The file next to the current Lean file. -/
def relPath (p : String) : MetaM System.FilePath := do
  if p.startsWith "/" then return p
  let dir := (← getFileName) |> System.FilePath.mk |>.parent |>.getD "."
  return dir / p

/-- `realfp-grid`, if installed. -/
def findTool : IO (Option String) := do
  if let some p ← IO.getEnv "REALFP_GRID" then
    if ← System.FilePath.pathExists p then return some p
  if let some path ← IO.getEnv "PATH" then
    for d in path.splitOn ":" do
      let p := System.FilePath.mk d / "realfp-grid"
      if ← p.pathExists then return some p.toString
  -- the realfp checkout: this module's olean is in <realfp>/RealFPMathlib/.lake/build/lib/lean
  let sp ← Lean.searchPathRef.get
  for d in sp do
    for up in [["..", "..", "..", "..", ".."], ["..", "..", "..", "..", "..", "..", "..", ".."]] do
      let p := up.foldl (· / ·) d / "grid" / "build" / "realfp-grid"
      if ← p.pathExists then return some p.toString
  return none

/-- Whether `realfp-grid` was built with CUDA and sees a GPU (`realfp-grid info`); `false` if
`REALFP_NO_GPU` is set or the tool is missing. Used by `(check := auto)`. -/
def gpuUsable : IO Bool := do
  if (← IO.getEnv "REALFP_NO_GPU").isSome then return false
  let some tool ← findTool | return false
  try
    let out ← IO.Process.output { cmd := tool, args := #["info"] }
    return out.exitCode == 0 && (out.stdout.splitOn "gpu-fp64").length > 1
  catch _ => return false

/-- A certificate line: lower-case hex digits only (split certificates and campaign chunk files
start with a word such as `top` or `root`). -/
def isHexLine (l : String) : Bool := l.all fun ch => ('0' ≤ ch && ch ≤ '9') || ('a' ≤ ch && ch ≤ 'f')

/-- The certificate line (the first line that is not empty and not a comment) and the problem
fingerprint recorded in the header, if any. -/
def readCert (p : System.FilePath) : IO (Option String × String) := do
  let txt ← IO.FS.readFile p
  let ls := txt.splitOn "\n"
  let key := ls.findSome? fun l =>
    if l.startsWith "# problem fnv " then some (l.drop 14).toString.trimAscii.toString else none
  let line := ls.filter (fun l => !l.startsWith "#" && !l.isEmpty) |>.headD ""
  -- a sealed file whose trailer does not match is corrupt (torn or truncated): no certificate
  if sealStatus txt == some false then
    throw <| IO.userError s!"{p}: sha256 trailer mismatch (corrupt or truncated certificate file)"
  -- a split certificate or a campaign chunk file is not a single certificate
  unless isHexLine line do
    throw <| IO.userError s!"{p}: not a single certificate (a split certificate or a campaign \
      chunk file? see docs/Campaign.md)"
  return (key, line)

def runTool (tool : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO (UInt32 × String) := do
  let out ← IO.Process.output { cmd := tool, args := args, env := env }
  return (out.exitCode, out.stdout ++ out.stderr)

/-- The `--engine` for `realfp-grid` from `(tool := …)`, fast mode and the no-GPU switch, and
the environment for the tool (`RFG_FAST_NO_GPU=1` for `--engine fast` without the GPU). -/
def toolEngine (cfg : GCfg) (fastOK : Bool) : String × Array (String × Option String) :=
  if cfg.noGpu then
    if cfg.tool == `auto && fastOK && cfg.fast == some true then ("fast", #[("RFG_FAST_NO_GPU", some "1")])
    else ("cpu", #[])
  else if cfg.tool == `auto then (if fastOK && cfg.fast == some true then "fast" else "auto", #[])
  else (cfg.tool.toString, #[])

/-- What a non-zero exit code of `realfp-grid prove` means (`grid/src/main.cpp`). -/
def toolExitMeaning (code : UInt32) : String :=
  match code with
  | 1 => "no certificate within the depth / box budget"
  | 2 => "the tool could not read the problem or write the certificate"
  | 3 => "CUDA error (a GPU failure, not a property of the inequality)"
  | 4 => "no usable GPU for the requested engine"
  | c => if c ≥ 128 then s!"killed by signal {c - 128} (out of host memory?)" else s!"exit {c}"

/-- Lean source of an `IExpr` (for `(export := …)`). -/
partial def iexprSrc : IExpr → Except String String
  | .var i => .ok s!"(.var {i})"
  | .rat q => .ok s!"(.rat ({q.num} / {q.den}))"
  | .add a b => do .ok s!"(.add {← iexprSrc a} {← iexprSrc b})"
  | .sub a b => do .ok s!"(.sub {← iexprSrc a} {← iexprSrc b})"
  | .mul a b => do .ok s!"(.mul {← iexprSrc a} {← iexprSrc b})"
  | .div a b => do .ok s!"(.div {← iexprSrc a} {← iexprSrc b})"
  | .neg a => do .ok s!"(.neg {← iexprSrc a})"
  | .sqrt a => do .ok s!"(.sqrt {← iexprSrc a})"
  | .pow a n => do .ok s!"(.pow {← iexprSrc a} {n})"
  | .inv a => do .ok s!"(.inv {← iexprSrc a})"
  | .abs a => do .ok s!"(.abs {← iexprSrc a})"
  | .exp a => do .ok s!"(.exp {← iexprSrc a})"
  | .log a => do .ok s!"(.log {← iexprSrc a})"
  | .sin a => do .ok s!"(.sin {← iexprSrc a})"
  | .cos a => do .ok s!"(.cos {← iexprSrc a})"
  | .pi => .ok "(.pi)"
  | .atan a => do .ok s!"(.atan {← iexprSrc a})"
  | .atan2 a b => do .ok s!"(.atan2 {← iexprSrc a} {← iexprSrc b})"
  | .sinh a => do .ok s!"(.sinh {← iexprSrc a})"
  | .cosh a => do .ok s!"(.cosh {← iexprSrc a})"
  | .tanh a => do .ok s!"(.tanh {← iexprSrc a})"
  | .log2 a => do .ok s!"(.log2 {← iexprSrc a})"
  | .log10 a => do .ok s!"(.log10 {← iexprSrc a})"
  | .tan a => do .ok s!"(.tan {← iexprSrc a})"
  | .asin a => do .ok s!"(.asin {← iexprSrc a})"
  | .acos a => do .ok s!"(.acos {← iexprSrc a})"
  | .matan a => do .ok s!"(.matan {← iexprSrc a})"
  | .ext .. | .extN .. => .error "registered extension functions cannot be exported"

def ratSrc (q : ℚ) : String := s!"({q.num} / {q.den} : Rat)"

/-- The certificate file: `(cert := "file")` (next to the Lean file), else `<cacheDir>/<key>.cert`
(the cache of fast mode, `realfp.grid.cacheDir`, `REALFP_GRID_CACHE`). -/
def certFile? (cfg : GCfg) (key : String) : MetaM (Option System.FilePath) := do
  if let some p := cfg.cert then return some (← relPath p)
  if let some d := cfg.cacheDir? then
    IO.FS.createDirAll d
    return some (d / s!"{key}.cert")
  return none

/-- `REALFP_GRID_COLLECT=1` (`scripts/grid_project_batch.sh`): no certificate cached, so write the
problem as `<cacheDir>/<key>.problem` for `realfp-grid batch` and stop. -/
def collectStop (cfg : GCfg) (key : String) (prob? : Option String) : MetaM Unit := do
  unless cfg.collect do return
  let some d := cfg.cacheDir? | return
  let some prob := prob? | return
  IO.FS.createDirAll d
  writeAtomic (d / s!"{key}.problem") prob
  throwError "interval_grid: collected {d / s!"{key}.problem"} (REALFP_GRID_COLLECT); run \
    realfp-grid batch on the collected problems, then build again"

def proveLe (cfg : GCfg) (lhs rhs : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let (f, c, upper) ← do
    if let some c ← ratOf? rhs then pure (lhs, c, true)
    else if let some c ← ratOf? lhs then pure (rhs, c, false)
    else
      let gs ← goal.apply (mkConst ``le_of_sub)
      replaceMainGoal gs
      pure (← mkAppM ``HSub.hSub #[lhs, rhs], (0 : ℚ), true)
  let goal ← getMainGoal
  goal.withContext do
  let vars ← collectVars f
  let e ← reify vars f
  let bs ← vars.mapM (fun v => (findBounds v : MetaM (ℚ × ℚ)))
  let d := vars.size
  let fe := compile e
  let envK := boxes bs.toList
  let env := envK.map toIC
  let cK := KI.ofRat c
  let cb := if upper then cK.lo else cK.hi
  let prob? := if cfg.taylor ≥ 2 then problemTextQ e upper cb env
    else if cfg.taylor == 1 then problemTextT e upper cb env else problemText fe upper cb env
  let depth := if cfg.depth == 0 then min 1000 (30 * d) else cfg.depth
  let eE := iexprToExpr e
  let bsE := toExpr bs.toList
  let cE := toExpr c
  let xsE ← mkListLit (mkConst ``Real) vars.toList
  let saved ← getGoals
  let hxsM ← mkFreshExprMVar (mkApp2 (mkConst ``InBoxes) xsE bsE)
  -- (use := thm): an existing theorem
  if let some thm := cfg.use? then
    let lemN := if upper then ``RealFP.Grid.use_le else ``RealFP.Grid.use_ge
    let h ← mkConstWithFreshMVarLevels thm
    let lem ← mkAppOptM lemN #[eE, none, bsE, none, cE, none, h]
    let ty ← inferType lem
    let .forallE _ heT b1 _ := ty | throwError "interval_grid: {thm} is not `∀ xs, InBoxes xs bs → …`"
    let .forallE _ hbT b2 _ := b1 | throwError "interval_grid: internal (use)"
    let .forallE _ hcT _ _ := b2 | throwError "interval_grid: internal (use)"
    let mut eqs := #[]
    for (t, what) in [(heT, "expression"), (hbT, "boxes"), (hcT, "bound")] do
      let m ← mkFreshExprMVar (← instantiateMVars t)
      setGoals [m.mvarId!]
      try evalTactic (← `(tactic| decide +kernel))
      catch _ => throwError "interval_grid: {thm} is about another {what}:{indentExpr (← instantiateMVars t)}"
      eqs := eqs.push (← instantiateMVars m)
    setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
    return ← closeWith false (mkAppN lem (eqs ++ #[xsE, hxsM]))
  -- (export := file): the problem file (and the problem as Lean source) for the CLI workflow
  if let some p := cfg.export? then
    let some prob := prob? | throwError "interval_grid: no problem file for this goal: it uses a \
      registered extension function (not in the tool), or its tape is longer than {maxTapeLen} \
      instructions (the checker's limit; split the goal or simplify the expression)"
    let path ← relPath p
    writeAtomic path prob
    let src ← match iexprSrc e with
      | .ok s => pure s | .error m => throwError "interval_grid: {m}"
    let bsSrc := ", ".intercalate (bs.toList.map fun (a, b) => s!"({ratSrc a}, {ratSrc b})")
    let lean := s!"-- problem written by interval_grid (export := ...); fnv {hexU64 (fnv prob)}\n\
      e : {src}\nbs : [{bsSrc}]\nc : {ratSrc c}\nupper : {upper}\n"
    writeAtomic (path.toString ++ ".lean.txt") lean
    throwError "interval_grid: wrote {path} and {path}.lean.txt (fnv {hexU64 (fnv prob)}); \
      run `realfp-grid prove {path} -o CERT`, then use (cert := \"CERT\")"
  -- (explore := true)
  if cfg.explore then
    let t0 ← IO.monoMsNow
    let tool? ← if cfg.tool == `none || prob?.isNone then pure none else findTool
    match tool?, prob? with
    | some tool, some prob =>
      let pp := System.FilePath.mk s!"/tmp/realfp-grid-{hexU64 (fnv prob)}.problem"
      writeAtomic pp prob
      let (eng, tenv) := toolEngine cfg false
      let (code, out) ← runTool tool (#["minmax", pp.toString, "--engine", eng] ++
        (if upper then #["--max"] else #[]) ++ #["--depth", toString depth]) tenv
      throwError "interval_grid (explore := true), realfp-grid ({(← IO.monoMsNow) - t0} ms, exit {code}):\n{out}\
        bound to prove: {fmtRat c} ({if upper then "upper" else "lower"}); variables {vars}"
    | _, _ =>
      let r := bnbMin e upper envK (if cfg.maxBoxes == 0 then 200000 else cfg.maxBoxes) 1e-9
      let (lo, hi) := if upper then (-r.upper, -r.lower) else (r.lower, r.upper)
      throwError "interval_grid (explore := true), built-in branch and bound ({(← IO.monoMsNow) - t0} ms, \
        {r.boxes} boxes): {if upper then "max" else "min"} f ∈ [{fmtFloat lo}, {fmtFloat hi}]; \
        bound to prove: {fmtRat c}; variables {vars}"
  -- the certificate
  let eStr ← ppExpr eE
  let key := match prob? with
    | some p => hexU64 (fnv p)
    | none => hexU64 (fnv s!"{bs.toList} {c} {upper} {eStr}")
  let mut hex? : Option String := none
  let mut how := ""
  let certPath? ← certFile? cfg key
  if let some cp := certPath? then
    if ← cp.pathExists then
      match ← (readCert cp).toBaseIO with
      | .ok (k, line) =>
        if k == some key && !line.isEmpty then hex? := some line; how := s!"cache {cp}"
        else logInfo m!"interval_grid: {cp} was made for another problem (fnv {k}, now {key}); searching again"
      | .error err =>
        if cfg.cert.isSome then throwError "interval_grid: {err}"
        logInfo m!"interval_grid: {err}; searching again"
  if hex?.isNone then collectStop cfg key prob?
  let t0 ← IO.monoMsNow
  if hex?.isNone && cfg.tool != `none then
    if let some prob := prob? then
      if let some tool ← findTool then
        let pp := System.FilePath.mk s!"/tmp/realfp-grid-{key}.problem"
        let cp := System.FilePath.mk s!"/tmp/realfp-grid-{key}.cert"
        writeAtomic pp prob
        let (eng, tenv) := toolEngine cfg false
        let mb := if cfg.maxBoxes == 0 then 1000000000 else cfg.maxBoxes
        let (code, out) ← runTool tool #["prove", pp.toString, "-o", cp.toString, "--engine", eng,
          "--depth", toString depth, "--max-boxes", toString mb] tenv
        if code != 0 then
          throwError "interval_grid: realfp-grid failed ({toolExitMeaning code}):\n{out}"
        let (_, line) ← readCert cp
        hex? := some line; how := s!"realfp-grid: {out.trimAscii}"
      else if cfg.tool != `auto then
        throwError "interval_grid: (tool := {cfg.tool}) but realfp-grid was not found (set \
          REALFP_GRID, put it on PATH, or build grid/ with grid/build.sh)"
  if hex?.isNone then
    let mb := if cfg.maxBoxes == 0 then 10000000 else cfg.maxBoxes
    if cfg.taylor ≥ 2 then
      match searchGridQ e upper cb d env depth mb with
      | .ok (h, n, nc, nq) =>
        hex? := some h
        how := s!"built-in search: {n} boxes, {nc} centred, {nq} second-order leaves"
      | .error n =>
        throwError "interval_grid: no certificate within depth {depth} / {mb} boxes ({n} evaluated, \
          built-in search, taylor 2). Try (explore := true) to see how close the bound is."
    else if cfg.taylor == 1 then
      match searchGridT e upper cb d env depth mb with
      | .ok (h, n, nc) => hex? := some h; how := s!"built-in search: {n} boxes, {nc} centred leaves"
      | .error n =>
        throwError "interval_grid: no certificate within depth {depth} / {mb} boxes ({n} evaluated, \
          built-in search, taylor). Try (explore := true) to see how close the bound is."
    else
    match searchGrid fe upper cb d env depth mb with
    | .ok (h, n) => hex? := some h; how := s!"built-in search: {n} boxes"
    | .error n =>
      throwError "interval_grid: no certificate within depth {depth} / {mb} boxes ({n} evaluated, \
        built-in search). Try (explore := true) to see how close the bound is."
  let some hex := hex? | throwError "interval_grid: internal (no certificate)"
  let t1 ← IO.monoMsNow
  if let some cp := certPath? then
    if !how.startsWith "cache" then
      writeSealed cp s!"# realfp-grid certificate v{min cfg.taylor 2 + 1}\n# problem fnv {key}\n# {how}\n{hex}\n"
  -- the proof: one native_decide (the C checker)
  RealFP.requireNative
  withCurrHeartbeats do
  let lemN := if cfg.taylor ≥ 2 then (if upper then ``RealFP.Grid.proveQ_le else ``RealFP.Grid.proveQ_ge)
    else if cfg.taylor == 1 then (if upper then ``RealFP.Grid.proveT_le else ``RealFP.Grid.proveT_ge)
    else (if upper then ``RealFP.Grid.prove_le else ``RealFP.Grid.prove_ge)
  let lem := mkAppN (mkConst lemN) #[eE, bsE, cE, toExpr d, mkStrLit hex]
  let .forallE _ hT _ _ ← whnfR (← inferType lem) | throwError "interval_grid: internal (lemma)"
  let hM ← mkFreshExprMVar hT
  setGoals [hM.mvarId!]
  evalTactic (← `(tactic| native_decide))
  let t2 ← IO.monoMsNow
  setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
  trace[interval] "interval_grid: {d} variable(s), certificate {hex.length * 4} bits ({how}, \
    {t1 - t0} ms), check {t2 - t1} ms"
  closeWith false (mkAppN lem #[← instantiateMVars hM, xsE, hxsM])

/-- One disjunct `lhs ≤ rhs`: the reified side, the bound, `upper`, and whether it is
`lhs - rhs ≤ 0`. -/
def disjunctOf (P : Expr) : MetaM (Expr × ℚ × Bool × Bool) := do
  let t ← whnfR (← instantiateMVars P)
  match t.getAppFnArgs with
  | (``LE.le, #[ty, _, a, b]) =>
    unless ← isDefEq ty (mkConst ``Real) do throwError "interval_grid: disjunct is not over ℝ: {P}"
    if let some c ← ratOf? b then return (a, c, true, false)
    if let some c ← ratOf? a then return (b, c, false, false)
    return (← mkAppM ``HSub.hSub #[a, b], 0, true, true)
  | (``LT.lt, _) => throwError "interval_grid: internal (strict disjunct {P} not rewritten)"
  | _ => throwError "interval_grid: unsupported disjunct {P}; expected `f ≤ g` or `f ≥ g` over ℝ"

/-- The disjuncts of a right-nested `∨`. -/
partial def disjuncts (t : Expr) : MetaM (Array Expr) := do
  let t ← whnfR (← instantiateMVars t)
  match t.getAppFnArgs with
  | (``Or, #[a, b]) => return #[a] ++ (← disjuncts b)
  | _ => return #[t]

/-- Close the main goal `P₁ ∨ … ∨ Pₖ` from `pf : AnyHolds as xs` (atoms `asE`, one per disjunct). -/
partial def closeDisj (pf xsE : Expr) (asE : List Expr) (subs : List Bool) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let closeOne (a : Expr) (sub : Bool) (P : Expr) : TacticM Expr := do
    let hT := mkApp2 (mkConst ``GAtom.Holds) a xsE
    let m ← mkFreshExprMVar (← mkArrow hT P)
    let (h, g) ← m.mvarId!.intro1
    let saved ← getGoals
    setGoals [g]
    g.withContext do
    let args := a.getAppArgs
    let pf1 := mkAppN (mkConst (if args[1]!.isConstOf ``Bool.true then ``holds_le else ``holds_ge))
      #[args[0]!, args[2]!, args[3]!, xsE, mkFVar h]
    if sub then
      let gs ← g.apply (mkConst ``le_of_sub)
      setGoals gs
    closeWith false pf1
    setGoals saved
    return m
  match asE, subs with
  | [a], [sb] =>
    let hp ← closeOne a sb t
    goal.assign (mkAppN (mkConst ``anyHolds_one) #[a, xsE, t, pf, hp])
  | a :: b :: rest, sb :: subs' =>
    let args := t.getAppArgs
    unless t.isAppOfArity ``Or 2 do throwError "interval_grid: internal (disjunction shape)"
    let P := args[0]!
    let Q := args[1]!
    let hp ← closeOne a sb P
    let tl ← mkListLit (mkConst ``GAtom) (b :: rest)
    let hq ← mkFreshExprMVar (← mkArrow (mkApp2 (mkConst ``AnyHolds) tl xsE) Q)
    let (h2, g2) ← hq.mvarId!.intro1
    goal.assign (mkAppN (mkConst ``anyHolds_or) #[a, b, (← mkListLit (mkConst ``GAtom) rest), xsE, P, Q,
      pf, hp, hq])
    setGoals [g2]
    g2.withContext do closeDisj (mkFVar h2) xsE (b :: rest) subs'
  | _, _ => throwError "interval_grid: internal (atoms)"

/-- Format 4 (`RealFP.Grid.proveV`): a disjunction `P₁ ∨ … ∨ Pₖ` (or one inequality with
`(mono := true)`). Every leaf of the certificate records which disjunct it proves; leaves are
natural, centred (`ord ≥ 1`) or second-order (`ord ≥ 2`), and monotonicity nodes reduce a box to a
face. -/
def proveDisj (cfg : GCfg) (Ps : Array Expr) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let infos ← Ps.mapM (fun P => (disjunctOf P : MetaM _))
  let mut vars : Array Expr := #[]
  for (f, _) in infos do
    for v in ← collectVars f do
      unless vars.contains v do vars := vars.push v
  -- (param := x): parameters go last; `ds` (the certificate's `d`) counts the search variables
  let mut pvars : Array Expr := #[]
  for n in cfg.params do
    let some ld := (← getLCtx).findFromUserName? n
      | throwError "interval_grid: (param := {n}): no local variable {n}"
    let v := mkFVar ld.fvarId
    if vars.contains v && !pvars.contains v then pvars := pvars.push v
  vars := vars.filter (!pvars.contains ·) ++ pvars
  let ds := vars.size - pvars.size
  if ds == 0 then throwError "interval_grid: every variable is a (param := …); nothing to split"
  let k := infos.size
  let ords : Array Nat ← match cfg.orders with
    | none => pure (Array.replicate k (if cfg.taylor == 0 then 1 else cfg.taylor))
    | some s =>
      let ws := (s.split (fun c => c == ' ' || c == ',')).filter (!·.isEmpty) |>.map (·.toString)
      let ns := ws.filterMap String.toNat?
      unless ns.length == k && ws.length == k do
        throwError "interval_grid: (orders := \"{s}\") needs {k} numbers (one per disjunct)"
      pure ns.toArray
  if cfg.kernel && ords.any (· ≥ 2) then
    throwError "interval_grid (kernel := true): second-order leaves are not available in the \
      kernel checker; use (orders := …) with every order ≤ 1 (and not (taylor := 2))"
  let mut atoms : Array GAtom := #[]
  for i in [0:k] do
    let (f, c, upper, _) := infos[i]!
    atoms := atoms.push { e := ← reify vars f, upper := upper, c := c, ord := ords[i]! }
  let bs ← vars.mapM (fun v => (findBounds v : MetaM (ℚ × ℚ)))
  let d := vars.size
  let envK := boxes bs.toList
  let env := envK.map toIC
  let as := atoms.toList
  let mono := cfg.mono.getD true
  let prob? := problemTextV as env ds cfg.split
  let depth := if cfg.depth == 0 then min 1000 (30 * ds) else cfg.depth
  let asE := atoms.toList.map fun a =>
    mkApp4 (mkConst ``GAtom.mk) (iexprToExpr a.e) (toExpr a.upper) (toExpr a.c) (toExpr a.ord)
  let asLE ← mkListLit (mkConst ``GAtom) asE
  let bsE := toExpr bs.toList
  let xsE ← mkListLit (mkConst ``Real) vars.toList
  if let some p := cfg.export? then
    let some prob := prob? | throwError "interval_grid: no problem file for this goal: it uses a \
      registered extension function (not in the tool), or its tape is longer than {maxTapeLen} \
      instructions (the checker's limit; split the goal or simplify the expression)"
    let path ← relPath p
    writeAtomic path prob
    -- the problem as Lean source, for generated proofs (grid/campaign_lean.py, docs/Campaign.md)
    let mut asSrc : Array String := #[]
    for a in as do
      match iexprSrc a.e with
      | .ok s => asSrc := asSrc.push s!"\{ e := {s}, upper := {a.upper}, c := {ratSrc a.c}, ord := {a.ord} }"
      | .error m => throwError "interval_grid: {m}"
    let bsSrc := ", ".intercalate (bs.toList.map fun (a, b) => s!"({ratSrc a}, {ratSrc b})")
    writeAtomic (path.toString ++ ".lean.txt")
      s!"-- problem written by interval_grid (export := ...), format 4; fnv {hexU64 (fnv prob)}\n\
        as : [{", ".intercalate asSrc.toList}]\nbs : [{bsSrc}]\nd : {ds}\n"
    throwError "interval_grid: wrote {path} and {path}.lean.txt (format 4, fnv {hexU64 (fnv prob)}); \
      search it with realfp-grid prove {path} -o CERT [--no-mono], then (cert := \"CERT\"), or \
      run a campaign (docs/Campaign.md)"
  if cfg.explore then
    throwError "interval_grid: (explore := true) is not available for disjunctions / (mono := true)"
  if let some thm := cfg.use? then
    let h ← mkConstWithFreshMVarLevels thm
    let lem ← mkAppOptM ``RealFP.Grid.useV #[asLE, none, bsE, none, h]
    let ty ← inferType lem
    let .forallE _ hasT b1 _ := ty
      | throwError "interval_grid: {thm} is not `∀ xs, InBoxes xs bs → AnyHolds as xs`"
    let .forallE _ hbsT _ _ := b1 | throwError "interval_grid: internal (useV)"
    let saved ← getGoals
    let mut eqs := #[]
    for (t, what) in [(hasT, "atoms"), (hbsT, "boxes")] do
      let m ← mkFreshExprMVar (← instantiateMVars t)
      setGoals [m.mvarId!]
      try evalTactic (← `(tactic| first | rfl | decide +kernel))
      catch _ => throwError "interval_grid: {thm} is about another {what}:{indentExpr (← instantiateMVars t)}"
      eqs := eqs.push (← instantiateMVars m)
    let hxsM ← mkFreshExprMVar (mkApp2 (mkConst ``InBoxes) xsE bsE)
    setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
    let pf := mkAppN lem (eqs ++ #[xsE, ← instantiateMVars hxsM])
    closeDisj pf xsE asE (infos.toList.map (·.2.2.2))
    return
  let asStr ← ppExpr asLE
  let key := match prob? with
    | some p => hexU64 (fnv (p ++ s!"mono {mono}"))
    | none => hexU64 (fnv s!"{bs.toList} {asStr} {mono}{if cfg.split == 1 then " split widest" else ""}")
  let mut hex? : Option String := none
  let mut how := ""
  let certPath? ← certFile? cfg key
  if let some cp := certPath? then
    if ← cp.pathExists then
      match ← (readCert cp).toBaseIO with
      | .ok (kk, line) =>
        -- the tactic's own cache key, or the plain problem fnv of a `realfp-grid prove` output
        -- (any certificate is checked below, so the key only guards against stale files)
        let toolKey := prob?.map fun p => hexU64 (fnv p)
        if (kk == some key || (toolKey.isSome && kk == toolKey)) && !line.isEmpty then
          hex? := some line; how := s!"cache {cp}"
        else logInfo m!"interval_grid: {cp} was made for another problem (fnv {kk}, now {key}); searching again"
      | .error err =>
        if cfg.cert.isSome then throwError "interval_grid: {err}"
        logInfo m!"interval_grid: {err}; searching again"
  if hex?.isNone then collectStop cfg key prob?
  let t0 ← IO.monoMsNow
  let mut toolErr := ""
  if hex?.isNone && cfg.tool != `none then
    if let some prob := prob? then
      if let some tool ← findTool then
        let pp := System.FilePath.mk s!"/tmp/realfp-grid-{key}.problem"
        let cp := System.FilePath.mk s!"/tmp/realfp-grid-{key}.cert"
        writeAtomic pp prob
        let (eng, tenv) := toolEngine cfg true
        let mb := if cfg.maxBoxes == 0 then 1000000000 else cfg.maxBoxes
        let args (eng : String) := #["prove", pp.toString, "-o", cp.toString, "--engine", eng,
          "--depth", toString depth, "--max-boxes", toString mb, "--face-cap", toString cfg.faceCap] ++
          (if mono then #[] else #["--no-mono"])
        let (code, out) ← runTool tool (args eng) tenv
        -- a GPU failure (exit 3, or 4: no usable GPU) is not a property of the problem: with
        -- (tool := auto) search again on the CPU threads
        let (code, out) ← if code != 0 && (code == 3 || code == 4) && cfg.tool == `auto && eng != "cpu" then do
            logInfo m!"interval_grid: realfp-grid --engine {eng} failed ({toolExitMeaning code}); \
              searching again with --engine cpu:\n{out}"
            let (c2, o2) ← runTool tool (args "cpu") tenv
            pure (c2, s!"{out}\n(then --engine cpu:)\n{o2}")
          else pure (code, out)
        if code == 0 then
          let (_, line) ← readCert cp
          hex? := some line; how := s!"realfp-grid: {out.trimAscii}"
        else if cfg.tool != `auto || code != 2 then
          -- the tool searched and ran out of budget (exit 1), or failed in a way the 10⁷-box
          -- built-in search cannot repair: stop with the tool's own message
          throwError "interval_grid: realfp-grid found no certificate ({toolExitMeaning code}). \
            This is not evidence that the statement is false: raise (maxBoxes := …), split the \
            domain, or see docs/Flyspeck.md. The tool's output:\n{out}"
        else
          toolErr := s!"\nrealfp-grid failed first ({toolExitMeaning code}):\n{out}"
          logInfo m!"interval_grid: realfp-grid failed on the format-4 problem ({toolExitMeaning code}); \
            built-in search:\n{out}"
      else if cfg.tool != `auto then
        throwError "interval_grid: (tool := {cfg.tool}) but realfp-grid was not found"
      else if cfg.fast == some true then
        logInfo m!"interval_grid (fast): realfp-grid was not found (set REALFP_GRID, put it on PATH, \
          or build grid/ with grid/build.sh); using the slow built-in search"
  if hex?.isNone then
    let mb := if cfg.maxBoxes == 0 then 10000000 else cfg.maxBoxes
    -- sequential first (small budget: small certificates for easy goals), then the top
    -- `par` levels in parallel (`Task.spawn`)
    let par := if cfg.par == 0 then 5 else cfg.par
    let r := match searchGridV as mono ds env depth (min mb 50000) cfg.faceCap (sr := cfg.split) with
      | .ok r => Except.ok r
      | .error _ => searchGridV as mono ds env depth mb cfg.faceCap par cfg.split
    match r with
    | .ok (h, st) =>
      hex? := some h
      how := s!"built-in search: {st.boxes} boxes, {st.leaves} leaves ({st.cen} centred, \
        {st.q2} second-order; per disjunct {st.perAtom.toList}), {st.mono} monotonicity nodes"
    | .error n =>
      throwError "interval_grid: no format-4 certificate within depth {depth} / {mb} boxes \
        ({n} evaluated, built-in search){toolErr}"
  let some hex := hex? | throwError "interval_grid: internal (no certificate)"
  let t1 ← IO.monoMsNow
  if let some cp := certPath? then
    if !how.startsWith "cache" then
      writeSealed cp s!"# realfp-grid certificate v4\n# problem fnv {key}\n# {how}\n{hex}\n"
  if cfg.kernel then
    -- (kernel := true): decode natively (untrusted), check the tree in the kernel (`proveVK`)
    let t := decodeGridV as ds 0 hex none env cfg.split
    let (nodes, hasQ2) := t.stats
    if hasQ2 then
      throwError "interval_grid (kernel := true): the certificate has second-order leaves \
        (orders ≤ 1 needed; a cached certificate may come from another setting)"
    let lem := mkAppN (mkConst ``RealFP.Grid.proveVK) #[asLE, bsE, vcertToExpr t]
    let .forallE _ hT _ _ ← whnfR (← inferType lem) | throwError "interval_grid: internal (lemma)"
    let hM ← mkFreshExprMVar hT
    let saved ← getGoals
    setGoals [hM.mvarId!]
    try withCurrHeartbeats (evalTactic (← `(tactic| decide +kernel)))
    catch err => throwError "interval_grid (kernel := true): the kernel check of the decoded tree \
      ({nodes} nodes) failed: {err.toMessageData}"
    let t2 ← IO.monoMsNow
    let hxsM ← mkFreshExprMVar (mkApp2 (mkConst ``InBoxes) xsE bsE)
    setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
    trace[interval] "interval_grid (kernel): {d} variable(s), {k} disjunct(s), tree of {nodes} nodes \
      ({hex.length * 4} bits, {how}, {t1 - t0} ms), kernel check {t2 - t1} ms"
    let pf := mkAppN lem #[← instantiateMVars hM, xsE, ← instantiateMVars hxsM]
    closeDisj pf xsE asE (infos.toList.map (·.2.2.2))
    return
  -- (check := auto): the GPU check for big certificates when a GPU is usable (docs/Flyspeck.md)
  let check ← if cfg.check == `auto then
      (do pure (if hex.length ≥ cfg.gpuMinHex && !cfg.noGpu && (← gpuUsable) then `gpu else `cpu))
    else pure cfg.check
  RealFP.requireNative
  withCurrHeartbeats do
  -- `(check := vpure)`: pure-Lean format-4/4c checker (`proveVPureAuto`, no C grid checker)
  -- format 4c (`(split := widest)`): `proveVR` / `proveVGpuR` with the split rule
  let lem := if check == `vpure then
      mkAppN (mkConst ``RealFP.Grid.VPure.proveVPureAuto) #[asLE, bsE, toExpr ds, toExpr cfg.split, mkStrLit hex]
    else if check == `ivTape then
      mkAppN (mkConst ``RealFP.Grid.VPure.proveVPureTapeAuto) #[asLE, bsE, toExpr ds, toExpr cfg.split, mkStrLit hex]
    else if check == `ivGpu then
      mkAppN (mkConst ``RealFP.Grid.VPure.proveVPureGpuAuto) #[asLE, bsE, toExpr ds, toExpr cfg.split, mkStrLit hex]
    else if cfg.split != 0 then
      let lemName := if check == `gpu then ``RealFP.Grid.proveVGpuR else ``RealFP.Grid.proveVR
      mkAppN (mkConst lemName) #[asLE, bsE, toExpr ds, toExpr cfg.split, mkStrLit hex]
    else
      let lemName := if check == `gpu then ``RealFP.Grid.proveVGpu else ``RealFP.Grid.proveV
      mkAppN (mkConst lemName) #[asLE, bsE, toExpr ds, mkStrLit hex]
  let .forallE _ hT _ _ ← whnfR (← inferType lem) | throwError "interval_grid: internal (lemma)"
  let hM ← mkFreshExprMVar hT
  let saved ← getGoals
  setGoals [hM.mvarId!]
  evalTactic (← `(tactic| native_decide))
  let t2 ← IO.monoMsNow
  let hxsM ← mkFreshExprMVar (mkApp2 (mkConst ``InBoxes) xsE bsE)
  setGoals [hxsM.mvarId!]; inBoxesTac; setGoals saved
  trace[interval] "interval_grid: {d} variable(s){if ds < d then s!" ({d - ds} parameter(s))" else ""}, \
    {k} disjunct(s), format-4{if cfg.split != 0 then "c" else ""} certificate {hex.length * 4} bits ({how}, {t1 - t0} ms), check {t2 - t1} ms ({check})"
  let pf := mkAppN lem #[← instantiateMVars hM, xsE, ← instantiateMVars hxsM]
  closeDisj pf xsE asE (infos.toList.map (·.2.2.2))

/-- The margin used for strict goals: `a < c` is proved as `a ≤ c - strictδ`. It is far below
one unit in the last place of any `Float`, so the checker's bound (`c - strictδ` rounded down to a
`Float`) is the largest `Float` below `c` (or `c` rounded down if `c` is not a `Float`): the check
`hi ≤ that` is exactly the strict test `hi < c`, nothing is lost. -/
def strictδ : ℚ := 1 / 2 ^ 1100

/-- The real numeral `(q : ℝ)` as an expression (`n / d`, or `-(n / d)`). -/
def realOfRat (q : ℚ) : MetaM Expr := do
  let R := mkConst ``Real
  let n ← mkAppOptM ``OfNat.ofNat #[R, mkRawNatLit q.num.natAbs, none]
  let dd ← mkAppOptM ``OfNat.ofNat #[R, mkRawNatLit q.den, none]
  let v ← mkAppM ``HDiv.hDiv #[n, dd]
  if q.num < 0 then mkAppM ``Neg.neg #[v] else return v

/-- A strict disjunct `a < b` over ℝ as a non-strict one with the margin `strictδ`:
`a ≤ c - δ` (`b = c` a rational), `c + δ ≤ b` (`a = c`), else `a - b ≤ -δ`. `none` if `P` is
not strict. -/
def strictToLe? (P : Expr) : MetaM (Option Expr) := do
  let t ← whnfR (← instantiateMVars P)
  match t.getAppFnArgs with
  | (``LT.lt, #[ty, _, a, b]) =>
    unless ← isDefEq ty (mkConst ``Real) do return none
    if let some c ← ratOf? b then return some (← mkAppM ``LE.le #[a, ← realOfRat (c - strictδ)])
    if let some c ← ratOf? a then return some (← mkAppM ``LE.le #[← realOfRat (c + strictδ), b])
    return some (← mkAppM ``LE.le #[← mkAppM ``HSub.hSub #[a, b], ← realOfRat (-strictδ)])
  | _ => return none

/-- Close `P₁ ∨ … ∨ Pₖ` (`Ps`, right-nested) from the hypothesis `h : P'₁ ∨ … ∨ P'ₖ` where each
`P'ᵢ` is `Pᵢ` or its non-strict form: case split, pick the disjunct, `linarith`. -/
partial def closeStrict (h : Name) (k : Nat) : TacticM Unit := do
  let hI := mkIdent h
  if k ≤ 1 then
    evalTactic (← `(tactic| linarith [$hI:ident]))
    return
  let h1 ← mkFreshUserName `hs
  let h2 ← mkFreshUserName `hs
  let i1 := mkIdent h1
  let i2 := mkIdent h2
  evalTactic (← `(tactic| rcases $hI:ident with $i1:ident | $i2:ident))
  let gs ← getGoals
  match gs with
  | g1 :: g2 :: rest =>
    setGoals [g1]
    evalTactic (← `(tactic| left))
    evalTactic (← `(tactic| linarith [$i1:ident]))
    setGoals [g2]
    evalTactic (← `(tactic| right))
    closeStrict h2 (k - 1)
    setGoals rest
  | _ => throwError "interval_grid: internal (strict disjunction)"

partial def gridCore (cfg : GCfg) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  -- strict disjuncts `a < b`: prove the non-strict forms (margin `strictδ`), then `linarith`
  let t0 ← whnfR (← instantiateMVars (← goal.getType))
  unless t0.isAppOf ``And do
    let Ps ← disjuncts t0
    let Ps' ← Ps.mapM fun P => do return (← strictToLe? P).getD P
    if (← Ps.zip Ps' |>.anyM fun (P, P') => return P != P') then
      let P' := Ps'.pop.foldr (fun P acc => mkApp2 (mkConst ``Or) P acc) Ps'.back!
      let hM ← mkFreshExprMVar P'
      let hn ← mkFreshUserName `hstrict
      let (_, g') ← (← goal.assert hn P' hM).intro1P
      setGoals [hM.mvarId!]
      gridCore cfg
      setGoals [g']
      g'.withContext do closeStrict hn Ps.size
      return
  let t ← whnfR (← instantiateMVars (← goal.getType))
  match t.getAppFnArgs with
  | (``And, #[_, _]) =>
    let gs ← goal.apply (mkConst ``And.intro [])
    for g in gs do
      setGoals [g]; gridCore cfg
    setGoals []
  | (``Or, #[_, _]) => proveDisj cfg (← disjuncts t)
  | (``LE.le, #[ty, _, a, b]) =>
    unless ← isDefEq ty (mkConst ``Real) do throwError "interval_grid: goal is not over ℝ"
    if cfg.v4 || !cfg.params.isEmpty || cfg.split != 0 then proveDisj cfg #[t] else proveLe cfg a b
  | (``LT.lt, _) => throwError "interval_grid: internal (strict goal not rewritten)"
  | _ => throwError "interval_grid: unsupported goal {t}; expected `f ≤ g` or `f ≥ g` over ℝ \
      (variables bounded in context), or a conjunction of these"

/-- For `(check := lean)` / `REALFP_GRID_CHECK=lean` (trust tier "Lean native"): fail unless the
compiled interval backend is pure Lean (`Interval64.Directed.backendId () = 2`, i.e. the core was
built with `IV64_BACKEND=pure` or without a C compiler), so that `lean` never silently runs the C
interval kernels. The backend is fixed when the core package is built; it cannot be changed by an
option of this tactic. -/
def checkLeanBackend : CoreM Unit := do
  let id ← Interval64.Directed.backendId ()
  unless id == 2 do
    let name ← Interval64.Directed.backendName
    throwError "interval_grid: (check := lean) needs the pure-Lean interval backend, but this build uses the C interval backend {name} (backendId {id}). Rebuild the core with IV64_BACKEND=pure (in a separate checkout), or use (check := iv) (pure-Lean checker, C interval kernels)."

/-- Fast mode, the format, the check and the cache from the tactic options, the global options
(`RealFPGrid/Options.lean`) and the environment variables (which take precedence). -/
def resolveCfg (cfg : GCfg) : CoreM GCfg := do
  let opts ← getOptions
  let envFast ← IO.getEnv "REALFP_GRID_FAST"
  let fast := cfg.fast.getD (match envFast with
    | some v => v == "1" || v == "true"
    | none => realfp.grid.fast.get opts)
  let check0 := if cfg.check == `default then (if fast then `auto else `cpu) else cfg.check
  let ov := match ← IO.getEnv "REALFP_GRID_CHECK" with
    | some v => v
    | none => realfp.grid.check.get opts
  let check ← match ov with
    | "" => pure check0
    | "cpu" | "c" => pure `cpu
    | "gpu" => pure `gpu
    | "auto" => pure `auto
    | "vpure" | "iv" | "lean" => pure `vpure
    | "iv-tape" | "iv_tape" => pure `ivTape
    | "iv-gpu" | "iv_gpu" => pure `ivGpu
    | v => throwError "interval_grid: realfp.grid.check / REALFP_GRID_CHECK must be cpu (c), gpu, auto, vpure (iv), iv-tape, iv-gpu or lean, not {v}"
  -- `lean` (trust tier "Lean native"): the pure-Lean checker AND the pure-Lean interval backend
  let wantLean := ov == "lean" || (ov == "" && cfg.leanCheck)
  if wantLean then checkLeanBackend
  let useAnyHolds ← match cfg.use? with
    | none => pure false
    | some thm =>
      match (← getEnv).find? thm with
      | some info =>
        let rec retName : Expr → Name
          | .forallE _ _ b _ => retName b
          | e => e.getAppFn.constName?.getD Name.anonymous
        pure (retName info.type == ``RealFP.Grid.AnyHolds)
      | none => pure false
  let useV4 := (fast && !cfg.explore && cfg.use?.isNone) || useAnyHolds ||
    cfg.mono == some true || !cfg.params.isEmpty || cfg.split != 0 || cfg.kernel ||
    (cfg.check != `default && cfg.check != `cpu) ||
    ((check == `vpure || check == `ivTape || check == `ivGpu) && !cfg.explore && cfg.use?.isNone)
  let dir := match ← IO.getEnv "REALFP_GRID_CACHE" with
    | some v => v
    | none => realfp.grid.cacheDir.get opts
  let collect := (← IO.getEnv "REALFP_GRID_COLLECT").any (· != "0")
  let dir := if dir.isEmpty && (fast || collect) then ".realfp-grid-cache" else dir
  let cacheDir : Option System.FilePath := if dir.isEmpty then none else some (System.FilePath.mk dir)
  let minHex := realfp.grid.gpuMinHex.get opts
  let noGpu := (← IO.getEnv "REALFP_NO_GPU").isSome || realfp.grid.noGpu.get opts
  let cfg := { cfg with fast := some fast }
  let cfg := { cfg with check := check }
  let cfg := { cfg with v4 := useV4 }
  let cfg := { cfg with cacheDir? := cacheDir }
  let cfg := { cfg with collect := collect }
  let cfg := { cfg with noGpu := noGpu }
  return { cfg with gpuMinHex := minHex }

/-- Introduce the variables, normalise the hypotheses, prove. -/
def runGrid (cfg : GCfg) : TacticM Unit := do
  let cfg ← resolveCfg cfg
  liftMetaTactic fun g => do
    let (_, g) ← g.introNP (getIntrosSize (← instantiateMVars (← g.getType)))
    return [g]
  evalTactic (← `(tactic| try simp only [Set.mem_Icc, Set.mem_Ioo, Set.mem_Ico, Set.mem_Ioc,
    ge_iff_le, gt_iff_lt] at *))
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  -- (param := c) for a global constant `c` (e.g. a root known only by an enclosure): generalize
  -- it to a local variable, so that its bounds in the context become a parameter's bounds
  let mut ps : Array Name := #[]
  for n in cfg.params do
    if ((← (← getMainGoal).getDecl).lctx.findFromUserName? n).isSome then ps := ps.push n; continue
    let c ← try realizeGlobalConstNoOverload (mkIdent n)
      catch _ => throwError "interval_grid: (param := {n}): no local variable or constant {n}"
    let x := Name.mkSimple s!"{c.toString.replace "." "_"}_param"
    let cI := mkIdent c
    let xI := mkIdent x
    evalTactic (← `(tactic| generalize $cI:ident = $xI:ident at *))
    ps := ps.push x
  let cfg := { cfg with params := ps }
  gridCore cfg

/-- `interval_grid` (options in any order): `(cert := "file")`, `(tool := auto|none|cpu|gpu|gpu32|gpu64)`,
`(depth := n)`, `(maxBoxes := n)`, `(explore := true)`, `(export := "file")`, `(use := thm)`,
`(taylor := true | 1 | 2)`, `(mono := …)`, `(orders := "…")`, `(check := cpu | c | gpu | auto | vpure | iv | lean)`,
`(fast := true)`, `(param := x)`, `(split := rotate | widest)`, `(kernel := true)`.
See the module docstring and `docs/GPU.md`. -/
syntax (name := intervalGridTac) "interval_grid" (ppSpace gridOpt)* : tactic

def parseOpts (opts : Array Syntax) : CoreM GCfg := do
  let mut cfg : GCfg := {}
  for o in opts do
    let k := if o[1].isIdent then o[1].getId else Name.mkSimple o[1].getAtomVal
    let v := o[3]
    if k == `depth then cfg := { cfg with depth := v.isNatLit?.getD 0 }
    else if k == `maxBoxes then cfg := { cfg with maxBoxes := v.isNatLit?.getD 0 }
    else if k == `tool then
      let t := v.getId
      unless [`auto, `none, `cpu, `gpu, `gpu32, `gpu64].contains t do
        throwErrorAt o "interval_grid: (tool := auto | none | cpu | gpu | gpu32 | gpu64)"
      cfg := { cfg with tool := t }
    else if k == `cert then
      let some s := v.isStrLit? | throwErrorAt o "interval_grid: (cert := \"file\")"
      cfg := { cfg with cert := some s }
    else if k == `export then
      let some s := v.isStrLit? | throwErrorAt o "interval_grid: (export := \"file\")"
      cfg := { cfg with export? := some s }
    else if k == `explore then cfg := { cfg with explore := v.getId != `false }
    else if k == `taylor then
      cfg := { cfg with taylor := match v.isNatLit? with
        | some n => n
        | none => if v.getId == `false then 0 else 1 }
    else if k == `mono then cfg := { cfg with mono := some (v.getId != `false) }
    else if k == `check then
      let t := if o.getNumArgs == 7 then Name.mkSimple s!"{o[3].getId}-{o[5].getId}" else v.getId
      unless [`cpu, `c, `gpu, `auto, `vpure, `iv, `lean,
              `«iv-tape», `iv_tape, `«iv-gpu», `iv_gpu].contains t do
        throwErrorAt o "interval_grid: (check := cpu | c | gpu | auto | vpure | iv | iv-tape | iv-gpu | lean)"
      -- aliases: `c` = `cpu` (C checker), `iv` = `lean` = `vpure` (pure-Lean checker); `lean`
      -- additionally requires the pure-Lean interval backend (`checkLeanBackend`)
      if t == `lean then cfg := { cfg with leanCheck := true }
      let t := if t == `c then `cpu
        else if t == `iv || t == `lean then `vpure
        else if t == `«iv-tape» || t == `iv_tape then `ivTape
        else if t == `«iv-gpu» || t == `iv_gpu then `ivGpu
        else t
      cfg := { cfg with check := t }
    else if k == `fast then cfg := { cfg with fast := some (v.getId != `false) }
    else if k == `par then cfg := { cfg with par := v.isNatLit?.getD 0 }
    else if k == `faceCap then cfg := { cfg with faceCap := v.isNatLit?.getD 128 }
    else if k == `orders then
      let some s := v.isStrLit? | throwErrorAt o "interval_grid: (orders := \"2 0 1\")"
      cfg := { cfg with orders := some s }
    else if k == `use then cfg := { cfg with use? := some (← realizeGlobalConstNoOverloadWithInfo v) }
    else if k == `param then
      unless v.isIdent do throwErrorAt o "interval_grid: (param := x) with a variable or constant x"
      cfg := { cfg with params := cfg.params.push v.getId }
    else if k == `kernel then cfg := { cfg with kernel := v.getId != `false }
    else if k == `split then
      let t := v.getId
      unless [`rotate, `widest].contains t do throwErrorAt o "interval_grid: (split := rotate | widest)"
      cfg := { cfg with split := if t == `widest then 1 else 0 }
    else throwErrorAt o "interval_grid: unknown option {k} (expected cert, tool, depth, maxBoxes, \
      explore, export, use, taylor, mono, orders, faceCap, par, check, fast, param, split, kernel)"
  return cfg

@[tactic intervalGridTac] def evalIntervalGrid : Tactic := fun stx => do
  runGrid (← parseOpts stx[1].getArgs)

/-- `#grid_export "file.problem" : statement` writes the problem file for `realfp-grid` and its
Lean source (`file.problem.lean.txt`, for `grid/gen_lean.py`), without proving anything. -/
syntax (name := gridExportCmd) "#grid_export " str " : " term : command

open Command in
@[command_elab gridExportCmd] def elabGridExport : CommandElab := fun stx => liftTermElabM do
  let some p := stx[1].isStrLit? | throwError "#grid_export: expected a file name"
  let ty ← Term.elabType stx[3]
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let g ← mkFreshExprMVar ty
  try
    discard <| Tactic.run g.mvarId! (runGrid { export? := some p, fast := some false })
  catch ex =>
    let msg ← ex.toMessageData.toString
    if msg.startsWith "interval_grid: wrote" then logInfo m!"{msg}" else throw ex

/-- `#grid_export_taylor "file.problem" : statement`: as `#grid_export`, for a format-2
(`taylor := true`, centred-form leaves) problem file. -/
syntax (name := gridExportTCmd) "#grid_export_taylor " str " : " term : command

open Command in
@[command_elab gridExportTCmd] def elabGridExportT : CommandElab := fun stx => liftTermElabM do
  let some p := stx[1].isStrLit? | throwError "#grid_export_taylor: expected a file name"
  let ty ← Term.elabType stx[3]
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let g ← mkFreshExprMVar ty
  try
    discard <| Tactic.run g.mvarId! (runGrid { export? := some p, taylor := 1, fast := some false })
  catch ex =>
    let msg ← ex.toMessageData.toString
    if msg.startsWith "interval_grid: wrote" then logInfo m!"{msg}" else throw ex

/-- `#grid_export_taylor2 "file.problem" : statement`: as `#grid_export`, for a format-3
(`taylor := 2`, second-order leaves) problem file. -/
syntax (name := gridExportQCmd) "#grid_export_taylor2 " str " : " term : command

open Command in
@[command_elab gridExportQCmd] def elabGridExportQ : CommandElab := fun stx => liftTermElabM do
  let some p := stx[1].isStrLit? | throwError "#grid_export_taylor2: expected a file name"
  let ty ← Term.elabType stx[3]
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let g ← mkFreshExprMVar ty
  try
    discard <| Tactic.run g.mvarId! (runGrid { export? := some p, taylor := 2, fast := some false })
  catch ex =>
    let msg ← ex.toMessageData.toString
    if msg.startsWith "interval_grid: wrote" then logInfo m!"{msg}" else throw ex

end RealFP.Grid.Tac
