/-
Diagnostics for running realfp outside Lake.

`lake build`, `lake lean` and the editor start `lean` with realfp's compiled code loaded
(`--load-dynlib` for the C kernels and the precompiled realfp libraries, `--plugin` for the precompiled modules
of the core). Plain `lean` and `lake env lean` do not, and the first call of a C kernel fails with
"Could not find native implementation of external declaration …" (inside a tactic this can
abort the whole process). `nativeOk` is a cheap probe the tactics evaluate first (through
`evalConst`, which turns the failure into an ordinary error). `leanFlags` asks Lake for the exact
flags (`lake setup-file`, see `Interval64.LeanArgs` and `lake exe realfp-lean-args`).
Loading only some of the libraries is worse than it looks: the checks then run *interpreted*
(3-4 times slower, and they can hit `maxHeartbeats`); `libLoaded?` lets a tactic notice.
Display/diagnostics only; nothing here affects proofs.
-/
import Interval64.Directed
import Interval64.LeanArgs

namespace Interval64.NativeLoad

/-- Calls a C kernel; evaluating it fails if the compiled code is not loaded. -/
def nativeOk : IO Bool := Interval64.Directed.backendOk ()

/-- Shared-library file name on this platform. -/
def sharedLib (stem : String) : String :=
  if System.Platform.isWindows then s!"{stem}.dll"
  else if System.Platform.isOSX then s!"lib{stem}.dylib"
  else s!"lib{stem}.so"

/-- The directories `<pkg>/.lake/build/lib` next to the `LEAN_PATH` entries. -/
def libDirs : IO (Array System.FilePath) := do
  let some lp ← IO.getEnv "LEAN_PATH" | return #[]
  let sep := if System.Platform.isWindows then ";" else ":"
  let mut out := #[]
  for entry in lp.splitOn sep do
    if entry.isEmpty then continue
    if let some dir := (System.FilePath.mk entry).parent then out := out.push dir
  return out

/-- Best-effort flags without Lake: the realfp libraries found next to the `LEAN_PATH` entries
(`librealfp__core_*` as `--plugin`, the other `lib*` files as `--load-dynlib`; test libraries skipped).
`none` if there are none. `lake exe realfp-lean-args File.lean` is exact; this is the fallback when
Lake cannot be run. -/
def loadFlags : IO (Option String) := do
  let ext := if System.Platform.isWindows then "dll" else if System.Platform.isOSX then "dylib" else "so"
  let mut dyn : Array String := #[]
  let mut plug : Array String := #[]
  for dir in ← libDirs do
    if !(← (dir / sharedLib "leaninterval64").pathExists) then continue
    for e in (← dir.readDir) do
      let n := e.fileName
      if e.path.extension != some ext || !(n.startsWith "lib" || System.Platform.isWindows) then continue
      if (n.splitOn "Test").length > 1 || (n.splitOn "CSpec").length > 1 then continue
      -- module plugins of the core package `realfp_core` (Lake writes `_` in a package name as `__`)
      if n.startsWith "librealfp__core_" || (System.Platform.isWindows && n.startsWith "realfp__core_") then
        plug := plug.push e.path.toString
      -- leftovers of the old package name `interval64` (before the rename) are not loaded
      else if n.startsWith "libinterval64_" || (System.Platform.isWindows && n.startsWith "interval64_") then
        continue
      else dyn := dyn.push e.path.toString
  if dyn.isEmpty && plug.isEmpty then return none
  -- the C kernels first (the other libraries link against them)
  let isKernels (a : String) := (a.splitOn "libleaninterval64").length > 1
  let dynSorted := dyn.qsort fun a b => isKernels a && !isKernels b
  return some (LeanArgs.Flags.line { dynlibs := dynSorted, plugins := plug })

/-- The exact flags for `file` as `lake lean file` passes them (from `lake setup-file`; `$LAKE`
or `lake` on the `PATH`), else the best-effort `loadFlags`. The second component says which. -/
def leanFlags (file : String) : IO (Option (String × Bool)) := do
  match ← LeanArgs.flagsOfFile file with
  | .ok f =>
    if f.dynlibs.isEmpty && f.plugins.isEmpty then return (← loadFlags).map (·, false)
    else return some (f.line, true)
  | .error _ => return (← loadFlags).map (·, false)

/-- The text of `/proc/self/maps` (Linux), else `none`. -/
def mapsText : IO (Option String) := do
  let p : System.FilePath := "/proc/self/maps"
  try
    if System.Platform.isWindows || !(← p.pathExists) then return none
    return some (← IO.FS.readFile p)
  catch _ => return none

/-- Is the shared library `lib<stem>.so` mapped into this process? `none` when that cannot be
told (not Linux). -/
def libLoaded? (stem : String) : IO (Option Bool) := do
  let some t ← mapsText | return none
  return some ((t.splitOn (sharedLib stem)).length > 1)

end Interval64.NativeLoad
