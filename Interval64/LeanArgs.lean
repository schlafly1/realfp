/-
Run Lean outside Lake exactly the way `lake lean` runs it.

`lake lean File.lean` starts `lean` with `--setup <json>`: a JSON file that Lake computes from the
file's imports (`lake setup-file File.lean` prints it). It lists the compiled libraries to load
(`dynlibs` → `--load-dynlib`, `plugins` → `--plugin`: the C kernels, and the precompiled modules of realfp such
as the IntLP batch checker `RealFPLPNative`), and the olean files of every import. A plain `lean` that is
not given all of these runs the missing modules *interpreted* (3-4 times slower, and the extra
allocations can hit `maxHeartbeats`) or cannot find the C kernels at all.

This module reads Lake's answer and turns it into `lean` flags. It is used by the executable
`realfp-lean-args` (`lake exe realfp-lean-args File.lean`) and by the "not loaded" error message of
the tactics. Display/diagnostics only; nothing here affects proofs.
-/
import Lean.Data.Json

namespace Interval64.LeanArgs

open Lean

/-- The libraries `lake lean` loads for a file. -/
structure Flags where
  dynlibs : Array String := #[]
  plugins : Array String := #[]
  deriving Repr, Inhabited

/-- `--load-dynlib=…` flags, then `--plugin=…` flags, in Lake's order. -/
def Flags.args (f : Flags) : Array String :=
  f.dynlibs.map ("--load-dynlib=" ++ ·) ++ f.plugins.map ("--plugin=" ++ ·)

private def strOrPath (j : Json) : Except String String :=
  match j.getStr? with
  | .ok s => .ok s
  | .error _ => j.getObjValAs? String "path"

private def libs (j : Json) (key : String) : Except String (Array String) :=
  match j.getObjVal? key with
  | .error _ => .ok #[]
  | .ok v => do (← v.getArr?).mapM strOrPath

/-- The flags in the JSON of `lake setup-file`. -/
def ofSetupJson (j : Json) : Except String Flags := do
  return { dynlibs := ← libs j "dynlibs", plugins := ← libs j "plugins" }

/-- The `lake` executable: `$LAKE` (set by `lake env`, `lake exe`, `lake lean`), else `lake`. -/
def lakeCmd : IO String := do
  match ← IO.getEnv "LAKE" with
  | some c => if c.isEmpty then return "lake" else return c
  | none => return "lake"

/-- Run `lake setup-file <file>` (builds the imports of the file when needed) in directory
`cwd?` and parse its JSON answer. -/
def setupJson (file : String) (cwd? : Option String := none) : IO (Except String Json) := do
  let out ← try
      IO.Process.output { cmd := ← lakeCmd, args := #["setup-file", file], cwd := cwd?.map System.FilePath.mk }
    catch e => return .error s!"could not run lake ({e})"
  if out.exitCode != 0 then
    let msg := (out.stderr.trimAscii.toString.splitOn "\n").getLast?.getD ""
    return .error s!"`lake setup-file {file}` failed (exit code {out.exitCode}): {msg}"
  -- the JSON is the last line that looks like an object (build logs may come first)
  let some line := (out.stdout.splitOn "\n").reverse.find? (·.startsWith "{")
    | return .error "`lake setup-file` printed no JSON"
  return Json.parse line

/-- The flags for a file, from Lake. -/
def flagsOfFile (file : String) (cwd? : Option String := none) : IO (Except String Flags) := do
  match ← setupJson file cwd? with
  | .error e => return .error e
  | .ok j => return ofSetupJson j

/-- A command-line word, single-quoted for a POSIX shell when it needs it. -/
def shellQuote (s : String) : String :=
  if s.toList.all (fun c => c.isAlphanum || "-_./=:+,@%".toList.contains c) then s
  else "'" ++ s.replace "'" "'\\''" ++ "'"

/-- The flags as one line for a POSIX shell. -/
def Flags.line (f : Flags) : String := " ".intercalate (f.args.toList.map shellQuote)

end Interval64.LeanArgs
