/-
`lake exe realfp-lean-args` — print the `lean` flags that `lake lean` uses (docs/GETTING_STARTED.md,
"Plain lean"). Built from the core package; works in any Lake project that requires realfp.

  lake exe realfp-lean-args File.lean        -- the --load-dynlib / --plugin flags for File.lean
  lake exe realfp-lean-args --json File.lean -- Lake's whole setup JSON, for `lean --setup`
  lake exe realfp-lean-args --import RealFPMathlib.LP.BatchTactic   -- the flags for some imports
  lake exe realfp-lean-args --dir DIR ...    -- run in the Lake project DIR

then, in the project directory:  `lake env lean $(lake -q exe realfp-lean-args File.lean) File.lean`
-/
import Interval64.LeanArgs

open Interval64.LeanArgs

def usage : String :=
  "usage: lake exe realfp-lean-args [--json] [--dir DIR] (File.lean | --import Module ...)\n\
   Prints the lean flags (--load-dynlib=..., --plugin=...) that `lake lean File.lean` passes."

structure Opts where
  json : Bool := false
  dir : Option String := none
  imports : Array String := #[]
  file : Option String := none

partial def parseArgs (o : Opts) : List String → Except String Opts
  | [] => .ok o
  | "--json" :: r => parseArgs { o with json := true } r
  | "--dir" :: d :: r => parseArgs { o with dir := some d } r
  | "--import" :: m :: r => parseArgs { o with imports := o.imports.push m } r
  | ("-h" :: _) | ("--help" :: _) => .error ""
  | a :: r =>
    if a.startsWith "-" then .error s!"unknown option {a}"
    else if o.file.isSome then .error "only one file"
    else parseArgs { o with file := some a } r

def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs {} args with
    | .ok o => pure o
    | .error e => do
      if e != "" then IO.eprintln s!"realfp-lean-args: {e}"
      IO.eprintln usage
      return (if e == "" then 0 else 2)
  if o.file.isNone && o.imports.isEmpty then
    IO.eprintln usage
    return 2
  -- for --import: a throw-away file with these imports (Lake only reads its header)
  let mut tmp : Option System.FilePath := none
  let file ← match o.file with
    | some f => pure f
    | none => do
      let (h, p) ← IO.FS.createTempFile
      h.putStr ("\n".intercalate (o.imports.toList.map ("import " ++ ·)) ++ "\n")
      h.flush
      let q : System.FilePath := ⟨p.toString ++ ".lean"⟩
      IO.FS.rename p q
      tmp := some q
      pure q.toString
  let r ← setupJson file o.dir
  if let some q := tmp then
    try IO.FS.removeFile q catch _ => pure ()
  match r with
  | .error e =>
    IO.eprintln s!"realfp-lean-args: {e}"
    return 1
  | .ok j =>
    if o.json then
      IO.println j.compress
      return 0
    match ofSetupJson j with
    | .error e => IO.eprintln s!"realfp-lean-args: unexpected setup JSON ({e})"; return 1
    | .ok f => IO.println f.line; return 0
