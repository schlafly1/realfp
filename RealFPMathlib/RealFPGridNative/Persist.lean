/-! # RealFP.Grid: crash-safe certificate files (Lean side, `docs/Campaign.md`)

The `interval_grid` tactic writes problem files and cached certificates. These helpers make
those writes crash-safe and checkable, in the same format as the `realfp-grid` tool
(`grid/src/persist.hpp`):

* `writeAtomic`: write `p.tmp.<pid>`, fsync, rename over `p`, fsync the directory. A reader (or a
  concurrent `lake build`) sees the old file or the complete new one, never a torn file.
* `writeSealed`: the text plus a trailer line `# sha256 <hex>` (the SHA-256 of every byte before
  it), and the sidecar `p.sha256` (`sha256sum` format).
* `sealStatus`: checks the trailer of a file's text (`none` = an old file without a trailer).

The trailer is a comment line, so every reader that takes the first line not starting with `#`
(`grid_hex%`, `readCert`, `grid/gen_lean.py`) reads sealed and old files alike. Nothing here is
used by any proof: certificates are re-checked by Lean (`native_decide`) whatever their file. -/

namespace RealFP.Grid

/-- SHA-256 of the first `n` bytes of `b` (64 lower-case hex digits; `c/grid_persist.c`). -/
@[extern "rfg_sha256_hex"]
opaque sha256Prefix (b : @& ByteArray) (n : @& Nat) : String

def sha256Hex (b : ByteArray) : String := sha256Prefix b b.size

/-- `fsync` a file (`dir = 0`) or a directory (`dir = 1`). -/
@[extern "rfg_fsync_path"]
opaque fsyncPath (p : @& String) (dir : UInt8) : IO Bool

/-- Replace `p` by `s` atomically (tmp file, fsync, rename, fsync the directory). -/
def writeAtomic (p : System.FilePath) (s : String) : IO Unit := do
  let tmp := System.FilePath.mk s!"{p}.tmp.{← IO.Process.getPID}"
  IO.FS.writeFile tmp s
  let _ ← fsyncPath tmp.toString 0
  IO.FS.rename tmp p
  let _ ← fsyncPath ((p.parent.getD ".").toString) 1

/-- `s` (ending in a newline) followed by the trailer line `# sha256 <hex>`. -/
def sealText (s : String) : String :=
  let b := if s.endsWith "\n" then s else s ++ "\n"
  b ++ s!"# sha256 {sha256Hex b.toUTF8}\n"

/-- Write a sealed file and its `.sha256` sidecar (both atomically). -/
def writeSealed (p : System.FilePath) (body : String) : IO Unit := do
  let t := sealText body
  writeAtomic p t
  writeAtomic (System.FilePath.mk s!"{p}.sha256") s!"{sha256Hex t.toUTF8}  {p.fileName.getD p.toString}\n"

/-- The trailer check of a file's text: `some true` (sealed, digest matches), `some false`
(a trailer that does not match: a corrupt or truncated file), `none` (no trailer: an old file). -/
def sealStatus (txt : String) : Option Bool :=
  let b := txt.toUTF8
  -- the start of the last line
  let n := b.size
  let e := if n > 0 && b.get! (n - 1) == 10 then n - 1 else n
  let s := Id.run do
    let mut i := e
    while i > 0 && b.get! (i - 1) != 10 do i := i - 1
    return i
  let last := String.fromUTF8! (b.extract s e)
  if last.startsWith "# sha256 " then
    some (e < n && (last.drop 9).toString.trimAscii.toString == sha256Prefix b s)
  else none

end RealFP.Grid
