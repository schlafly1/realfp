/-
Trust switch shared by realfp's tactics.

By default every Boolean certificate check is closed by `decide +kernel`: the Lean kernel
evaluates the check, and the theorem depends only on `propext`, `Classical.choice`,
`Quot.sound`. With `set_option realfp.native true` (or `realfp (trust := native)`), the checks
are closed by `native_decide` instead: faster for large certificates, but the proof then also
trusts the Lean compiler and the compiled code (`#print axioms` shows a `native_decide` axiom).
-/
import Lean
import Interval64.NativeLoad

open Lean Elab Tactic

register_option realfp.native : Bool := {
  defValue := false
  descr := "realfp tactics: close certificate checks with `native_decide` (trusts the compiler) \
    instead of `decide +kernel` (default, kernel-only)" }

namespace RealFP

/-- Close `b = true` by `eagerReduce (Eq.refl true)` in an auxiliary theorem: the kernel
evaluates the check with eager (call-by-value) reduction, which avoids re-evaluating shared
intermediate results (about 2× faster than `decide +kernel` on the Taylor-model quadrature at 128). Only the
kernel checks the term; on failure we fall back to `decide +kernel` for its diagnostics. -/
def kernelEager : TacticM Unit := do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let rf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``eagerReduce [Level.zero]) ty rf
  try
    let pf' ← Meta.mkAuxTheorem ty pf
    g.assign pf'
    replaceMainGoal []
  catch _ =>
    evalTactic (← `(tactic| decide +kernel))

/-- Close the main goal `check = true` with `decide +kernel`, or `native_decide` when
`realfp.native` is set. -/
def closeCheck : TacticM Unit := do
  if realfp.native.get (← getOptions) then
    evalTactic (← `(tactic| native_decide))
  else
    evalTactic (← `(tactic| decide +kernel))

/-- As `closeCheck`, but the kernel path uses `kernelEager`. -/
def closeCheckEager : TacticM Unit := do
  if realfp.native.get (← getOptions) then
    evalTactic (← `(tactic| native_decide))
  else
    -- uses the surrounding declaration's `maxHeartbeats` (raise it for a large kernel check)
    kernelEager


/-- Run `k` with the trust option given by an identifier (`kernel` or `native`); `inherit`
(the tactics' default when no `trust` option is given) keeps the current `realfp.native`. -/
def withTrust {α} (v : Name) (k : TacticM α) : TacticM α := do
  if v == `inherit then return ← k
  let native ← match v with
    | `kernel => pure false
    | `native => pure true
    | _ => throwError "trust must be `kernel` (default) or `native`, got `{v}`"
  withOptions (fun o => realfp.native.set o native) k

open Meta in
unsafe def requireNativeImpl : MetaM Unit := do
  match (← getEnv).evalConst (IO Bool) (← getOptions) ``Interval64.NativeLoad.nativeOk with
  | .ok act => let _ ← act; pure ()
  | .error err =>
    let file ← getFileName
    let how ← match ← Interval64.NativeLoad.leanFlags file with
      | some (f, true) =>
        pure s!" With plain `lean`, run it inside `lake env` as: lean {f} {file}  (these are exactly the \
          flags of `lake lean`; `lake exe realfp-lean-args {file}` prints them)."
      | some (f, false) =>
        pure s!" With plain `lean`, load these libraries (a best guess; `lake exe realfp-lean-args {file}` \
          prints the exact flags): {f}"
      | none =>
        pure s!" With plain `lean`, run `lake exe realfp-lean-args {file}` to print the flags it needs."
    let first := (toString err).splitOn "\n" |>.headD ""
    throwError m!"realfp: the compiled realfp code (C kernels) is not loaded in this Lean \
      process, so the certificate search cannot run ({first}). Run Lean through Lake: the \
      editor, `lake build`, or `lake lean {file}` (not `lake env lean`).{how}"

/-- Fail with a clear message (instead of aborting the process) if realfp's compiled code is
not loaded, e.g. under plain `lean` or `lake env lean`. -/
@[implemented_by requireNativeImpl]
opaque requireNative : MetaM Unit

initialize interpretedWarned : IO.Ref (Array String) ← IO.mkRef #[]

/-- Warn (once per library and process) when the library `lib<stem>.so` of a precompiled realfp
module is not loaded although the core's own compiled code is: the module then runs
*interpreted* (3-4 times slower for the LP batch checker, and its extra allocations can exceed
`maxHeartbeats`). This is what happens under plain `lean` / `lake env lean` given only the two
flags of the old advice. No warning where this cannot be told (not Linux) or in the pure-Lean
build (no compiled code at all). -/
def warnIfInterpreted (stem what : String) : CoreM Unit := do
  if (← interpretedWarned.get).contains stem then return
  let some core ← Interval64.NativeLoad.libLoaded? "realfp__core_Interval64" | return
  let some here ← Interval64.NativeLoad.libLoaded? stem | return
  if core && !here then
    interpretedWarned.modify (·.push stem)
    let file ← getFileName
    logWarning m!"realfp: {what} runs interpreted: its compiled library lib{stem}.so is not loaded in \
      this Lean process (plain `lean` / `lake env lean` without all the flags of `lake lean`). \
      Expect it to be 3-4 times slower; large batches can hit the heartbeat limit. Use \
      `lake lean {file}`, or give plain `lean` the flags printed by `lake exe realfp-lean-args {file}`."

end RealFP
