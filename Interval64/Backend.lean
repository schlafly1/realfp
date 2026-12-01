/-
Backend selection: C kernels or pure Lean.

`@[iv64_by cImpl]` attaches the C kernel `cImpl` to a definition with `@[implemented_by]`,
exactly as before, **unless** the library is built with the option `iv64.pure`
(`lake build -Kbackend=pure`, or automatically when `lakefile.lean` finds no working C
compiler; it passes `-Dweak.iv64.pure=true` to Lean). In that case the C symbol is not used:

* `@[iv64_by cImpl]` does nothing, so the logical (specification) body of the definition is
  what runs; and
* `@[iv64_by cImpl leanImpl]` attaches the Lean function `leanImpl` (a faster Lean
  implementation of the same specification) with `@[implemented_by]`.

The definition's logical body (what the kernel sees, and what every theorem is about) is the same
in both modes, so all theorems are unchanged.
`native_decide` trusts the compiled code, as with any `@[implemented_by]`: here either
the C kernel or the (differentially tested) Lean implementation.
-/
import Lean.Attributes
import Lean.Compiler.ImplementedByAttr
import Lean.Elab.InfoTree

open Lean

/-- Build without C: `iv64_by` ignores the C kernels (set by `lakefile.lean`). -/
initialize iv64Pure : Lean.Option Bool ← do
  -- Guarded: with `precompileModules` this initializer can run once per loaded library.
  try
    Lean.Option.register `iv64.pure {
      defValue := false
      descr := "realfp: use the pure-Lean kernels instead of the C kernels" }
  catch _ =>
    pure { name := `iv64.pure, defValue := false }

/-- `@[iv64_by cImpl]` / `@[iv64_by cImpl leanImpl]`; see the module documentation. -/
syntax (name := iv64By) "iv64_by " ident (ppSpace ident)? : attr

/-- `@[iv64_pure leanImpl]`: only in the pure-Lean build, attach the Lean function `leanImpl`
    with `@[implemented_by]` (the definition's own body, which calls a C kernel, is then not
    compiled). Does nothing in the C build. -/
syntax (name := iv64Pure') "iv64_pure " ident : attr

initialize do
  try
    registerBuiltinAttribute {
      name := `iv64Pure'
      descr := "pure-Lean build only: implemented_by the given Lean function"
      applicationTime := .afterTypeChecking
      add := fun decl stx _ => do
        if iv64Pure.get (← getOptions) then
          let fn ← withoutExporting <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo stx[1]
          setImplementedBy decl fn
    }
  catch _ => pure ()

initialize do
  try
    registerBuiltinAttribute {
      name := `iv64By
      descr := "implemented_by the C kernel, or (pure-Lean build) by the Lean implementation"
      applicationTime := .afterTypeChecking
      add := fun decl stx _ => do
        let arg? : Option Syntax :=
          if iv64Pure.get (← getOptions) then stx[2].getOptional? else some stx[1]
        match arg? with
        | none => pure ()
        | some id =>
          let fn ← withoutExporting <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
          setImplementedBy decl fn
    }
  catch _ => pure ()
