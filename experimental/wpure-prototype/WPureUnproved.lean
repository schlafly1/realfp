import RealFPGridX.WPure

/-! # Unproved prototype theorems about `checkGridWPure` (experimental, not built by Lake or CI)

Moved out of `RealFPMathlib/RealFPGridX/WPure.lean` so that the library has no `sorry`. Both theorems are
superseded by `proveWPure_valid` (RealFPGridXSound/WPureValid.lean), and `checkGridWPure_eq` as stated is not
provable (docs/PURE_LEAN.md, "Proof status"). Kept for reference only; nothing imports this file. -/

open Interval64 Interval64.KF

namespace RealFP.Grid.WPure

/-! ### The theorem (UNPROVED) -/

/-- **UNPROVED (prototype).** The pure checker computes the specification. This is the only `sorry` of the module.
Proof plan: docs/PURE_LEAN.md, "Prototype: a pure-Lean checker for the W grid format". -/
theorem checkGridWPure_eq [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) : checkGridWPure D l0 hex env = checkGridW P Ts l0 hex env := by
  sorry -- UNPROVED: see the proof plan

/-- Soundness of the pure checker w.r.t. the specification (from the equality above). -/
theorem checkGridWPure_sound [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) (h : checkGridWPure D l0 hex env = true) : checkGridW P Ts l0 hex env = true := by
  rw [← checkGridWPure_eq D l0 hex env]; exact h

end RealFP.Grid.WPure
