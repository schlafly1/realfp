import RealFPGridNative.Campaign

/-! # Prebuilt tapes for the format-4 C checker (DRAFT, N=6 minimal build)

`checkGridV`'s implementation (`checkGridVImpl`, `RealFPGridNative/Disj.lean`) rebuilds the atoms'
tapes from their `IExpr`s (`tapesV as env.length`) on **every** call. For a big atom list that
dominates: 0.41 s per call for the 15 pair-witness atoms of the N=6 table (Step 0), against
≈ 0.17 ms for the check itself. Checking 1.44M table cells one call each is then infeasible.

`TapesFor as n` carries the tapes **together with a proof** that they are `tapesV as n`. Written
as a top-level `def` (`TapesFor.build as n`), it is a closed term, so the compiled code builds the
tapes once per process. `checkGridVT T …` is *by definition* `checkGridV as …`
(`checkGridVT_eq`, `rfl`); its implementation is `checkGridVImpl` with `tapesV as env.length`
replaced by `T.tp`, which is the same value when `env.length = n` (checked; otherwise it falls back
to `checkGridV`). So the trusted implementation is unchanged in meaning: it equals
`checkGridVImpl`, which the existing trust story already covers. Nothing about formats changes. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- The C checker's per-problem data, as returned by `tapesV`. -/
abbrev TapesVData :=
  Array ByteArray × Array FloatArray × Array ByteArray × Array ByteArray × ByteArray

/-- The tapes of `as` in dimension `n`, with the proof that they are `tapesV as n`. -/
structure TapesFor (as : List GAtom) (n : Nat) where
  tp : Option TapesVData
  eq : tp = tapesV as n

/-- Build once: write `def T : TapesFor as n := TapesFor.build as n` at top level. -/
def TapesFor.build (as : List GAtom) (n : Nat) : TapesFor as n := ⟨tapesV as n, rfl⟩

/-- The implementation: `checkGridVImpl` (`Disj.lean`) with the tapes taken from `T`. -/
def checkGridVTImpl [ExtTbl] {as : List GAtom} {n : Nat} (T : TapesFor as n) (d l0 : Nat)
    (hex : String) (act : Option Nat) (env : List Interval64) (sr : Nat := 0) : Bool :=
  if env.length == n then
    let a := match act with | none => 0 | some j => j + 1
    match T.tp with
    | some (cs, ks, os, ds, mt) =>
        if d ≤ env.length && 0 < d && env.length ≤ gridMaxD && 0 < as.length &&
            as.length ≤ gridMaxAtoms && l0 < 2 ^ 20 && a < 2 ^ 32 && sr ≤ 1 then
          checkTapeVExt cs ks os ds mt q2Consts (d + 256 * sr).toUInt32 l0.toUInt32 a.toUInt32 hex
            (boxFA env) Tape.unaryFns Tape.atan2Fn
        else checkGridVSpec as d l0 hex act env sr
    | none => checkGridVSpec as d l0 hex act env sr
  else checkGridV as d l0 hex act env sr

/-- `checkGridV` with prebuilt tapes. Equal to `checkGridV` by definition (`checkGridVT_eq`). -/
@[implemented_by checkGridVTImpl]
def checkGridVT [ExtTbl] {as : List GAtom} {n : Nat} (_T : TapesFor as n) (d l0 : Nat)
    (hex : String) (act : Option Nat) (env : List Interval64) (sr : Nat := 0) : Bool :=
  checkGridV as d l0 hex act env sr

theorem checkGridVT_eq [ExtTbl] {as : List GAtom} {n : Nat} (T : TapesFor as n) (d l0 : Nat)
    (hex : String) (act : Option Nat) (env : List Interval64) (sr : Nat) :
    checkGridVT T d l0 hex act env sr = checkGridV as d l0 hex act env sr := rfl

/-- `leafOKR` (`RealFPGridNative/Campaign.lean`) with prebuilt tapes. -/
def leafOKRT [ExtTbl] {as : List GAtom} {n : Nat} (T : TapesFor as n) (d sr : Nat)
    (p : List KI × CLeaf) : Bool :=
  match p.2 with
  | .job l0 hex => checkGridVT T d l0 hex none (p.1.map toIC) sr
  | .opn => false

theorem leafOKRT_eq [ExtTbl] {as : List GAtom} {n : Nat} (T : TapesFor as n) (d sr : Nat)
    (p : List KI × CLeaf) : leafOKRT T d sr p = leafOKR as d sr p :=
  rfl

theorem all_leafOKRT [ExtTbl] {as : List GAtom} {n : Nat} (T : TapesFor as n) (d sr : Nat)
    (ls : List (List KI × CLeaf)) : ls.all (leafOKRT T d sr) = ls.all (leafOKR as d sr) :=
  rfl

end RealFP.Grid
