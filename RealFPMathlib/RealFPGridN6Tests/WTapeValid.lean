import RealFPGridN6Tests.W
import RealFPGridX.WTapeGen

/-! # Test: the tape validator `WV.tapeValid` on the W test problems

Every prebuilt tape is accepted with the generated witness (`builderValid D (genWits D)`), and deliberately
corrupted tapes are rejected (with the original witness and with a witness generated for the corrupted tape). -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.WPure RealFP.Grid.WV

namespace RealFP.N6.WTapeValidTest
open RealFP.N6.XTest RealFP.N6.WTest

def allValid {P : WProb} {Ts : List XTab} (D : WData P Ts) : Bool := builderValid D (genWits D)

theorem valid_all :
    allValid DW = true ∧ allValid DW0 = true ∧ allValid DWA = true ∧ allValid DC = true ∧
    allValid DW2 = true ∧ allValid DWW = true ∧ allValid DX = true ∧ allValid DP = true := by native_decide

/-! ### Corrupted tapes -/

/-- The atoms with their tapes. -/
def tapes {P : WProb} {Ts : List XTab} (D : WData P Ts) : List (GAtom × AT) :=
  match ctxOf D with
  | some C => (List.range P.cAtoms.length).filterMap fun i => P.cAtoms[i]?.map fun a => (a, C.ats.getD i default)
  | none => []

def setOp (T : AT) (k op : Nat) : AT := { T with code := T.code.set! (3 * k) op.toUInt32 }

/-- Corruptions: the opcode of the value register (add ↔ sub, mul → add, neg → inv, other → neg), a constant's low bit, the
value output pointing to another register, a condition's kind, a condition's register, `ne` - 1 (`ne` + 1 when it is 0). -/
def corrupt (T : AT) : List (String × AT) :=
  let k := T.outs.getD 0 0
  let op := (T.code.getD (3 * k) 0).toNat
  let op' := if op == 2 then 3 else if op == 3 then 2 else if op == 4 then 2 else if op == 5 then 11 else 5
  let kc := (List.range (T.code.size / 3)).find? fun j => (T.code.getD (3 * j) 0).toNat == 1
  [("op", setOp T k op')] ++
  (match kc with
    | some j =>
      let a := (T.code.getD (3 * j + 1) 0).toNat
      [("const", { T with ks := T.ks.set! (2 * a) (Float.ofBits ((T.ks.get! (2 * a)).toBits ^^^ 1)) })]
    | none => []) ++
  (if 0 < k then [("out", { T with outs := T.outs.set! 0 (k - 1) })] else []) ++
  (if 0 < T.conds.size then
    let (kk, r) := T.conds.getD 0 (0, 0)
    [("condKind", { T with conds := T.conds.set! 0 (if kk == 0 then 1 else 0, r) }),
     ("condReg", { T with conds := T.conds.set! 0 (kk, if r == 0 then 1 else r - 1) })]
   else []) ++
  [("ne", { T with ne := if 0 < T.ne then T.ne - 1 else T.ne + 1 })]

/-- Corrupted variants accepted (should be none): with the original witness and with a fresh one. -/
def accepted {P : WProb} {Ts : List XTab} (D : WData P Ts) : List (Nat × String) :=
  ((tapes D).zipIdx.flatMap fun ((a, T), i) =>
    let two := Nat.ble 2 a.ord
    let w := genWit P.d T a.e two
    (corrupt T).filterMap fun (nm, T') =>
      if tapeValid P.d T' a.e two w || tapeValid P.d T' a.e two (genWit P.d T' a.e two) then some (i, nm) else none)

def nCorrupt {P : WProb} {Ts : List XTab} (D : WData P Ts) : Nat :=
  ((tapes D).map fun (_, T) => (corrupt T).length).sum

#eval (accepted DW, accepted DC, accepted DW2, accepted DX, accepted DP, nCorrupt DW, nCorrupt DC, nCorrupt DW2, nCorrupt DX, nCorrupt DP)

end RealFP.N6.WTapeValidTest
