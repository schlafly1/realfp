import RealFPGridN6Tests.XSound

/-! # Test: [D4] the auto leaf (DRAFT 4)

The problem of `RealFPGridN6Tests/X.lean` with the `auto 1` flag (`PA`). `prodA` writes the auto
leaf `010` wherever some plain or tab atom passes (else a fam leaf, else a split). The C checker
and the specification agree on every one-bit mutation and on random strings; the auto tree is
proved end to end (`demoA`); with an `ord ≥ 2` atom the auto problem is invalid (both checkers
reject); without the flag the same string is decoded with the old `010` meaning (no auto leaf). -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6

namespace RealFP.N6.XAuto
open RealFP.N6.XTest

def PA : XProb := { P with auto := true }
def DA : XData PA Ts := XData.build PA Ts

/-- Greedy producer with auto leaves (untrusted; tests only). -/
partial def prodA (Q : XProb) (Ts : List XTab) (l depth : Nat) (env : Array Interval64) :
    Option (List Bool) := Id.run do
  let e := env.toList
  if autoOK Q Ts e then return some [false, true, false]
  for f in List.range Q.fams.length do
    let K := match Q.fams[f]? with | some F => F.rows.size | none => 0
    for r in List.range K do
      if famOK Q f r e then
        return some ([false, true, true, true, true, false] ++ natBits (wOf Q.fams.length) f ++ natBits (wOf K) r)
  if depth == 0 then return none
  let i := splitVarX Q.sr Q.weights.toArray Q.d l env
  let X := env.getD i zeroI
  let m := midF X.lo X.hi
  match prodA Q Ts (l + 1) (depth - 1) (env.set! i ⟨X.lo, m⟩) with
  | none => return none
  | some L =>
    match prodA Q Ts (l + 1) (depth - 1) (env.set! i ⟨m, X.hi⟩) with
    | none => return none
    | some R => return some (true :: L ++ R)

def bitsA : List Bool := (prodA PA Ts 0 40 box.toArray).getD []
def hexA : String := toHex bitsA

/-- Number of auto leaves of a decoded tree. -/
def autos : XCert → Nat
  | .auto => 1
  | .split _ _ l r => autos l + autos r
  | _ => 0

theorem auto_found : bitsA ≠ [] ∧ 0 < autos (decodeX PA Ts 0 hexA box) := by native_decide
theorem auto_valid : PA.autoValid = true := by native_decide
theorem autoC : checkGridXT DA 0 hexA box = true := by native_decide
theorem autoSpec : checkGridX PA Ts 0 hexA box = true := by native_decide

/-- Without the flag, `010` keeps its old meaning: no auto leaf in the decoded tree. -/
theorem noflag_old : autos (decodeX P Ts 0 hexA box) = 0 := by native_decide

/-- With an `ord = 2` atom the auto problem is invalid: both checkers reject. -/
def PB : XProb := { PA with as := PA.as ++ [{ e := v 0, upper := false, c := 0, ord := 2 }] }
theorem invalid_rejected :
    PB.autoValid = false ∧ checkGridX PB Ts 0 hexA box = false ∧
      checkGridXT (XData.build PB Ts) 0 hexA box = false := by native_decide

def casesA : List String :=
  (List.range bitsA.length).map (flip bitsA) ++ (List.range 300).map (fun k => rnd (k + 7) (2 + k % 30)) ++
    [hexA, hexP, "", "4", "44", "c4", "e4"]

/-- C and specification agree on every case, with and without the flag. -/
def agreeA : Nat × Nat × Nat :=
  casesA.foldl (fun (a, b, n) h =>
    let c := checkGridXT DA 0 h box
    let s := checkGridX PA Ts 0 h box
    let c0 := checkGridXT D 0 h box
    let s0 := checkGridX P Ts 0 h box
    (a + (if c == s then 1 else 0), b + (if c0 == s0 then 1 else 0), n + (if c then 1 else 0))) (0, 0, 0)

theorem auto_agree : agreeA.1 = casesA.length ∧ agreeA.2.1 = casesA.length := by native_decide

theorem checkBA : checkGridXT DA 0 hexA ((boxes bsP).map toIC) = true := by native_decide

/-- **End to end (auto)**: the auto tree proves the problem on `[0, 1] × [0, 3]`. -/
theorem demoA (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds PA Ts xs :=
  proveX DA (fun T hT => by simp only [Ts, List.mem_singleton] at hT; subst hT; exact tiny_cert) (noRefs rfl)
    bsP 0 hexA checkBA xs h

/-- The flag line is emitted only with the flag. -/
theorem text_flag : (((problemTextX PA Ts box).getD "").splitOn "\nauto 1\n").length = 2 ∧
    (((problemTextX P Ts box).getD "").splitOn "\nauto 1\n").length = 1 := by native_decide

end RealFP.N6.XAuto
