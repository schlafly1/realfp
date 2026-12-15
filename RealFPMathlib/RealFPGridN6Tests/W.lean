import RealFPGridN6Tests.X
import RealFPGridN6Tests.XAuto
import RealFPGridX.W

/-! # Test: the extended format-5 checker (wip-wleaf, docs/wleaf.md)

* compatibility: on the format-5 test problems (`P`, `P0`, `PA`) and all their test strings,
  `checkGridW (WProb.ofX P)` and the C checker `checkGridWT` give the verdict of `checkGridX`, and
  `problemTextW (ofX P) = problemTextX P`;
* `conj`: a toy problem with a conjunctive atom, a greedy tree using conjunctive leaves (C = spec on
  the tree, its one-bit mutations and random strings), and rejected trees;
* `wleaf`: one weighted leaf closes the whole box (centred and second-order forms, le and ge goals,
  a conjunctive slack with a guard); wrong weights, a failing guard, and the flag off are rejected;
* `xcut`: an explicit cut point; parameters (`ds < d`). -/

open Interval64 Interval64.KF RealFP.Grid

namespace RealFP.N6.WTest
open RealFP.N6.XTest

/-! ### Compatibility with format 5 -/

def WP : WProb := WProb.ofX P
def WP0 : WProb := WProb.ofX P0
def WPA : WProb := WProb.ofX RealFP.N6.XAuto.PA
def DW : WData WP Ts := WData.build WP Ts
def DW0 : WData WP0 Ts := WData.build WP0 Ts
def DWA : WData WPA Ts := WData.build WPA Ts

def compat (Q : XProb) (D : XData Q Ts) (QW : WProb) (DW : WData QW Ts) (cs : List String) : Nat × Nat :=
  cs.foldl (fun (a, n) h =>
    let x := checkGridXT D 0 h box
    let s := checkGridW QW Ts 0 h box
    let c := checkGridWT DW 0 h box
    (a + (if x == s && s == c then 1 else 0), n + (if c then 1 else 0))) (0, 0)

def casesC : List String := cases ++ RealFP.N6.XAuto.casesA ++ [hexP0]

theorem compat_P : (compat P D WP DW casesC).1 = casesC.length ∧ 0 < (compat P D WP DW casesC).2 := by
  native_decide
theorem compat_P0 : (compat P0 D0 WP0 DW0 casesC).1 = casesC.length := by native_decide
theorem compat_PA : (compat RealFP.N6.XAuto.PA RealFP.N6.XAuto.DA WPA DWA casesC).1 = casesC.length := by
  native_decide
theorem compat_text : problemTextW WP Ts box = problemTextX P Ts box ∧
    problemTextW WPA Ts box = problemTextX RealFP.N6.XAuto.PA Ts box := by native_decide

/-! ### Conjunctive atoms -/

/-- On `[0, 1]²`: (x0 + x1 ≤ 3/2 ∧ x0·x1 ≤ 1/2) ∨ x0 + x1 ≥ 7/5. -/
def PC : WProb where
  d := 2
  xas := [.conj [{ e := .add (v 0) (v 1), upper := true, c := 3 / 2, ord := 1 },
                 { e := .mul (v 0) (v 1), upper := true, c := 1 / 2, ord := 2 }],
          .one { e := .add (v 0) (v 1), upper := false, c := 7 / 5, ord := 1 }]
def boxC : List Interval64 := [⟨0, 1⟩, ⟨0, 1⟩]
def DC : WData PC [] := WData.build PC []

/-- Greedy producer (untrusted): conjunctive leaves (natural, centred, second order), then single
natural leaves, else a split. -/
partial def prodC (Q : WProb) (l depth : Nat) (env : Array Interval64) : Option (List Bool) := Id.run do
  let e := env.toList
  let wk := wOf Q.xas.length
  for j in List.range Q.xas.length do
    for k in [0, 1, 2] do
      if conjOK Q j k e then
        return some ((match k with | 0 => [false, false, false] | 1 => [false, false, true] | _ => [false, true, false]) ++ natBits wk j)
    if checkV Q.toX.as none (.leaf j .nat) e then return some ([false, false, false] ++ natBits wk j)
  if depth == 0 then return none
  let i := splitVarX Q.sr Q.weights.toArray Q.ds l env
  let X := env.getD i zeroI
  let m := midF X.lo X.hi
  match prodC Q (l + 1) (depth - 1) (env.set! i ⟨X.lo, m⟩) with
  | none => return none
  | some L =>
    match prodC Q (l + 1) (depth - 1) (env.set! i ⟨m, X.hi⟩) with
    | none => return none
    | some R => return some (true :: L ++ R)

def bitsC : List Bool := (prodC PC 0 30 boxC.toArray).getD []
def hexC : String := toHex bitsC

def conjLeaves : WCert → Nat
  | .conj _ _ => 1
  | .split _ _ l r => conjLeaves l + conjLeaves r
  | _ => 0

theorem conj_found : bitsC ≠ [] ∧ 0 < conjLeaves (decodeW PC [] 0 hexC boxC) := by native_decide
theorem conjC : checkGridWT DC 0 hexC boxC = true := by native_decide
theorem conjSpec : checkGridW PC [] 0 hexC boxC = true := by native_decide

def casesConj : List String :=
  (List.range bitsC.length).map (flip bitsC) ++ (List.range 200).map (fun k => rnd (k + 11) (2 + k % 30)) ++
    [hexC, "", "0", "1", "2", "4"]

def agreeOn (Q : WProb) (Ts : List XTab) (D : WData Q Ts) (bx : List Interval64) (cs : List String) : Nat × Nat :=
  cs.foldl (fun (a, n) h =>
    let c := checkGridWT D 0 h bx
    let s := checkGridW Q Ts 0 h bx
    (a + (if c == s then 1 else 0), n + (if c then 1 else 0))) (0, 0)

theorem conj_agree : (agreeOn PC [] DC boxC casesConj).1 = casesConj.length := by native_decide

/-- Negative: a conjunctive natural leaf on the whole box fails (x0 + x1 ≤ 3/2 fails at (1, 1));
so does a monotonicity node on the conjunctive atom (bad). -/
theorem conj_reject : checkGridWT DC 0 "0" boxC = false ∧ checkGridW PC [] 0 "0" boxC = false ∧
    checkGridWT DC 0 "60" boxC = false ∧ checkGridW PC [] 0 "60" boxC = false := by native_decide

/-! ### The weighted leaf -/

/-- `wleaf` bits: header, then terms `(j, s, e, m)`. -/
def wlBits (Q : WProb) (o : Bool) (ts : List (Nat × Nat × Nat × Nat)) : List Bool :=
  [false, true, true, true, true, false, true, o] ++ natBits 5 (ts.length - 1) ++
    ts.flatMap fun (j, s, e, m) =>
      let r := match Q.xas[j]? with | some xa => xa.comps.length | none => 1
      natBits (wOf Q.xas.length) j ++ natBits (wOf r) s ++ natBits 6 e ++ natBits 16 m

/-- On `[0, 1]²`: x0 − x1 ≤ 1/10 ∨ x0 − x1 ≥ −1/10 (ge goal) ∨ (x0 ≥ −1 ∧ x1 − x0 ≤ 1/10), and
the second-order versions with x0² instead of x0. -/
def PW : WProb where
  d := 2
  wleaf := true
  xas := [.one { e := .sub (v 0) (v 1), upper := true, c := 1 / 10, ord := 1 },
          .one { e := .sub (v 0) (v 1), upper := false, c := -1 / 10, ord := 1 },
          .conj [{ e := v 0, upper := false, c := -1, ord := 0 },
                 { e := .sub (v 1) (v 0), upper := true, c := 1 / 10, ord := 1 }],
          .one { e := .sub (.pow (v 0) 2) (v 1), upper := true, c := 1 / 10, ord := 2 },
          .one { e := .sub (.pow (v 0) 2) (v 1), upper := false, c := -1 / 10, ord := 2 },
          .conj [{ e := v 0, upper := false, c := 1 / 2, ord := 0 },
                 { e := .sub (v 1) (.pow (v 0) 2), upper := true, c := 1 / 10, ord := 2 }]]
def DWW : WData PW [] := WData.build PW []

/-- (x0 − x1 − 1/10) − (x0 − x1 + 1/10) < 0: centred. -/
def hw1 : String := toHex (wlBits PW false [(0, 0, 0, 1), (1, 0, 0, 1)])
/-- the same with the conjunctive slack (x1 − x0 − 1/10), weights 1/2 and 1/2. -/
def hw2 : String := toHex (wlBits PW false [(0, 0, 1, 1), (2, 1, 1, 1)])
/-- second order: (x0² − x1 − 1/10) − (x0² − x1 + 1/10). -/
def hw3 : String := toHex (wlBits PW true [(3, 0, 0, 1), (4, 0, 0, 1)])
/-- second order with weights 3·2^-3 and 3·2^-3: the sum is −3/40. -/
def hw4 : String := toHex (wlBits PW true [(3, 0, 3, 3), (4, 0, 3, 3)])
/-- adding (5/16)·(−(x0 − x1) − 1/10) makes the sum positive near (0, 1). -/
def hn6 : String := toHex (wlBits PW true [(3, 0, 3, 3), (4, 0, 3, 3), (1, 0, 4, 5)])

theorem wl_accept :
    checkGridWT DWW 0 hw1 boxC = true ∧ checkGridW PW [] 0 hw1 boxC = true ∧
    checkGridWT DWW 0 hw2 boxC = true ∧ checkGridW PW [] 0 hw2 boxC = true ∧
    checkGridWT DWW 0 hw3 boxC = true ∧ checkGridW PW [] 0 hw3 boxC = true ∧
    checkGridWT DWW 0 hw4 boxC = true ∧ checkGridW PW [] 0 hw4 boxC = true := by native_decide

/-- weights 1 and 3: −2(x0 − x1) − 2/5 reaches 8/5 > 0 on the box. -/
def hn1 : String := toHex (wlBits PW false [(0, 0, 0, 1), (1, 0, 0, 3)])
/-- the guard x0 ≥ 1/2 fails on the box. -/
def hn2 : String := toHex (wlBits PW true [(3, 0, 0, 1), (5, 1, 0, 1)])
/-- o = 1 needs ord ≥ 2: atoms 0, 1 have ord 1. -/
def hn3 : String := toHex (wlBits PW true [(0, 0, 0, 1), (1, 0, 0, 1)])
/-- a slack index out of range (atom 0 is single), and weight 0. -/
def hn4 : String := toHex (wlBits PW false [(2, 1, 0, 0), (1, 0, 0, 1)])
/-- one term only: x0 − x1 − 1/10 ≤ 0 fails at (1, 0). -/
def hn5 : String := toHex (wlBits PW false [(0, 0, 0, 1)])

theorem wl_reject :
    checkGridWT DWW 0 hn1 boxC = false ∧ checkGridW PW [] 0 hn1 boxC = false ∧
    checkGridWT DWW 0 hn2 boxC = false ∧ checkGridW PW [] 0 hn2 boxC = false ∧
    checkGridWT DWW 0 hn3 boxC = false ∧ checkGridW PW [] 0 hn3 boxC = false ∧
    checkGridWT DWW 0 hn4 boxC = false ∧ checkGridW PW [] 0 hn4 boxC = false ∧
    checkGridWT DWW 0 hn5 boxC = false ∧ checkGridW PW [] 0 hn5 boxC = false ∧
    checkGridWT DWW 0 hn6 boxC = false ∧ checkGridW PW [] 0 hn6 boxC = false := by native_decide

/-- A slack whose goal pattern is infinite (`le`, c = −2^2000: `cb = −∞`) is rejected by both. -/
def PWi : WProb := { PW with xas := PW.xas ++ [.one { e := v 0, upper := true, c := -(2 ^ 2000), ord := 1 }] }
def hni : String := toHex (wlBits PWi false [(6, 0, 0, 1), (0, 0, 0, 1)])
theorem wl_inf : checkGridWT (WData.build PWi []) 0 hni boxC = false ∧ checkGridW PWi [] 0 hni boxC = false := by
  native_decide

/-- Without the flag the same bits are a fam leaf (no family: rejected). -/
def PWoff : WProb := { PW with wleaf := false }
theorem wl_flag_off : checkGridWT (WData.build PWoff []) 0 hw1 boxC = false ∧
    checkGridW PWoff [] 0 hw1 boxC = false := by native_decide

/-- A tree of weighted leaves after splits (one-term leaves need small boxes) and mutations:
C = spec. -/
partial def prodW (Q : WProb) (l depth : Nat) (env : Array Interval64) : Option (List Bool) := Id.run do
  let e := env.toList
  for (o, ts) in [(false, [(0, 0, 0, 1)]), (false, [(1, 0, 0, 1)]), (false, [(2, 1, 0, 1)]),
      (true, [(3, 0, 0, 1)]), (true, [(3, 0, 2, 3), (4, 0, 2, 1)]), (false, [(0, 0, 3, 1), (2, 1, 0, 7)])] do
    let bs := wlBits Q o ts
    if checkGridW Q [] 0 (toHex bs) e then return some bs
  if depth == 0 then return none
  let i := splitVarX Q.sr Q.weights.toArray Q.ds l env
  let X := env.getD i zeroI
  let m := midF X.lo X.hi
  match prodW Q (l + 1) (depth - 1) (env.set! i ⟨X.lo, m⟩) with
  | none => return none
  | some L =>
    match prodW Q (l + 1) (depth - 1) (env.set! i ⟨m, X.hi⟩) with
    | none => return none
    | some R => return some (true :: L ++ R)

/-- `PW` without atom 1 (so the tree must split). -/
def PW2 : WProb := { PW with xas := PW.xas.set 1 (.one { e := .sub (v 0) (v 1), upper := false, c := 1, ord := 1 }) }
def DW2 : WData PW2 [] := WData.build PW2 []
def bitsW : List Bool := (prodW PW2 0 12 boxC.toArray).getD []
def hexW : String := toHex bitsW

def wls : WCert → Nat
  | .wl _ _ => 1
  | .split _ _ l r => wls l + wls r
  | _ => 0

theorem wtree_found : bitsW ≠ [] ∧ 4 ≤ wls (decodeW PW2 [] 0 hexW boxC) := by native_decide
theorem wtreeC : checkGridWT DW2 0 hexW boxC = true := by native_decide

def casesW : List String :=
  (List.range bitsW.length).map (flip bitsW) ++ (List.range 200).map (fun k => rnd (k + 5) (2 + k % 40)) ++
    [hw1, hw2, hw3, hw4, hn1, hn2, hn3, hn4, hn5, hn6]
theorem wtree_agree : (agreeOn PW2 [] DW2 boxC casesW).1 = casesW.length ∧
    (agreeOn PW [] DWW boxC casesW).1 = casesW.length := by native_decide

/-! ### Explicit cut points and parameters -/

/-- x0 ≤ 3/10 ∨ x0 ≥ 2999/10000 on [0, 1] (d = 1): one explicit cut at the binary64 0.3. -/
def PX : WProb where
  d := 1
  xcut := true
  xas := [.one { e := v 0, upper := true, c := 3 / 10, ord := 0 },
          .one { e := v 0, upper := false, c := 2999 / 10000, ord := 0 }]
def DX : WData PX [] := WData.build PX []
def boxX : List Interval64 := [⟨0, 1⟩]
/-- `011111 v(0 bits) 11 1 p`, then the leaves `000 0` and `000 1`. -/
def bitsX : List Bool := [false, true, true, true, true, true, true, true, true] ++
  natBits 64 (0.3 : Float).toBits.toNat ++ [false, false, false, false] ++ [false, false, false, true]
def hexX : String := toHex bitsX

theorem xcut_accept : checkGridWT DX 0 hexX boxX = true ∧ checkGridW PX [] 0 hexX boxX = true := by
  native_decide
/-- Without the flag the same bits are a table cut (no table: rejected). -/
theorem xcut_flag_off : checkGridWT (WData.build { PX with xcut := false } []) 0 hexX boxX = false ∧
    checkGridW { PX with xcut := false } [] 0 hexX boxX = false := by native_decide
def casesX : List String :=
  (List.range bitsX.length).map (flip bitsX) ++ (List.range 100).map (fun k => rnd (k + 3) (2 + k % 30))
theorem xcut_agree : (agreeOn PX [] DX boxX casesX).1 = casesX.length := by native_decide

/-- Parameters: x0 ∈ [0, 1] split, t = x1 ∈ [1, 2] never split: x0·t ≤ 1 ∨ x0 ≥ 1/3. -/
def PP : WProb where
  d := 2
  ds := 1
  xas := [.one { e := .mul (v 0) (v 1), upper := true, c := 1, ord := 1 },
          .one { e := v 0, upper := false, c := 1 / 3, ord := 0 }]
def DP : WData PP [] := WData.build PP []
def boxP : List Interval64 := [⟨0, 1⟩, ⟨1, 2⟩]
def bitsPP : List Bool := (prodC PP 0 30 boxP.toArray).getD []
def hexPP : String := toHex bitsPP

/-- No split of the parameter in the decoded tree. -/
def splitsOn (i : Nat) : WCert → Nat
  | .split j _ l r => (if i == j then 1 else 0) + splitsOn i l + splitsOn i r
  | _ => 0

theorem param_accept : bitsPP ≠ [] ∧ splitsOn 1 (decodeW PP [] 0 hexPP boxP) = 0 ∧
    checkGridWT DP 0 hexPP boxP = true ∧ checkGridW PP [] 0 hexPP boxP = true := by native_decide
def casesP : List String :=
  (List.range bitsPP.length).map (flip bitsPP) ++ (List.range 100).map (fun k => rnd (k + 17) (2 + k % 30))
theorem param_agree : (agreeOn PP [] DP boxP casesP).1 = casesP.length := by native_decide
theorem param_text : (((problemTextW PP [] boxP).getD "").splitOn "\nsplit 1\n").length = 2 := by native_decide


/-- Deduplicated side conditions (`wleaf 1` problems): one per distinct subexpression, in `domConds`
order; a repeated node adds nothing, a different node with the same condition is listed again. -/
theorem dcw_test :
    (domConds (.add (.sqrt (.var 0)) (.sqrt (.var 0)))).length = 2 ∧
    (domCondsW (.add (.sqrt (.var 0)) (.sqrt (.var 0)))).length = 1 ∧
    (domCondsW (.add (.div (.var 1) (.var 0)) (.abs (.var 0)))).length = 2 := by native_decide


/-! ### The shared-DAG tapes (`WD.tapeQD` / `WD.tapeTD`) equal the tree-walk reference -/

/-- Tapes as comparable data (floats by their bits). -/
def tapeKey (t : Option (Array UInt32 × Array Float × Array UInt32 × Array UInt32 × Nat)) :
    Option (Array UInt32 × Array UInt64 × Array UInt32 × Array UInt32 × Nat) :=
  t.map fun (c, k, o, cs, ne) => (c, k.map Float.toBits, o, cs, ne)

def sameTapes (es : List IExpr) (ords : List Nat) (d : Nat) : Bool :=
  es.all fun e => ords.all fun o => tapeKey (tapeVW true e o d) == tapeKey (tapeVWRef e o d)

def x0 : IExpr := .var 0
def x1 : IExpr := .var 1
def x2 : IExpr := .var 2
def dagEs : List IExpr :=
  let a := .div (.sqrt (.add (.mul x0 x1) (.rat (1 / 3)))) (.pow (.add x0 (.rat 2)) 2)
  let b := .add (.abs (.sub x0 x1)) (.abs (.sub x0 x1))
  let c := .add (.mul (.sin x0) (.cos (.mul x1 x0))) (.add (.exp (.log (.add x0 (.rat 3)))) (.atan x1))
  let c2 := .add (.tanh x0) (.mul (.sinh x1) (.cosh (.sub x0 x2)))
  let dd := .add (.tan x0) (.add (.asin (.div x0 (.rat 4))) (.acos (.div x1 (.rat 4))))
  let d2 := .add (.inv (.add x0 (.rat 5))) (.add (.log2 (.add x0 (.rat 3))) (.log10 (.add x1 (.rat 3))))
  let n1 := .add (.div (.atan2 x0 x1) (.add x1 (.rat 2))) (.div (.atan2 x0 x1) (.add x1 (.rat 2)))
  let n2 := .mul (.matan x0) (.sqrt (.add x2 (.rat 1)))
  let m := .add (.mul (.rat 2) (.mul (.rat (1 / 2)) x0)) (.add (.div x0 (.rat 3)) (.pow (.rat 2) 3))
  let m2 := .sub (.neg (.neg x0)) (.sub (.rat 0) (.mul x1 .pi))
  let m3 := .div (.mul x0 x1) (.pow (.add (.mul x0 x0) (.rat 1)) 3)
  let m4 := .pow (.div (.rat 1) (.add (.mul x2 x2) (.rat 1))) 0
  let big := .mul (.add a b) (.sub c (.mul dd m3))
  let mn := fun (p q : IExpr) => IExpr.mul (.sub (.add p q) (.abs (.sub p q))) (.rat (1 / 2))
  let mins := mn (mn (.mul x0 x1) (.sin x2)) (mn (.cos x0) (.mul x2 x1))
  [a, b, c, c2, dd, d2, n1, n2, m, m2, m3, m4, big, mins, .rat 0, x1, .pi]

theorem dag_tapes : sameTapes dagEs [0, 1, 2] 3 = true := by native_decide

/-- The atoms of the test problems (format-5 and extended), at their own ord and as ord 2. -/
theorem dag_tapes_tests :
    ((PW.cAtoms ++ PW2.cAtoms ++ PC.cAtoms ++ PX.cAtoms ++ PP.cAtoms).all fun a =>
      sameTapes [a.e] [a.ord, 1, 2] 2) = true ∧
    ((RealFP.N6.XTest.P.as ++ RealFP.N6.XAuto.PA.as).all fun a =>
      sameTapes [a.e] [a.ord, 1, 2] RealFP.N6.XTest.P.d) = true := by native_decide

end RealFP.N6.WTest
