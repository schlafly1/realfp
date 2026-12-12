import RealFPGridN6Tests.X
import RealFPGridN6Tests.Tab120.Data

/-! # Test: format 5, C checker against the specification on a bigger problem (DRAFT)

The 120 × 120 test table (`Tab120`, L ≈ 1.7–2.0, zlo ≈ 1.376), box [0, 2.5]², sr = 2. Tab atom:
w = 13/10 + 1/(1 + 100((x0 − 1/4)² + (x1 − 1/20)²)) (above the table near (1/4, 1/20), where the family closes); axis 0: s = x0, bearing arg((cos x1 − 1/2) + i sin x1) (crosses the
X = 0 chart boundary); axis 1: s = x1, bearing arg((x1 − 1) + i (x0 − 1)) (the box meets the
origin at (1, 1): whole axis there). Plain atoms: ((x0 − 1)² + (x1 − 1)² ≤ 1/100, ord 1), x0 ≥ 5/4;
family c = 2 with 3 rows. The greedy producer's tree (depth ≤ 22) and 1000 mutations / random
strings: C and specification agree on every one. -/

open Interval64 Interval64.KF RealFP.Grid

namespace RealFP.N6.XTest2

open RealFP.N6.XTest (v q toHex flip rnd kinds natBits)

def T120 : XTab := { qs := [], hdr := RealFPGridN6Tests.Tab120.Th, L := RealFPGridN6Tests.Tab120.tabL }

def P2 : XProb where
  d := 2
  sr := 2
  weights := [.c 1, .c 1]
  as := [{ e := .add (.pow (.sub (v 0) (q 1)) 2) (.pow (.sub (v 1) (q 1)) 2), upper := true,
           c := 1 / 100, ord := 1 },
         { e := v 0, upper := false, c := 5 / 4, ord := 0 }]
  tabs := [{ tab := 0, w := .add (q (13 / 10)) (.inv (.add (q 1) (.mul (q 100) (.add (.pow (.sub (v 0) (q (1 / 4))) 2) (.pow (.sub (v 1) (q (1 / 20))) 2))))),
             ax := [(v 0, .sin (v 1), .sub (.cos (v 1)) (q (1 / 2)), true),
                    (v 1, .sub (v 0) (q 1), .sub (v 1) (q 1), true)] }]
  fams := [{ c := 2,
             rows := #[[⟨(0.2 : Float).toBits.toNat, (0.3 : Float).toBits.toNat⟩, ⟨0, (0.1 : Float).toBits.toNat⟩],
                       [⟨(2.0 : Float).toBits.toNat, (2.1 : Float).toBits.toNat⟩, ⟨(2.0 : Float).toBits.toNat, (2.5 : Float).toBits.toNat⟩],
                       [⟨(1.0 : Float).toBits.toNat, (1.0 : Float).toBits.toNat⟩, ⟨(1.0 : Float).toBits.toNat, (1.0 : Float).toBits.toNat⟩]],
             as := [{ e := .pow (.sub (v 0) (v 2)) 2, upper := true, c := 1 / 2, ord := 0 },
                    { e := .pow (.sub (v 1) (v 3)) 2, upper := true, c := 1 / 2, ord := 0 }] }]

def Ts2 : List XTab := [T120]
def box2 : List Interval64 := [⟨0, 2.5⟩, ⟨0, 2.5⟩]
def D2 : XData P2 Ts2 := XData.build P2 Ts2

/-- Greedy producer, plain leaves first, then fam, then tab (untrusted; tests only). -/
partial def prodY (P : XProb) (Ts : List XTab) (l depth : Nat) (env : Array Interval64) :
    Option (List Bool) := Id.run do
  let e := env.toList
  for j in List.range P.as.length do
    if checkV P.as none (.leaf j .nat) e then return some ([false, false, false] ++ natBits (wOf P.as.length) j)
  for f in List.range P.fams.length do
    let K := match P.fams[f]? with | some F => F.rows.size | none => 0
    for r in List.range K do
      if famOK P f r e then
        return some ([false, true, true, true, true, false] ++ natBits (wOf P.fams.length) f ++ natBits (wOf K) r)
  for t in List.range P.tabs.length do
    if tabOK P Ts t e then return some ([false, true, true, true, false] ++ natBits (wOf P.tabs.length) t)
  if depth == 0 then return none
  let i := splitVarX P.sr P.weights.toArray P.d l env
  let X := env.getD i zeroI
  let m := midF X.lo X.hi
  match prodY P Ts (l + 1) (depth - 1) (env.set! i ⟨X.lo, m⟩) with
  | none => return none
  | some L =>
    match prodY P Ts (l + 1) (depth - 1) (env.set! i ⟨m, X.hi⟩) with
    | none => return none
    | some R => return some (true :: L ++ R)

def bits2 : List Bool := (prodY P2 Ts2 0 22 box2.toArray).getD []
def hex2 : String := toHex bits2

theorem data2 : D2.tp.isSome = true ∧ T120.ok = true := by native_decide
theorem found2 : bits2 ≠ [] := by native_decide
theorem kinds2 : let k := kinds (decodeX P2 Ts2 0 hex2 box2); 0 < k.1 ∧ 0 < k.2.1 ∧ 0 < k.2.2 := by
  native_decide
theorem check2 : checkGridXT D2 0 hex2 box2 = true ∧ checkGridX P2 Ts2 0 hex2 box2 = true := by
  native_decide

def cases2 : List String :=
  ((List.range 700).map fun k => flip bits2 (k * 7919 % bits2.length)) ++
    (List.range 300).map (fun k => rnd (k + 1000) (4 + k % 60))

def agree2 : Nat × Nat :=
  cases2.foldl (fun (a, n) h =>
    let c := checkGridXT D2 0 h box2
    let s := checkGridX P2 Ts2 0 h box2
    (a + (if c == s then 1 else 0), n + (if c then 1 else 0))) (0, 0)

theorem diff2 : agree2.1 = cases2.length := by native_decide

end RealFP.N6.XTest2
