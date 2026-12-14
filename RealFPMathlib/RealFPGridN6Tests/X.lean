import RealFPGridN6.X

/-! # Test: the format-5 checker (DRAFT)

A small format-5 problem with all three leaf kinds: d = 2, box x0 ∈ [0, 1], x1 ∈ [0, 3], split
rule sr = 2 (weights sinmax 1 1, c 1).
* tab atom: w = 3/2 + x0; axis 0 plain (u = x1), axis 1 arg (u = x1 − arg(cos x0 + i sin x0)
  = x1 − x0) on the 6 × 6 table `tiny` (period 2π/3, L = 2 except the vacuous cell (3, 3));
* family: c = 1, rows y0 = 1.1, 1.3; atom (x1 − y0)² ≤ 1/25;
* plain atoms: x0 ≥ 1/2, x1 ≥ 29/10.
`prodX` is a tiny greedy producer (tries tab, fam, plain leaves, else splits). The tree it
writes is checked by the C checker (`checkGridXT`) and by the specification (`checkGridX`), and
every one-bit mutation of it (and some random strings) gets the same verdict from both. -/

open Interval64 Interval64.KF RealFP.Grid

namespace RealFP.N6.XTest

def v (i : Nat) : IExpr := .var i
def q (r : Rat) : IExpr := .rat r

/-- The tiny table: n = 6 per axis, p = 2π/3, hlo = 0.349, hhi = 0.3491 (p/6 ≈ 0.34907), zlo = 1. -/
def ax6 : TabAxis := { n := 6, hlo := (0.349 : Float).toBits.toNat, hhi := (0.3491 : Float).toBits.toNat }
def ThT : TabHdr := { num := 2, den := 3, ax0 := ax6, ax1 := ax6, zlo := (1 : Float).toBits.toNat }
def LT : String := String.join ((List.range 36).map fun k =>
  if k == 3 * 6 + 3 then "3fe0000000000000" else "4000000000000000")
/-- Witness problem of the tiny table: z ≤ 100 (one atom; each job is one natural leaf). -/
def qsT : List GAtom := [{ e := v 2, upper := true, c := 100, ord := 0 }]
def tiny : XTab := { qs := qsT, hdr := ThT, L := LT, sha := "tiny" }

/-- Per-cell jobs of the tiny table: "0" (one natural leaf), "-" for the vacuous cell. -/
def rowsT : List String := (List.range 6).map fun i =>
  " ".intercalate ((List.range 6).map fun j => if i == 3 && j == 3 then "-" else "0")

def TT : TapesFor qsT 3 := TapesFor.build qsT 3

theorem tiny_hdr_ok : tiny.ok = true := by native_decide
theorem tiny_rows_ok : checkTabRows TT ThT LT 0 rowsT = true := by native_decide

def P : XProb where
  d := 2
  sr := 2
  weights := [.sinmax 1 1, .c 1]
  as := [{ e := v 0, upper := false, c := 1 / 2, ord := 0 },
         { e := v 1, upper := false, c := 29 / 10, ord := 0 }]
  tabs := [{ tab := 0, w := .add (q (3 / 2)) (v 0),
             ax := [(v 1, q 0, q 1, false), (v 1, .sin (v 0), .cos (v 0), true)] }]
  fams := [{ c := 1, rows := #[[⟨(1.1 : Float).toBits.toNat, (1.1 : Float).toBits.toNat⟩],
                                [⟨(1.3 : Float).toBits.toNat, (1.3 : Float).toBits.toNat⟩]],
             as := [{ e := .pow (.sub (v 1) (v 2)) 2, upper := true, c := 1 / 25, ord := 0 }] }]

def Ts : List XTab := [tiny]
def box : List Interval64 := [⟨0, 1⟩, ⟨0, 3⟩]

/-- The same problem with the cyclic split rule. -/
def P0 : XProb := { P with sr := 0, weights := [] }

def D : XData P Ts := XData.build P Ts
def D0 : XData P0 Ts := XData.build P0 Ts

/-- `w` bits of `n`, MSB first. -/
def natBits (w n : Nat) : List Bool := (List.range w).reverse.map fun t => n.testBit t

/-- Greedy producer (untrusted; tests only). -/
partial def prodX (P : XProb) (Ts : List XTab) (l depth : Nat) (env : Array Interval64) :
    Option (List Bool) := Id.run do
  let e := env.toList
  for t in List.range P.tabs.length do
    if tabOK P Ts t e then return some ([false, true, true, true, false] ++ natBits (wOf P.tabs.length) t)
  for f in List.range P.fams.length do
    let K := match P.fams[f]? with | some F => F.rows.size | none => 0
    for r in List.range K do
      if famOK P f r e then
        return some ([false, true, true, true, true, false] ++ natBits (wOf P.fams.length) f ++ natBits (wOf K) r)
  for j in List.range P.as.length do
    if checkV P.as none (.leaf j .nat) e then return some ([false, false, false] ++ natBits (wOf P.as.length) j)
  if depth == 0 then return none
  let i := splitVarX P.sr P.weights.toArray P.d l env
  let X := env.getD i zeroI
  let m := midF X.lo X.hi
  match prodX P Ts (l + 1) (depth - 1) (env.set! i ⟨X.lo, m⟩) with
  | none => return none
  | some L =>
    match prodX P Ts (l + 1) (depth - 1) (env.set! i ⟨m, X.hi⟩) with
    | none => return none
    | some R => return some (true :: L ++ R)

/-- Bits to hex (padded with 0 bits). -/
def toHex (bs : List Bool) : String :=
  let bs := bs ++ List.replicate ((4 - bs.length % 4) % 4) false
  String.ofList ((List.range (bs.length / 4)).map fun k =>
    let d := (List.range 4).foldl (fun a t => 2 * a + (if bs.getD (4 * k + t) false then 1 else 0)) 0
    (Nat.toDigits 16 d).head!)

def bitsP : List Bool := (prodX P Ts 0 40 box.toArray).getD []
def hexP : String := toHex bitsP
def hexP0 : String := toHex ((prodX P0 Ts 0 40 box.toArray).getD [])

/-- Leaf kinds of a tree written by `prodX` (tab, fam, plain), from the decoded tree. -/
def kinds : XCert → Nat × Nat × Nat
  | .tab _ => (1, 0, 0)
  | .fine _ => (1, 0, 0)
  | .fam _ _ => (0, 1, 0)
  | .plain _ => (0, 0, 1)
  | .auto => (0, 0, 1)
  | .split _ _ l r => let a := kinds l; let b := kinds r; (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  | .bad => (0, 0, 0)

theorem prod_found : bitsP ≠ [] ∧ hexP0 ≠ "" := by native_decide

/-- All three leaf kinds occur. -/
theorem prod_kinds : let k := kinds (decodeX P Ts 0 hexP box); 0 < k.1 ∧ 0 < k.2.1 ∧ 0 < k.2.2 := by
  native_decide





theorem checkC : checkGridXT D 0 hexP box = true := by native_decide
theorem checkC0 : checkGridXT D0 0 hexP0 box = true := by native_decide
theorem checkSpec : checkGridX P Ts 0 hexP box = true := by native_decide
theorem checkSpec0 : checkGridX P0 Ts 0 hexP0 box = true := by native_decide

/-- Flip bit `k`. -/
def flip (bs : List Bool) (k : Nat) : String := toHex (bs.set k (!bs.getD k false))

/-- Pseudo-random hex strings (LCG). -/
def rnd (seed n : Nat) : String := Id.run do
  let mut x := seed
  let mut s := ""
  for _ in [0:n] do
    x := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    s := s.push (Nat.toDigits 16 ((x >>> 60) % 16)).head!
  return s

def cases : List String :=
  (List.range bitsP.length).map (flip bitsP) ++ (List.range 300).map (fun k => rnd k (4 + k % 40)) ++
    ["", "0", "f", "ffffffff", "7", "77", "70", "78", "7c"]

/-- C and specification agree on every mutation (count of accepted, and agreement). -/
def agree (D : XData P Ts) : Nat × Nat :=
  cases.foldl (fun (a, n) h =>
    let c := checkGridXT D 0 h box
    let s := checkGridX P Ts 0 h box
    (a + (if c == s then 1 else 0), n + (if c then 1 else 0))) (0, 0)

theorem diff_agree : (agree D).1 = cases.length := by native_decide

/-- The problem text (§2). -/
def textP : String := (problemTextX P Ts box).getD ""
theorem text_some : textP ≠ "" := by native_decide

end RealFP.N6.XTest
