import RealFPGridN6Tests.Roots
import RealFPGridN6Tests.X2

/-! # Test: DRAFT 3 cut nodes (E1, E2) and range minima (E5)

* `prodZ`: a greedy producer with cuts (table-entry contractions `s = 3`, peels `s = 0, 1, 2`,
  else rule splits). Its trees on the tiny problem (`demoCut`: end to end, from the C check) and on
  the 120 × 120 problem; 1000 mutations / random strings: C and specification agree.
* Cuts inside a monotonicity subtree (hand-written trees): accepted; a cut on the fixed variable,
  and a tab leaf inside the subtree, are rejected (C and specification).
* Chunk `top` with cuts (`topTreeX`): a pass-0 tree with a rule split and a cut, closed by jobs:
  `demoTop` (mode A, end to end).
* E5: the C range-minimum query against `tabScan` on random index ranges (wraps, whole axes,
  empty ranges, vacuous cells), on the tiny table, the 120 × 120 table, a copy with vacuous cells,
  and a table with a NaN entry (rejected by `XTab.ok`; the C query falls back to the scan). -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6

namespace RealFP.N6.XTest3

open RealFP.N6.XTest (v q toHex flip rnd natBits P Ts box D tiny tiny_cert bsP box0K ThT LT)
open RealFP.N6.XTest2 (P2 Ts2 box2 D2 T120)

/-- A leaf's bits (plain, then fam, then tab), as `prodY`. -/
def leafBits (P : XProb) (Ts : List XTab) (e : List Interval64) : Option (List Bool) := Id.run do
  for j in List.range P.as.length do
    if checkV P.as none (.leaf j .nat) e then return some ([false, false, false] ++ natBits (wOf P.as.length) j)
  for f in List.range P.fams.length do
    let K := match P.fams[f]? with | some F => F.rows.size | none => 0
    for r in List.range K do
      if famOK P f r e then
        return some ([false, true, true, true, true, false] ++ natBits (wOf P.fams.length) f ++ natBits (wOf K) r)
  for t in List.range P.tabs.length do
    if tabOK P Ts t e then return some ([false, true, true, true, false] ++ natBits (wOf P.tabs.length) t)
  return none

/-- Cut prefix and fields (§3.1, DRAFT 3). -/
def cutBits (P : XProb) (Ts : List XTab) (v s : Nat) (tij : Option (Nat × Nat × Nat)) : List Bool :=
  [false, true, true, true, true, true] ++ natBits (wOf P.d) v ++ natBits 2 s ++
    match tij with
    | some (t, i, j) =>
      let (n0, n1) := match Ts[t]? with | some T => (T.hdr.ax0.n, T.hdr.ax1.n) | none => (0, 0)
      natBits (wOf Ts.length) t ++ natBits (wOf n0) i ++ natBits (wOf n1) j
    | none => []

/-- Greedy producer with cuts: bits, number of peels (s ≤ 2), number of table cuts (s = 3). -/
partial def prodZ (P : XProb) (Ts : List XTab) (cand : List (Nat × Nat)) (l depth : Nat)
    (env : Array Interval64) : Option (List Bool × Nat × Nat) := Id.run do
  if let some b := leafBits P Ts env.toList then return some (b, 0, 0)
  if depth == 0 then return none
  for vv in List.range P.d do
    let X := env.getD vv zeroI
    if let some T := Ts[0]? then
      for (i, j) in cand do
        let x := tabEntry T.hdr T.L i j
        if X.lo < x && x < X.hi then
          if let some lb := leafBits P Ts (env.set! vv ⟨X.lo, x⟩).toList then
            return (prodZ P Ts cand (l + 1) (depth - 1) (env.set! vv ⟨x, X.hi⟩)).map fun (rb, a, c) =>
              (cutBits P Ts vv 3 (some (0, i, j)) ++ lb ++ rb, a, c + 1)
          if let some rb := leafBits P Ts (env.set! vv ⟨x, X.hi⟩).toList then
            return (prodZ P Ts cand (l + 1) (depth - 1) (env.set! vv ⟨X.lo, x⟩)).map fun (lb, a, c) =>
              (cutBits P Ts vv 3 (some (0, i, j)) ++ lb ++ rb, a, c + 1)
    let m := midF X.lo X.hi
    for s in [0, 1, 2] do
      let x := if s == 0 then midF X.lo m else if s == 1 then m else midF m X.hi
      if X.lo < x && x < X.hi then
        if let some lb := leafBits P Ts (env.set! vv ⟨X.lo, x⟩).toList then
          return (prodZ P Ts cand (l + 1) (depth - 1) (env.set! vv ⟨x, X.hi⟩)).map fun (rb, a, c) =>
            (cutBits P Ts vv s none ++ lb ++ rb, a + 1, c)
        if let some rb := leafBits P Ts (env.set! vv ⟨x, X.hi⟩).toList then
          return (prodZ P Ts cand (l + 1) (depth - 1) (env.set! vv ⟨X.lo, x⟩)).map fun (lb, a, c) =>
            (cutBits P Ts vv s none ++ lb ++ rb, a + 1, c)
  let i := splitVarX P.sr P.weights.toArray P.d l env
  let X := env.getD i zeroI
  let m := midF X.lo X.hi
  match prodZ P Ts cand (l + 1) (depth - 1) (env.set! i ⟨X.lo, m⟩) with
  | none => return none
  | some (L, a1, c1) =>
    match prodZ P Ts cand (l + 1) (depth - 1) (env.set! i ⟨m, X.hi⟩) with
    | none => return none
    | some (R, a2, c2) => return some (true :: L ++ R, a1 + a2, c1 + c2)

/-! ### The tiny problem, end to end -/

def candT : List (Nat × Nat) := [(0, 0), (3, 3)]
def resT : List Bool × Nat × Nat := (prodZ P Ts candT 0 30 box.toArray).getD ([], 0, 0)
def hexT : String := toHex resT.1

theorem foundT : resT.1 ≠ [] ∧ 0 < resT.2.2 := by native_decide
theorem checkT : checkGridXT D 0 hexT ((boxes bsP).map toIC) = true ∧
    checkGridX P Ts 0 hexT ((boxes bsP).map toIC) = true := by native_decide

/-- **End to end with cut nodes** (a table-entry cut at `L[0][0] = 2` among them). -/
theorem demoCut (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds P Ts xs :=
  proveX D (fun T hT => by simp only [Ts, List.mem_singleton] at hT; subst hT; exact tiny_cert) (noRefs rfl)
    bsP 0 hexT checkT.1 xs h

/-! ### The 120 × 120 problem: C against the specification -/

def candZ : List (Nat × Nat) := (List.range 40).map fun k => (k * 37 % 120, k * 53 % 120)
def resZ : List Bool × Nat × Nat := (prodZ P2 Ts2 candZ 0 26 box2.toArray).getD ([], 0, 0)
def bitsZ : List Bool := resZ.1
def hexZ : String := toHex bitsZ

theorem foundZ : bitsZ ≠ [] ∧ 0 < resZ.2.1 ∧ 0 < resZ.2.2 := by native_decide
theorem checkZ : checkGridXT D2 0 hexZ box2 = true ∧ checkGridX P2 Ts2 0 hexZ box2 = true := by
  native_decide

def casesZ : List String :=
  ((List.range 700).map fun k => flip bitsZ (k * 7919 % bitsZ.length)) ++
    (List.range 300).map (fun k => rnd (k + 5000) (6 + k % 60))

def agreeZ : Nat × Nat :=
  casesZ.foldl (fun (a, n) h =>
    let c := checkGridXT D2 0 h box2
    let s := checkGridX P2 Ts2 0 h box2
    (a + (if c == s then 1 else 0), n + (if c then 1 else 0))) (0, 0)

theorem diffZ : agreeZ.1 = casesZ.length := by native_decide

/-! ### Cuts inside a monotonicity subtree -/

/-- x0 + x1 ≥ 1 on [1, 2] × [0, 3], cyclic rule. -/
def PM : XProb := { d := 2, as := [{ e := .add (v 0) (v 1), upper := false, c := 1, ord := 0 }] }
def boxM : List Interval64 := [⟨1, 2⟩, ⟨0, 3⟩]
def DM : XData PM [] := XData.build PM []

def bs (s : String) : List Bool := s.toList.filterMap fun c =>
  if c == '0' then some false else if c == '1' then some true else none

/-- mono (var 0, increasing) { cut (var 1, s = 01) { leaf, leaf } }. -/
def hexM1 : String := toHex (bs "0110 0 1 011111 1 01 000 000")
/-- the same cut on the fixed variable 0 (lo = hi): bad. -/
def hexM2 : String := toHex (bs "0110 0 1 011111 0 01 000 000")
/-- a tab leaf code inside the subtree: bad. -/
def hexM3 : String := toHex (bs "0110 0 1 01110 000")
/-- a quarter peel (s = 00) and a table-free s = 11 attempt (no table: bad). -/
def hexM4 : String := toHex (bs "0110 0 1 011111 1 00 000 000")
def hexM5 : String := toHex (bs "0110 0 1 011111 1 11 000 000")

def verdicts (h : String) : Bool × Bool := (checkGridXT DM 0 h boxM, checkGridX PM [] 0 h boxM)

theorem mono_cuts :
    verdicts hexM1 = (true, true) ∧ verdicts hexM2 = (false, false) ∧
    verdicts hexM3 = (false, false) ∧ verdicts hexM4 = (true, true) ∧
    verdicts hexM5 = (false, false) ∧ DM.tp.isSome = true := by native_decide

/-- The decoded tree: the cut is a format-4 split at 1.5 = midF 0 3. -/
theorem mono_cut_point :
    (match decodeX PM [] 0 hexM1 boxM with
     | .plain (.mono 0 0 true (.split 1 m _ _)) => m == (1.5 : Float).toBits.toNat
     | _ => false) = true := by native_decide

/-! ### Chunk top with cuts (E2), mode A -/

/-- top: rule split (sr = 2 picks x1 at depth 0), lower half a record; upper half: cut x1 at
`L[0][0] = 2` (fields `1 11 000 000`), both records. -/
def topBits : String := toHex (bs "1 00 01 1 11 000 000 00 00")
def dummy : List CLeaf := [.opn, .opn, .opn]
def boxesTop : List (List KI) :=
  ((topTreeX P Ts topBits dummy 0 box0K).bind fun t => openRoots t box0K).getD []

def jobAt (l : Nat) (b : List KI) : CLeaf :=
  .job l (toHex ((prodZ P Ts candT l 30 (b.map toIC).toArray).getD ([], 0, 0)).1)

def recsTop : List CLeaf :=
  [jobAt 1 (boxesTop.getD 0 []), jobAt 2 (boxesTop.getD 1 []), jobAt 2 (boxesTop.getD 2 [])]
def topT : PTree := (topTreeX P Ts topBits recsTop 0 box0K).getD (.leaf .opn)
def passesT : List (List PTree) := [[topT]]
def lsT : List (List KI × CLeaf) := (campaignLeaves passesT box0K).getD []

theorem top_shape : boxesTop.length = 3 ∧ (topTreeX P Ts topBits recsTop 0 box0K).isSome = true ∧
    (match topT with
     | .split _ _ _ (.split 1 m _ _) => m == (2.0 : Float).toBits.toNat
     | _ => false) = true := by native_decide

theorem chainT : campaignLeaves passesT (boxes bsP) = some lsT := by
  have h : (campaignLeaves passesT box0K).isSome = true := by native_decide
  show campaignLeaves passesT box0K = some ((campaignLeaves passesT box0K).getD [])
  revert h; cases campaignLeaves passesT box0K <;> simp
theorem leavesT : lsT.length = 3 ∧ lsT.all (leafOKX D) = true := by native_decide

/-- **Mode A with a cut in the chunk top**: the problem on box0. -/
theorem demoTop (xs : List ℝ) (h : RealFP.InBoxes xs bsP) : XHolds P Ts xs :=
  proveCampaignX D (fun T hT => by simp only [Ts, List.mem_singleton] at hT; subst hT; exact tiny_cert) (noRefs rfl)
    bsP passesT lsT chainT leavesT.2 xs h

/-! ### E5: range minima against the scan -/

/-- The 120 × 120 table with every 37th entry replaced by 1.0 (below zlo: vacuous). -/
def Lvac : String := String.join ((List.range (120 * 120)).map fun k =>
  if k % 37 == 0 then "3ff0000000000000" else hex16 (entryBits T120.hdr T120.L (k / 120) (k % 120)))
def Tvac : XTab := { T120 with L := Lvac }
/-- The tiny table with a NaN entry at (2, 4). -/
def Tnan : XTab := { tiny with L := String.join ((List.range 36).map fun k =>
  if k == 2 * 6 + 4 then "7ff8000000000000" else hex16 (entryBits ThT LT (k / 6) (k % 6))) }

def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Random index range on an axis of `n` cells: whole (1/8), else start in [-3n, 3n] and length
in [-1, n - 1] (length ≤ 0: empty). -/
def rrange (n x : Nat) : Option (Int × Int) :=
  if (x >>> 61) % 8 == 0 then none else
    let a : Int := ((x >>> 20) % (6 * n + 1) : Nat) - 3 * n
    let len : Int := ((x >>> 40) % (n + 1) : Nat) - 1
    some (a, a + len - 1)

def whis (T : XTab) : List Float :=
  [fb T.hdr.zlo, 1.0, 1.5, 1.7, 1.8, 1.9, 1.95, 2.0, 2.1, 0.5, tabEntry T.hdr T.L 0 0,
   tabEntry T.hdr T.L 1 1, (0 : Float) / 0, (1 : Float) / 0, -(1 : Float) / 0]

/-- (agreements, accepted) over `n` random queries. -/
def rmqAgree (T : XTab) (seed n : Nat) : Nat × Nat := Id.run do
  let ws := whis T
  let mut x := seed
  let mut a := 0
  let mut c := 0
  for _ in [0:n] do
    x := lcg x
    let r0 := rrange T.hdr.ax0.n x
    x := lcg x
    let r1 := rrange T.hdr.ax1.n x
    x := lcg x
    let whi := ws.getD (x % ws.length) 0
    let s := tabScan T.hdr T.L whi r0 r1
    if tabQueryC T whi r0 r1 == s then a := a + 1
    if s then c := c + 1
  return (a, c)

theorem tables_ok : tiny.ok = true ∧ T120.ok = true ∧ Tvac.ok = true ∧ Tnan.ok = false := by
  native_decide

theorem rmq_tiny : let r := rmqAgree tiny 1 3000; r.1 = 3000 ∧ 0 < r.2 := by native_decide
theorem rmq_120 : let r := rmqAgree T120 2 3000; r.1 = 3000 ∧ 0 < r.2 := by native_decide
theorem rmq_vac : let r := rmqAgree Tvac 3 3000; r.1 = 3000 ∧ 0 < r.2 := by native_decide
theorem rmq_nan : let r := rmqAgree Tnan 4 3000; r.1 = 3000 ∧ 0 < r.2 := by native_decide

end RealFP.N6.XTest3
