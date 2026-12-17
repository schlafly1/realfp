import RealFPGridX.X
import RealFPGridN6.Problem6Rows

/-! # The N=6 problem as a Lean value (DRAFT, wip-n6mvs; not imported by the default roots)

A port of math's `n6defs.py` / `gen_problem.py` (/workspace/n6proto/producer/src) to an `XProb`,
for `problemTextX` (N6-draft.md, sphere-packing; realfp history 5caf049, §2). Variables `x0..x14` = (t_k, ψ_k, σ_k), k = 1..5; triangle
0 is the pole, spin 0. `n6Prob g` takes the **goal constants** `g : Goals`:
* `tiny` (default `2^-1100`, D2): the closest-pair atoms are `d_ij − t_1 ≤ −tiny` and the order atoms
  `t_k − t_{k+1} ≥ tiny`; Lean rounds the bound outward (bits `8000000000000001` / `0000000000000001`,
  test `strict_bits`);
* `collar` (default: the binary64 `3feffb0278c89d3d` = math's `collar_const(2.0, 1e-9)`): the family
  atoms are `cos(t_k − tc_k) − sin t_k sin tc_k (1 − cos(ψ_k − ψc_k)) ≥ collar`.
Atoms: 14 closest-pair (pairs ≠ (0,1)) and 3 order plain atoms, 15 tab atoms (one per pair, all on
table 0, both axes `arg`), 1 family (c = 10, K = 4320, 5 atoms), split rule weighted (sr = 2). The box
is math's `box0()` (bits); the table is the coarse 1200 × 1200 header with an empty L literal (the
literal is not needed to write the problem text). -/

open Interval64 Interval64.KF Interval64.Spec

namespace RealFP.N6.P6
open RealFP.Grid

/-- The goal constants. -/
structure Goals where
  tiny : Rat := 1 / 2 ^ 1100
  collar : Rat := (bitsToRat? (0x3feffb0278c89d3d : UInt64)).getD 0

/-- Triangle `k ≥ 1`: `(t, ψ, σ)`. -/
def tri (k : Nat) : IExpr × IExpr × IExpr :=
  (.var (3 * (k - 1)), .var (3 * (k - 1) + 1), .var (3 * (k - 1) + 2))

/-- `(d, s0, Y0, X0, s1, Y1, X1)` of the pair `i < j` (math's `pair_exprs`). -/
def pairExprs (i j : Nat) : IExpr × IExpr × IExpr × IExpr × IExpr × IExpr × IExpr :=
  let (tj, pj, sj) := tri j
  if i == 0 then
    let st := IExpr.sin tj
    (tj, .rat 0, .mul st (.sin pj), .mul st (.cos pj), sj, .rat 0, .neg st)
  else
    let (ti, pi', si) := tri i
    let ci := IExpr.cos ti
    let sni := IExpr.sin ti
    let cj := IExpr.cos tj
    let snj := IExpr.sin tj
    let D := IExpr.sub pj pi'
    let cD := IExpr.cos D
    let sD := IExpr.sin D
    (.acos (.add (.mul ci cj) (.mul (.mul sni snj) cD)), si, .mul snj sD,
     .sub (.mul (.mul ci snj) cD) (.mul sni cj), sj, .mul sni (.neg sD),
     .sub (.mul (.mul cj sni) cD) (.mul snj ci))

/-- The 15 pairs, in math's order. -/
def pairs : List (Nat × Nat) :=
  (List.range 6).flatMap fun i => ((List.range 6).filter (i < ·)).map fun j => (i, j)

/-- The 17 plain atoms: 14 closest-pair, then 3 order. -/
def plainAtoms (g : Goals) : List GAtom :=
  ((pairs.filter (· ≠ (0, 1))).map fun (i, j) =>
    { e := .sub (pairExprs i j).1 (.var 0), upper := true, c := -g.tiny, ord := 0 }) ++
  ((List.range 3).map fun t =>
    { e := .sub (tri (t + 2)).1 (tri (t + 3)).1, upper := false, c := g.tiny, ord := 0 })

/-- The 15 tab atoms (table 0): `w = d_ij`, axis 0 from `(s0, Y0, X0)`, axis 1 from `(s1, Y1, X1)`. -/
def tabAtoms : List TabAtom :=
  pairs.map fun (i, j) =>
    let (d, s0, Y0, X0, s1, Y1, X1) := pairExprs i j
    { tab := 0, w := d, ax := [(s0, Y0, X0, true), (s1, Y1, X1, true)] }

/-- The family rows: copies, ten degenerate centres each (`Problem6Rows`). -/
def rows : Array (List KI) :=
  ((rowsHex.splitOn "\n").filter (· ≠ "")).toArray.map fun l =>
    (List.range 10).map fun k =>
      let b := (hexAcc l (16 * k) 16 0) % 2 ^ 64
      ⟨b, b⟩

/-- The collar family (row constants are variables 15..24). -/
def collarFam (g : Goals) : FamAtoms where
  c := 10
  rows := rows
  as := (List.range 5).map fun k =>
    let tk := IExpr.var (3 * k)
    let pk := IExpr.var (3 * k + 1)
    let tc := IExpr.var (15 + 2 * k)
    let pc := IExpr.var (16 + 2 * k)
    { e := .sub (.cos (.sub tk tc)) (.mul (.mul (.sin tk) (.sin tc)) (.sub (.rat 1) (.cos (.sub pk pc)))),
      upper := false, c := g.collar, ord := 0 }

/-- The weights: `c 1`, `sinmax (3k) 1`, `c 1` for each triangle. -/
def weights6 : List SrW :=
  (List.range 5).flatMap fun k => [.c 1, .sinmax (3 * k) 1, .c 1]

/-- **The N=6 problem** with the goal constants `g`; **[D4]** `auto := true` sets the auto-leaf flag
(opt-in; the default problem and its text are unchanged). -/
def n6Prob (g : Goals := {}) (auto : Bool := false) : XProb where
  auto := auto
  d := 15
  sr := 2
  weights := weights6
  as := plainAtoms g
  tabs := tabAtoms
  fams := [collarFam g]

/-- The coarse table's axis: n = 1200, `hlo, hhi` = `3f5c987103b761f4, 3f5c987103b761f6`. -/
def ax1200 : TabAxis := { n := 1200, hlo := 0x3f5c987103b761f4, hhi := 0x3f5c987103b761f6 }

/-- The coarse table header: period 2π/3, `zlo = 3ff60277ac037689` (RD(2r)). -/
def hdr6 : TabHdr := { num := 2, den := 3, ax0 := ax1200, ax1 := ax1200, zlo := 0x3ff60277ac037689 }

/-- Table 0 for the problem text: header and sha256 only (the L literal is separate; empty here,
so `XTab.ok` is false for this value). `sha` is math's `tab_d2.table` digest. -/
def table6 (sha : String := "9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa") : XTab :=
  { qs := [], hdr := hdr6, L := "", sha := sha }

/-- math's `box0()` (bits). -/
def box0Bits6 : List (Nat × Nat) :=
  [(0x3ff60277ac037689, 0x3ff921fb54442d19), (0, 0x3ff0c152382d7366), (0, 0x4000c152382d7366)] ++
  (List.range 4).flatMap fun _ =>
    [(0x3ff60277ac037689, 0x400921fb54442d19), (0, 0x401921fb54442d19), (0, 0x4000c152382d7366)]

def box6 : List Interval64 := box0Bits6.map fun (a, b) => ⟨toFlC a, toFlC b⟩

/-- The problem text (§2) for the goal constants `g`. -/
def problemText6 (g : Goals := {}) (sha : String := "9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa")
    (auto : Bool := false) : Option String :=
  problemTextX (n6Prob g auto) [table6 sha] box6

/-- **[D4] (Q3)** Where the family rows come from (campaign metadata, not checked): the file and its
sha256. Root lists and chunks carry it as the comment line `# rows n6_best.json sha256 <hex>`. -/
def rowsSource : String × String :=
  ("n6_best.json", "226e6edd9d72aba2e5f2dd0f7cee6180c4c38bd7446bb6ecd687f20398c076a0")

/-- The comment line of `rowsSource`. -/
def rowsComment : String := s!"# rows {rowsSource.1} sha256 {rowsSource.2}"

end RealFP.N6.P6
