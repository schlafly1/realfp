import RealFPGridN6Tests.X
import RealFPGridN6Sound.Stages

/-! # Test: two format-5 stages composed into one theorem (docs/stages.md)

A toy with the shape of the N=6 collar stages. d = 2, box0 = [0, 1]², split rule cyclic, no table.
* plain atom: x0² + x1² ≥ 1/100 (the point is far from the "optimum" (0, 0));
* family (c = 2, one row (0, 0)): (x0 − y0)² + (x1 − y1)² ≤ c ("within the collar").
Stage 1 has the narrow collar c = 1/400 (radius 0.05): the annulus 0.05 < r < 0.1 can be closed by
neither, so its above tree (pre-split depth ≤ 8, jobs of depth ≤ 6) leaves open boxes there.
Stage 2 has the wide collar c = 1/50 (radius ≈ 0.141 > 0.1) and starts on exactly those boxes,
with their depths (`openRootsD`), and closes all of them. Stage 1's claim implies stage 2's
(`XHolds_weaken_fams`), so `toy_two_stages` proves stage 2's claim on all of box0. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.N6

namespace RealFP.N6.StageTest

set_option linter.concreteInstances false

def sq (e : IExpr) : IExpr := .pow e 2
def r2 : IExpr := .add (sq (.var 0)) (sq (.var 1))

def collarAtom (c : ℚ) : GAtom :=
  { e := .add (sq (.sub (.var 0) (.var 2))) (sq (.sub (.var 1) (.var 3))), upper := true, c := c,
    ord := 0 }
def famT (c : ℚ) : FamAtoms := { c := 2, rows := #[[⟨0, 0⟩, ⟨0, 0⟩]], as := [collarAtom c] }
def toyP (c : ℚ) : XProb :=
  { d := 2, as := [{ e := r2, upper := false, c := 1 / 100, ord := 0 }], fams := [famT c] }

def P1 : XProb := toyP (1 / 400)
def P2 : XProb := toyP (1 / 50)
def D1 : XData P1 [] := XData.build _ _
def D2 : XData P2 [] := XData.build _ _

def bsT : List (ℚ × ℚ) := [(0, 1), (0, 1)]
def box0 : List KI := boxes bsT

/-- A job for box `b` at depth `l` (the tests' greedy producer, at most `depth` more levels). -/
def jobOr (P : XProb) (l depth : Nat) (b : List KI) : Option CLeaf :=
  (XTest.prodX P [] l depth (b.map toIC).toArray).map fun bits => .job l (XTest.toHex bits)

/-- Untrusted above-tree producer: a job if one is found, else split at the midpoint of variable
`l % 2` (cyclic) up to `k` more levels, else an open leaf. -/
def aboveT (P : XProb) : Nat → Nat → List KI → PTree
  | k, l, b =>
    match jobOr P l 6 b with
    | some j => .leaf j
    | none =>
      match k with
      | 0 => .leaf .opn
      | k + 1 =>
        let i := l % 2
        let X := (b.map toIC).getD i zeroI
        let m := (midF X.lo X.hi).toBits.toNat
        .split i m (aboveT P k (l + 1) (kLower b i m)) (aboveT P k (l + 1) (kUpper b i m))

/-! Stage 1: narrow collar, from box0. -/

def t1 : PTree := aboveT P1 8 0 box0
def passes1 : List (List PTree) := [[t1]]
def roots1 : List (Nat × List KI) := [(0, box0)]
def res1 : List (List KI × CLeaf) × List (List KI) := (campaignOpenD passes1 roots1).getD ([], [])
def ls1 : List (List KI × CLeaf) := res1.1
def opens1 : List (List KI) := res1.2

theorem chain1 : campaignOpenD passes1 roots1 = some (ls1, opens1) := by
  have h : (campaignOpenD passes1 roots1).isSome = true := by native_decide
  show _ = some (((campaignOpenD passes1 roots1).getD ([], [])).1,
    ((campaignOpenD passes1 roots1).getD ([], [])).2)
  revert h; cases campaignOpenD passes1 roots1 <;> simp

theorem leaves1 : ls1.all (leafOKX D1) = true := by native_decide

/-- Stage 1 really leaves open boxes (a non-trivial composition): 4, all at depth 8. -/
theorem opens1_count : opens1.length = 4 ∧ ls1.length = 6 ∧
    ((openRootsD t1 0 box0).getD []).map (·.1) = [8, 8, 8, 8] := by native_decide

/-- The producer with the narrow collar cannot close the open boxes (at 10 more levels). -/
theorem p1_fails_on_opens : ((openRootsD t1 0 box0).getD []).all
    (fun r => (jobOr P1 r.1 10 r.2).isNone) = true := by native_decide

/-! Stage 2: wide collar, from stage 1's open boxes with their depths. -/

def roots2 : List (Nat × List KI) := (openRootsD t1 0 box0).getD []
def passes2 : List (List PTree) := [roots2.map fun r => .leaf ((jobOr P2 r.1 12 r.2).getD .opn)]
def ls2 : List (List KI × CLeaf) := (campaignLeavesD passes2 roots2).getD []

theorem chain2L : campaignLeavesD passes2 roots2 = some ls2 := by
  unfold ls2; cases h : campaignLeavesD passes2 roots2 with
  | none => exact absurd h (by native_decide)
  | some l => rfl

theorem chain2 : campaignOpenD passes2 roots2 = some (ls2, []) :=
  campaignOpenD_of_campaignLeavesD _ _ _ chain2L

theorem leaves2 : ls2.all (leafOKX D2) = true := by native_decide

/-- The link: every open box of stage 1 is a root of stage 2. -/
theorem link : opens1.all (fun o => (roots2.map Prod.snd).contains o) = true := by native_decide

/-! Composition. -/

/-- Stage 1's claim (narrow collar) implies stage 2's (wide collar). -/
theorem weaken12 {xs : List ℝ} (h : XHolds P1 [] xs) : XHolds P2 [] xs :=
  XHolds_weaken_fams (P := P1) (P' := P2) rfl rfl (by
    intro F hF
    change F ∈ [famT (1 / 400)] at hF
    rw [List.mem_singleton] at hF
    subst hF
    refine ⟨famT (1 / 50), List.mem_singleton_self _, rfl, ?_⟩
    intro a' ha'
    change a' ∈ [collarAtom (1 / 50)] at ha'
    rw [List.mem_singleton] at ha'
    subst ha'
    exact ⟨collarAtom (1 / 400), List.mem_singleton_self _, fun xs h =>
      GAtom.Holds_weaken (collarAtom (1 / 400)) (1 / 50) (by
        show (1 / 400 : ℚ) ≤ 1 / 50
        norm_num) h⟩) h

/-- **End to end, two stages**: at every point of box0, stage 2's claim holds (the plain atom, or
the wide-collar family atom). -/
theorem toy_two_stages (xs : List ℝ) (h : RealFP.InBoxes xs bsT) : XHolds P2 [] xs :=
  proveTwoStagesX D1 D2 (by simp) (by simp) (by simp) (by simp) _ (fun _ h => weaken12 h) (fun _ h => h)
    passes1 roots1 ls1 opens1 chain1 leaves1 passes2 roots2 ls2 chain2 leaves2 link bsT
    (List.mem_singleton_self _) xs h

/-- The same through the n-stage form (`stages_sound` over a list of two `xStage`s). -/
theorem toy_stages_list (xs : List ℝ) (h : RealFP.InBoxes xs bsT) : XHolds P2 [] xs :=
  stages_sound_on (XHolds P2 []) (fun xs => RealFP.InBoxes xs bsT)
    (xStage D1 (by simp) (by simp) passes1 roots1 ls1 opens1 chain1 leaves1)
    [xStage D2 (by simp) (by simp) passes2 roots2 ls2 [] chain2 leaves2]
    (fun _ hx => inSome_boxes (List.mem_singleton_self _) hx)
    ⟨rest_sub_dom_of_all kiSys link, rest_nil kiSys⟩
    (by
      intro R hR x _ hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · exact weaken12 hc
      · exact hc)
    xs h

end RealFP.N6.StageTest
