# Composing certificate stages

No certificate format changes: stages reuse the `xgrid` (Extended Grid) problem text, root list `draft 2`, chunks and job
records as they are ([CertificateFormats.md §2.9](CertificateFormats.md#29-format-5-box-search-certificates-with-tables-families-cuts-and-campaigns)).
Only new Lean definitions and theorems.

## Why

A proof by exhaustion may need more than one stage. Stage 0 starts on the whole domain and leaves a
few boxes open. Stage 1 starts on those boxes, possibly with a *different problem*: other goal
constants (for example a wider tolerance near a boundary), other atoms or other tables. More
stages may follow. The last stage leaves nothing open. We want **one theorem on the whole original
domain**.

The stages prove different claims (`XHolds P1 Ts1`, `XHolds P2 Ts2`, ...). They are combined
through a **common target** `Q`: each stage's claim must imply `Q` on that stage's region. Usually
`Q` is the weakest claim, e.g. the last stage's `XHolds`.

## The generic layer (`RealFPGrid/Stages.lean`, no floating point)

```lean
structure Stage (X : Type u) where
  dom : X → Prop          -- where the stage starts (e.g. the union of its root boxes)
  claim : X → Prop        -- what its closed leaves prove
  rest : X → Prop         -- what it leaves open (the union of its open boxes)
  valid : ∀ x, dom x → claim x ∨ rest x

def Linked : List (Stage X) → Prop
  | [] => True
  | [S] => ∀ x, ¬ S.rest x                       -- the last stage leaves nothing
  | S :: T :: Ss => (∀ x, S.rest x → T.dom x) ∧ Linked (T :: Ss)

theorem stages_sound (Q : X → Prop) :
    ∀ (S : Stage X) (Ss : List (Stage X)), Linked (S :: Ss) →
      (∀ R ∈ S :: Ss, ∀ x, R.dom x → R.claim x → Q x) →
      ∀ x, S.dom x → Q x
```

Also `stages_sound_on` (on a domain `D ⊆ S.dom`), `two_stages_sound` and `Stage.weaken`.

Box stages over any split system (`SplitSys`):

* `chainOpen ok lower upper isOpen passes roots : Option (closed leaves × open boxes)`: a chain of
  passes exactly as `chainLeaves`, except that the last pass may keep open leaves; those are
  returned (in preorder). `chainOpen_of_chainLeaves`: a complete chain gives `(ls, [])`.
* `chainOpen_sound`: if `Q` holds on every closed leaf box, then every point of every root satisfies
  `Q` or lies in one of the open boxes.
* `boxStage`: a checked `chainOpen` as a `Stage` (`dom` = some root contains the point, `rest` = some
  open box contains it).
* The link condition is checked on bit patterns: `rest_sub_dom_of_all` takes
  `opens.all (fun o => roots'.contains o) = true` (by `decide` / `native_decide`): **every open box
  of stage k is literally a root of stage k + 1**. Stage k + 1 may have extra roots (its root set
  contains stage k's open set); it does not need the same order. `rest_nil`: an empty open list.

## Extended Grid `xgrid` (`RealFPGridXSound/Stages.lean`; generic, not N=6-specific)

* `campaignOpenD passes roots`: an `xgrid` campaign over depth-annotated roots (root list `draft 2`)
  whose last pass may keep `open` records.
* `campaignOpen_soundXD`: on every root, `XHolds P Ts` or the point is in an open box.
* `xStage D hT passes roots ls opens hc hl : Stage (List ℝ)` with `dom = InSome kiSys (roots.map
  Prod.snd)`, `claim = XHolds P Ts`, `rest = InSome kiSys opens`. Each stage has its own problem
  `P`, tables `Ts`, `XData` and table certificates.
* `inSome_boxes`: in mode A, stage 0's roots contain `boxes bs` (box0), so every point of `bs` is in
  stage 0's domain.
* `proveTwoStagesX`: two stages on rational boxes, to any common target `Q`:

```lean
theorem proveTwoStagesX (D1 : XData P1 Ts1) (D2 : XData P2 Ts2) (hT1 …) (hT2 …) (Q : List ℝ → Prop)
    (hQ1 : ∀ xs, XHolds P1 Ts1 xs → Q xs) (hQ2 : ∀ xs, XHolds P2 Ts2 xs → Q xs)
    (passes1 roots1 ls1 opens1) (hc1 : campaignOpenD passes1 roots1 = some (ls1, opens1))
    (hl1 : ls1.all (leafOKX D1) = true)
    (passes2 roots2 ls2) (hc2 : campaignOpenD passes2 roots2 = some (ls2, []))
    (hl2 : ls2.all (leafOKX D2) = true)
    (hlink : opens1.all (fun o => (roots2.map Prod.snd).contains o) = true)
    (bs) (h0 : boxes bs ∈ roots1.map Prod.snd) (xs) (hxs : RealFP.InBoxes xs bs) : Q xs
```

  For n stages, use `stages_sound_on` with a list of `xStage`s (test `toy_stages_list`).
* Weakening, so that different problems reach one target:
  `GAtom.Holds_weaken` (a goal constant moved outwards: down for `≥`, up for `≤`),
  `FamWeaker F F'` (same rows, each atom of `F'` follows from one of `F`) and `FamHolds_mono`,
  `XHolds_mono` (by cases, fully general), `XHolds_weaken_fams` (same plain and tab atoms, weaker
  families).

## Example: the N=6 application (`sphere-packing/lean-n6/RealFPGridN6Sound/Problem6Stages.lean`)

What the collar means (math, answers-for-lean.md §1): the fam leaf proves
`cos(dist(c_k, row_k)) ≥ c_W` for all five centres, i.e. every centre is within `W_eff = acos(c_W)` of
the matching centre of some copy row. So a **smaller `c_W` (wider collar) is a weaker claim**, and
the plain and tab atoms do not depend on the collar:

* `collarFam_weaker g c2 (h : c2 ≤ g.collar)`, `n6_claim_weaken`: `XHolds (n6Prob g a1) Ts xs →
  XHolds (n6Prob { g with collar := c2 } a2) Ts xs` (any auto flags).
* `n6_twoStages`: stage 1 with collar `g.collar` (2°: `3feffb0278c89d3d`, W_eff = 1.99999988541°)
  from box0, stage 2 with `c2 ≤ g.collar` (2.5°: `3feff833f9e64369`, W_eff = 2.49999988541°) on
  stage 1's open boxes; conclusion on all of box0: `XHolds (n6Prob { g with collar := c2 } a2) Ts`.

So the N=6 target is **the 2.5° claim on box0**: every configuration in box0 is excluded by
a plain or tab atom, or all five centres are within 2.5° (minus margin) of a copy. The local
certificate then has to cover 2.5° (see the open questions).

## Workflow

1. Stage 1: the campaign as now (mode A: pass 0 = the above tree on box0), with the near roots that do
   not close kept as `open` records in the last pass. `campaignOpenD` returns `opens1`.
2. Stage 2: a root list `draft 2` for the stage-2 problem text whose roots are (at least) the boxes
   of `opens1`, with their depths (`openRootsD` gives them for a pass-0 tree). Its chain must leave
   nothing open.
3. Link: `opens1.all (roots2.map Prod.snd).contains` by `native_decide` (bitwise box equality).
4. `proveTwoStagesX` / `n6_twoStages` (or `stages_sound_on` for more stages).

## Test

`RealFPGridXTests/Stages.lean`: d = 2, box0 = [0, 1]², plain atom x0² + x1² ≥ 1/100, family "within
the collar" (x0 − y0)² + (x1 − y1)² ≤ c around the row (0, 0). Stage 1 (c = 1/400) leaves 4 open boxes
at depth 8 that its producer cannot close (`p1_fails_on_opens`); stage 2 (c = 1/50) starts on exactly
those, with their depths, and closes them. `toy_two_stages` and `toy_stages_list` prove stage 2's
claim on all of box0 (C checker by `native_decide`, as for every campaign test).

## Axioms

The audit `lake build RealFPGridXAudit` now also covers `RealFPGrid.Stages`. Every new theorem
outside the tests uses only `propext`, `Classical.choice`, `Quot.sound` (`stages_sound`: none). The
tests also use `native_decide`. No `sorry`.
