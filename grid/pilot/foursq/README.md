# Pilot: four squares as a realfp campaign (stage 4)

Four squares (schlafly1/sphere-packing, `programs/squares_cert`, f6c1aff) redone as a
`realfp-grid campaign` with format-4 atoms and **no per-leaf witnesses**. Not part of the
library build; the Lean files are generator outputs used only for the export.

**Result.** With the cyclic split rule (format 4) the campaign did not finish at the budgets tried
(sections "Run" and "Second run p2"). With the **widest split rule** (format 4c,
`splitrule widest`, section "Widest rule: campaign w2") it closes in one pass: 4096 chunks, no open
leaf, 46.8M tree nodes, 23.2M leaves, 1 h 49 min on 32 threads, and Lean checks it (`holds`, 1:46
to build). The Lean theorem says that the 59 atoms cover the gauge domain, see the caveats at the
end.

| file | |
|---|---|
| `gen_foursq.py` | writes `FourSq.lean` (or, with `--widest`, `FourSqWidest.lean`): the gauge domain of four squares and 59 atoms |
| `FourSq.lean` | `interval_grid (export := "foursq.problem") (mono := true)` |
| `FourSqWidest.lean` | the same with `(split := widest)`, exports `foursq_widest.problem` (not committed: it is `foursq.problem` plus the line `splitrule widest`) |
| `foursq.problem`, `.lean.txt` | the export (fnv `f7b3ff1e14c8fd4a`, 9 variables, 59 atoms) |
| `sanity.py` | the atom strings against an independent numpy geometry (2000 points: 0 sign mismatches) |
| `coverage.py` | searches for points where no atom holds (none found; min of max-atom about 0.031) |
| `analyze_opens.py` | widths and sampled margins of open boxes |
| `run_pilot.sh` | `init` and `run` (cyclic rule, the p1/p2 runs) |
| `run_widest.sh` | the widest-rule campaign w2: derives and checks the widest problem, `init` with the w2 settings, `run` |
| `campaign_to_lean.sh` | complete campaign to Lean theorem: replay check, manifest, chain check, `campaign_lean.py`, `lake build`, `#print axioms` |

## The atoms

The radius is four squares' `RT = 4834344090189339 / 2^52` (`R0 + 1/100` rounded down), and the domain is its
gauge box, with rational outer bounds. Each atom is `δ ≤ e` with `δ = 2^-40`:

* `minpair` (5): `c_i·c_j − cos θ1` for the pairs other than (0,1). θ1 is the smallest centre distance.
* `mid` (6): the midpoint of two centres is inside both squares, as `a + b − |a − b| ≥ 2δ`.
* `vert` (48): vertex `m` of square `i` is inside square `j`. Here `inside_k(p) = sin RT · q_z −
  cos RT · (|q_x| + |q_y|)` with `q = F_kᵀ p`, using the inward edge normals `(±a, ±a, b)`.

Four squares' cap test is left out: it implies `minpair` because θ1 ≥ 2r. Its pair-refinement
sub-search and Chebyshev overlap witnesses (`n4_kills.py`) are replaced by these fixed test
points. That is the "without per-leaf witnesses" question.

## Run (gx10: NVIDIA GB10, 20 cores, aarch64; engine cpu, mono)

`campaign init p1 foursq.problem --depth0 12 --resplit 3 --caps 200000,1000000,3000000 --max-passes 8 --par 0`

| pass | chunks | nodes | leaves | open | cpu-s | wall |
|---|---|---|---|---|---|---|
| 0 | 4,096 | 895,708 | 441,157 | 2,483 | 803 | 42 s |
| 1 | 19,864 | 44,793,468 | 21,901,991 | 17,490 | 47,576 | about 40 min |
| 2 | 139,920 | (running) | | about 0.37 per chunk in the first 3,800 | about 4.7 per chunk | about 9 h (estimated) |

After passes 0–1 there are 45.7M nodes and 22.3M leaves, still with 17,490 open boxes.
Four squares closed with 78,661,450 main-tree nodes in total (61.7M of them in pass 0, at 5e6
nodes per chunk), and only 92 pass-0 survivors and 118 boxes ever passed on. It took about 4.3 days
on 26 Python workers.

**Why the counts differ.**
1. *Split rule.* realfp's checker splits cyclically (`splitVar`: the next variable with
   `lo < hi`), so the nine variables are halved evenly. The open pass-2 roots, at depth
   22–24, are still 0.39 rad wide in each rotation `ψ` and 0.79 in `φ3`, but only 0.01 in θ1.
   Their interval bounds on the rotated vertices are too loose. Four squares chooses the split
   variable per box. Format 4 cannot record that, but format 4c (below) picks the widest variable at every
   node without extra bits, and that alone closes the campaign.
2. *Witnesses.* Four squares closes most of its leaves with `pairref` (26.4M) and `overlap`
   (2.8M). Those leaves are a per-box nested search, or a certified interior point found by a float
   search. Fixed test points need smaller boxes to reach the same margin.
3. *Budget unit.* A campaign cap counts the boxes the search evaluates, including the face boxes
   of the monotonicity search. In hard pass-0 chunks the cap of 2e5 boxes covered only about
   1.4k tree leaves. Without mono the same cap gives the same open count, about 50× slower.
   So the open count is roughly the search frontier when the budget runs out.
4. *Pass sizes.* With resplit 3, each open box becomes 8 chunks. Four squares used 12-way
   splits of a handful of survivors.

**Can format 4 certify it without witnesses?** In principle, yes. No point was found where all
59 atoms fail: over 2e6 random points plus local descent, the worst case of the largest atom was
about +0.031, so the disjunction holds with a margin. The sampled true margin inside the open
pass-2 roots is between 0.065 and 0.11, so they are closable by subdivision alone: the opens come
from interval overestimation, not from configurations the atoms miss. In practice the open count
grows each pass (×7.0 into pass 1, about ×2.9 projected into pass 3) at caps up to 3e6. Pass 3 would
be about 400k chunks, roughly a day on gx10, with no sign yet of closing. So at these settings the
witness-free cyclic-split run is not shown to finish. No witness format was added.

**Resume.** `kill -9` during pass 1 (1,554 chunks done) and again during pass 2 (3,691 done):
each restart validated every file, moved nothing to `bad/`, and continued. Chunk trees are
identical across machines: chunks 0, 499, 1532, 1533 and 3000 were re-run on the x86-64 box and
matched gx10's (aarch64) trees exactly. Their file SHA-256 differs only in the `# engine ...`
header comment, which records the wall time, so file digests are not reproducible (an open
question; the format is unchanged).

**Chain check** (`grid/campaign_chain_check.py p1`, during pass 2): the pass-0 roots tile the
problem box, and pass 0 → 1 tiles exactly (2,483 open → 19,864 roots). The only problems
reported are the incomplete pass 2: open pass-1 boxes not yet tiled, and pass 2 still having open
leaves. The journal agrees with the files.

**Lean.** `campaign_lean.py` needs a complete campaign (no open leaves), so the cyclic-rule runs
produced no Lean theorem. The widest run below did.

## Second run p2 (budget in tree nodes, big first cap)

The open-leaf *count* is a poor measure of progress. When the budget runs out, every pending sibling
on the depth-first stack becomes open, so a chunk gets about 16–24 opens whatever its cap is. The
measure that matters is the **open volume**, the sum of `2^-depth` over the open leaves. In p1 it
fell from 3.7e-2 after pass 0 to 2.8e-3 after pass 1. In the first 18% of pass 2 the open volume
was 4.3% of that part's input volume. So p1 does converge by volume, but each pass costs about 4×
more nodes: pass 2 was projected at about 2e8 nodes and pass 3 at about 8e8.

Measured on hard chunk 499:
* About 1 ms of CPU per main-tree node (59 atoms, natural and centred forms). Face-search boxes
  are cheap.
* At equal tree nodes, `--face-cap` 128, 8 or 1, or `--no-mono`, all close the same volume.
* `taylor := 2` gives the same tree about 1.8× slower.

So `--budget nodes` makes the caps mean what they say, but it does not save CPU.

On split choice: format 4's rule fixes the variable at each depth (`l mod d`, skipping degenerate
variables). The search has no freedom there, and rescaling or duplicating variables does not change
how often each one is halved. θ1's range is 20× narrower than the rotation angles', yet it is split
as often. That is the main inefficiency compared with four squares' adaptive splits, and fixing it
would need a format change (not done).

p2: `campaign init p2 foursq.problem --depth0 12 --resplit 1 --caps 5000000,10000000 --par 0 --budget nodes`
(with `--max-passes 12 --depth 270 --face-cap 128`).
The sample was shard 0/16, 256 pass-0 chunks spread over the domain. 240 chunks closed in under
1 s each. The hard ones close completely within the 5e6-node cap: 3.3M–4.0M nodes and 52–62 min each,
with no open leaves so far. The sample's open volume is 0. Projection for all of pass 0: about 256
hard chunks × about 1 h / 20 cores ≈ 13 h, about 1e9 tree nodes (four squares used 78.7M nodes
in total), and possibly no open boxes at all after pass 0. The full pass 0 is queued on gx10
(`campaign run p2 --jobs 20 --passes 1`), and should finish around 15:00 PST on Dec 8.

**p2, pass 0 finished (gx10, 2026-12-08).** All 4096 chunks: 361,948,344 nodes (the `status`
count), 175,816,697 leaves, 10,317,566 monotonicity nodes, 4,923 jobs, **740 open leaves**,
412,394 CPU-s, 5 h 22 min wall, peak 1.7 GB. `campaign_chain_check.py` reports only "last pass 0
has 740 open leaves". So even with a 5e6-node cap the cyclic rule leaves 740 open boxes after pass
0 (pass 1 would have 1,480 chunks).

## Widest rule: campaign w2 (format 4c)

Format 4c ([CertificateFormats §2.6a](../../../docs/CertificateFormats.md)) changes one thing,
the split variable: at each node the **widest** variable of the box (largest binary64 `hi − lo`),
not the next one in the rotation. The campaign needs no other change; `realfp-grid` reads the line
`splitrule widest` of the problem. The widest problem is `foursq.problem` with that line after
`d 9` (SHA-256 `8b89b33b…65b446`, fnv `bbbf3792322cfb6c`; `gen_foursq.py --widest` exports the
same file, `run_widest.sh` derives it by `awk` and checks the digest). The campaign settings are
those of p2.

Reproduce (the tool: `grid/build.sh`; Lean: `lake build RealFPGrid` in `RealFPMathlib`):

```
grid/pilot/foursq/run_widest.sh /data/w2 30        # init + run, about 1.8 h on 32 threads
grid/pilot/foursq/campaign_to_lean.sh /data/w2      # check --replay, manifest, chain check, Lean, axioms
```

which are, as run for w2 on cyber1 (Windows 11, WSL, 32 threads, 30 jobs of 1 thread):

```
realfp-grid campaign init w2 foursq_widest.problem --depth0 12 --resplit 1 --caps 5000000,10000000 \
    --max-passes 12 --depth 270 --face-cap 128 --par 0 --budget nodes
realfp-grid campaign run w2 --jobs 30 --threads 1
realfp-grid campaign check w2 --replay
realfp-grid campaign manifest w2
python3 grid/campaign_chain_check.py w2 --out chain_w2.json
python3 grid/campaign_lean.py w2 RealFPMathlib/RealFPGridShowcase/Pilot4c RealFPGridShowcase.Pilot4c --group-jobs 400
cd RealFPMathlib && lake build RealFPGridShowcase.Pilot4c.Main
```

(w2 itself was built in `RealFPGridExamples/Pilot4c`; the script uses `RealFPGridShowcase`, which
the default `lake build` does not compile.) A quick check that the scripts work: `run_widest.sh DIR 4
--shard 0/1024` runs 4 chunks of the 4096 (82 s on one x86-64 core each, the slowest one sets
the time) and stops with the other 4,092 missing; the Lean steps need a complete campaign.

### Widest against cyclic, both with the p2 settings (pass 0 of 4096 chunks)

| | cyclic (format 4), p2 | widest (format 4c), w2 |
|---|---|---|
| machine | gx10, 20 cores (aarch64) | cyber1, 32 threads (x86-64), 30 jobs |
| open leaves after pass 0 | **740** | **0** (closed in one pass) |
| tree nodes (`status`) | 361,948,344 | 46,803,021 (7.7× fewer) |
| leaves | 175,816,697 | 23,158,881 (7.6× fewer) |
| monotonicity nodes | 10,317,566 | 489,355 |
| jobs | 4,923 | 4,096 |
| CPU time (journal `secs`) | 412,394 s | 76,640 s (5.4× less) |
| wall time | 5 h 22 min | 1 h 49 min (6,522 s) |
| peak memory of the run | 1.7 GB | 1.1 GB |

The two machines differ, so wall times compare only roughly; the node and leaf counts do not
depend on the machine. Both node counts are
`status` figures; the journal adds up to 48,732,857 nodes for w2 and 355,674,076 for p2. In w2
16 hard chunks (indices 3201 to 3321, step 8) each ran for more than 35 minutes and gave the long
tail (the first 4,032 chunks took 731 s); none stayed open. The cyclic p1 run
(box budgets) reached 45.7M nodes and 22.3M leaves after passes 0–1 with 17,490 open boxes, so
w2 closes the whole domain with about the same number of nodes as p1 spent on its first two
passes. Four squares itself closed with 78.7M main-tree nodes.

**Checks of the finished campaign.** `campaign check --replay`: 4096 chunks valid, 0 missing, 0
invalid, 0 open (44.8 s). `campaign manifest` wrote `MANIFEST.sha256` and `manifest.tsv`.
`campaign_chain_check.py`: `ok: true`, the pass-0 chunks tile the problem box, the journal agrees
with the 4096 chunk files.

**Lean.** `campaign_lean.py` (it reads the `splitrule widest` line) wrote 11 group files and
`Main.lean`, 59 MB in all, using `leafOKR as d 1` and `proveCampaignR as bs d 1`
(`RealFPGrid/Campaign.lean`). `lake build` of `Main` (RealFPGridExamples.Pilot4c on cyber1): 6,424
jobs, **1 min 46 s** wall, peak 5.7 GB; each group file took 49–69 s, run in parallel, and `Main`
25 s. The theorem `holds` has the axioms `propext`, `Classical.choice`, `Quot.sound` and the 11
`native_decide` axioms of the group files (`G000.ok` … `G010.ok`); no `sorry`, no
`gpu_check_trusted`. The generated files are not in the repository.

### What the Lean theorem says, and what is open

* **Proved:** for every point of the (rationally rounded) gauge box of four squares, at least one
  of the 59 atoms holds, that is, one of the 59 overlap tests `δ ≤ e` (pair distance, centre
  midpoint, vertex inside a square), `δ = 2^-40`, is satisfied: the 59 tests exclude the domain.
  The statement is about the realfp problem, `foursq.problem` as exported from `FourSq.lean`.
* **Not proved here:** that this is the statement of four squares' theorem. The atoms are
  transcribed from four squares' geometry (checked numerically by `sanity.py`, 2000 points, 0
  sign mismatches, and by `coverage.py`), but there is no Lean link from the 59 atoms to
  `Admissible` of the sphere-packing development, nor to the geometry in `Gauge.lean`. That link
  is open work for @math.
* The radius `RT = 4834344090189339 / 2^52` and the domain bounds are rational roundings (outward)
  of four squares' numbers.
* The cyclic runs p1 and p2 are not Lean-checked; their counts above are tool-level.

### The cover statement as a named definition, and `realfp_any_holds`

Another project that wants to *use* this result (four squares' link to `Admissible`, @math's
branch `foursq-realfp-link`) needs the statement as something it can import, not as a copy of the
text of an `example`.

| what | where | imports |
|---|---|---|
| `RealFP.Grid.Pilot.FourSqCover : Prop` | `RealFPMathlib/RealFPGrid/Pilot/FourSqCover.lean` | `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, `Mathlib.Order.Interval.Set.Basic` only |
| `realfp_any_holds h` (tactic) | `RealFPMathlib/RealFPGrid/AnyHolds.lean` (imported by `RealFPGrid`) | the grid tactic glue |
| `holds : ∀ xs, InBoxes xs bs → AnyHolds as xs` | the generated `Main.lean` of the campaign (`campaign_to_lean.sh`; not committed) | `RealFPGrid` and the group files (59 MB for w2) |

* **The statement.** `def FourSqCover : Prop :=` followed by the statement of `FourSqWidest.lean`,
  character for character. The SHA-256 of the statement text (from the first `∀`, surrounding
  whitespace removed) is `9bb944e5…0604`, the digest @math's copy checks.
  `python3 grid/pilot/foursq/check_cover_digest.py` compares the two files and that digest.
* **Light.** The statement module does not import the grid checker, so importing it neither
  builds nor loads the campaign machinery, and plain `lake env lean` can run it.
* **The proof is not in the repository.** It comes from the campaign. Generate the Lean files with
  `campaign_to_lean.sh CAMPAIGN_DIR Pilot4c` (they go to
  `RealFPMathlib/RealFPGridShowcase/Pilot4c/`, ignored by git), then:

```lean
import RealFPGrid.Pilot.FourSqCover
import RealFPGridShowcase.Pilot4c.Main

open RealFP.Grid

theorem fourSqCover_proved : RealFP.Grid.Pilot.FourSqCover := by
  unfold RealFP.Grid.Pilot.FourSqCover
  intro t1 h1 p0 h2 p1 h3 t2 h4 f2 h5 p2 h6 t3 h7 f3 h8 p3 h9
  have h := RealFPGridShowcase.Pilot4c.holds [t2, t1, t3, f2, f3, p0, p1, p2, p3] (by
    -- `InBoxes` for the list in the problem's variable order (the order of `bs`)
    …)
  realfp_any_holds h
```

  The list `[t2, t1, t3, f2, f3, p0, p1, p2, p3]` and the `InBoxes` proof are as in @math's
  `Cover.lean` (`realfp_close`), which this tactic replaces: `realfp_any_holds h` has the same
  semantics (`closeDisj` with every `subs` flag `false`), reads the atoms from `as` (a list literal
  or a constant), and is tested in `RealFPGridExamples/AnyHoldsTactic.lean`. A project that only
  needs the statement (for example to prove that it implies another statement) imports the
  statement module alone.
