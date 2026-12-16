# experimental/pilot-foursq: four-squares pilot (from branch wip-pilot)

Source: branch `wip-pilot`, tip `93800c5` (`pilot: table fix`, 2026-12-07), 5 commits on top of
`48b36f9`. Moved here on 2026-12-15 when the realfp repository was cleaned up (approved by Roger
Schlafly). The branch `wip-pilot` is kept on GitHub.

On the branch the files lived in `grid/pilot/foursq/`. They are copied here unchanged, except
`run_pilot.sh`, whose default tool path was adjusted from `../../build/realfp-grid` to
`../../grid/build/realfp-grid` for the new location (or set `REALFP_GRID`). Nothing here is built by
Lake or CI.

* Below the separator: the pilot's own README (atoms, run, numbers, reasons).
* `Campaign-pilot-section.md`: the section "Pilot: four squares without witnesses" that the branch
  added to `docs/Campaign.md` (not added to main's `docs/Campaign.md`).
* `gen_foursq.py`, `FourSq.lean`, `foursq.problem`, `foursq.problem.lean.txt`: generator, generated
  Lean statement and the format-4 export (59 atoms, 9 variables). These are the problem statement,
  not certificate data.
* `sanity.py`, `coverage.py`, `analyze_opens.py`, `run_pilot.sh`: checks and the campaign runner.

The campaign run directories (chunk states, journals) were never committed; the README reports the
results (passes 0-1: 45.7M nodes, about 41 minutes on gx10, 17,490 open boxes).

---

# Pilot: four squares as a realfp campaign (stage 4)

Four squares (schlafly1/sphere-packing, `programs/squares_cert`, f6c1aff) redone as a
`realfp-grid campaign` with format-4 atoms and **no per-leaf witnesses**. Not part of the
library build; the Lean file is a generator output used only for the export.

| file | |
|---|---|
| `gen_foursq.py` | writes `FourSq.lean`: the gauge domain of four squares and 59 atoms |
| `FourSq.lean` | `interval_grid (export := "foursq.problem") (mono := true)` |
| `foursq.problem`, `.lean.txt` | the export (fnv `f7b3ff1e14c8fd4a`, 9 variables, 59 atoms) |
| `sanity.py` | the atom strings against an independent numpy geometry (2000 points: 0 sign mismatches) |
| `coverage.py` | searches for points where no atom holds (none found; min of max-atom about 0.031) |
| `analyze_opens.py` | widths and sampled margins of open boxes |
| `run_pilot.sh` | `init` and `run` |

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
   variable per box, which format 4 cannot record (adaptive split variables are out of scope here).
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

**Lean.** `campaign_lean.py` needs a complete campaign (no open leaves), so no Lean theorem was
generated for the pilot. The atoms are also not yet linked in Lean to four squares'
`Admissible` (an open design question).
