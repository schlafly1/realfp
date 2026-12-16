# Split-variable experiment (wip-splitexp, interim)

Question: does letting each box choose its split variable, instead of format 4's fixed rotation
(`splitVar`), shrink the search trees enough to justify a new certificate format?
No certificate format and no Lean code was changed. `realfp-grid prove --split-rule R` (version-4
problems, CPU depth-first search) builds the tree under rule R, prints a `STATS` line, and writes
**no certificate** unless R = `rotate` (then the output is byte-identical to before; checked on
`grid/tests/data/*.problem`, `--engine cpu` and `cpu-bfs`, against a build of main).

Rules (`split_var_exp`, `grid/src/disj.cpp`; candidates are the split variables with lo < hi,
ties go to the first in rotation order from `l mod ds`):

| rule | score of variable i |
|---|---|
| `rotate` | the checker's rule |
| `widest` | hi_i - lo_i (absolute binary64 width) |
| `widestrel` | width / width of the root box |
| `sens` | max abs(natural enclosure of d f / d x_i) * width, for the atom nearest to passing (the current atom inside a face or `mono` subtree) |
| `hybrid` | `sens`, but keep the rotation's variable if its score is at least half the best |
| `trial` | try every split with the centred/natural enclosure of that atom, keep the one with the smallest worse-child excess |
| `sens2` | `sens` with a non-finite bound replaced by the largest finite one |

Metric: **tree nodes** (`--budget nodes`, as campaigns do). Boxes are dominated by `mono` face
searches on multi-atom problems (e.g. 694M boxes for 24.6M nodes) and say little about the
certificate. Equal budget per rule; CPU, `--engine cpu`, all threads. gx10 (20 cores) and aegis
(i9-14900F, 32 threads, WSL, CPU only) are different machines; node counts do not depend on the
machine, times do.

## Results (interim; runs still going)

See `experimental/splitexp/table.py` (compiles the `STATS` lines). Ratios are rotate / rule,
nodes; where rotate did not close within the budget the ratio is only a lower bound and the
record is left out of the geometric mean (so the means are conservative).

Findings so far:

* `widest` is the robust winner. It never failed, and it has the simplest possible encoding
  (below).
* `sens` / `hybrid` / `sens2` are brittle on disjunctions: scoring one atom's gradient can give a
  variable that atom does not depend on score 0, so the search splits two other variables to
  width 1e-10 and hits the depth limit (`RFG_SPLITDBG=1` trace; pilot chunks 1512 and 504).
  An all-atom score would be needed.
* Gains are not uniform: 5-variable multi-disjunct records (1586903463, 5546286427) are about
  1x, 5546286427 is 0.83x with `widest`.
