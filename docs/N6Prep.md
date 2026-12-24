# High-dimensional grid searches: limits, overlap atoms, kernel-checked mode

Features of realfp's `interval_grid` / `realfp-grid` checkers for grid searches with many variables
and many disjuncts: the variable and disjunct limits (item 4), an assessment of tighter per-box
bounds (item 5), overlap atoms written in the existing problem format (item 6), and a
kernel-checked mode (item 7). **No certificate format changed.** Items 4, 6 and 7 are implemented;
item 5 is an assessment and a design note.

The file keeps its original name `N6Prep.md` so that existing links keep working. It started as the
preparation for the N = 6 triangle-packing search, which asked for about 15 variables
(6 triangles × (centre 2 + spin 1) − 3 gauge) and spherical-polygon overlap tests; that application
is used below as an example. Nothing here was run at N = 6.

| item | status | format impact |
|---|---|---|
| 4 more variables | done: 16 → 32 variables, 64 → 256 disjuncts (CPU) | none |
| 5 tighter per-box bounds | assessed; design note below | needs a new, opt-in problem line (new key) |
| 6 overlap atoms | works in the current problem format; generator + tested example | none |
| 7 kernel-checked mode | done: `interval_grid (kernel := true)`; small trees only | none |

## Item 4: limits

* **Variables.** The C checker (`RFG_MAXD`, `c/grid_tape.c`), the tool (`grid/src/grid.hpp`) and
  the Lean gates (`RealFP.Grid.gridMaxD`, in `Tape`, `TM`, `TM2`, `Disj`) now accept 32. Above the
  limit the checkers do what they always did: the C path is skipped and the compiled Lean
  specification runs (slow), so a larger value is a recompile, not a proof change. `RFG_MAXD` is
  an `#ifndef`, so `-DRFG_MAXD=64` works for the C side if `gridMaxD` is raised with it; the C
  checker passes `d + 256·sr` in one 32-bit argument, so 255 is the hard ceiling.
* **Disjuncts.** 64 → 256 (`RFG_MAXATOMS`, `gridMaxAtoms`). N = 6 with all 15 pairs and 17 atoms
  per pair is 255 atoms (`gen_sphtri.py count 6`). The GPU check keeps 16 variables and 64 atoms
  (its kernels and the 7-bit atom field of its leaf batch); `gpu_setup` returns to the CPU
  above that. The static GPU engine of the single-inequality `grid` searches (`gpu.cu`) keeps 16 (`make_gpu` returns null
  above it); the JIT kernels size their stack arrays by `d`.
* **Format.** None of the grammar has a field of fixed width tied to 16 or 64: a split costs one
  bit, a leaf `wOf k` bits for `k` atoms, a monotonicity variable `wOf ds` bits (`docs/CertificateFormats.md`
  §2.6). Existing certificates and problem keys are unchanged.
* **Cost.** A centred leaf evaluates `d + 1` tapes; at d = 15 that is 16×, see item 5. The
  per-box state is `iv env[RFG_MAXD]` in the threaded tasks, 512 bytes instead of 256.
* **Tests.** `VCheckerTests` (C checker against the specification, every build): 17, 18, 20 (4
  parameters), 32 variables; 33 variables (above the limit, specification only); 100 and 200
  disjuncts (7- and 8-bit atom indices), with mutants. `grid/tests/DisjToolTest.lean`: 18
  variables with the tool, with and without the kernel mode.
* **Not tested here:** the GPU build (no CUDA on this box): the `gpu.cu` / `grid_tape.c`
  changes (`d > 16` or `na > 64` return to the CPU; `RFG_MAXD_OPS` set by the JIT source) compile
  on the CPU side only. Please run `grid/tests/ToolTest.lean` with `RFG_ENGINE=gpu64` on a GPU box
  before relying on them.

## Item 5: tighter per-box bounds

**What exists** (all `grid`, all checked by `checkV`, none needs anything from the problem
format beyond `ord`):

* *Centred (mean-value) leaves*, `ord ≥ 1`: `f(X) ⊆ f(m) + ∇f(X)·(X − m)` as the nested form
  `encK` (`RealFPMathlib/Opt.lean`, `docs/TAYLOR.md`); centre = midpoint of every
  non-degenerate side. In the two-triangle example below 66,099 of 89,734 leaves are centred.
* *Second-order leaves*, `ord ≥ 2`: gradient at the centre, interval Hessian, Gershgorin
  bound (`q2F`). Weak when the Hessian is not diagonally dominant; the tape then includes `d²`
  Hessian outputs, which at d = 15 means 225+ extra outputs per atom.
* *Monotonicity nodes*: `∂ᵢe` has a sign on the box, so the box is replaced by the face at the
  worst end of variable `i` (`mono_face`); this is a derivative-based reduction by one dimension
  and is the main thing that keeps high-dimensional boxes small (11,875 nodes in the example).
* *Widest split rule* (`grid`): split variable chosen per box, no bits.
* `abs`, `atan2`, `matan` and `ext` have no derivative rule in `domConds`: `abs` needs `a ≠ 0`
  on the box for a centred or monotonicity step, `atan2`/`matan`/`ext` never. The min-of-terms
  atoms of item 6 use `|·|`, so a box on which an `abs` argument straddles 0 falls back to the
  natural enclosure there (sound, and the reason for splitting such boxes).
* *Witness points.* For a disjunction `∃ atom` the leaf test already is the witness: a box is
  closed by one atom holding on the whole box. A separate witness (a point where an atom holds
  with margin, plus a Lipschitz bound) is what four squares' `pairref`/`overlap` leaves use; in
  realfp that is the same as a centred leaf with the centre `m` (the value `f(m)` plus the gradient
  term). The numpy sampling (`gen_sphtri.py check`, `sphere-packing/lean-realfp/foursq/coverage.py`) is a search
  aid and gives no proof.

**What is missing.** (a) Leaf kinds beyond nat / centred / Gershgorin: slope forms (Hansen
slopes are tighter than the gradient on the box by a constant factor, no derivative of
`min`-via-`|·|` terms), Hessian bounds better than Gershgorin (scaled Gershgorin, LDLᵀ), and a
centre other than the midpoint (a centre at a witness point or at the box point nearest the
minimum). (b) A per-leaf choice of centre or order is decided by the checker (first success in a
fixed order), not recorded. (c) Split variable per node recorded in the certificate.
(d) Preconditioning / interval Newton leaves. (e) Per-dimension cost: every centred leaf needs
`d + 1` tape runs.

**Format-neutral change implemented: none.** Every improvement that is more than search policy
changes what the checker accepts, so it changes the decoder or the leaf grammar. The search
side (tool) already tries natural, centred, second-order and monotonicity in cost order. What
would help at d = 15 without a format change is outside realfp: reformulate the atoms so the
natural enclosure is tight (item 6: one atom per vertex-in-triangle and per edge crossing; fewer
`|·|` in the hot atoms; the `--no-hemi` option drops a term when the caller proves it separately).

### Design note (needs your go-ahead; changes certificates)

Everything below is selected by a **new problem line** (like `splitrule widest`), so that the
problem text, its fnv key and every existing certificate stay as they are, and an older tool
rejects the problem ("expected box") instead of misreading it.

1. **`leaves ext`** (a new leaf kind, e.g. slope forms): in `grid` the leaf code is `0 b b` and
   all four values of `bb` are taken (`00` natural, `01` centred, `10` second order, `11`
   monotonicity), so a fifth kind cannot be added without re-coding. The problem line `leaves ext`
   would give every leaf / monotonicity code one more bit (`0 b b e`; `e = 1` selects the new
   kinds), leaving existing `grid` certificates as they are. Cost: +1 bit per leaf (about +25% on a
   certificate with ~4 bits per leaf, less with the split bits), a new checker branch in C, CUDA
   and the Lean specification, and a soundness theorem for slopes (about the size of
   `RealFPGrid/TM2Sound.lean`). Expected gain: slopes tighten the gradient form by a factor that
   grows with `d`; unmeasured here.
2. **Explicit split variable** (the "adaptive split" of `docs/CertificateFormats.md` §6):
   `⌈log₂ ds⌉ = 4` bits per split at d = 15, about +2 bits per node on top of 1 (so the
   certificate grows roughly 2.5×). Only useful if the encoder's choice beats the widest rule
   by more than that; four squares needed no extra bits with widest, so I would not do it first.
3. **Recorded centre**: 64·d bits per centred leaf is not affordable; a one-bit "centre at
   the box point nearest the witness the previous sibling used" is a decoder rule, not data,
   and needs the same new line.

Effort for 1: encoder (tool), C checker, CUDA kernel, Lean spec + soundness, tests ≈ 2–3 weeks;
for 2: 3 days. Neither is started.

## Item 6: overlap atoms

**They can already be written.** The problem format has `+ − × ÷`, powers, `|·|`, `sin`, `cos`,
`sqrt`, constants, and disjunction (`AnyHolds`, up to 256 atoms). A conjunction inside one atom
is a minimum, `min(a, b) = (a + b − |a − b|)/2`, which is what `sphere-packing/lean-realfp/foursq` already does
(`mid`: `a + b − |a − b| ≥ 2δ`). Strict signs come from the margin `δ ≤ e` (four squares uses
`2⁻⁴⁰`).

The generator `grid/pilot/sphtri/gen_sphtri.py` (example for the N=6 application; moved to
[sphere-packing](https://github.com/schlafly1/sphere-packing), still available here in git history at
commit `5caf049`) generates, for two spherical triangles with
frames `Rz(φ) Ry(θ) Rz(ψ)`, per pair 17 atoms: 6 `vin` (a vertex strictly inside the other
triangle: the three determinants `det(q_k, q_k+1, p)` positive), 2 `cin` (centre inside),
9 `cross` (edge `i` of P and edge `j` of Q cross: endpoints strictly on opposite sides of each
other's great circle, and the arc test `(X·(p_i + p_i+1))·(X·(q_j + q_j+1)) > 0` with
`X = (p_i × p_i+1) × (q_j × q_j+1)`, see the soundness fix below). Optional `--witness` adds the
"midpoint of the centres lies in both" atom; `--no-hemi` drops the arc-test term. The converse
(separating great circle, one atom per edge of either triangle) is `separation_atoms`.

* *Soundness of each atom.* `vin` and `cin`: a point strictly inside the other triangle and a
  vertex of the first, so the interiors share the neighbourhood of that vertex; `cross`: two
  geodesic arcs crossing transversally at an interior point of both, and near the crossing both
  triangles' interiors contain points on either side, so the interiors meet. These are the
  geometric facts the Lean link to `Gauge.lean` must prove (they are not proved in realfp; the
  theorem here says only that some inequality holds on the box).
* *Soundness bug in the crossing atom (found by @math, fixed on `wip-sphtri-fix`).* Up to main
  95ae5a2 the third term of `cross` was the "same hemisphere" term `(p_i + p_i+1)·(q_j + q_j+1) > 0`.
  The two great circles meet at two antipodal points `±X`, `X = (p_i × p_i+1) × (q_j × q_j+1)`;
  the two side conditions say that each arc contains exactly one of them, and the edges cross
  only if it is the same one. The hemisphere term does not test that: it is sound only when both
  edges are ≤ 90°. For N=6 the edge is 95.4°, and in 20,000 random pairs per edge length (B placed
  by a uniform random rotation) it gave 2 false overlap claims at 95.4° and 54 at 110° (in 5,000
  pairs with B's centre near the antipode of A's: 162 at 110°). A false claim can wrongly exclude
  a packing, so it is unsound in the direction that matters. The N=6 example of item 6 and any
  use of the old generator with edges > 90° are affected; the two-triangle pair example
  (circumradius 1/5, edge ≈ 19.8°) is not.
* *Fix: the arc test.* The third term is now `(X·(p_i + p_i+1))·(X·(q_j + q_j+1))`, following
  math's prototype (`/workspace/n6proto/gen_n6.py`). Why it is sound for edges < 180°: `p_i + p_i+1`
  points to the midpoint of the edge arc, and every point of an arc shorter than 180° is less than
  90° from its midpoint, so `Y·(p_i + p_i+1) > 0` for the point `Y ∈ {±X}` on the arc and `< 0`
  for the other one (which is 180° away). So the two factors have the same sign iff the same one
  of `±X` lies on both arcs. It uses only `+ − ×` and is still one term of the same `min`, so the
  atom count is unchanged (17 per pair, 255 for the 15 pairs of N=6, limit 256) and no certificate
  format changes. `--old-hemi` keeps the old term for comparison only. The generated Lean goal of
  the pair example grows from 452 kB to 644 kB (the generator also drops literal `0 * …` terms in cross products, which shrinks some `vin`/`cin` atoms).
* *Check.* `gen_sphtri.py check [--edges 60,90,95.4,110] [--n 20000] [--old-hemi]`: the original
  pair-example samples, plus per edge length 20,000 random pairs, 10,000 near-crossing pairs (a
  point of an edge of B within 20° of a point of an edge of A) and 5,000 antipodal pairs, against
  an independent separating-axis overlap test (edge planes and vertex–vertex planes; agrees with
  `spheretri.overlaps` on 15,000 pairs). Arc test: 0 false claims everywhere, and every real
  overlap has a positive atom (full coverage). Old term: false claims as above.
* *Lean time of the pair example after the fix.* The arc-test crossing atoms make the
  generated goal larger (644 kB instead of 452 kB; each `cross` atom about 1.6× the text and
  operations of the old one). The grid tool and the certificate are barely affected: tool 22.3 s →
  24.5 s, certificate 217,152 → 226,890 hex digits (89,734 → 94,810 leaves, 868,605 → 907,558 bits,
  +4.5%), C verify below 1 s. But the Lean check went from 7.6 min to more than 50 min, and one run
  was killed by the out-of-memory killer after 67 min. The cause is the closing step of
  `interval_grid` (`denoteSimp`, used by `closeDisj`): it proves that each disjunct equals the
  denotation of its reified atom, and the two sides differ only by rational literals written as
  `1 / 5` on one side and `↑(1 / 5)` on the other. `push_cast; done` does not close that, so
  `ring_nf` ran on every disjunct; with the old atoms `ring_nf` took 260 s of the 456 s run, and
  with the larger new atoms much longer. The cost does not depend on the certificate: the same
  17 atoms on `θ ≤ 1/20` (certificate of 63 hex digits, 28 leaves) took 473 s with the old atoms.
  Trying `rfl` before `push_cast` did not help and was slower.
* *Fix of the closing step.* `denoteSimp` now tries `push_cast; with_reducible rfl` before
  `ring_nf`, and falls back to `ring_nf` if that fails. `push_cast` turns `↑(1 / 5)` into `1 / 5`,
  after which the sides agree. With it, the old pair example takes 119 s and the new one 230 s
  with the certificate given, 279 s for the full run (tool search and check); axioms: standard +
  `native_decide`. `RealFPGridExamples` (including `AnyHoldsTactic`) builds, and the axiom audits
  pass (core 3353, full 3901, grid 464 theorems).
* *End to end* (`gen_sphtri.py pair`, not committed, 450 kB): A at the pole, B with
  `θ ∈ [0, 3/20]`, circumradius 1/5, `φ, ψ ∈ [0, 2π/3]`. `interval_grid (split := widest)
  (mono := true)` with `realfp-grid` (8 threads, CPU): 831,927 boxes, 19 s, certificate 217,152
  hex digits (868,608 bits, 89,734 leaves of which 66,099 centred, 11,875 monotonicity nodes;
  13 of the 17 atoms are used); Lean `native_decide` check 2 s; whole file 7.6 min (elaboration
  of the big goal, `maxRecDepth 100000`); axioms: standard + `native_decide`. This is a 3-variable
  problem with a wide `φ, ψ` range; it is a feasibility test of the atoms, not a measure of N = 6.
* *Scale for N = 6.* 15 pairs × 17 = 255 atoms fits the new limit of 256 but the tape would be
  about 15 × (the pair tape, a few thousand instructions each after common-subexpression sharing)
  and every centred leaf needs the gradient of **all** of them in the atoms it is tried on (one
  atom per leaf, so the cost is per atom, not per disjunction). In practice one expects to split
  the problem by the pairs that can be close (a campaign chunk per configuration region, each with
  the few relevant pairs), which is the way four squares does it. The checker cost is linear in the
  leaf count; the search cost grows with `d`.

## Item 7: kernel-checked mode

**What exists.** The plain `interval` tactic and the LP/SDP exact checks are kernel-checked
(`decide +kernel`). `interval_grid` was `native_decide` only: the checker is native C, and the
kernel has neither the C code nor Lean's `Float` arithmetic.

**Added.** `RealFP.Grid.checkVK` (`RealFPGrid/Kernel.lean`) is `checkV` on realfp's kernel
intervals `KI` (`evalK`, `encK`, `domOK`, the bit-pattern `Nat` arithmetic that `decide +kernel`
runs with GMP-accelerated `Nat` operations): same tree, same tests, no `Float`. `checkVK_sound`
(standard axioms only) and `proveVK` follow the proof of `checkV_sound` using the existing
kernel lemmas (`encK_mem`, `mono_face`). `interval_grid (kernel := true)` runs the usual search,
decodes the certificate natively (`decodeGridV`, untrusted: only the tree is used) and puts the
tree into the proof term (raw `Nat` literals), closed by `decide +kernel`. The **certificate and
problem file are unchanged**: the same hex line can be checked both ways (the example in
`grid/tests/DisjToolTest.lean` does it). Works with disjunctions, strict goals, mono nodes,
parameters, `(split := widest)`. `#print axioms` shows `propext`, `Classical.choice`,
`Quot.sound` only (`RealFPGridExamples/KernelGrid.lean` guards this with `#guard_msgs`).

**Limits** (measured on this box, 8 cores, 15 GB; the peak memory includes about 3.5 GB for
loading Mathlib):

| goal | tree | kernel check | peak memory |
|---|---|---|---|
| `x*y - x^2 ≤ 1/4 + 1/100`, 2 vars, natural leaves only | 347 nodes | 3.2 s (about 15 ms/leaf) | 3.8 GB |
| annulus disjunction, 18 variables, 2 atoms (widest) | 55 nodes | 6.4 s | – |
| Nesbitt (3 vars, division), margin 1/4 | 39 nodes (15 centred leaves) | 3.0 s | 3.6 GB |
| same, margin 1/10 | 130 nodes (62 centred) | 135 s (about 2 s/leaf) | 3.6 GB |
| same, margin 1/30 | 451 nodes (220 centred) | 61 s | 7.7 GB |
| same, margin 1/100 | about 1,000+ nodes (the native search: 595 centred leaves, 53 mono nodes) | killed (out of memory after 3 min) | > 15 GB |

* No second-order leaves (`.q2` is rejected, orders must be ≤ 1; the tactic says so).
* The cost is the kernel evaluation of the interval operations (division, `exp`, `log`, `sin`,
  `cos` as `Nat` bit manipulation, each leaf tens of thousands of reductions) and the proof term
  size; the tree itself is cheap. Expect `10³–10⁵` times the native check, memory in the GB range
  for a few hundred centred leaves. It is for top-level trees and small, final steps, not for the
  millions of leaves of a campaign.
* No bit-string decoding in the kernel: the tree is in the term. A kernel `decV` would shrink
  the term but is not worth it at these sizes.
* Campaigns and the GPU path are not affected (campaign leaves are always `native_decide`).
* Not done: a split-proof flow in which the top of a campaign chain is kernel-checked and its
  leaves are `checkVK`-checked in parallel files (possible with `proveVK` per leaf, but at
  23 M leaves it is hopeless; use `native_decide` there).
* **Standard axioms only**, so such a theorem can sit under Palomar's axiom set; the
  same statement through the native path adds the `native_decide` compiler-trust axiom.

## Item 8 (not asked here, for completeness)

The GPU check's trust model is in `docs/GPU.md`: the kernels use directed-rounding intrinsics,
results enter proofs only through `gpu_check_trusted`, and `verify --replay` (CPU, bit for bit)
is an independent second replay.
