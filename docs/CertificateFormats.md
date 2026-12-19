# Certificate formats

This page is the reference for the certificates that realfp's `interval_grid` tactic, the
`realfp-grid` tool and the campaign scripts read and write, with a short guide to the other
certificate kinds. The Lean checkers are the definition of every format; the `realfp-grid`
encoder (`grid/src/`) is meant to produce exactly what they decode. Where this page says
"spec" it means the Lean definition, and every statement about a bit layout cites the function
that decodes it.

Contents: [1 Overview](#1-overview) · [2 Grid formats 1–4](#2-grid-formats-1–4) ·
[2.9 Format 5](#29-format-5-box-search-certificates-with-tables-families-cuts-and-campaigns) ·
[3 Campaign files](#3-campaign-files) · [4 Other certificate kinds](#4-other-certificate-kinds) ·
[5 Versioning and compatibility](#5-versioning-and-compatibility) ·
[6 Known issues and limits](#6-known-issues-and-limits) · [7 Where the definitions live](#7-where-the-definitions-live)

File paths: Lean files are given from the Lean source root `RealFPMathlib/`, except `Interval64/…`
and `Interval128/…` at the top level of the repository (see [7](#7-where-the-definitions-live)).

Related pages: [GPU.md](GPU.md) (workflow, timings, trust), [TAYLOR.md](TAYLOR.md) (formats 2
and 3), [Flyspeck.md](Flyspeck.md) (fast mode, parameters, the cache), [Campaign.md](Campaign.md)
(crash-safe files, campaigns).

## 1. Overview

### 1.0 Names: Core Grid (`grid`) and Extended Grid (`xgrid`)

The grid formats form one nested chain, `1 ⊂ 2 ⊂ 3 ⊂ 4 / 4c ⊂ 5 (X) ⊂ extended 5 (W)`: every
format adds leaf or node kinds to the previous one, and the later checker can check the earlier
certificates when the problem uses none of the added features. The chain is about features, not
bit layouts: a format-1, 2 or 3 certificate is not a format-4 certificate (format 4 writes three
bits per leaf, and formats 1–3 split `l mod d` even when that variable is degenerate, while
format 4 skips degenerate variables). For names, the formats are grouped into
two general-purpose grid formats:

| name | slug | formats | what it adds | checkers (C / pure Lean) |
|---|---|---|---|---|
| **Core Grid** | `grid` | format 4 and 4c (formats 1–3 are the single-inequality cases without the format-4 features) | disjunctions, centred and second-order leaves, monotonicity nodes, parameters, the widest split rule (4c), campaigns (chunk files v4) | `checkGridV` / `rfg_check_v`, GPU `gpuCheckV`; `checkGridVPureF` |
| **Extended Grid** | `xgrid` | format 5 (X) and extended format 5 (W) | pair tables and tab atoms, row families, the fine (refinement) leaf, the weighted split rule, cut nodes, campaign files v5; W adds conjunctive atoms, weighted-combination leaves, explicit cut points and parameters | `checkGridWT` / `rfg_check_w` (format 5 through `WProb.ofX`: `checkXGridOfXT`); `checkGridWPureF` (format 5: `checkGridXPureF`). The older format-5 checker `checkGridXT` / `rfg_check_x` is kept for existing certificates |

The extended format 5 (W, §2.9.8) is a strict superset of format 5 (X, §2.9): a W problem that
uses none of the W extensions is checked exactly as format 5. Extended Grid (`xgrid`) is the W
checker, and format 5 is its compatible subset through `WProb.ofX`: a format-5 problem `P` is the
W problem `WProb.ofX P`, and its certificates are read unchanged. The format-5 entry points of
this route are `xgridDataOfX`, `checkXGridOfX` (specification), `checkXGridOfXT` (C checker
`rfg_check_w`) and `leafOKXGrid`, with soundness `proveXGridOfX` and `leafOKXGrid_sound`
(`RealFPGridX/XGrid.lean`, `RealFPGridXSound/XGrid.lean`). The older format-5 checker
(`XData`, `checkGridX`, `checkGridXT` / `rfg_check_x`, `leafOKX`, `proveX`) stays available and
unchanged, so existing format-5 `.rfg` / `.rfgc` certificates, generated modules and the
campaign, stage, shard and ND drivers work as before. The pure-Lean format-5 checker
`checkGridXPureF` already runs `WProb.ofX P` through `checkGridWPureF`.

One small difference between the routes: `checkGridW` also requires `WProb.valid`, which for
`WProb.ofX P` needs `0 < d`. A problem with `d = 0` is therefore rejected by the Extended Grid
route (and a box of `d = 0` variables is empty in any case). The format numbers, version lines
and bit layouts below are unchanged; `grid` and `xgrid` are names for these groups, not new
formats. Formats 1–3 keep their own checkers (`checkGrid`, `checkGridT`, `checkGridQ`) and are
still the default for a bare `interval_grid` on one inequality (and with `(taylor := …)`); they
have their own bit layouts and split rule (see the note in §1.0). See §5 for the rule on changing formats.

### 1.1 Which tactic produces which certificate

| you write | problem file | certificate | Lean entry point (soundness) | checker |
|---|---|---|---|---|
| `interval_grid` on one `f ≤ c` / `c ≤ f` (default) | `realfp-grid-problem 1` | **format 1** | `RealFP.Grid.prove_le` / `prove_ge` (`RealFPGrid/Sound.lean`) | `checkGrid`, C `rfg_check` |
| `interval_grid (taylor := true)` | `… 2` | **format 2** | `proveT_le` / `proveT_ge` (`RealFPGrid/TMSound.lean`) | `checkGridT`, C `rfg_check_tm` |
| `interval_grid (taylor := 2)` | `… 3` | **format 3** | `proveQ_le` / `proveQ_ge` (`RealFPGrid/TM2Sound.lean`) | `checkGridQ`, C `rfg_check_q2` |
| a disjunction, `(mono := true)`, `(param := x)`, `(fast := true)`, `(check := gpu \| auto)` | `… 4` | **format 4** | `proveV` / `proveVGpu` (`RealFPGrid/DisjSound.lean`) | `checkGridV`, C `rfg_check_v`; opt-in GPU `gpuCheckV` |
| `realfp-grid campaign …` + `grid/campaign_lean.py` | `… 4` | chunk files of format-4 trees (§3) | `proveCampaign` (`RealFPGrid/Campaign.lean`) | `leafOK` = `checkGridV` per leaf |

The format is chosen by the tactic's options (`resolveCfg` and `gridCore` in
`RealFPGrid/Tactic.lean`), not read from the certificate: see
[5](#5-versioning-and-compatibility). A conjunction is proved one conjunct at a time, each with
its own problem and certificate. Formats 1–3 prove a single inequality; only format 4 proves a
disjunction.

### 1.2 Who creates a certificate

Normally nobody does by hand. `interval_grid` reifies the goal to an `IExpr`, builds the problem
file (§2.2), and looks for a certificate in this order (`proveLe` for formats 1–3, `proveDisj`
for format 4, in `RealFPGrid/Tactic.lean`):

1. the certificate file, if it exists and its `# problem fnv` header equals the problem's key
   (`(cert := "file")`, or `<cacheDir>/<key>.cert`);
2. the `realfp-grid` tool (`$REALFP_GRID`, then `PATH`, then `grid/build/realfp-grid`): the tactic
   writes `/tmp/realfp-grid-<key>.problem`, runs `realfp-grid prove … -o /tmp/realfp-grid-<key>.cert`
   and reads the certificate line back;
3. the built-in Lean search (`searchGrid`, `searchGridT`, `searchGridQ`, `searchGridV`), which
   is much slower and has a smaller default budget.

Then it passes the certificate string to the theorem above and closes the goal with one
`native_decide`. If the tool is run by hand (`interval_grid (export := "f")`, then
`realfp-grid prove f -o CERT`, then `(cert := "CERT")`), the certificate is the same file.

### 1.3 Caching and where files go

* **Key.** The key is `hexU64 (fnv prob)`: FNV-1a 64-bit of the exact bytes of the problem file
  (offset basis `14695981039346656037`, prime `1099511628211`; `RealFP.Grid.Tac.fnv`, `read_problem` in
  `grid/src/problem.cpp`), written as 16 lower-case hex digits. For format 4 the string
  `"mono true"` or `"mono false"` is appended before hashing (`proveDisj`). The key does **not**
  include the tool version, the engine, `depth`, `maxBoxes`, or `(check := …)`.
  (If no problem file exists, because the expression has no tape, the key is a hash of the
  printed expression and the tool is not used.)
* **`/tmp/realfp-grid-<key>.problem` and `.cert`**: scratch files of the tool run, written
  atomically and left in place.
* **`(cert := "file")`**: the path is relative to the Lean file. After a search the tactic
  writes the certificate there (sealed, §2.7). A file whose key differs is reported
  ("was made for another problem; searching again") and **overwritten** by the new
  certificate.
* **The cache directory** `<cacheDir>/<key>.cert`, used when no `(cert := …)` is given:
  `realfp.grid.cacheDir` / `REALFP_GRID_CACHE`, default `.realfp-grid-cache` (relative to the
  working directory) in fast mode and with `REALFP_GRID_COLLECT=1`, otherwise no cache.
  `REALFP_GRID_COLLECT=1` writes `<cacheDir>/<key>.problem` for `realfp-grid batch` and stops.
* **Committed certificates**: `RealFPMathlib/RealFPGridExamples/certs/*.cert` (format 1, named
  by the example), `certs/fast/<key>.cert` (format 4, a fast-mode cache), and
  `paper/snippets/certs/`.

### 1.4 What is trusted and what is checked

The certificate, the file, the search tool, the cache and the key are untrusted: a wrong
certificate can only make the check return `false` (see [SOUNDNESS.md](SOUNDNESS.md)).

| check | where it runs | trusted by the proof |
|---|---|---|
| formats 1–3 (`checkGrid`, `checkGridT`, `checkGridQ`) | C code `c/grid_tape.c` under `native_decide`; if the expression has no tape, the compiled Lean spec | `native_decide`'s compiler-trust axiom(s) (`Lean.ofReduceBool`; see `nativeAx` in `RealFPGrid/Trust.lean`), and that the C code computes the spec |
| format 4, default (`checkGridV`) | C `rfg_check_v` under `native_decide` | same |
| format 4, opt-in GPU (`(check := gpu)`, or `auto` for certificates of at least `realfp.grid.gpuMinHex` hex digits when a GPU is usable) | CUDA via `gpuCheckV` (`RealFPGridNative/Gpu.lean`) | additionally the axiom `RealFP.Grid.gpu_check_trusted`, visible in `#print axioms` and listed by `#grid_trust_report` |
| campaign | the chain `campaignLeaves … = some ls` by kernel `rfl`; every closed leaf by `checkGridV` (`native_decide`) | as format 4 on the CPU |

Only the plain `interval` tactic's certificates (`Cert`/`MCert`, §4) are checked by the kernel
alone, and format-4 trees with `interval_grid (kernel := true)` (`checkVK`, [N6Prep.md](N6Prep.md): same
certificate, decoded natively, small trees only, no second-order leaves). The GPU check exists only for format 4.
`REALFP_GRID_CHECK=cpu` rechecks every cached certificate on the CPU without editing a file.

The trust tiers of these checks (`kernel`, `lean`, `iv`, `iv-tape`, `c`, `iv-gpu`, `gpu`) are compared in
[TRUST_MODELS.md](TRUST_MODELS.md).

The soundness theorems (`checkC_sound`, `checkT3_sound`, `checkQ_sound`, `checkV_sound`,
`campaign_sound`) are proved in Lean for the specs; the C and CUDA code are tested against the
specs (`RealFPGridExamples/*CheckerTests.lean`) but are trusted code.

## 2. Grid formats 1–4

### 2.1 Conventions common to all formats

* **Bit string.** A certificate is a preorder walk of a binary tree, written as a string of
  lower-case hex digits `0-9a-f`; the first bit is the most significant bit of the first digit
  (`bitAtC` in `RealFPGridNative/Basic.lean`, `bit_at` in `c/grid_tape.c`). Reading past the end
  of the string gives bit 0. A character that is not a lower-case hex digit reads as the digit
  0 (so upper-case `A–F` read as `0`). Bits after the end of the tree are never examined, so the
  final digit may be padded with zeros and extra trailing digits are ignored by the checker.
  The tactic's reader (`readCert`) and `grid_hex%` reject a certificate *line* that is not
  all lower-case hex.
* **Root.** A certificate is relative to a problem (§2.2): a box of `d` intervals with binary64
  endpoints, and a goal. The tree starts at depth `l0` (`0` for a whole problem, the node depth
  for a sub-certificate, §2.7).
* **Split.** A `1` bit is a split. At depth `l` the split variable is `splitVar d l env`:
  * formats 1–3 (`decG`, `decT`, `decQ`): variable `l mod d`, always;
  * format 4 (`splitVar` in `RealFPGridNative/Disj.lean`): the first variable with `lo < hi` in
    the cyclic order starting at `l mod d` (or `l mod d` if every variable is degenerate).
    Here `d` is the number of *search* variables (§2.6, parameters).
  The split point is `midF lo hi = lo * 0.5 + hi * 0.5` in binary64, round to nearest even
  (`midF` in `RealFPGridNative/Basic.lean`; `midF` in `grid/src/ops.hpp` is the same two
  multiplications and one addition, with contraction off). The two halvings are exact unless an
  operand is in the subnormal range, so the sum is the only rounding in the normal range. The
  children are `[lo, m]` (read first) and `[m, hi]`, and both children are at depth `l + 1`.
* **What the checker checks at a split.** Only that the split point is not NaN and is a 64-bit
  pattern (`!isNaN m && Nat.blt m (2^64)` in `checkC`, `checkV`, …). The soundness proof does not
  use that `m` is the midpoint (`RealFP.split_mem`, used by `checkV_sound`): the midpoint rule is how the *decoder*
  reconstructs `m` from a certificate that stores no split points.
* **Leaf goal test.** `gLe c` (goal `f ≤ c`): the enclosure `[flo, fhi]` of `f` on the leaf box is
  not NaN (neither endpoint, nor `c`) and `fhi ≤ c`; `gGe c` (goal `c ≤ f`): the same with
  `c ≤ flo` (`gLe`, `gGe` in `Interval64/Kernel/Reflect.lean`).
  `c` is a binary64 pattern: `(KI.ofRat c).lo` for `≤`, `.hi` for `≥`.
* **Limits (spec and C checker).** `1 ≤ d ≤ 32` (`gridMaxD`; 16 before the N=6 preparation, the
  GPU check still 16), `l0 < 2^20`, tape at most
  `maxTapeLen = 65536` instructions. Outside these the C path is not used and the (much slower)
  compiled Lean spec runs instead (`checkGridImpl` and its relatives); the GPU check returns
  `false`.

### 2.2 The problem a certificate is relative to

`interval_grid` writes a text problem file (`problemText`, `problemTextT`, `problemTextQ`,
`problemTextV`; the tool reads it with `read_problem` and `read_problem4` in
`grid/src/problem.cpp`). Tokens are whitespace-separated; a line starting with `#` is a comment
for the tool. Every 64-bit pattern is 16 hex digits (`hex16`).

```
realfp-grid-problem <1|2|3|4>          the version; it selects the format
d <d>                                  number of variables, 1..32
split <ds>                             (version 4 only, only with parameters, §2.6)
box <lo bits> <hi bits>                d lines: the variable's interval
goal le|ge <c bits>                    (versions 1-3)
consts <m>                             m lines "<lo bits> <hi bits>": the constant pool
tape <n>                               n lines "<op> <a> <b>"
outs <k>                               (versions 2-4) then one line of k register numbers
econds <e>                             (versions 3-4)
conds <k>                              k lines "<kind> <register>"   (versions 2-4)
q2consts <6 bit patterns>              (version 3; ofRat 0, ofRat 2, ofRat (1/2))
atoms <k>                              (version 4) then, per atom (disjunct): goal, ord,
                                       consts, tape, outs, econds, conds
```

* **Box.** The rational bounds of the hypotheses, rounded outward to binary64
  (`boxes bs = KI.ofRatInterval …`). The variables are ordered by `collectVars`; in format 4 the
  parameters (`(param := x)`) come last.
* **Goal.** `le`/`ge` and the pattern `c` of §2.1. A strict goal `f < c` is proved as
  `f ≤ c - 2^-1100`, so the leaf test is exactly `fhi < c`.
* **Tape.** Each line defines the register with that line's index, from `(op, a, b)`:
  `0` variable `a`; `1` constant `a` of the pool; `2` add, `3` sub, `4` mul (registers `a`, `b`);
  `5` neg `a`; `6` pow `a` to the exponent `b`; `7` div `a / b` (computed as `a * inv b`);
  `8` sqrt `a`; `9` elementary function `b` of register `a` (`0` exp, `1` log, `2` sin, `3` cos,
  `4` atan, `5` sinh, `6` cosh, `7` tanh, `8` log2, `9` log10, `10` tan, `11` asin, `12` acos,
  `13` matan; `Tape.unaryFns`); `10` abs; `11` inv; `12` atan2 `a b`. Constants are intervals
  (`ofRat q` rounded once, `compile`), `π` is a constant. Equal subexpressions share one register
  (`tapeAux`). In version 1 the value is the last register. Expressions with a node that has no
  tape op (a registered `ext` function) or more than 65536 instructions have no problem file.
* **`outs`.** Versions 2 and 4 with `ord < 2`: the registers of `f`, `∂₀f`, …, `∂_{d−1}f`
  (`d + 1` entries; `IExpr.deriv`). Version 3 and atoms with `ord ≥ 2`: also the Hessian,
  row-major, entry `(k, j)` = `∂_min ∂_max` (`hessQ`), so `1 + d + d²` entries.
* **`conds`.** The side conditions of `domConds` (`RealFPGridNative/TM.lean`): kind `0` the
  enclosure of the register is positive (`posK`), `1` it excludes `0` (`nzK`), `2` never holds.
  `matan`, `atan2` and `ext` produce kind `2`, so centred, second-order and monotonicity steps
  never apply to expressions containing them. Version 3 and atoms with `ord ≥ 2`: the first
  `econds` conditions are those of `f`, followed by those of every `∂ₖf`; for `ord < 2`, all
  are those of `f`.
* **Atoms (version 4).** One block per disjunct; `ord` is `0` natural leaves only, `1` also
  centred, `≥ 2` also second-order. The `GAtom` list in the theorem statement and this problem
  describe the same atoms: `proveV` takes `as : List GAtom`, the box list and `d`.

The certificate is **only meaningful for this exact problem**: the tape (which contains the
derivative and Hessian expressions), the constants, the box bits, the goal bits, the atom order
and `ord`, and `d` (and `split ds`). Change any of them and the bits decode to a different tree.

### 2.3 Format 1: plain bisection (`decG`, `checkC3`)

```
tree  ::=  1 tree tree        split (variable l mod d, at midF)
        |  0                  leaf: the natural enclosure evalFE of f on the box satisfies the goal
```

One bit per node, so a tree with `n` leaves has `2n − 1` bits. `decodeGrid d l0 hex env` rebuilds
realfp's `Cert` (`.leaf` / `.split i m l r`); `checkGridSpec = checkC3 fe g (decodeGrid …) env`
(`checkGrid_eq` is `rfl`).

### 2.4 Format 2: centred-form leaves (`decT`, `checkT3`)

```
tree  ::=  1 tree tree
        |  0 0                natural leaf
        |  0 1                centred leaf
```

Same split rule as format 1. A centred leaf encloses `f` by the nested mean-value form
`encF e (cenOf env) env` ([TAYLOR.md](TAYLOR.md)). The centring is **not** in the certificate:
`cenOf` centres every variable with `lo < hi` at `midF lo hi`, variable 0 outermost
(`RealFPGridNative/TM.lean`). If a side condition of `domConds e` fails, `encF` falls back to
the natural enclosure, so the leaf test is still sound. Soundness: `checkT3_sound`.

### 2.5 Format 3: second-order leaves (`decQ`, `checkQ`)

```
tree  ::=  1 tree tree
        |  0 0 0              natural leaf
        |  0 0 1              centred leaf (as format 2)
        |  0 1 0              second-order leaf (q2F)
        |  0 1 1              invalid: decodes to a split at a NaN point, which fails
```

Same split rule. The second-order leaf (`q2F`, `RealFPGridNative/TM2.lean`) uses the centre
`centreBits` (the midpoint of every non-degenerate side, `lo` of a degenerate one), the gradient
at the centre, the interval Hessian on the box, and Gershgorin's bound. It needs the Hessian
registers in the problem (`outs` with `1 + d + d²` entries). Soundness: `checkQ_sound`
(`RealFPGrid/TM2Sound.lean`).

### 2.6 Format 4: disjunctions, monotonicity nodes, parameters (`decV`, `checkV`)

A format-4 certificate proves `P₀ ∨ … ∨ P_{k−1}` on the box, `k ≤ 256` atoms (`gridMaxAtoms`; 64 on the GPU check; `k = 1` for a single
inequality). With `wOf n = 0` if `n ≤ 1`, else `⌈log₂ n⌉` (`wOf` in `RealFPGridNative/Disj.lean`,
`wOf` in `grid/src/disj.cpp`), and `act` the atom the current subtree is restricted to
(`none` at the root):

```
tree(act)  ::=  1 tree(act) tree(act)                                  split
             |  0 0 0  [j]                                             natural leaf, atom j
             |  0 0 1  [j]                                             centred leaf
             |  0 1 0  [j]                                             second-order leaf
             |  0 1 1  [j]  var  inc  tree(some j)                     monotonicity node

[j]  = wOf(k) bits, most significant first, present only when act = none; else j = act
var  = wOf(d) bits;   inc = 1 bit
```

* **Leaves.** Atom `j` is proved on the leaf box by its natural enclosure, by the centred form
  (`cenOf`, all variables of the box with `lo < hi`), or by the second-order leaf, which needs
  `ord ≥ 2` for that atom. The leaf records the atom, so the checker evaluates exactly one tape
  per leaf. An index `j ≥ k` makes the leaf fail.
* **Monotonicity node.** On the box, `∂ᵢe_j` is `≥ 0` (`inc = 1`) or `≤ 0`
  (`inc = 0`) by its natural enclosure, and `e_j` is differentiable there (`domConds`). The
  worst value of `e_j` in variable `i` is at the end `hi` if `inc` equals the atom's `upper`,
  else at `lo` (`monoPt`). The node continues with the subtree for the **face** (variable `i`
  fixed to that endpoint), restricted to atom `j`, at the **same depth** `l`. Variables with
  `lo = hi` are skipped by `splitVar`, so a face never splits the fixed variable. `var ≥ d`
  or `j ≥ k` decodes to `bad` (rejected). Soundness: the mean value theorem, `mono_face`.
* **Disjunction.** One atom per leaf is enough: a leaf that needs two atoms is split further.
  The atom order is the order of the disjuncts in the goal (right-nested `∨`, via `AnyHolds`).
* **Parameters.** With `(param := x)` the problem has `d` variables of which only the first
  `ds` are search variables (`split ds` line, `problemTextV`). The certificate and the checker
  use `ds` as `d`: `splitVar ds` and the width of `var` (`wOf ds`) never reach a parameter, and
  `proveV` is applied to `ds` with the full box list. A parameter is never split and never the
  variable of a monotonicity node. It **is** still centred by a centred or second-order leaf
  (`cenOf` and `centreBits` run over the whole box, so a parameter with `lo < hi` is centred at
  its midpoint like any other variable); its natural enclosure uses the whole interval.
  Campaigns do not accept problems with a `split` line (`campaign.cpp`).

Soundness: `checkV_sound`, entry points `proveV` and `proveVGpu` (`RealFPGrid/DisjSound.lean`).

### 2.6a Format 4c: widest split rule

Format 4c is format 4 (§2.6) with **one** change: the decoder's split rule. The bit grammar,
leaves, monotonicity nodes, parameters, `wOf`, `midF`, the preorder and the text container are
those of format 4; a 4c certificate carries no extra bits.

* **Rule** (`splitVarW` in `RealFPGridNative/Disj.lean`, `split_var` in `c/grid_tape.c`,
  `rfg_split_var` in `grid/src/grid.hpp`). At depth `l`, over the split variables `i = (l mod ds
  + t) mod ds`, `t = 0 … ds−1`, with `lo < hi`, take the one of **largest binary64 width**
  `hi − lo` (computed in binary64, round to nearest). Ties, and any later candidate whose width
  is not strictly larger (`bw < w` is false, e.g. a NaN), go to the first in that rotation order.
  With no candidate (all `lo = hi`), `l mod ds`, as `splitVar`. Parameters (`x_ds … x_{d−1}`) are
  never candidates. The split point is `midF` as in format 4.
* **Where the rule is selected.** `interval_grid (split := widest)` (default `rotate`, i.e.
  format 4). The problem file gets the line `splitrule widest` right after `d` / `split`
  (`problemTextV … sr`); without it the problem text, its fnv key and every format 1–4
  certificate are unchanged. `realfp-grid` reads the line (`Problem4.sr`) and its search and
  `verify` use the same rule. An older `realfp-grid` rejects such a problem ("expected box"), and
  the tactic falls back to its built-in search.
* **Lean side.** `decV sr …`, `decodeGridV`, `checkGridVSpec`, `checkGridV` take `sr`
  (`0` = format 4, `1` = 4c; default `0`). The C checker receives `d + 256·sr` and rejects
  `sr > 1`. Soundness is untouched: `checkV` reads the split variable and point from the decoded
  tree, so `checkV_sound` holds for any split rule; the entry point is
  `proveVR as bs d sr hex` (`RealFPGrid/DisjSound.lean`).
* **Checking.** On the CPU (`native_decide`, `proveVR`), or on the GPU with `(check := gpu)`,
  and with `(check := auto)` / `(fast := true)` for big certificates, as for format 4: `gpuCheckV
  … sr`, proof `proveVGpuR as bs d sr hex`, axiom `gpu_check_trusted` (which takes `sr`;
  `docs/GPU.md`). The GPU checker walks the certificate on the host with the same `split_var`
  as the CPU checker (the GPU evaluates leaves only), so the rule needs no kernel change.
* **Campaigns** accept 4c problems (`docs/Campaign.md`, "Widest-split-rule (`grid`) campaigns"): chunk paths
  and job sub-certificates use the widest rule; Lean `leafOKR … 1`, `proveCampaignR`.
* **Why.** On a set of Flyspeck records (`docs/SplitExperiment.md`, branch `wip-splitexp`) the
  widest rule needed 2.5× fewer tree nodes than rotation (geometric mean), up to 5× on
  anisotropic boxes; e.g. `OXLZLEZ_6346351218_4_45` (d = 6): see the table below.

| `OXLZLEZ_6346351218_4_45`, box (8 threads), `fast` CPU engine | rotate (format 4) | widest (4c) |
|---|---|---|
| boxes evaluated | 9,288,570 | 1,705,471 |
| certificate (hex digits / leaves) | 4,619,500 / 4,619,199 | 827,774 / 827,720 |
| tool search | 277.8 s | 56.6 s |
| Lean check (`native_decide`, CPU; rerun from the certificate file) | 54.3 s | 8.9 s |

### 2.7 The text container

**Single certificate file** (written by the tactic and by `realfp-grid prove`):

```
# realfp-grid certificate v<1|2|3|4>
# problem fnv <16 hex digits>
# <free-text comment: engine, counts, how it was found>
<hex digits on one line>
# sha256 <64 hex digits>
```

* The lines starting with `#` are comments for every reader: the tactic's `readCert`, `grid_hex%` (`RealFPGridNative/Tape.lean`),
  `grid/gen_lean.py` and the tool take the first line that is neither empty nor a comment as the
  certificate. Only `# problem fnv` (the cache key, §1.3) and the trailer are interpreted. The
  `v<N>` is informational and equals the format number (the tool writes `v1`, `v2`, `v3` by
  problem version, and `v4`; the tactic writes `min taylor 2 + 1`, or `v4`).
* The comment line has no wall time (the bytes are reproducible). Old files may have a
  different comment (the committed `cos_ge.cert` says "639 nodes").
* **Trailer.** `# sha256 <digest>` is the last line; the digest is SHA-256 of every byte before
  that line. The sidecar `FILE.sha256` holds the SHA-256 of the whole file in `sha256sum`
  format (`<digest>  <file name>`). Both are written atomically (`FILE.tmp.<pid>`, `fsync`,
  `rename`, `fsync` of the directory). Readers verify the trailer when present: a mismatch is an error
  (`readCert`, `grid_hex%`; a torn or truncated file is never used). Files without a trailer (older
  certificates) still load. The committed `matan_*.cert` are sealed but have no sidecar. Nothing
  here is used by a proof.
* A line that is not all hex (`top …`, `root …`) means the file is a split certificate or a
  campaign chunk, not a single certificate; `readCert` and `grid_hex%` refuse it.

**Split certificates (formats 1–3)** for very large trees (`realfp-grid prove … --split K`,
or `realfp-grid split PROBLEM CERT K -o SPLITCERT` on an existing certificate):

```
# realfp-grid split certificate v<1|2|3>
# problem fnv <16 hex>
# <comment>
top <hex>                      preorder of the top tree: 1 = split, 0 = a sub-check
job <l0> <hex>                 one per 0 of the top tree, in preorder: its subtree, rooted at depth l0
```

The top tree has one bit per node (`1` split, `0` a sub-check); each `0` is paired, in preorder,
with the next `job` line, which holds that subtree of the original certificate. Lean sees it as `Top`
(`RealFPGridNative/Tape.lean`): `.sub l0 hex` or `.split i m l r` with explicit `(i, m)`,
generated by `grid/gen_lean.py`; `Top.sound` glues the sub-checks (`checkGrid` with `l0`) into
`checkC2` on the whole box, and `TopC` (also `Tape.lean`) does the same one level up. Format 2 uses `TopT`
(`RealFPGridNative/TM.lean`). Split format 3 lives in `experimental/grid-split-q2`. Format 4
has no split container; its large-scale form is the campaign (§3).

### 2.8 Worked examples

**Format 1: `certs/cos_ge.cert`** proves `-1/1000 ≤ cos x - 1 + x²/2` on `x ∈ [-2, 2]` (`d = 1`,
box `[-2, 2]`). The first digits are `f4d3327c…` = `1111 0100 1101 0011 0011 …`. Decoding:

```
bit 0  = 1  split  depth 0  [-2, 2]       at  0
bit 1  = 1  split  depth 1  [-2, 0]       at -1
bit 2  = 1  split  depth 2  [-2, -1]      at -1.5
bit 3  = 1  split  depth 3  [-2, -1.5]    at -1.75
bit 4  = 0  leaf   depth 4  [-2, -1.75]
bit 5  = 1  split  depth 4  [-1.75, -1.5] at -1.625
bit 6  = 0  leaf   depth 5  [-1.75, -1.625]
bit 7  = 0  leaf   depth 5  [-1.625, -1.5]
bit 8  = 1  split  depth 3  [-1.5, -1]    at -1.25     (the right child of bit 2's split)
...
```

The whole string is 639 bits (320 leaves, 319 splits) in 160 digits; the last bit of the last
digit is padding. (The same decode applies to `matan_ge_pade.cert`: 315 bits, 158 leaves.)

**Format 4: `certs/fast/37e0ea58c5c92992.cert`**, the goal `hyps_fast` of `RealFPGridExamples/Fast.lean`:
`x*y - x^2 < 1/4 + 1/1000` on `[0,1]²`, with `d = 2`, one atom (`≤`), so `wOf 1 = 0` atom
bits and `wOf 2 = 1` variable bit. The file is `7da180` = `0111 1101 1010 0001 1000 0000`:

```
bits 0-2   011    monotonicity node (atom 0: no index bits)
bit  3     1      var = 1 (y)
bit  4     1      inc: ∂y f = x ≥ 0 on the box; upper = true, so the face is y = hi = 1
bit  5     1      split (act = atom 0; splitVar picks x, since y is now degenerate) at 0.5
 bits 6-8   011   monotonicity node on [0, 0.5] × {1}
 bit  9     0     var = 0 (x)
 bit  10    1     inc: ∂x f = 1 − 2x ≥ 0 there; face x = hi = 0.5
 bits 11-13 000   natural leaf (f(0.5, 1) = 0.25)
 bits 14-16 011   monotonicity node on [0.5, 1] × {1}
 bit  17    0     var = 0
 bit  18    0     inc = 0: ∂x f ≤ 0; face x = lo = 0.5
 bits 19-21 000   natural leaf
bits 22-23  00    padding
```

That is 22 bits: 1 split, 3 monotonicity nodes, 2 leaves, which is also what the file's comment
says. I checked this decode against `realfp-grid verify … --replay` on a hand-written problem
file for this goal (same box, goal and gradient tape; not the tactic's exact file, so the
`# problem fnv` header was replaced by that file's key).

### 2.9 Format 5: box-search certificates with tables, families, cuts and campaigns

Format 5 is a grid format for searches that an external **producer** (the search program that
writes certificates) runs over a box and that realfp then checks. It extends format 4 (§2.6) with
three kinds of atoms, cut nodes, a weighted split rule and campaign files for sharded runs. It is
opt-in: formats 1–4c and campaign v4 are unchanged, and format 5 is checked by its own sibling
checkers (`RealFPGridX`, C `rfg_check_x` in `c/grid_x.c`). Conventions (bits, `wOf`, `midF`, hex,
preorder) are those of §2.1. The Lean definitions are the specification; see
[generic-grid.md](generic-grid.md) for the modules and how another project uses them.

**Problem text** (`problemTextX`, `RealFPGridX/X.lean`):

```
realfp-grid-problem 5
draft 1
d <d>                                   1..32 search variables
auto 1                                  optional: the auto leaf (§2.9.3)
splitrule weighted                      optional; absent = cyclic (sr 0); "widest" = sr 1 (as 4c); "weighted" = sr 2
weights <d>                             only with "weighted": d lines "c <bits>" or "sinmax <g> <bits>"
box <lo bits> <hi bits>                 d lines
atoms <k>                               plain atoms, 0 ≤ k ≤ 256: per atom the format-4 block
                                        (goal, ord, consts, tape, outs, econds, conds); ord 0 ⇒ "outs 1"
tables <T>                              0 ≤ T ≤ 4: per table
  table <sha256 of the table file> <n0> <n1> <num> <den> <hlo0> <hhi0> <hlo1> <hhi1> <zlo>
  refine <body sha256> <n0f> <n1f> <sub>   only if the table has a refinement (§2.9.6)
tabatoms <m>                            0 ≤ m ≤ 64: per tab atom
  tab <table index>
  consts / tape                         as in format 4
  outs 7                                registers  w  s0 Y0 X0  s1 Y1 X1
  axes arg arg                          per axis "arg" (u = s − argMod2(Y, X)) or "plain" (u = s)
fams <F>                                0 ≤ F ≤ 8: per family
  fam <c> <K> <r>                       c row constants (d + c ≤ 32), K rows (1 ≤ K ≤ 65536), r atoms (1 ≤ r ≤ 16)
  r format-4 atom blocks                over d + c variables (x_0..x_{d-1}, then row constants y_0..y_{c-1}); ord 0
  K lines of 2c bit patterns            row j: lo_0 hi_0 … lo_{c-1} hi_{c-1}
end
```

* **Source of truth.** The checker builds every tape from the Lean problem value, not from the
  text. The producer searches against the Lean-emitted problem file; its fnv key (FNV-1a 64 of the
  bytes) identifies the problem in every downstream file.
* **Plain atoms** are format-4 atoms (`GAtom`, §2.2). A strict goal `f < c` is written
  `f ≤ c − 2^−1100` (Lean rounds the bound outward, so it stays strict).
* **Tab atoms** refer to a *pair table* (§2.9.4) through seven expressions `w, s0, Y0, X0, s1, Y1, X1`.
* **Families** are lists of rows of interval constants; the fam leaf shows that the point is
  covered by some row (§2.9.3).
* **Table data is not inline**: it is passed to the checker separately and identified by its
  sha256 and header fields.
* **Limits.** `d ≤ 32`, `k ≤ 256`, `m ≤ 64`, `T ≤ 4`, `F ≤ 8`, `r ≤ 16`, `K ≤ 65536`, at most
  65536 tape instructions per atom.

#### 2.9.1 Tree grammar (`decX`, `checkX`)

```
tree(act) ::= 1 tree(act) tree(act)                split: variable by rule sr, point midF lo hi; children [lo,m], [m,hi], depth l+1
            | 0 0 0 [j]                            natural leaf, plain atom j
            | 0 0 1 [j]                            centred leaf (needs ord ≥ 1)
            | 0 1 0 [j]                            second-order leaf (needs ord ≥ 2)
            | 0 1 0                                with `auto 1` and act = none: auto leaf (no [j])
            | 0 1 1 0 [j] var inc tree(some j)     monotonicity node (as format 4, with one extra 0 bit)
            | 0 1 1 1 0 t                          tab leaf: t = tab atom index, wOf(m) bits         (act = none only)
            | 0 1 1 1 0 1…1 t                      fine leaf: the escape 2^wt − 1 (wt one bits), then the tab atom t  (see below)
            | 0 1 1 1 1 0 f r                      fam leaf: family f (wOf(F) bits), row r (wOf(K_f) bits)   (act = none only)
            | 0 1 1 1 1 1 v s [t i j] tree(act) tree(act)
                                                   cut: split variable v at the point p; children [lo,p], [p,hi], depth l+1 (any act)

[j] = wOf(k) bits when act = none, else absent (j = act);  var = wOf(d) bits;  inc = 1 bit
v = wOf(d) bits;  s = 2 bits;  [t i j] only when s = 11: t = wOf(T) bits (always written, 0 bits when T = 1),
                               i = wOf(n0_t) bits, j = wOf(n1_t) bits
```

* Indices are written most significant bit first. An index out of range, or a tab, fine or fam
  leaf inside a monotonicity subtree, decodes to `bad` (rejected). Reading past the end gives 0 bits.
* **Cut node.** With `X = [lo, hi]` the current interval of variable `v` and `m = midF lo hi`:
  `s = 00`: `p = midF(lo, m)`; `01`: `p = m`; `10`: `p = midF(m, hi)`; `11`: `p = L_t[i][j]`, the
  table entry exactly as stored. The cut is **bad** if `v ≥ d`, if (`s = 11`) `t ≥ T`, `i ≥ n0_t`
  or `j ≥ n1_t`, or unless `lo < p < hi` (so `p` is not NaN). Both children are at depth `l + 1`,
  so a cut counts as one level for the rule rotation. Cuts are allowed inside monotonicity
  subtrees, where the children are again `tree(some j)`. The decoder turns a cut into an ordinary
  split at the explicit point, so cuts need no new soundness theorem (any non-NaN point is a sound split).
* **Fine leaf** `01110 E t`: after `01110` the checker reads `wt = wOf m` bits; if they are the
  escape value `2^wt − 1` and `m < 2^wt`, it reads `wt` more bits `t` and the leaf is a fine leaf
  `t`; otherwise the first bits are the tab atom (a plain tab leaf). The escape value was always
  rejected before, so every previously accepted tree decodes as before.
* Splits, plain leaves and monotonicity nodes mean what they mean in format 4.

#### 2.9.2 Split rules

`sr = 0` (cyclic) and `sr = 1` (widest, §2.6a) are as in formats 4 and 4c. `sr = 2` ("weighted",
`RealFPGridX/Split.lean`, `c/rfx_split.h`) has the structure of widest with a weighted score. At
depth `l`, over the candidates `i = (l mod d + t) mod d`, `t = 0 … d−1`, with `lo_i < hi_i`:
`width_i = RN(hi_i − lo_i)`, `score_i = RN(width_i × weight_i)`; the largest score wins. Ties, and
any later score that is not strictly larger (NaN included), go to the earlier candidate in rotation
order; with no candidate, `l mod d`. The point is `midF lo hi`.

Weights, evaluated on the current box in binary64 RN: `c w` gives `w`; `sinmax g w` gives
`RN(w × m(x_g))`, where `m([lo, hi])` is a cheap upper proxy for `max sin` on `[lo, hi] ⊂ [0, π]`:
`m = 1` if `hi ≥ 1` and `lo ≤ π − 1`, otherwise `m = min(max(min(lo, π − lo), min(hi, π − hi)), 1)`
(π = bits `400921fb54442d18`). The rule only affects node counts; soundness never depends on it,
but **the producer must implement it bit-exactly**, because the tree stores no variables.

#### 2.9.3 Leaves

* **Plain leaves** are as in format 4.
* **Tab leaf** (tab atom `t`, table `T = tabs[t].tab`), from the tape's natural enclosures on the
  leaf box: `W` encloses `w`; per axis `e`, `S_e, Y_e, X_e`. If the axis is `plain`, `U_e = S_e`.
  Otherwise `A_e = argMod2(Y_e, X_e)`; if `argMod2` returns "full", the axis is whole (all `n_e`
  cells), else `U_e = S_e − A_e` (outward) and the index range comes from the rule below. The leaf
  passes iff for **every** `i` in the axis-0 range and `j` in the axis-1 range, `L[i][j]` is not
  NaN and `W.hi ≤ zlo` or (`zlo < L[i][j]` and `W.hi ≤ L[i][j]`), i.e. `W.hi ≤ max(L[i][j], zlo)`.
  Real statement at `x`: `w(x) ≤ zlo`, or there are `a, b` with
  `a ≡ s0(x) − arg(X0(x) + i·Y0(x)) (mod p)`, `b ≡ s1(x) − arg(X1(x) + i·Y1(x)) (mod p)` and
  `AnyHolds qs [a, b, w(x)]`, where `p = π·num/den`. Lean: `TabHolds`, `tabLeafCore_sound`.
* **`argMod2(Y, X)`** (`RealFPGridX/ArgMod2.lean`, C reference `rfx_argmod2` in `c/rfx_iv.h`),
  charts tried in this order, all with `Interval64` operations:

  | case | result (outward) |
  |---|---|
  | `X.lo > 0` | `atan(Y · inv X)` |
  | `X.hi < 0` | `atan(Y · inv X) + π` |
  | `Y.lo > 0` (`X ∋ 0`) | `π/2 − atan(X · inv Y)` |
  | `Y.hi < 0` (`X ∋ 0`) | `(π/2 − atan(X · inv Y)) − π` |
  | otherwise (the box meets the origin) | **full** (whole axis) |

  The result encloses a representative of `arg(X + iY) mod 2π`; a NaN gives "full". The quotient
  is `Y * inv X` (`iv_inv`, then `iv_mul`), `atan` is the directed CORE-MATH kernel, and the
  constants are `π = [400921fb54442d18, 400921fb54442d19]`, `π/2 = [3ff921fb54442d18, 3ff921fb54442d19]`.
* **Index range on an axis** (`n`, `hlo`, `hhi`; real cell `k` is `[k·p/n, (k+1)·p/n]`, and the
  header guarantees `hlo ≤ p/n ≤ hhi`). For `U = [ulo, uhi]`:
  `qlo = RD(ulo / (ulo ≥ 0 ? hhi : hlo))`, `qhi = RU(uhi / (uhi ≥ 0 ? hlo : hhi))`; if any value
  is NaN/inf or `|qlo| > 2^50` or `|qhi| > 2^50`: whole axis; `kmin = ⌊qlo⌋`, `kmax = ⌊qhi⌋`; if
  `kmax − kmin + 1 ≥ n`: whole axis, else the cells `k mod n` for `k = kmin … kmax`. `−0` counts
  as `≥ 0`. Producers write raw angles; the checker reduces them (Lean `idxRange_sound`, `axis_sound`).
  The C checker answers the scan from range minima.
* **Fine leaf**: the tab scan on the fine grid of the table's refinement (§2.9.6).
* **Fam leaf** (family `f`, row `r`): with `env' = env ++ rows_f[r]`, the leaf passes iff **every**
  atom of the family passes its goal by natural enclosure on `env'`. Real statement:
  `∃ r < K, ∀ ρ ∈ rowbox_r, ∀ atoms a of f, a.Holds (x ++ ρ)`.
* **Auto leaf** (`auto 1`): at `act = none`, `0 1 0` is the auto leaf (3 bits, no index). It
  passes iff some plain atom `j` passes as a natural leaf, or else some tab atom `t` passes as a
  tab leaf (problem order). A problem with `auto 1` and a plain atom of `ord ≥ 2` is invalid.
  Without the flag `0 1 0 [j]` is the second-order leaf.

#### 2.9.4 Table file `realfp-grid-table 1`

```
realfp-grid-table 1
draft 1
axes 2
period <num> <den>                       p = π·num/den
axis <n> <hlo bits> <hhi bits>           2 lines: axis 0, then axis 1
zlo <bits>
qs <fnv of the witness problem, 16 hex>  the format-4 qs problem (variables a, b, z; splitrule widest)
cells <n0·n1>
L <n1 × 16 hex digits>                   n0 lines, each starting "L "; line i = axis-0 index i; entry j = L[i][j]
# sha256 <digest of all bytes before this line>
```

* The table's sha256 in the problem's `table` line is the trailer digest. `L` values must be finite.
  A cell with `L ≤ zlo` is **vacuous**: it needs no certificate, and in a lookup it passes exactly
  when `W.hi ≤ zlo`. `qs <fnv>` is informational.
* **Header checks** (`TabHdr.ok`): `P = [RD(RD(πlo·num)/den), RU(RU(πhi·num)/den)]`, and
  `RU(hlo·n) ≤ P.lo`, `RD(hhi·n) ≥ P.hi`, which give `hlo ≤ p/n ≤ hhi`; also `0 < hlo`; `hlo`,
  `hhi`, `zlo` finite; `num > 0`, `den > 0`, `num ∣ 2·den`.
* **Cell boxes** (what each per-cell job proves): cell `(i, j)` has the box
  `[RD(i·hlo0), RU((i+1)·hhi0)] × [RD(j·hlo1), RU((j+1)·hhi1)] × [zlo, L[i][j]]` (`cellI`, `mem_cellI`).
* **Certificate** `TabCert T qs`: every non-vacuous cell's box satisfies `AnyHolds qs`, assembled
  from row ranges covering `0..n0` (`rowsOK_of_check`, `rowsOK_trans`). The theorems
  `checkX_sound`, `proveX`, … take `∀ T ∈ Ts, TabCert …` as a hypothesis, which is vacuous when
  there is no table.

#### 2.9.5 Per-cell jobs `realfp-grid-tabjobs 1`

```
realfp-grid-tabjobs 1
draft 1
table <sha256>
qs <fnv>
sr 1
rows <i0> <i1>                         rows i0 ≤ i < i1 of axis 0
r <i> <job_0> <job_1> … <job_{n1−1}>   one line per row; job_j = format-4c hex for cell (i, j), or "-" if L[i][j] ≤ zlo
# sha256 <digest>
```

`checkTabRows Th tabL qs sr i0 i1 jobs = true` (by `native_decide`, one module per few rows) checks
the jobs with the format-4 checker on the cell boxes. A `r <i>` line must have exactly `n1`
entries, and `-` exactly where `L ≤ zlo`. The producer may write the jobs itself if it uses the
same boxes and `sr = 1`.

#### 2.9.6 Refinements (fine leaf) and `realfp-grid-refine 1`

A table may carry a refinement (`XTab.ref`, `XRef`; `RealFPGridX/Refine.lean`, `RefineIO.lean`):
each coarse cell is divided into `sub × sub` fine cells, and selected coarse cells store their
fine entries. The problem text then has `refine <body sha> <n0f> <n1f> <sub>` right after the
table's `table` line.

```
realfp-grid-refine 1
draft 1
base <sha256 of the base table>
sub <sub>
axis <n0f> <hlo bits> <hhi bits>         fine axis 0 (n0f = sub·n0)
axis <n1f> <hlo bits> <hhi bits>         fine axis 1
zlo <bits>                               must equal the table's
qs <fnv>
cells <N>                                number of records
C <i> <j> <sub² × 16 hex digits>         N records, strictly increasing (i, j), i, j < 65536
# sha256 <digest>
```

* A fine leaf is the tab scan on the fine grid (`tabLeafCoreF`): a refined coarse cell uses its
  record (binary search `XRef.find`), an unrefined one inherits `L(i div sub, j div sub)`; a
  whole-axis range is allowed. `checkGridXT_eq` is still `rfl`.
* **Soundness** (`RealFPGridXSound/Refine.lean`): `fineLeaf_sound`, `fineOK_sound`: an accepted
  fine scan, a certified table (`TabCert`) and a certified refinement (`RefCert`) give the tab
  leaf's statement `TabHolds`. `checkX_sound`, `proveX` and the campaign, stage and shard theorems
  take `hR : ∀ T ∈ Ts, RefCertO T` (`RefCertO T := ∀ Rf, T.ref = some Rf → RefCert T.qs T.hdr Rf`);
  `noRefs rfl` discharges it for tables without a refinement.
* **Refinement jobs** `realfp-grid-finejobs 1`: header lines `draft 1`, `refine <body sha>`,
  `qs <fnv>`, `sr 1`, `recs <K0> <K1>`, then one line `c <k> <j_0> … <j_{sub²−1}>` per record `k`
  (`K0 ≤ k < K1`): the format-4c jobs of the record's fine cells, `-` for a vacuous cell
  (`e ≤ zlo`). Record `k` (line `C i j e…`, `a`-major) has fine cells `(sub·i + a, sub·j + b)`,
  entry `e[a·sub + b]`, with job box `cellI(fine axis 0, sub·i+a) × cellI(fine axis 1, sub·j+b) × [zlo, e]`.
  Checked by `checkRefRecs`; see [grid-refinement.md](grid-refinement.md).

#### 2.9.7 Roots, passes and chunk files v5

* **Lean chain.** `campaignLeavesN passes roots` (`RealFPGridX/Roots.lean`) is the campaign chain
  of §3: pass 0 has one tree per root, in order; pass `p + 1` has one tree per open leaf of pass
  `p`, in preorder. Closed leaves are checked by `leafOKX D` (`checkGridXT`). Mode A: the roots
  are the open leaves of a checked "above" tree over box0, given as pass 0, so the roots are not trusted.
* **Root list file** `realfp-grid-roots 1`: `draft 1` or `draft 2` in line 2, then
  `problem fnv <16 hex>`, `d <d>`, `roots <N>`, `N` root lines, `# sha256 <digest>`. A `draft 1`
  root line is `<2d bits>` (as a chunk's `box` line); a `draft 2` line starts with the root's
  starting depth in decimal. `parseRoots` reads both.
* **Chunk file v5** (one per shard or sub-problem):

```
# realfp-grid chunk v5
# draft 2
# problem fnv <16 hex>
# campaign pass <p> index <k>
root <ref>                  informational: "-" (box0), "#<k>" (root k), or "@<p'>:<k'>/<q>" (open leaf q of chunk k' of pass p')
box <2d bits>               this chunk's root box; must equal the chain's box bit for bit
top <hex>                   per node: 1 = rule split; 01 v s [t i j] = cut (§2.9.1); 00 = a record
job <depth> <hex>           a closed subtree: a format-5 tree, act = none, rooted at that depth
open <depth>                an unclosed leaf; the next pass has one chunk for it
end <jobs> <opens>
# sha256 <digest>
```

  Records match the `00` nodes of `top` in preorder. The `top` tree is not trusted: Lean turns it
  into a `PTree` with explicit points. Depth matters only to the split rules, but the true depth
  from box0 is always written.
* **Sharded stages** ([grid-shards.md](grid-shards.md)): shard manifests (`MANIFESTS.txt`,
  `manifest.json` / `manifest.txt`), chain manifests with several passes, and override manifests
  are resolved by `resolveKeys`; `shard_sound` and `shard_then_sound` give `XHolds` on every root
  or list the open boxes left. **Stages** with different problems are composed by
  [stages.md](stages.md).
* **Embedding in Lean by `native_decide`** (`RealFPGridND.Check`, `RealFPGridNDSound.ND`):
  `ndRange`, `ndLeafRange`, `ndOpensOK`, `ndClosedOK`, `ndLinkOK` on the string literals of the
  root list and chunk data; generator `grid/gen_nd.py` ([generic-grid.md](generic-grid.md)).

#### 2.9.8 Extensions: conjunctive atoms, weighted leaf, explicit cuts, parameters

A separate opt-in checker (`RealFPGridX/W.lean`, C `rfg_check_w` in `c/grid_w.c`) adds, each
selected by a problem line: conjunctive atoms (`conj <r>`, 2 ≤ r ≤ 16 components, all of which a
leaf must establish), the weighted-combination leaf (`wleaf 1`), explicit cut points (`xcut 1`,
a 64-bit cut point written in the certificate) and parameters (`split ds`: variables `ds … d−1`
are never split). A problem with none of them is checked exactly as format 5. Details:
[wleaf.md](wleaf.md).

#### 2.9.9 Soundness and trust

`checkX_sound`: if `checkX P Ts tree box = true`, and `TabCert` and `RefCertO` hold for each table,
then every `x` in the box satisfies some plain atom, some tab atom (§2.9.3) or some family.
`checkGridXT = checkGridX` by `rfl` (`checkGridXT_eq`), also for the fine leaf. Campaign, stage
and shard theorems (`campaign_soundX[D]`, `proveCampaignX`, `proveTwoStagesX`, `shard_sound`)
build on it. Trust: the standard axioms plus one `native_decide` axiom per check, and that the C
checker computes the specification, as for format 4. A pure-Lean format-5 checker
(`checkGridXPureF`) is described in [PURE_LEAN.md](PURE_LEAN.md).


## 3. Campaign files

A campaign (`realfp-grid campaign`, [Campaign.md](Campaign.md)) proves a format-4 problem too large
for one certificate or one run. It is a directory of small sealed files that can be produced over
several runs and machines, resumed after a crash, and turned into a Lean proof by
`grid/campaign_lean.py`. The files are the tool's bookkeeping; the proof uses only the chunk
files and the problem.

```
CAMPAIGN/
  campaign.cfg                 sealed key/value file, header "# realfp-grid campaign v1"
  problem.problem              the version-4 problem (SHA-256 recorded in campaign.cfg)
  problem.problem.lean.txt     the goal's `as`, `bs`, `d` as Lean terms (from interval_grid (export := …))
  LOCK                         flock(2): one writer per campaign (holds "pid N on HOST")
  journal.jsonl                append-only log of finished chunks
  pass0/00000000.chunk         chunk files, one directory per pass; the name is the chunk index,
  pass0/00000000.chunk.sha256    zero-padded to 8 digits ("%08zu.chunk"), with a sidecar
  pass1/…
  bad/                         chunks that failed verification, moved aside
  manifest.tsv, MANIFEST.sha256   written when the campaign is complete (`realfp-grid campaign manifest`)
```

**`campaign.cfg`** lines `key value`: `problem_sha256`, `problem_fnv`, `depth0`, `resplit`, `caps`,
`max_passes`, `maxdepth`, `engine`, `mono`, `face_cap`, `par`, and `budget nodes` when set.

**Chunk file** (`write_chunk` in `grid/src/campaign.cpp`):

```
# realfp-grid chunk v4
# problem fnv <16 hex>
# campaign pass <p> index <i>
# engine …
root <path>                    a string of 0/1 (the splits from the whole box), or "-" for the empty path
box <2d hex words>             lo and hi of every variable, as 16-hex-digit patterns
top <hex>                      the top tree, preorder, 1 bit per node
job <depth> <hex>              a closed subtree
open <depth>                   a leaf that was not closed in this pass
end <number of jobs> <number of opens>
# sha256 <digest>
```

* **Path to box.** `root` is read left to right; digit `s` at depth `l` takes the lower (`0`) or
  upper (`1`) half of `splitVar d l env` at `midF` of the current box. The `box` line must equal
  the box computed from `root`, and the root box of chunk `k` of pass `p` must equal the `k`-th
  open leaf of pass `p − 1` (`campaign_lean.py`, `campaign_chain_check.py`).
* **`top`.** Bit `1`: a split, written only where the subtree contains an open leaf. Bit `0`: a
  record, matched in preorder with the `job`/`open` lines (a `job`/`open` line's depth is that of
  its node, which the reader checks). A chunk with no open leaf has `top 0` and one `job`.
* **`job d h`.** `h` is an ordinary **format-4 tree** (§2.6) rooted at depth `d` on the box of
  that node, with `act = none` (the leaf carries its atom). So a job is exactly what
  `checkGridV as ds d h box` consumes. Monotonicity faces inside a job never contain open leaves.
* **Open leaves.** The search emits symbol `2` for an open leaf internally; it is never written
  as a hex digit, only as an `open` record.
* **Passes.** Pass 0 has `2^depth0` chunks, whose roots are all paths of length `depth0` in
  binary counting order. Pass `p + 1` has, for each chunk of pass `p` in index order, for each
  of its `open` leaves in preorder (path `q`), the `2^resplit` chunks with roots `q·s`
  (`s` in binary counting order). The last pass has no open leaves.
* **`journal.jsonl`.** One JSON object per finished chunk:
  `{"pass":P,"index":I,"path":…,"sha256":…,"jobs":…,"open":…,"boxes":…,"nodes":…,"leaves":…,"secs":…,"host":…,"pid":…,"crc":"xxxxxxxx"}`.
  `crc` is the CRC-32 of the line up to (not including) `,"crc"`, in 8 hex digits; a line that
  does not parse or does not match is ignored (a torn append), so a crash loses at most the
  chunk in flight.
* **Manifest.** `manifest.tsv`, tab-separated `pass index path file sha256 jobs open`, and
  `MANIFEST.sha256` (`sha256sum` format) over `manifest.tsv`, `campaign.cfg`, `problem.problem`,
  `problem.problem.lean.txt` and every chunk.
* **What Lean checks** (`RealFPGrid/Campaign.lean`, `RealFPGrid/Pass.lean`,
  `RealFPGridNative/Campaign.lean`). `campaign_lean.py` rebuilds each chunk as a `CTree` /
  `PTree` with an **explicit split variable `i` and point `m` at every node** and leaves
  `CLeaf.job l0 hex` or `CLeaf.opn`, re-splitting every open leaf `resplit` levels so that the
  next pass has one tree per open leaf; the first "pass" is the `depth0`-level tree of `opn`
  leaves. Lean then checks, with `rfl` in the kernel, `chain : campaignLeaves passes env0 = some ls`
  (each pass's roots are the previous pass's open leaves, in order; `chainLeaves`; `PassCertified.sound`,
  `chain_sound`), `splitOK` at every split (the point is not NaN: **any non-NaN split point covers**
  its box, so the tool's choices are never trusted), and `leafOK` (= `checkGridV` on the closed
  leaf's box) for every `job`, by `native_decide`. The theorem is `campaign_sound` /
  `proveCampaign`, with the standard axioms plus `native_decide`'s; nothing the tool says is
  trusted. `CTree.cover` states that the leaves cover the box.
* **Limits.** Campaigns require `ds = d` (no `(param := …)`), a format-4 problem, and little-endian
  hosts. They do not use the GPU check.

## 4. Other certificate kinds

These are separate from the grid formats: each is an `Option`/`List`/`Array` literal embedded in the
proof term and checked by a Lean function.

* **Kernel interval certificates** (`interval`, `realfp`, `integral_bound` … tactics): `Cert` and
  `checkK` (`Interval64/Kernel/Reflect.lean`) for a bisection tree of one inequality, `ECert`/`MCert`
  (`RealFPMathlib/Opt.lean`) for optimization with sub-boxes and derivative signs, `DCert`
  (`Interval64/Kernel/Deriv.lean`) for derivative side conditions. Checked by `decide +kernel`; no
  files. This is the format `interval_grid` formats 1–3 generalize with bit strings.
* **SOS** (`sos`, [SOS.md](SOS.md)): text `realfp-sos-cert 1` with the lines `qc`, `qsq`, `eps`,
  `block` and `sq <coef>@<exponents>`; it asserts the exact polynomial identity
  `q · p = eps + Σ g_K · σ_K` with each `σ_K` a sum of squares. Checked by `RealFP.SOS.Cert.check`
  (`RealFPSOSNative.lean`, kernel or native), used through `Cert.nonneg` / `Cert.pos`
  (`RealFPMathlib/SOS/Basic.lean`). The Gram variant `realfp-sos-gram 1` adds blocks `gram K`
  with basis lines `b <poly>` and entries `q i j v` (`σ_K = bᵀ Q b`); checked by
  `RealFP.SOS.GCert.checkText` (`RealFPSOSGram.lean`: exact identity, `Q ≻ 0` by interval
  Cholesky, `native_decide`), used through `GCert.nonneg_text` / `GCert.pos_text`
  (`RealFPMathlib/SOS/Gram.lean`).
* **SDP** (`realfp_sdp`, [SDP.md](SDP.md#certificates)): text `realfp-sdpf-cert 1` (`lambda HEX`,
  `y HEX…`, optional `mu RAT…`) or `realfp-sdp-cert 1` (the same with rationals). Checked by
  `RealFP.SDP.checkF` (`RealFPSDPFloat.lean`, `native_decide`) or `checkQ`
  (`RealFPMathlib/SDP/Basic.lean`, `decide +kernel`).
* **ODE** ([ODE.md](ODE.md) §2): `List LStepV` (Lohner steps; `lohCheckP`, `lohCheckPD`,
  `Interval64/Kernel/ODEPoly.lean`, `ODELohner.lean`), `List TStepV` (Taylor-model steps;
  `tmCheckP`, `ODETM.lean`), `SplitCert C` (`Interval128/ODESplit.lean`) and `TmTree`
  (`Interval128/ODETMCut.lean`) for restarted or split enclosures. The elaborators `loh_certP%`
  and `loh_splitP%` compute the literal; soundness is in `RealFPMathlib/ODE*.lean`.
* **Matrices** ([LINALG.md](LINALG.md)): `LinCert` (`R`, `Xt`, `D`; `linCheck` in
  `Interval64/LinSolve.lean`), `DetCert` (`LinDet.lean`), `EigCert` (`LinEig.lean`), `NsCert`
  (`LinEigNs.lean`), their 128-bit variants (`*128.lean`), and the exact-rational congruence
  certificate of `pos_def` (`PosDefQ.lean`, `MatrixPD.lean`; the kernel variant is `approxXK` / `pdCheckK`
  in `Interval64/Kernel/Matrix.lean`, with the elaborator `pd_cert%` in `MatrixCert.lean`).
* **Quadrature**: `Interval64.KF.KQ.quadK e K a b cs` (`Interval64/Kernel/Quad.lean`): cells
  `(lo, m, hi)` as binary64 patterns and an even Taylor order `K`; soundness
  `RealFP.KQ.integral_mem_quadK` (`RealFPMathlib/KQuad.lean`). The adaptive variant is
  `Interval64.Quad` with `RealFPMathlib/Quad.lean`; tactic `integral_bound`.

## 5. Versioning and compatibility

* **How a certificate is identified.** It is not self-describing. The hex bits mean nothing
  without the problem and the format; the format is the one the tactic option selects (§1.1) and
  the version line of the problem file. The `# realfp-grid certificate vN` line is a comment (the
  tool's `verify` reads it, the tactic does not). A certificate used with the wrong format
  decodes to a different tree and the check returns `false`. The package version is not recorded
  in a certificate.
* **What invalidates a certificate.**
  * *Any change to the problem text* (expression, hence tape and derivative registers, box, goal
    bits, `ord`, atom order, `d`, `split`): the key changes, the old file is a cache miss (or
    "made for another problem" for an explicit `(cert := …)`), and a new search runs. For
    format 4 a change of `(mono := …)` is a different key too.
  * *A change in what the checker accepts.* The checkers compute with the same binary64
    interval kernels as the rest of the library; a change in the accuracy of a kernel operation
    (for example `exp`, `pow`) can make an old certificate fail its check, never make a wrong
    one pass. The key does not capture this; the symptom is a failed `native_decide` with a
    certificate from an earlier version, and the fix is `rm` the cache file and re-search.
  * *A change in the split rule, the leaf encodings, `wOf`, `midF`, the preorder or the version
    numbers* would silently reinterpret every committed certificate. These are fixed.
    (Format 4c, §2.6a, does not change the format-4 rule: it is selected by its own problem line
    `splitrule widest`, so its certificates have a different key.)
* **Rule.** Changing a certificate format (bit layout, split rule, problem-file grammar, header or
  trailer grammar, key computation) needs the maintainer's explicit approval, as does a version
  bump. New formats should get a new problem-file version number rather than reuse an old one.
* **Trailer and sidecar** are additive: files without them load; files with them are verified.

## 6. Known issues and limits

1. **The split rule is fixed.** The certificate stores no split variable and no split point, so
   a search cannot choose to split the variable that matters. A variable that is thin but not
   degenerate (a width of `1e-13`, say) is still split in its turn; formats 1–3 also split
   variables with `lo = hi` in their turn (only format 4 skips them). The usual workaround for a
   variable the search should not split is a parameter (§2.6), which costs the monotonicity
   nodes for that variable. Where an inequality is tight only because of a thin
   variable, expect a deep tree.
2. **Sharp inequalities.** A bound that is exact on the box (equality at a point in the box)
   cannot be proved by any grid certificate: every leaf containing the point has an enclosure
   wider than the goal. Use a margin, or a strict inequality that holds, or split the box so the
   equality point is on a face and use monotonicity ([Flyspeck.md](Flyspeck.md)).
3. **Size.** Hex text costs four times the bits, and the certificate is a string literal in the
   proof term and so in the compiled module. The largest Flyspeck certificate in the user's run
   report is 1.4 Gbit (347 MB of hex) (`Flyspeck.md` quotes a 358,107,532-bit certificate in
   its examples). The campaign format (§3) exists to avoid building such a string: it
   splits the work into chunk files and many small `native_decide` checks.
4. **The GPU check adds an axiom.** `gpu_check_trusted`; format 4 only; falls back to CPU when
   no GPU or leaf kinds outside the kernel's set (natural and centred leaves of atoms built from
   `+ - * / neg pow sqrt abs inv atan acos`) occur. `(check := auto)` uses it only for large
   certificates. `scripts/grid_recheck_cpu.sh` rechecks without it.
5. **Parameters (`(param := x)`):** format 4 only; centred and second-order leaves centre them
   too (§2.6), which can make those leaves weaker than for a split variable;
   campaigns do not accept them.
6. **Hard limits.** `d ≤ 32` (GPU check: 16), at most 256 atoms (GPU check: 64), a tape of at most 65536 instructions, `l0 < 2^20`,
   default depth `min(1000, 30·ds)`. Expressions containing `ext` functions have no tape (no
   `interval_grid`); `atan2`, `matan` and `ext` have no centred, second-order or monotonicity
   steps (their side condition is `never`).
7. **Hosts.** The checker C code and the tool assume a little-endian host and IEEE binary64 with
   round-to-nearest and no fused multiply-add (`-ffp-contract=off`). The tool's CPU, GPU and
   `verify --replay` paths are required to produce the checker's value bit for bit
   ([GPU.md](GPU.md)).
8. **Weak identifiers.** The cache key is a non-cryptographic 64-bit hash of the problem; a
   collision would only cause a re-check (a certificate for another problem fails). A truncated
   certificate is not an error by itself: missing bits read as leaves, each of which is
   then checked; the `sha256` trailer is what detects truncation.
9. **Old files.** The committed certificates in `RealFPGridExamples/certs` predate the trailer
   (all but `matan_*.cert` have none), and none of the committed `matan_*.cert` has a sidecar.
10. **No split container for format 4**: very large format-4 runs use a campaign.

**Options that have been discussed, not decided** (each would change a format, §5): an *explicit
or adaptive split* (per-node variable and, optionally, point, as campaign trees and `mono`
nodes already do), which would let a certificate avoid thin variables at the price of about
`⌈log₂ d⌉` bits per split; a *binary or compressed encoding* of the bit string (the hex line
wastes half a byte per four bits, and the bits compress well); parameters in campaigns.

## 7. Where the definitions live

Paths are relative to the Lean source root `RealFPMathlib/` (so `RealFPMathlib/Opt.lean` is
`RealFPMathlib/RealFPMathlib/Opt.lean` from the repository root), except `Interval64/…` and
`Interval128/…` (top level of the repository) and the paths starting with `grid/`, `docs/`
or `scripts/`.

| what | where |
|---|---|
| bit reader, `midF`, format-1 spec | `RealFPGridNative/Basic.lean` (`bitAtC`, `midF`, `decG`, `checkC`) |
| problem text, tape, format 1 and C hooks, split containers `Top`/`TopC` | `RealFPGridNative/Tape.lean` (`problemText`, `compile`, `checkGridImpl`, `grid_hex%`) |
| format 2: `cenOf`, `decT`, `domConds` | `RealFPGridNative/TM.lean` |
| format 3: `q2F`, `centreBits`, `decQ` | `RealFPGridNative/TM2.lean` |
| format 4: `splitVar`, `wOf`, `decV`, `checkV`, atoms | `RealFPGridNative/Disj.lean` |
| GPU check and its axiom | `RealFPGridNative/Gpu.lean`, `RealFPGrid/Trust.lean` |
| campaign spec | `RealFPGridNative/Campaign.lean`, `RealFPGrid/Campaign.lean`, `RealFPGrid/Pass.lean` |
| sealing (`writeSealed`, `sealStatus`) | `RealFPGridNative/Persist.lean`; C++ `grid/src/persist.cpp` |
| soundness theorems | `RealFPGrid/{Sound,TMSound,TM2Sound,DisjSound}.lean` |
| tactic, options, cache, key | `RealFPGrid/Tactic.lean`, `RealFPGrid/Options.lean` |
| C checkers | `c/grid_tape.c` (`rfg_check`, `rfg_check_tm`, `rfg_check_q2`, `rfg_check_v`) |
| tool: problem reader, encoder, search | `grid/src/{problem,main,disj,cpu,campaign,verify}.cpp`, `grid/src/{grid.hpp,ops.hpp}` |
| split-cert and campaign to Lean | `grid/gen_lean.py`, `grid/campaign_lean.py`, `grid/campaign_chain_check.py` |
| checker tests against the specs | `RealFPGridExamples/{CheckerTests,TMCheckerTests,Q2CheckerTests,VCheckerTests,GpuCheckerTests}.lean` |
