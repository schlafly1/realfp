# Long searches: crash-safe files, resume, campaigns

realfp's many-box proofs (`interval_grid`, the `realfp-grid` tool, [docs/GPU.md](GPU.md)) can
run for hours or days. This page describes the parts of the tool that make long runs safe to
kill, resume, move between machines, and audit. It is general-purpose: any `grid` (Core Grid) goal can be
run as a campaign. (Acknowledgement: several ideas were first tried in the certified four-squares
search in `schlafly1/sphere-packing`.)

Nothing on this page is part of the trust base. The files are checked by Lean
(`native_decide` on the C checker) whatever their history; the hashes, locks and journals only
make sure that a crash, a full disk or two writers cannot leave a corrupt file that wastes a
long Lean build, and that an audit can see exactly which files were used.

> **Single monolithic certificate?** If you already have one large `grid` certificate file (rather than a multi-pass campaign) and want to slice verification across machines, see `realfp-grid verify --depth K --begin B --end E` and `grid/shard_lean.py` in [grid-shards.md](grid-shards.md).

## Crash-safe certificate files

Every certificate the tool or the `interval_grid` tactic writes is **sealed**:

* it is written atomically: `FILE.tmp.<pid>`, `fsync`, `rename` over `FILE`, `fsync` of the
  directory. A reader (or a parallel `lake build`) sees the old file or the complete new one;
* its last line is a trailer `# sha256 <64 hex digits>`, the SHA-256 of every byte before that
  line;
* a sidecar `FILE.sha256` holds the digest of the whole file in `sha256sum` format, so
  `sha256sum -c FILE.sha256` (in the file's directory) checks it with standard tools.

The trailer is a comment line. Every reader takes the first line that does not start with `#`
(Lean's `grid_hex%` and `readCert`, `grid/gen_lean.py`), so **old certificates without a
trailer still load**, and the certificate formats, the checkers and the proofs are unchanged.
When a trailer is present, the Lean readers check it: a sealed file whose digest does not match
is reported as corrupt (an explicit `(cert := "file")` is an error; a fast-mode cache entry is
searched again). A split certificate or a campaign chunk file given where a single certificate
is expected is rejected with a clear message.

Problem files written by the tactic (`(export := …)`, the fast-mode cache, the files passed to
the tool) are written atomically too.

## `realfp-grid verify`

```
realfp-grid verify FILE... [--problem PROBLEM] [--replay] [--sealed] [-q]
```

A file-based check that needs no Lean, in constant memory (files are streamed; the tree walk
keeps one box per level):

1. **Integrity**: the trailer and the sidecar. Unsealed (old) files are reported as such, and
   rejected with `--sealed`.
2. With `--problem`: the `# problem fnv` header must match the problem file (or the tactic's
   cache key for `grid` goals), and the tree is decoded exactly as the Lean checker decodes it
   (split variable, binary64 midpoints, leaf kinds, atom indices, monotonicity faces). It reports
   the number of splits, leaves (natural, centred, second order), monotonicity nodes, jobs, open
   leaves and the maximum depth. A tree that runs past the end of its hex digits is rejected:
   the checker would read the missing bits as zeros (leaves), so this is how a truncated
   unsealed file is detected.
3. With `--replay`: every leaf test and monotonicity test is re-run with the tool's CPU
   arithmetic, the same tests as the checker (elementary functions use libm widened by 4 ulp, so
   the replay can only be stricter than the checker).

Exit codes: 0 valid and complete, 1 valid with open leaves (campaign chunks), 3 rejected, 2
usage or I/O errors. It handles single `grid` certificates (all `grid` leaf kinds), split
certificates (the single-inequality `grid` leaf kinds) and `grid` campaign chunk files.

## Batch runs: resume and journal

```
realfp-grid batch LIST [--resume] [--journal FILE] [prove options]
```

* `--resume` skips a line whose certificate already exists, is sealed, has a matching sidecar and
  matches its problem's fingerprint. A killed batch loses at most the problem in progress; a
  corrupt or foreign file is proved again.
* `--journal FILE` appends one JSON line per proved problem (line number, time, SHA-256, problem
  and certificate paths). Each line ends with `"crc":"<CRC-32>"` over the rest of the line, so a
  line torn by a crash is detected and ignored.
* `realfp-grid manifest -o MANIFEST FILE...` writes a `sha256sum`-format manifest of a set of
  files (`sha256sum -c MANIFEST`).

The test script `grid/tests/persist_test.sh` checks all of this (sealing, sidecars, tampering,
truncation of sealed and old files, old certificates, the replay, wrong problems, split
certificates, batch resume and journal, manifests).

## Campaigns: multi-pass searches

A **campaign** proves one `grid` goal (a disjunction of inequalities, `interval_grid` with
`(mono := true)`, a disjunction, or fast mode) in passes over many small files, so that a search
too big for one process can be stopped, resumed, sharded over machines and audited chunk by
chunk: pass-0 chunks, then the boxes left open split again with a bigger budget.

```
realfp-grid campaign init DIR PROBLEM [--depth0 K] [--resplit M] [--caps C0,C1,...]
                  [--max-passes P] [--depth D] [--engine cpu|cpu-bfs|gpu] [--no-mono]
                  [--face-cap N] [--par K] [--budget boxes|nodes]
realfp-grid campaign run DIR [--jobs J] [--threads T] [--shard I/N] [--passes N] [-v]
realfp-grid campaign status DIR
realfp-grid campaign check DIR [--replay] [--jobs J]
realfp-grid campaign manifest DIR
```

* A **chunk** is named by a **path**: a string of `0`/`1` choices (lower/upper child) from the
  problem box under the checker's own split rule (`splitVar`: the first variable with `lo < hi`
  cyclically from `depth mod d`; split point `midF lo hi = lo·0.5 + hi·0.5` in binary64). Its depth
  is the length of the path. Pass 0 is all `2^K` paths of length `K` (`--depth0`), in binary
  counting order.
* A chunk's file is a `grid` search from its root box with at most `caps[p]` boxes (`--caps`,
  per pass; the last value repeats). When the budget is used up, the boxes left are **open**
  leaves: an explicit tag in the chunk file, never a `grid` leaf, so the single-pass checker
  and `grid_hex%` reject a chunk file. The search splits the chunk into `2^par` subtrees with
  `caps[p] / 2^par` boxes each and no work sharing, so a chunk's file depends only on its root
  and the parameters (not on thread timing): a re-run gives the same tree.
* **Pass `p + 1`** consists of, for each chunk of pass `p` in order and each of its open leaves
  (path `q`, in preorder), the `2^M` paths `q·s` (`--resplit M`). The campaign is complete when a
  pass has no open leaves (at most `--max-passes`).
* **Budget unit** (`--budget`, recorded in `campaign.cfg` as `budget nodes`; absent means
  `boxes`): by default a cap counts every box the search evaluates, including the boxes of the
  monotonicity face searches (up to `--face-cap` each, also for face searches that fail and are
  thrown away). On problems with many atoms these can use up most of the cap, leaving few tree
  nodes. With `--budget nodes` the cap counts only the depth-first tree's nodes; each face search
  is still limited by `--face-cap`. The certificate format does not change, only the search.
* **Reproducible bytes.** Chunk files (and `prove` certificates) record no wall time, so a re-run
  writes byte-identical files with the same SHA-256 (across machines too: the trees depend only
  on the binary64 arithmetic). Times are kept in `journal.jsonl` (`secs`) and on stdout. Chunk
  files written before this change have `, <t> s` at the end of their `# engine` comment; comments
  are not part of what is checked, so they still validate (tested in `campaign_test.sh`), but
  their digests differ from a re-run's.
* Chunks are independent and named by `(pass, index)` with their path inside, so they can be
  run anywhere: `run --shard I/N` runs the chunks with `index mod N = I` of the current pass and
  stops when the pass is incomplete (copy the other shards' `passP/` files in, or run the other
  shards, then `run` again). `--engine gpu` / `cpu-bfs` run each chunk with the breadth-first
  engine, all or nothing (a chunk that does not finish within its cap is one open leaf).

Directory layout:

| file | |
|---|---|
| `campaign.cfg` | parameters, sealed; the problem's SHA-256 and fingerprint |
| `problem.problem` | the problem (and `problem.problem.lean.txt`, its Lean source, if the export wrote one) |
| `LOCK` | `flock` of the single writer (`run`, `init`, `manifest`); released when the process dies |
| `journal.jsonl` | one CRC'd JSON line per finished chunk (pass, index, path, SHA-256, counts, time, host): informational |
| `pass<p>/<index>.chunk` (index zero-padded to 8 digits) | the chunk files, sealed, with `.sha256` sidecars |
| `bad/` | chunk files that failed validation, **moved** there (never deleted) and run again |
| `manifest.tsv`, `MANIFEST.sha256` | written by `campaign manifest` when complete |

**Resume.** `run` never trusts the journal: on start, and after each pass, it validates every
chunk file of the pass (seal, sidecar, fingerprint, root path and box, structure, `end` counts)
and runs only the missing or invalid ones. A `kill -9` at any point (also between a chunk file
and its sidecar) loses at most the chunks in progress. The totals that `status` and `check`
print are recomputed from the files by decoding, never read from the journal.

The `grid` trees inside a chunk are specified in [CertificateFormats.md](CertificateFormats.md#2-grid-formats-1–4),
the whole campaign layout in [its §3](CertificateFormats.md#3-campaign-files).

**Chunk file** (`grid` container, sealed):

```
# realfp-grid chunk v4
# problem fnv <16 hex>
# campaign pass <p> index <i>
root <path or ->
box <2d words: lo hi bit patterns of the root box>
top <hex: a preorder tree of splits over the closed subtrees and open leaves>
job <depth> <format-4 hex>        one per closed subtree, in preorder
open <depth>                      one per open leaf, in preorder
end <jobs> <open>
# sha256 <digest>
```

`realfp-grid verify CHUNK --problem P [--replay]` checks one chunk (exit code 1: valid with open
leaves).

### Lean: from a campaign to a theorem

```
interval_grid (export := "goal.problem")    -- writes goal.problem and goal.problem.lean.txt
realfp-grid campaign init C goal.problem ...  &&  realfp-grid campaign run C
realfp-grid campaign check C --replay  &&  realfp-grid campaign manifest C
python3 grid/campaign_lean.py C OUTDIR MODULE [--group-jobs N] [--check c|iv|lean]
lake build MODULE.Main
```

`--check c|iv|lean` names the checker by trust tier ([PURE_LEAN.md](PURE_LEAN.md)): `c` is the
default C grid checker, `iv` is the pure-Lean checker (the same as `--pure`), and `lean` is the
pure-Lean checker plus a generated `Guard.lean`, imported by `Problem.lean`, that fails the build
unless the interval backend is pure Lean (`IV64_BACKEND=pure`). `--pure` stays as an alias of
`--check iv`.

Pass `--check iv` (legacy alias `--pure`) to check each shard group with the pure-Lean `grid` checker
(`RealFP.Grid.VPure.leafOKRP` / `proveCampaignRP`, no C grid checker `rfg_check_v` in the trust
base; `Problem.lean` builds and validates the atom tapes once via `validV`). Campaigns also
support problems with parameters (`(param := …)`, a `split <ds>` line in the problem file).
Once `MODULE.Main` is built, close the original Lean goal directly with
`interval_grid (use := MODULE.holds)` (matching `as` and `bs` by `rfl` / `decide +kernel`).

`grid/campaign_lean.py` reads the manifest (checking every file's SHA-256) and writes, in the
style of `grid/gen_lean.py`: `Problem.lean` (`as`, `bs`, `d`, the box bits), one group file per
run of chunks of a pass (`trees`, their closed leaves `ls` with boxes, and
`ok : ls.all (leafOK as d) = true` by `native_decide`, the C checker), and `Main.lean`:
`passes` (the depth-`K` pre-split tree, then every pass's chunk trees, each open leaf re-split
`M` levels as the next pass expects), `chain : campaignLeaves passes env0 = some ls` by `rfl`,
and `theorem holds (xs) (hxs : InBoxes xs bs) : AnyHolds as xs`.

The Lean side (`RealFPGridNative/Campaign.lean`, `RealFPGrid/Pass.lean`,
`RealFPGrid/Campaign.lean`; standard axioms only, plus `native_decide` for the leaf checks):

* `CTree ι μ L` (split trees with explicit split variables and points), `chainLeaves` (the closed
  leaves of a chain of passes, `none` unless pass `p + 1` has exactly one tree per open leaf of
  pass `p` and the last pass none) and, generically over a *split system* `SplitSys`,
  `CTree.cover`, `chain_sound` and the nested `PassCertified.sound`. The instance `realSys n`
  (real boxes in `Fin n → ℝ`) gives four squares' `CTree.cover`, `CTree.excluded` and
  `PassCertified.excluded` for any dimension `n` and leaf type.
* `kiSys`: realfp's boxes of bit patterns as a split system (a split point that is not NaN and
  below `2^64` covers the box: `RealFP.split_mem`); `campaign_sound` / `proveCampaign`: a well
  formed chain plus `leafOK` (`grid` `checkGridV` on each closed leaf's box, soundness
  `checkV_sound`) proves `AnyHolds as xs` on the whole box.
* Nothing about the tool is trusted: the split variables and points in the trees need not be the
  checker's `splitVar` / `midF` (any non-NaN split covers), the boxes are recomputed by the kernel
  from the splits, and every sub-certificate is checked on the box the kernel computed.

`RealFPGridExamples/CampaignDemo.lean` is a small example end to end (3 passes, 16 chunks, 14
sub-certificates in 4 group files, `RealFPGridExamples/Campaign/`).

**Widest-split-rule (`grid`) campaigns** (`docs/CertificateFormats.md` §2.6a). A problem
with the line `splitrule widest` (`interval_grid (split := widest) (export := …)`) gives a
campaign whose chunk paths, chunk trees and job sub-certificates all use the widest split rule
(`rfg_split_var`; `path_box`, the search and `verify` agree). `campaign_lean.py` then reads the
trees with the same rule and writes `ls.all (leafOKR as d 1)` and `proveCampaignR as bs d 1`
(`RealFPGrid/Campaign.lean`: `leafOKR_sound`, `campaign_soundR`; the chunk trees carry explicit
splits, so only the job checks depend on the rule). `campaign_chain_check.py` follows the rule
too. Without the line every file is as before. Example: `rosen_widest` in
`RealFPGridExamples/CampaignDemo.lean` (`RealFPGridExamples/CampaignW/`, 2 passes).

Cost: the kernel's `rfl` for `chain` replays every split of every chunk tree; on the box this
took about 23 s for 3920 chunks (4237 sub-certificates, `lse6` with tiny caps). Group files
check in parallel.

## What a campaign proves, and what is trusted

This section follows the arithmetic and certificate notes of the four-squares project
(`docs/squares/N4_CERT_ARITHMETIC.md`, Definition A.1 and the conditional theorem A.4), adapted to
realfp. The difference is that in realfp both conditions are **proved in Lean**, not assumed.

**Arithmetic (cf. Definition A.1).** The checker's interval operations (`+ − × /`, `√`, powers,
`abs`, the elementary functions of `RealFPMathlib`, with binary64 ends) are *sound*: each
contains the exact real value at every point of its arguments where the function is defined
(`RealFP.encK_mem`, `q2F_sound`, `eval_sound`). A binary64 word, in particular every box end and
every split point in a certificate, is read as the exact dyadic rational it denotes (`toI`); the
split point `m` of a split is only required not to be NaN and to be a 64-bit pattern
(`splitOK`), so the binary64 midpoint `midF` of the search is a *proposal*, never an enclosure.
In four squares Definition A.1 is a hypothesis (H1) about `n4_iv.py` and `mpmath`; here it is
the theorem `checkV_sound`, with Mathlib's reals and the kernel's model of the C checker
(`native_decide`).

**Certificate (cf. H2).** A campaign certificate is the list of passes (chunk trees with
explicit splits, closed job leaves and open leaves). It is accepted when
`campaignLeaves passes env0 = some ls` (checked by the kernel: pass 0 is the pre-split of the
problem box, each later pass has one tree per open leaf of the previous pass, in order, and the
last pass has none) and every closed leaf passes `leafOK` (the `grid` checker on the box the
kernel computed). Coverage of the box by the leaves is `chain_sound` (from `CTree.cover`).

**Theorem.** `proveCampaign`: if the certificate is accepted, then for every `xs` in the
rational boxes `bs`, some atom of `as` holds at `xs`. Axioms: Lean's standard three and the
`native_decide` of the leaf checks (as for every `interval_grid` proof).

**Trusted outside Lean: nothing for the theorem.** The tool, the journal, the manifest, the
chain checks below and the generator only decide which files Lean is asked to check; a wrong
file makes the Lean build fail, it cannot make a false theorem. What remains outside, as in
four squares, is the link from the atoms to the statement one cares about (for four squares:
gauge, closest-pair labeling, Tammes `N = 4`, and that the atoms imply "not a packing"), unless
that link is also proved in Lean.

## Chain checks outside Lean

Two independent checks of a finished campaign, useful before a long Lean build:

* `realfp-grid campaign check DIR [--replay]` (C++): the configuration and problem hashes, every
  chunk file (seal, sidecar, fingerprint, root path and box, structure, `end` counts, and with
  `--replay` every leaf and monotonicity test), the chain **by paths** (pass 0 = all `2^K`
  paths; pass `p + 1` = the re-split of pass `p`'s open paths; the last pass has none), and the
  totals recomputed by decoding. Streaming, one chunk at a time per thread.
* `grid/campaign_chain_check.py DIR` (Python, sharing no code with the tool or the
  generator): the chain **by box geometry**. It walks
  each chunk's top tree from its recorded root box with the checker's split rule, and checks
  that the pass-0 roots tile the problem box exactly (merging face-adjacent boxes), that every
  open box of pass `p` is exactly tiled by pass-`p + 1` roots and every root lies in exactly one
  open box, that the last pass has no open leaves, every trailer and sidecar, every
  fingerprint, and (informational) that the journal agrees with the files. Output: JSON with
  `ok`, `problems`, `info`; exit code 0 iff no problems.

Tests: `grid/tests/campaign_test.sh` (tool, chain checks, generator) and
`grid/tests/campaign_unit.py` (seed unit tests: the midpoint rule, chunk round trip: embedded SHA-256, sidecar, root bits = box of the path, end
counts, replay of every chunk).

## Pilot: four squares without witnesses

[`lean-realfp/foursq/`](https://github.com/schlafly1/sphere-packing/tree/main/lean-realfp/foursq) of schlafly1/sphere-packing (formerly in this repository under `grid/pilot/`) redoes four squares (`R_opt(4) < RT`)
as a campaign with 59 witness-free `grid` atoms: pair distances, centre midpoints, and vertices
inside squares. Passes 0–1 took 45.7M nodes and about 41 minutes on gx10 (20 cores), leaving 17,490
open boxes. Four squares closed with 78.7M nodes in total, but it splits adaptively and uses
per-box overlap witnesses and pair refinement. The atoms cover the domain with a positive margin,
so subdivision alone can close the open boxes. At these caps, though, the open count still grows
each pass: the cyclic split rule spends most splits on the rotation angles too slowly. The README
has the numbers and the reasons.

With the **widest split rule** (a `grid` problem with the line `splitrule widest`, see
"Widest-split-rule (`grid`) campaigns" above) the same campaign closes in one pass: 4,096 chunks, 0
open leaves, 46.8M tree nodes and 23.2M leaves in 1 h 49 min on 32 threads (the cyclic rule, same
settings: 740 open leaves after 362M nodes and 5 h 22 min on gx10). `campaign check --replay` and the
chain check pass, and the generated Lean theorem builds in 1 min 46 s (standard axioms and
`native_decide` only). `run_widest.sh` and `campaign_to_lean.sh` in the pilot directory reproduce
the run; the generated Lean files (59 MB) are not committed. The Lean statement is that the 59
atoms cover the gauge box; linking them to the sphere-packing development is open.
