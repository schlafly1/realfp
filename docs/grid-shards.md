# Sharded campaign stages

Generic: any `xgrid` (Extended Grid) problem `P`, tables `Ts`. (For sharding a single `grid`
(Core Grid) `interval_grid` goal across parallel Lean modules—with the `c` checker or the
pure-Lean checker (`--check iv` or `--check lean`)—see [Campaign.md](Campaign.md),
`grid/campaign_lean.py --check c|iv|lean`, and `interval_grid (use := MODULE.holds)`.) Builds on `chainOpen` / `campaignOpenD` / `Stage`
([stages.md](stages.md)). No existing certificate format changes; the manifest formats below
are new (they are what a bulk producer writes).

## Monolithic `grid` certificate sharding (`--begin`/`--end` and `grid/shard_lean.py`)

When you already have a **single monolithic `grid` certificate** (version 4 / 4c, or formats 1–3
for the CLI) and want to distribute verification across multiple cores or machines without
changing the binary certificate format, slice it at a **frontier depth `K`**:

* Walk the preorder tree down to depth `K`. Every node at depth `K`—and every non-split node
  (leaf or monotonicity node) at depth `< K`—is one frontier subtree unit, giving `M` subtrees
  indexed `0 .. M-1` that partition the domain box exactly once.

### 1. Standalone C/CPU verification across machines (`realfp-grid verify`)

Count subtrees (and inspect per-subtree bit sizes for load balancing):

```sh
# Print M and each subtree's depth, bit size, and bit offset:
realfp-grid verify CERT --problem P.problem --depth 6 --count-subtrees

# Print only M (for shell scripts):
M=$(realfp-grid verify CERT --problem P.problem --depth 6 --count-subtrees -q)
```

Verify disjoint half-open slices `[B, E)` on separate machines using the same binary and certificate
file:

```sh
# Machine 0: subtrees [0, 32)
realfp-grid verify CERT --problem P.problem --depth 6 --begin 0 --end 32 --replay --sealed

# Machine 1: subtrees [32, M)
realfp-grid verify CERT --problem P.problem --depth 6 --begin 32 --end "$M" --replay --sealed
```

Each machine validates the file's SHA-256 seal (with `--sealed`), walks the top tree to compute
the exact box bounds for every frontier root, structurally skips subtrees outside `[B, E)`, and
replays every leaf and monotonicity test inside `[B, E)`. Invalid ranges (`B < 0`, `B >= E`,
`E > M`, `K < 0`, missing `--depth`, or non-single certificates) exit nonzero.

### 2. Sharded Lean verification and combining (`grid/shard_lean.py`)

For a version-4 / 4c (`grid`) problem exported with `interval_grid (export := "P.problem")`
(which writes `P.problem` and `P.problem.lean.txt`) and its monolithic certificate `CERT`,
`grid/shard_lean.py` generates independent Lean shard modules and a kernel-checked combiner:

```sh
# Size-balanced into 4 shards at frontier depth 6 (trust tier c, iv, or lean):
python3 grid/shard_lean.py P.problem CERT RealFPMathlib/MyPkg/Shards MyPkg.Shards \
  --depth 6 --shards 4 --check iv

# Or explicit contiguous ranges covering [0, M):
python3 grid/shard_lean.py P.problem CERT RealFPMathlib/MyPkg/Shards MyPkg.Shards \
  --depth 6 --ranges 0:16,16:32,32:48,48:64 --check c
```

Generated files:

* `Problem.lean` — `as`, `bs`, `d`, `env0`, `env0_eq` (plus `A`, `ws`, `valid` for `--check iv|lean`).
* `Guard.lean` — generated only for `--check lean` (imported by `Problem.lean`); fails the build
  unless built with `IV64_BACKEND=pure` (`Interval64.Directed.backendId () == 2`).
* `S000.lean`, `S001.lean`, … — independent modules (each imports only `MyPkg.Shards.Problem`)
  checking its slice `[begin, end)` via `native_decide` (`leafOK`/`leafOKR` for `c`,
  `VPure.leafOKRP` for `iv`/`lean`).
* `Main.lean` — imports all `S###`, proves `campaignLeaves [[topTree]] env0 = some ls` by `rfl`,
  combines the shard proofs via `all_append_of`, and exports `holds` (via `proveCampaign` /
  `proveCampaignR` / `VPure.proveCampaignRP`) directly usable with
  `interval_grid (use := MyPkg.Shards.holds)`.

To distribute the Lean build across machines (same architecture, Lean toolchain, `IV64_BACKEND`,
and generated sources): build `MyPkg.Shards.Problem` once, run `lake build MyPkg.Shards.S000` (etc.)
on separate machines, rsync each shard's `.olean`, `.ilean`, `.c`, `.hash`, and `.trace` files
into the combining box's `.lake/build/`, and run `lake build MyPkg.Shards.Main`.

## Sharded `xgrid` campaign stages — Inputs

* **Root list.** Mode A: the open leaves (preorder, with depths) of a pass-0 chunk on box0; a
  `realfp-grid-roots 1` / `draft 2` file is cross-checked bit for bit. Or a root list file alone
  (later stages), optionally restricted to root positions (`rootKeys`).
* **Shard manifests.** `MANIFESTS.txt`: lines `<shard manifest.json> <sha256>`. Each `manifest.json` has
  `problem_fnv`, `rows_sha256`, `roots [a, b]`, `manifest_txt_sha256`; the `manifest.txt` beside it has
  one line per root `<k> <file> <sha256> <status> <nodes> <bits>` for exactly the keys `a … b-1`.
* **Chain manifests** (any number of passes): lines `<pass> <index> <ref> <file> <sha256> <status>
  <nodes> <bits>`; `ref` = `#k` (pass 1, root `k`) or `@p:i/q` (open leaf `q`, preorder, of pass-`p`
  chunk `i`).
* **Override manifests** (e.g. `caproots/manifest.txt`): same line formats; an override entry for root
  `k` replaces the base entry for `k`.
* Statuses (cross-checked against the chunk): `closed` = no open leaf; `open` = a single `open`
  record; `closed-above` = has open leaves continued by the next pass; anything else (`near`, `cap`) =
  has open leaves.

## Lean specification (`RealFPGridXSound/Shards.lean`, `RealFPGridX/Shards.lean`)

* `resolveKeys n bk ok`: per root `k < n`, the override entry if any, else the base entry; `none`
  unless every root has exactly one base entry and at most one override (keys in range).
* `rootChainOK D r passes` = `chainOpen` on `[r.2]` decodes and every closed leaf passes `leafOKX D`;
  `rootChainOpens`: the open boxes left. `stageOK` / `stageOpens`: over the roots, in order.
  `shardStageOK D roots base ovr` / `shardOpens`: the stage of the resolved chains.
* Theorems:
  * `rootChainOK_sound`, `stage_sound`, `shard_sound`: every point of every root satisfies
    `XHolds P Ts` or lies in an open box listed by `shardOpens`.
  * `stageOK_iff`: `stageOK` is the conjunction over roots (what the parallel driver evaluates).
  * `shardStage`: an accepted sharded stage as a `Stage (List ℝ)` (domain: the roots; claim:
    `XHolds P Ts`; remainder: the open boxes) for `stages_sound` / `two_stages_sound`.
  * `shard_then_sound`: later passes over the open boxes, closed by `campaignLeavesD` + `leafOKX`,
    give `XHolds` on every root (via `campaign_soundXD`).
* The table hypothesis `hT` is generic: for N=6 use `Ts := [tab_d2]` and `hT := tab_d2_hT`
  (`RealFP.N6.TabCertD2`).

## Driver (`RealFPGridX/ShardIO.lean`, N=6 entry `sphere-packing/n6/realfp/ShardCheck.lean`)

Not part of a proof: it evaluates the specification with compiled code (`checkGridXT`, the C checker,
`= checkGridX` by `rfl`), the same trust as other `checkGridXT` runs, not a kernel or `native_decide`
theorem.

1. Bindings: `fnv64 (problemTextX P Ts box0)` = the expected problem FNV; whole-file sha256 of the table
   (body digest), pass-0 chunk, root list, `MANIFESTS.txt` (optional expected digest), every
   `manifest.json` / `manifest.txt`, every override manifest and every chunk read; `# sha256` trailers =
   body digests; chunk headers name the problem FNV, pass, index and rows line; `root` = the ref; `box`
   = the chain's box bit for bit; record depths = decoded depths; `end` counts.
2. Resolution with the spec's `resolveKeys`.
3. Per root, in parallel (dedicated threads, LPT by manifest node counts): pass by pass, chunk by
   chunk (streaming; one chunk in memory per thread), every closed leaf by `leafOKX`. Open mode
   `stub` (N=6 convention): a root may be left open only by a pass-1 chunk that is a single `open`
   record; any other open leaf is a failure.
4. Output in `out`: `opens.roots` (`draft 2` root list of the open boxes, root order, with a
   `# sha256` trailer) for the next stage, `opens.tsv`, `results.tsv`, `summary.txt` (`.partial` when
   only a sample was selected).

Run (from `RealFPMathlib/`):

    RFG_SHARDS_ARGS="shards=s000,s028,s029 jobs=4 override=<bulk>/caproots/manifest.txt:<sha256> out=/var/tmp/n6shards/x" \
      lake lean SP/n6/realfp/ShardCheck.lean

## Example: sample run on the N=6 application (2026-12-13, PST; not the full campaign)

Box: 8 cores, 15 GB RAM; `jobs=4`. Shards s000, s028, s029 plus the caproots override manifest
(sha256 6a696b25…cb44); every manifest of all 187 shards and the resolution of all 46,572 roots were
checked (cheap), but chunks only for the selected 750 roots.

* Bindings: table body sha256 9c8719bd…dadaa; problem fnv 7f22e4c5bf7fbd96 (from `problemTextX`);
  pass-0 chunk a54d2a10…1855; root list eb028f27…d5f5 = the pass-0 open leaves bit for bit (46,572 roots,
  depths and boxes); MANIFESTS.txt 5998626d…d8ae; 187 manifest.json / manifest.txt; 5 overrides.
* Pass-0 leaves: a 1-in-1000 sample (1,208 leaves) accepted (sample only).
* 750 of 750 selected roots accepted (49.7 M manifest nodes, 155 MB of chunks, 750 chunks); 7273 and
  7280 came from the caproots chunks (16.0 M and 13.1 M nodes, 15.6 s and 13.7 s). Open boxes left: 3,
  roots 7035, 7042, 7043 (single-open pass-1 chunks), in root order, depth 28.
* 22.9 s wall for the chunks (74.9 s summed per-root time: about 1.5 µs per manifest node, including
  reading and sha256), 38 s for the whole process; peak RSS 2.2 GB.
* Negative tests, all as expected: a flipped job digit with all digests recomputed (rejected by
  `leafOKX`); a wrong expected MANIFESTS digest, a wrong override digest, a tampered shard against the
  original MANIFESTS digest (binding errors); a duplicate override (`resolveKeys` = none); s029 without
  the override and `allowopen` = the 5 near roots (7273, 7280 rejected as open roots not allowed).
* Near-root stage (2.5° collar, fnv 2189f55720b156f8, format sample only, `openmode=any`): root 7043
  (2 passes, 307 chunks) closed; root 7042 (3 passes, 607 chunks) leaves 4 open boxes (the `open`
  pass-3 entries); with `openmode=stub` 7042 is rejected.

Full-run estimate (bulk stage, all 187 shards + caproots): about 0.66 G nodes × 1.5 µs ≈ 1,000 CPU-s,
so about 5 minutes wall at `jobs=4` (plus ~10 s setup), peak RSS about 2–3 GB (largest chunk 230 MB).
Reading 2.2 GB from /workspace may add a few minutes if it is not cached. Not run: it needs Roger's
go-ahead.

