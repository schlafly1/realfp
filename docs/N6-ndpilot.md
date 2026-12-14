# N=6 campaign data as `native_decide` theorems: pilot (DRAFT, branch wip-n6-ndpilot)

> **wip-generic:** the generic parts of this work moved out of the `RealFPGridN6*` names (`RealFPGridX`, `RealFPGridXSound`, `RealFPGridND`, `RealFPGridNDSound`; namespace `RealFP.Grid` instead of `RealFP.N6`); the old module names are re-export shims and the old `RealFP.N6.<name>` names are aliases. See docs/generic-grid.md.

Goal: turn the compiled bulk run (docs/N6-shards.md, docs/N6-fine.md) into Lean theorems proved by `native_decide`.
This branch has the generic check, its soundness, a generator, and a pilot on one shard. No existing format changed.

## Design
* `RealFPGridND/Check.lean` (lean_lib `RealFPGridND`, Mathlib-free, **precompiled**, so the decoder and the C
  checker run as native code inside `native_decide`). The data of a stage part is two string literals: `rootsTxt`
  (draft-2 root lines) and `blob` (the chunk files, verbatim, per root: pass-1 chunk, then pass 2 in preorder, ...).
  `ndRange D rootsTxt blob a b`: roots `a … b-1` pass `rootChainOKN` (a copy of `rootChainOK`); `ndOpens`;
  `ndClosedOK` / `ndOpensOK`: root count and the open boxes (none, or exactly an expected root list).
  Decoding is untrusted: a failure gives an empty chain, i.e. the root is reported **open**, never proved; that is
  caught by `ndClosedOK` / `ndOpensOK`.
* `RealFPGridNDSound/ND.lean`: `chainOpenN_eq`, `rootChainOKN_eq`, `ndRange_trans`, **`nd_sound`**,
  `nd_sound_opens`, `nd_sound_closed` (via `RealFP.Grid.rootChainOK_sound`). Standard axioms only.
* `grid/n6/gen_ndcert.py` (pattern of gen_tabcert.py; its Common modules come from `grid/n6/n6_nd_config.py`, shared with `gen_ndfull.py` / `grid/gen_nd.py`) writes gitignored `RealFPMathlib/RealFPGridN6NDGen/`:
  `Common` (`tabD2` = `tab_d2` by rfl, `Pb := n6Prob {}`, `Db`), per shard `Data` (literals), `C<a>` (one
  `ndRange … = true := by native_decide` per ~8 MB), `Opens` (`ndOpensOK`/`ndClosedOK` by native_decide),
  `Assemble` (no native_decide). It checks first: MANIFESTS.txt and manifest sha256s, problem fnv, root list sha256,
  every chunk sha256, header (fnv, pass 1, index), `root #k`, box line = root box; caproots overrides replace base
  entries. Only closed or single-open pass-1 chunks (all bulk-stage chains). `--fine-sample MB`: a per-chunk timing
  sample of the fine stage (`ndChunksLeavesOK`; not a stage theorem).
* `RealFPGridN6NDPilot.lean` (committed glue, imports the generated modules): `RealFP.N6.NDPilot.pilot_s028`.
  `RealFPGridN6NDPilotAudit.lean`: every theorem of these libraries uses only the standard axioms and native_decide
  axioms created in `RealFPGridN6NDGen.*.C*`/`Opens` or `RealFPGridN6TabGen.Rows*`/`Hdr`.

Run (from the repository root; build dir on /var/tmp on this box):

    python3 grid/n6/gen_ndcert.py --shard s028 --mb-per-module 8
    cd RealFPMathlib && lake build RealFPGridN6NDPilot

## Pilot theorem (shard s028: roots 7000–7249, 22,365,543 chunk bytes, 6,896,057 nodes)

    theorem RealFP.N6.NDPilot.pilot_s028 :
        ∀ r ∈ ndRoots (n6Prob {}).d RealFPGridN6NDGen.S028.rootsTxt, ∀ xs : List ℝ, KMem r.2 xs →
          XHolds (n6Prob {}) [tab_d2] xs ∨
            ∃ o ∈ (ndRoots (n6Prob {}).d RealFPGridN6NDGen.S028.expTxt).map Prod.snd, KMem o xs

`expTxt` = the three single-open stub roots 7035, 7042, 7043 (as in the compiled run).
Axioms (`#print axioms`): propext, Classical.choice, Quot.sound + 55 native_decide: 51 from the table certificate
(`RealFPGridN6TabGen.Th_ok`, `ok0 … ok1176`) and 4 from the pilot (`S028.ok0`, `ok40`, `ok186`, `opens_ok`).
Audit: passed, 29 theorems. No sorry. Trusted beyond the axioms: the compiled checker (C tape walker, `implemented_by`).
Negative tests (scratch, not committed): a flipped job digit fails `C0`; a wrong `expTxt` fails `Opens`; an
undecodable chunk (extra record) passes `C0` (root reported open) and fails `Opens`.

## Measurements (2026-12-13 PST, this box: x86_64 VM, 8 cores, 15 GB; Lean 4.36.0)
| item | data | wall | CPU | peak RSS / process |
|---|---|---|---|---|
| generate s028 | 22.4 MB | 0.4–0.5 s | | 0.3 GB |
| Common (table literal) | | 2.6 s | | 1.6 GB |
| s028 Data | 22.4 MB | 2.2 s | | 0.55 GB |
| s028 C0/C40/C186 (3 parallel) | 8.0/8.2/6.2 MB | 11.3 s (modules 8–11 s) | 22.3 s user | 1.65–1.70 GB |
| s028 Opens | | 2.2–3.4 s | | 1.6 GB |
| s028 Assemble / glue / audit (Mathlib) | | 3.2 / 3.3 / 9.8 s | | 3.5–3.6 GB |
| whole pilot after generation (lake, from Check change) | | 32 s | 47 s user | |
| largest bulk chunk, root 7273 (Data / C) | 48.9 MB, 16.0 M nodes | 3.4 s / 14 s | 14.3 s | 0.66 / 1.82 GB |
| fine sample: first 623 fine chunks, 1 module | 25.2 MB, 7.95 M nodes | 138 s | 138.5 s | 1.78 GB |

Sizes: s028 sources 22.5 MB (Data.lean), oleans 22.5 MB (Data.olean; the rest ~9 KB each), IR `Data.c` 22.5 MB
(lake writes C for every module); Common.olean 23 MB (once). So build output ≈ 2 × data.
Rates: bulk 1.0 MB/CPU-s in the check modules (3.2 µs/node incl. ~2 s fixed per module; 7273: 0.9 µs/node); the
compiled driver took 18.7 s for s028 and 15.2 s for 7273, so the native_decide check costs about 1.0–1.2× the driver.
Fine: 17.4 µs/node vs the driver's 10.86 µs/node average (1.6×; includes an untrusted root-depth search per chunk).

## Extrapolation to the whole campaign
Chunk data (bytes): pass 0 (cuts.chunk, 1 chunk, 1,207,967 leaves) 16,335,109; bulk stage (46,572 chunks incl. the
caproots overrides, 706,358,883 nodes) 2,242,560,644; stage 1 (5 stubs) 4,030; fine stage (10,825 chunks,
199,472,299 nodes; per root 7035/7042/7043/8643/8651: 83.1/120.6/22.0/119.3/275.4 MB) 620,525,514.
**Total 2,879,425,297 bytes (2.88 GB)**, plus the 23.9 MB root list.
* Bulk stage: checks ≈ 1.0–1.2 × the driver's 1,755 CPU-s ≈ 1,800–2,100 CPU-s; fixed costs over 187 shards (Data ~230 s,
  ~300 check modules × ~2 s, Opens ~600 s, Assemble ~650 s) ≈ 2,100 s. ≈ 1.1–1.2 CPU-h.
* Fine stage: ≈ 1.6 × 2,166 CPU-s ≈ 3,500 CPU-s ≈ 1.0 CPU-h. Root 8651 alone ≈ 1,500 s (~25 min) as one module.
* Pass 0, stage 1, link and final assembly: minutes.
* **Total ≈ 2.2–2.5 CPU-hours** (this box's cores). Peak RAM: check modules 1.7–1.9 GB (measured to 49 MB of data;
  the 120–275 MB fine roots are untested, extrapolated 2–3 GB), Mathlib-importing modules 3.5 GB. Disk ≈ 9 GB
  (sources, oleans, IR, ~1× data each).
* Wall: this box with 3 jobs ≈ 50 min (the 25-min 8651 module fits in it). Splitting over ~5 machines saves little:
  setup (toolchain, Mathlib cache, generated table modules, 2.9 GB of data) dominates. One fast machine is enough.

### Combining oleans built on ARM64 and x86_64 Linux
The .olean header (Lean source `src/library/module.cpp`, and `od -c` of our files) holds magic, format version, a flags
byte (bit 0: GMP bignum encoding), the Lean version string, the build githash and the mmap base address; no
architecture. Mathlib's cache key (Cache/Hashing.lean) mixes the root files, path, content, imports and `Lean.githash`,
no platform: the same oleans are served to every platform. So oleans from the same v4.36.0 release on aarch64 and
x86_64 Linux are interchangeable in format (check the flags byte matches; a mismatch is a load error, not a silent
one). Not tried here. Caveats: native dynlibs (.so) are per platform and get rebuilt locally; Lake may rebuild copied
oleans whose traces it does not accept; and the final theorem then trusts each machine's compiled checker.

## Not done yet (needed for the full run)
1. Stage 0: the pass-0 chunk on box0 with `expTxt` = the root list (same functions), and a link check that the
   shards' root lists concatenate to it.
2. Multi-pass chains in the generator (fine stage; `decodeChain` already handles them).
3. A leaf-range variant of the root check, to split big roots (8651) over modules and cores.
4. The final composition (`stages_sound` / `n6_twoStages`, `xHolds_d2f_iff`).
