# Rebuilding the N=6 campaign modules

The Lean proof of the N=6 theorem (github.com/schlafly1/sphere-packing, `lean-n6/`, branch wip-lean-n6) uses one realfp theorem,
`RealFP.N6.NDFull.n6_campaign_box0` (`RealFPMathlib/RealFPGridN6NDFull.lean`). That theorem needs three families of
**generated modules** that are deliberately **not in git** (they hold the certificate data, about 3 GB of text):

| generated directory (under `RealFPMathlib/`) | holds | produced by | native_decide axioms in `n6_campaign_box0` |
|---|---|---|---|
| `RealFPGridN6TabGen/` | the pair table literal and the per-row jobs (`Data`, `Hdr`, `Rows<i>`, `Assemble`) | `grid/n6/gen_tabcert.py` | 51 |
| `RealFPGridN6FineGen/` | the table refinement literal and per-record jobs (`Data`, `Hdr`, `Recs<k>`, `Assemble`) | `grid/n6/gen_finecert.py` | 67 |
| `RealFPGridN6NDGen/` | the campaign chunks: roots, `Z0`, bulk shards `B000…B186`, near-root chains `F7035 F7042 F7043 F8643 F8651`, `Link`, `Final` | `grid/n6/gen_ndfull.py` (= `grid/gen_nd.py` + `grid/n6/n6_nd_config.py`) | 372 + 65 + 216 + 1 = 654 |

Total 772 native_decide axioms (plus the 3 standard ones = 775). The whole proof in lean-n6 has 823 (the other 51 are lean-n6's own checks, including
the wleaf certificate replay `cert_ok`, which needs the separate 78 MB certificate; see the lean-n6 README).
A fresh clone builds and passes the audit *without* these modules; only `RealFPGridN6TabCert`, `RealFPGridN6FineCert`,
`RealFPGridN6NDPilot`, `RealFPGridN6NDFull` and lean-n6's `N6.Global.Campaign` and everything above it need them. All three directories are in
`.gitignore`. **Do not commit them or the data they are made from.**

## Inputs that are NOT in git

The generators read the campaign data produced by the N=6 campaign (math's `producer/` tree). They check the sha256 of every input and stop on a mismatch.

1. **Pair table** `tab_d2.table` (math's `data/tab_d2.table`). Format sha256 (bytes before the `# sha256` trailer) `9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa`;
   the file's own sha256 on the box where the proof was built was `7bd8e7d5aa98efde8394061c31718fb88d2583f255e895ee9700b449d6c19170`.
2. **Table jobs** `rows_<i>.jobs` (24-row blocks, 50 files covering rows 0..1199). Digests are in `notes/tabcheck/jobs.sha256` (committed);
   regenerate with `python3 grid/n6/tab.py jobs TABLE --qs QS.problem --rows I0:I1 -o JOBS` (needs the compiled `realfp-grid`).
3. **Table refinement** `tab_fine_v2.refine`: file sha256 `0922e0aced5fdf56653326cecad86bd111122b1583b4584feb45a0ff4ff4ac7a`, body sha256 `42be4b53b893f8972d5a7f0525b7605d9541e3ed7f674f8b435fca7c4a11a491`.
4. **Fine jobs** `fine_<k>.jobs` (any partition of the 117,128 records into files; the proof was built from 66 files of up to 1800 records), made with `python3 grid/n6/fine_jobs.py REFINE --qs QS.problem --recs K0:K1 -o JOBS`; each file carries its own sha256 and names the refinement.
5. **The campaign directory** (the `--bulk` argument; about 7 GB in math's producer tree, of which the generator reads the files below):

   | path under the campaign directory | sha256 (pinned in `grid/n6/n6_nd_config.py`) |
   |---|---|
   | `pass0/cuts.roots` (46,572 roots, problem fnv `7f22e4c5bf7fbd96`) | `eb028f278ce691c43ca498147511fc7fb524a49928dab2939f6406e07090d5f5` |
   | `pass0/cuts.chunk` (stage Z0) | `a54d2a10c995f940d3b08ffdeba7cc7812d1348e3e6372214507f0810bbd1855` |
   | `caproots/manifest.txt` (bulk overrides) | `6a696b25b6106067efc1ebc2cc0ee4d13bac3f630a9e261389911bb20cfeb144` |
   | `nearroots/stage2_roots.txt` (5 near roots, fnv `2189f55720b156f8`) | `8d41b2a86f6c3a26ef739844e75f3b63592fffbc8d48d4d18d93b027fd59d6d0` |
   | `nearroots/manifest.txt` (near-root base) | `e273ebb7a5a19297ff4c603f40998f49ac81c24d572da57f0d148f0ee5df90e9` |
   | `nearroots/fine/manifest.txt` (near-root fine override, fine problem fnv `9fce1e5e73aa4a6b`) | `a9d7386d5f2f955523fad5f29d789d7f4be375428f380d211830071ad5f9b1ca` |
   | `MANIFESTS.txt` (bulk shard manifests; per-shard sha256 inside) | listed per shard; the file itself was `5998626d989ac89a938895edd45bd55d05776c01b41d6c33b2e81edb3e55d8ae` on the build box |

   plus the 187 bulk shards' `manifest.json` files and their chunk files named by the manifests, and the near-root chunks under `nearroots/`.
   (`nearroots/fine/manifest.txt` is the config's `override`, relative to the `nearroots` chain directory.)

Location of this data: sphere-packing (github.com/schlafly1/sphere-packing), directory `n6/`, on `main` (since 4c5cac1, which merged wip-n6-writeup and wip-replication; `lean-n6/` is on `main` too). The 78 MB wleaf certificate for lean-n6 is committed there compressed as `n6/local/data/local25w.hex.xz` (sha256 87ce58e6…be9d; decompressed 1bd88fa2…e88c), and the table inputs as xz streams in `n6/global/data/`. The global campaign data (2.9 GB, 57,778 files) are not stored; `n6/scripts/regenerate_campaign.sh` rebuilds them byte for byte, and `n6/checksums/campaign_inputs.sha256` lists every file. The sha256 values above are what to check.

## Commands

Run from the realfp repository root (or, for lean-n6, from its realfp checkout `.lake/packages/realfp_mathlib`, with the modules written to that checkout's `RealFPMathlib/`; this is where lean-n6's build looks for them). Below `OUT` is `RealFPMathlib` (or `<lean-n6>/.lake/packages/realfp_mathlib/RealFPMathlib`).

    # 1. table certificate (23 MB Data.lean, Hdr, 50 Rows*, Assemble)
    python3 grid/n6/gen_tabcert.py tab_d2.table TABLE_JOBS_DIR OUT          # writes OUT/RealFPGridN6TabGen/

    # 2. refinement certificate (69 files: Data, Hdr, 66 Recs*, Assemble)
    python3 grid/n6/gen_finecert.py tab_fine_v2.refine FINE_JOBS_DIR OUT    # writes OUT/RealFPGridN6FineGen/

    # 3. campaign modules (about 1450 files, 2.9 GB, 30 s, 1.1 GB RSS)
    python3 grid/n6/gen_ndfull.py --bulk CAMPAIGN_DIR --out OUT             # writes OUT/RealFPGridN6NDGen/

`gen_ndfull.py` accepts `--only Z0,B028,F8651` to write a subset (useful for testing one group) and `--generic-imports` (generated modules import
`RealFPGridND.Check` / `RealFPGridNDSound.ND` directly; this is *not* byte-identical to the default output, which keeps the legacy shim imports; use the default).
The generator is deterministic: an unchanged file is not rewritten, so re-running does not trigger rebuilds. On wip-generic the refactored generator was checked to reproduce all
1444 files of a full run byte for byte against the earlier script. `gen_nd.py` itself documents the layout dict format (`docs/generic-grid.md`).

The three generators check, before writing anything: the table and refinement sha256, that every jobs file belongs to that table or refinement
(own sha256 trailer and table or refinement line), that rows and records cover the full range exactly, and every campaign input sha256 in the table above.

## Building

Memory is the limit, not CPU. Keep at most 3 Lean jobs and put `.lake/build` on a disk with room (the outputs below are large).

    cd RealFPMathlib
    # (a) table and refinement certificates: build the row/record modules 2-3 at a time (about 1.5 GB RAM each)
    lake build RealFPGridN6TabGen.Hdr
    lake build RealFPGridN6TabGen.Rows0 RealFPGridN6TabGen.Rows24 …          # 50 Rows modules
    lake build RealFPGridN6TabCert RealFPGridN6TabCertAudit
    lake build RealFPGridN6FineGen.Hdr
    lake build RealFPGridN6FineGen.Recs0 RealFPGridN6FineGen.Recs1800 …      # 66 Recs modules
    lake build RealFPGridN6FineGen.Assemble RealFPGridN6FineCert RealFPGridN6FineCertAudit
    # (b) the campaign theorem
    LEAN_NUM_THREADS=3 lake build RealFPGridN6NDFull RealFPGridN6NDFullAudit
    # (c) lean-n6, from its own directory: lake build N6 N6Axioms

| step | time | memory / disk |
|---|---|---|
| NDGen + `RealFPGridN6NDFull` (docs/N6-ndfull.md, 3 threads, TabGen/FineGen/Mathlib already built) | 35 min 12 s wall (5509 s user CPU) | peak 3.9 GB RSS per `lean` process, 7.5 GB system peak; 5.6 GB .olean + 6.0 GB IR |
| the same campaign build as run for lean-n6 (2 threads) | about 69 min | peak about 3.9 GB per `lean` process |
| TabGen rows (docs/N6-tabcert.md) | see that file | about 1.5 GB per module; 42 MB of .olean |
| FineGen records (docs/N6-fine.md §8) | see that file | 182 MB of .olean |
| lean-n6 `N6` after the campaign modules exist | minutes (the wleaf replay `cert_ok` takes about 29 min once, in its own module) | about 3.8 GB peak |

Run Lean with `-M8500` or a watchdog; do not use `ulimit -v` (it breaks Lean's threads).

## What to expect from the audit

`lake build RealFPGridN6NDFullAudit`: 1365 theorems checked; only `propext`, `Classical.choice`, `Quot.sound` and native_decide axioms created in the generated
check modules or the table and refinement certificates; no `sorryAx`. `n6_campaign_box0` has 3 + 772 axioms (NDGen C* 372, L* 65, Opens 216, Link 1; TabGen 51; FineGen 67).
lean-n6's `N6Axioms` reports the whole proof: the three standard axioms plus 823 native_decide axioms. native_decide trusts Lean's compiler, and for the grid checks also the
compiled C tape walker (`implemented_by`) and libm / CORE-MATH; see docs/SOUNDNESS.md and docs/generic-grid.md.
