# Pruned branches

On 2026-12-14 (after merging wip-wleaf into main as d098711) the remote `wip-*` branches below were deleted from github.com/schlafly1/realfp. Each tip was an ancestor of main at that time
(`git merge-base --is-ancestor <sha> main`), so every commit is still reachable from main and no work was lost. Approved by Roger Schlafly on 2026-12-14.
Not deleted: `main`, `release-*`, all tags, and every branch not fully merged (`wip-pilot`, `wip-splitexp`).

The tip subjects below are quoted verbatim from git history and use the names of their time: the
legacy format numbers "format 1–4" / "4c" are today's Core Grid (`grid`), and "format 5" is today's
Extended Grid (`xgrid`).

To restore one: `git push origin <sha>:refs/heads/<name>`.

| branch | tip sha | tip date | tip subject |
|---|---|---|---|
| wip-campaign | d95052b1989428458aa0642120226f4595dbb793 | 2026-12-07 | Campaigns: multi-pass certified searches (realfp-grid campaign init/run/status/c |
| wip-campaign2 | 8a3e210f5cd280f119397e876808f7c6354cb55b | 2026-12-08 | CI: compare certificate hex lines, not the last line (certificate files end with |
| wip-certdocs | 8aa54b934f986b351a6375a13384a3928b944585 | 2026-12-08 | docs: CertificateFormats.md, the certificate formats reference (grid formats 1-4 |
| wip-chain | 48b36f9c03da4323acbb8c599440b72d6dcd59df | 2026-12-07 | Campaign chain checks: grid/campaign_chain_check.py (geometric, port of four squ |
| wip-decout | 9479597ba7151f1a17b36245b3a8d9a8fa030900 | 2026-12-11 | Display: directed decimal output (decimalOfRatDir, decimalOfFloatDown/Up, toStri |
| wip-deriv | 7ca1ecbbae16546a10211a01358afffbc9abc437 | 2026-11-21 | Derivative certificates: tests d01-d10, any-order tactic options, axioms, README |
| wip-fast | 5183dcdf2d2a5e2db25349fab51c315f84541f82 | 2026-12-06 | docs/Flyspeck.md: fast mode, batch mode, trust levels, rerun at a higher trust l |
| wip-flyspeck | 60ad25ef5b832def466be465de02cf0ca43b57e8 | 2026-12-08 | realfp-grid: free each finished depth-first task's register scratch (millions of |
| wip-flyspeck-cases | 1555bff8dc9626aeff0d13c957a5669d9b790438 | 2026-12-06 | realfp-grid: RFG_MAXT 1024 -> 4096 (same tape limit as the Lean exporter and the |
| wip-flyspeck2 | 61fcdf295d343954bab0fddbe953a4d267ec3278 | 2026-12-06 | realfp-grid: the problem reader accepted tapes of at most 4096 instructions; use |
| wip-format4c | 0cdfe148a36dd23155dac65ab89dd5804898e05a | 2026-12-09 | campaign: format-4c (splitrule widest) campaigns: path_box/search/verify use rfg |
| wip-foursq-cleanup | 4afdd76dc36880661b973334873b3e5de61e0daf | 2026-12-09 | realfp_any_holds: test on a campaign's holds (rosen campaign) |
| wip-fpformat | 33c3a2d02fb50d57346d2c373e7d8161472f7202 | 2026-12-12 | Output formats for doubles: hex (C %a / Python float.hex) with proved bit-exact  |
| wip-functions | c182e9c405d837283df865e3128424aef9f918c1 | 2026-11-21 | README/doc: rpow width depends on \|y log x\|; spot check vs Float.pow |
| wip-generic | cbc634a02d0fb7eb677f112a339409a1c02347a9 | 2026-12-14 | wip-generic: docs/generic-grid.md verification results |
| wip-gpu | 38d06bca8d4cc2517e56de67787dae03bdfdecde | 2026-12-03 | Docs: GPU paths for counting, singular values, nonsymmetric, least squares (CHAN |
| wip-gpucheck | e4966acc4a2abc22e4350aa9e04465053536b4d6 | 2026-12-05 | docs: end-to-end Lean timings for (check := gpu) on gx10 (GB10) |
| wip-gpucheck4c | e9fef29bc2f074ed68c04645fda178e918da2361 | 2026-12-09 | docs(GPU): format-4c GPU check timings and agreement tests (cyber1 RTX 5090) |
| wip-grid | e6c93ba2d8d71b1afcc8a25c20e45fb52519d9ba | 2026-12-05 | docs: format-4 tool/GPU benchmark table (7175074394, 8293089898 proved), limitat |
| wip-interval128 | 51641befd54d9df2a6f68cfc6905b1e840a0eea3 | 2026-11-21 | Interval128: C benchmark (vs Interval64, Arb), README, arm64 script |
| wip-intfast | 618cbf1e64655ea7dc7ca8ba0020fc1fc757f0ce | 2026-12-11 | docs: LP.md profile and CHANGELOG for the fast verified rational conversion |
| wip-kepler | 68255e7158d3b8fffab4172101bd2805279f2be1 | 2026-12-11 | docs: examples for split_blocks and cert_text_inf |
| wip-kepler2-mem | 7bf6a8d87d237c3a818036425b3eb73c25ca3b06 | 2026-12-11 | LP: lower memory for large IntLP/RatLP batches (trimmed imports, streaming check |
| wip-kepler2-tree | d81a587ae8aaaf543b62fce0b7bc8024900feaf3 | 2026-12-11 | LP: interval split trees with extra rows (ITree/splitRows, checkITree, IntLP.not |
| wip-kepler2-usab | af496fcd38de759cbff5f85f8dddd84a8b5aa601 | 2026-12-11 | LEA-97: lake lean advice, realfp-lean-args, native-missing error/warning, warnin |
| wip-kernel-tactic | a9e20bcc1c61f67f6319ac017c1d516ddfbfbd32 | 2026-11-21 | README: interval tactic cost |
| wip-lp | 8f486719d287498559b9c4156bc10f182b640d06 | 2026-12-09 | LP/SDP Phase 4: Python wrappers (realfp.LP/SDP, CLI lp/sdp), docs user guides, f |
| wip-lp2 | 2cafb6e46703baebd8abd76c2499f3259447d589 | 2026-12-09 | LP lp2: infinite bounds in float mode (Neumaier-Shcherbina sign rule), exact fea |
| wip-matan | 86c91364fa5f6666aac0134b7076c072839c8a77 | 2026-12-08 | matan: interval_grid examples (one crossing 0) with CPU-tool certs, axiom audits |
| wip-matrix | d1ac00d98e01778995df7c48e356c480ac01be99 | 2026-12-03 | docs: sparse CSR section in LINALG, CHANGELOG Unreleased, PYTHON/README mentions |
| wip-n6-fine | 92e0bf76b49b92b4d7ade78d11e57e23c228d1cf | 2026-12-13 | docs: N6-fine.md wording |
| wip-n6-ndfull | 4526239b4439311f4ac7d2ce95bbb7bf9939d0ff | 2026-12-13 | wip-n6-ndfull: docs/N6-ndfull.md (build results), audit grouping |
| wip-n6-ndpilot | 84e3cdfcf7782c96facce4d211286155f29eb8b3 | 2026-12-13 | wip-n6-ndpilot: fine-stage timing sample, docs/N6-ndpilot.md (measurements, extr |
| wip-n6-shards | 2c563a7b64ade3186843dd487cee0907391b001c | 2026-12-13 | N6 shards: sharded campaign stages (resolveKeys, per-root chains on chainOpen, s |
| wip-n6-stages | 7dced6a8017df5fcd09375adf6af55eca7f75d15 | 2026-12-13 | Stages: generic n-stage composition (Stage, Linked, stages_sound, chainOpen), fo |
| wip-n6-tabcert | 93c206401d5ac7dbfe37bac34f4104450f975800 | 2026-12-13 | N6 table certificate: gen_tabcert.py (generated modules gitignored), glue RealFP |
| wip-n6mvs | d2a2ba9e664208f963276d85ba8cdca25f6f0393 | 2026-12-12 | N6: full table-cell check of tab_d2.table PASS (1200 rows, 1,440,000 cells); cer |
| wip-n6prep | 22168ad2ffab8257b7e19f73ce256f4e8d9431e6 | 2026-12-10 | GpuCheckerTests: >16-variable cases use the widest split rule |
| wip-ns2 | fdc147a4d24d975a8a55b27335bb1a125ec2a989 | 2026-11-22 | README timing fix |
| wip-ns3 | fc4e0240b8618ffd37f6b3d4093331c88f81e015 | 2026-11-22 | README: integral_bound before/after timings |
| wip-nsfeatures | 71b2f04deafd2c104a9623910c91c28bcdd22399 | 2026-11-22 | WIP: NS benchmarks, axioms list, README section |
| wip-ode | 100706c636afe8d1fc30bb16d0fe45db87756ff8 | 2026-12-05 | docs: fill remaining ODETM128 measurement cells (p=28 at t=10, TM binary64 times |
| wip-opt | 42c8d1ee102396a343bdf23d53bddf5dd3ded283 | 2026-12-11 | Lyapunov/Stein stability certificates (RealFP.Lyap, realfp.lyapunov, CLI), docs/ |
| wip-paper | 9272ad54b4a1482974fac5d280643e3cc71f3c41 | 2026-12-11 | paper draft: Flyspeck external check timing as reported (214 files, 10 in parall |
| wip-paper2 | d173d349304bd64ee0e54959df52e9238146d357 | 2026-12-11 | paper: update draft for the LP fast conversion, decimal output, extra-row split  |
| wip-persist | 5dcf8a8ce7b529e80b78f8eec1dbc9dda0ffa35e | 2026-12-07 | Crash-safe certificate files: atomic writes, sha256 trailer + sidecar, realfp-gr |
| wip-pilot2 | 8e7814d8bb47d3ecedba783b33797a0f0e0487f5 | 2026-12-09 | pilot: widest-rule (format 4c) campaign w2 closes all 4096 chunks in one pass (4 |
| wip-slow | 17329edef1c22cee12506d786f2b268a81a607a5 | 2026-11-22 | README: optional RealFPMathlibSlow library |
| wip-sos | f3603325b1c8cfe89dd8bd3c90605cb8d5abb222 | 2026-12-10 | SOS Gram-matrix certificates and lower bounds |
| wip-sphtri-fix | 6c29a346af9d460289b4af0df1174139be5e52de | 2026-12-10 | Merge remote-tracking branch 'origin/main' into wip-sphtri-fix |
| wip-wleaf | c437938d247818013cb9f352789774e637c6beb5 | 2026-12-14 | wip-wleaf: deduplicated side conditions and shared-DAG tapes for wleaf problems |
| wip-wsl-cuda | 0b1bb6e124695fa9da106f36a77e347598b4fbc1 | 2026-12-06 | grid/build.sh: find libcuda in /usr/lib/wsl/lib and toolkit stubs, not only $CUD |

## 2026-12-15

On 2026-12-15, after merging `wip-purecheck` (merge 0772dab) and `wip-purecheck-docs` (merge ebde264) into main
and moving the `wip-pilot` and `wip-splitexp` work into `experimental/` (main 8665351), the remote `wip-*` branches below
were deleted from github.com/schlafly1/realfp. Each tip was an ancestor of main at that time
(`git merge-base --is-ancestor <sha> main`), so every commit is still reachable from main and no work was lost.
Approved by Roger Schlafly on 2026-12-15. The branches fully merged on 2026-12-14 had already been deleted then (table above).
Not deleted: `main`, `release-0.2.0`, all tags, `wip-purecheck` (kept by request), and the branches not fully merged
(`wip-pilot`, `wip-splitexp`, both kept, with their work copied to `experimental/`).

| branch | tip sha | tip date | tip subject |
|---|---|---|---|
| wip-purecheck-docs | fc39c104ce569a7e99aa8e14d4deca72a1583b5f | 2026-12-15 | docs: grid checkers are C (rfg_check_w/x) and not covered by the pure backend; measured cost of the pure specification; possible future work |

## 2026-12-17

On 2026-12-17, after merging `wip-python-iv64` into main (main 5caf049) and the docs/repo cleanup (main c560746), the remote `wip-*` branches below
were deleted from github.com/schlafly1/realfp. Each tip was an ancestor of main at that time
(`git merge-base --is-ancestor <sha> origin/main`), so every commit is still reachable from main and no work was lost.
Approved by Roger Schlafly on 2026-12-17. Not deleted: `main`, `release-0.2.0`, all tags, and the branches not fully merged
(`wip-pilot`, `wip-splitexp`).

| branch | tip sha | tip date | tip subject |
|---|---|---|---|
| wip-purecheck | c01d3b4782b3f1ae920ec06426726f131766139f | 2026-12-15 | docs/n6-rebuild.md: where the N=6 campaign data and the wleaf certificate are (s |
| wip-purecheck-vx | e1cf52ce76a5e366e4994d2165572a87f531bccb | 2026-12-16 | Phase 3c (realfp): opt-in pure assemblies TabCertPure / FineCertPure / NDFullPur |
| wip-python-iv64 | e340963156317f09214a48e501e5e045d0ce91ef | 2026-12-17 | docs/PYTHON_INTERVAL64.md: ARM64 (gx10, proart WSL) results; aliasing, unchecked |
| wip-realfp-core | ed45ddf0ec634c3cfe30917db598f1bb0faad93c | 2026-12-15 | Rename the core Lake package from interval64 to realfp_core (breaking; wip branc |
