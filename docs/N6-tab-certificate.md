# N=6 pair table: full cell check (certificate summary, notes only)

Date: 2026-12-12 (PST), run 15:44:02–16:11:00 PST, branch wip-n6mvs. Approved by Roger at 3:41 PM.

## Result: PASS
All 1200 row jobs pass. 1,439,906 non-vacuous cells checked (each job proved by `checkGridVT` on the §4.2 cell box) plus 94 vacuous cells (L ≤ zlo, job `-`) = 1,440,000 = 1200 × 1200. Failing rows: 0. Failing cells: 0. Generator failures: 0 (every cell got a certificate). Lean errors: 0.

| item | value |
|---|---|
| table | /workspace/n6proto/producer/data/tab_d2.table (23,043,863 bytes; file sha256 7bd8e7d5aa98efde8394061c31718fb88d2583f255e895ee9700b449d6c19170) |
| table sha256 (format digest: all bytes before the `# sha256` trailer line) | 9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa (recomputed independently with hashlib and by `tab.py check`; equals the trailer) |
| header | equals `RealFP.N6.P6.hdr6` field for field (num 2, den 3, both axes n = 1200, hlo 3f5c987103b761f4, hhi 3f5c987103b761f6, zlo 3ff60277ac037689); `TabHdr.ok` true; L literal 23,040,000 chars = 16·1200·1200. Checked in each of the 50 Lean blocks. |
| qs (witness problem) | data/qs.problem, fnv 4a3c710c65d40894 = the table's `qs` line (checked by `tab.py jobs`); Lean side: `RealFP.N6.PairTab.qs` (15 atoms, 2^-40 ≤ e) |
| job generator | grid/n6/tab.py `jobs` (24-row blocks, 8 threads) with grid/build/realfp-grid (built Dec 12 13:40 from grid/src, last commit d03e61f), sr = 1; 10.4 hex digits per job on average (16,269,863 bytes of job lines) |
| checker | `checkTabRows T Th L i [row]` (RealFPGridN6/Tab.lean), real Lean-backed path (C tape walker `checkGridVT`), one call per row, driver grid/n6/TabRun.lean, run by `lake lean` |
| repo commit of the tool | c8d2b20 (plus this notes commit; TabRun.lean and the pipeline were added after it) |
| Lean toolchain | leanprover/lean4:v4.36.0 (commit 611c117b…, x86_64-linux) |
| wall clock | 1618 s = 27.0 min (jobs 1601 s on 8 threads; Lean checks overlapped, 647 s in total, 0.45 ms per cell) |
| CPU | 6039.6 s user + 958.0 s system (all child processes) |
| agreement with math | its out/tabjobs rows 137, 411, 640, 802, 1010, 1188 (7200 cells): our jobs are identical, cell for cell |
| negative control | a one-digit change of one job (row 601, col 500) is reported as FAILCELL with row, column, L bits and value, zlo, job and box |

Per-row results: notes/tabcheck/lean_rows.log (1200 lines `ROW i PASS …`, 50 `BLOCK` lines); timings and per-block results: notes/tabcheck/pipeline.log, summary.json; job-file digests: notes/tabcheck/jobs.sha256 (the job files themselves, 16 MB, are under /workspace/realfp-notes/n6mvs/tabcheck/jobs/ and not committed; the table is not committed).

## What this is, and what it is not
This is an **evaluation** of the real checker path on every row, not yet the theorem. The statement `TabCert qs hdr L` needs the per-row Rows modules (`tab.py lean`), each a `native_decide` theorem `checkTabRows … = true`, assembled by `rowsOK_of_check` / `rowsOK_trans`. That has not been generated or built for the full table (the 23 MB L literal plus 50 row modules); it is a separate step.

## Axioms of the checker path
- `rowsOK_of_check`, `rowsOK_trans`, `checkX_sound`, `proveX`: propext, Classical.choice, Quot.sound only.
- A generated Rows module theorem (example `RealFPGridN6Tests.Tab120.ok0`): the three standard axioms plus its own `native_decide` axiom (`…ok0._native.native_decide.ax_1_1`, i.e. `Lean.ofReduceBool` on the compiled check).
- Trusted code beyond the axioms: the C tape walker behind `checkGridVT` / `checkGridXT` (`implemented_by`; `checkGridXT_eq` is rfl to the specification), and the Lean-compiled interval code the closures use.
