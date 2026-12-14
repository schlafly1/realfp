# N=6 MVS progress (branch wip-n6mvs, worktree /workspace/realfp-n6mvs, from main b5924fd)

- 2026-12-12 12:57 PM PST: approved by Roger (full MVS + tape fix; no merge/tag/version bump; formats "draft").
- Step 1: docs/N6-draft.md (51d90b5).
- Milestone 1 (1:30 PM): tape fix + argMod2 (c0f5e3e), sr=2 + N6 audit (358077b).
- Milestone 2 (about 2:30 PM):
  - e847986: pair tables: TabHdr/ok, cellI/cellBox, checkTabRows, idxRange, axisU, tabScan/tabLeafCore (RealFPGridN6/Tab.lean);
    soundness RealFPGridN6Sound/Tab.lean (rowsOK_of_check, rowsOK_trans, TabCert, hdr_bounds, mem_cellI, idxRange_sound,
    axis_sound, tabLeafCore_sound); grid/n6/tab.py (header, make-table, check, jobs, lean); 120x120 test table with rows 0-3, 60-61;
    vectors (68 boxes, 360 index ranges) equal to Python; caps disjunct w <= zlo (E3).
  - 6be7cbe: argMod2 uses Y * inv X (E4); C reference c/rfx_iv.h = Lean on 3000 vectors; strict-constant bits test (E6).
  - DRAFT 2 doc (E3, E4, E6, E7, E8, E9 answered); e1-e5-assessment.md written. E1/E2/E5 held for Roger's approval.
  - N6 audit: 87 theorems, standard axioms; native_decide only in RealFPGridN6Tests (24).
- Benchmarks: tab jobs 3600 cells / 5.6 s on 8 threads (10.7 hex/job); Lean check of those 3600 cells on the full 1200x1200 table: 2.8 s module build.
- Scratch: /workspace/n6-step0/mvs (t120/t1200 tables, jobs, qs.problem).
- Milestone 3 (2:33 PM PST):
  - 636ce32: format 5. RealFPGridN6/X.lean: XProb, TabAtom, FamAtoms, XTab, XCert, checkX (spec; plain/q2/mono nodes via format-4 checkV),
    decodeX (§3.1 grammar, splitVarX), checkGridX, problemTextX (E8), xData + XData (prebuilt C data with rfl proofs), checkGridXT
    (implemented_by C). c/grid_x.c: rfg_check_x (includes grid_tape.c verbatim with renamed exports; tab leaf via rfx_iv.h argMod2,
    idxRange, scan; fam leaf; sr=2 via rfx_split.h; serial). lakefile: target grid_x.o, extern_lib librealfpgridx.
    Soundness RealFPGridN6Sound/X.lean: mem_evalFE, tabOK_sound, famOK_sound, checkX_sound, proveXSpec, proveX.
    Tests: tiny 6x6 table with full TabCert; demo (XHolds on [0,1]x[0,3], tab+fam+plain leaves) from the C check;
    C == spec on 372 mutations/random strings (X) and 1000 (X2, 120x120 table, both axes arg, origin crossing).
  - de00097: campaigns/root list. RealFPGridN6/Roots.lean: leafOKX, campaignLeavesN, openRoots, rootsText/parseRoots;
    RealFPGridN6Sound/Roots.lean: leafOKX_sound, campaign_soundX, proveCampaignX; tests demoA (mode A), demoB (mode B), roots round trip.
  - docs/N6-draft.md: [D2.1] implementation notes (no bit-grammar or text-layout change).
  - N6 audit: 167 theorems, standard axioms; native_decide only in RealFPGridN6Tests (51). Default lake build + default audits pass.
- Not yet: multithreaded rfg_check_x; real N=6 XProb (math's side, or a gen script); campaign_lean.py --format 5; realfp-grid CLI for format 5.
- Stage 4 (DRAFT 3, approved by Roger 2:34 PM PST): cut nodes E1/E2 (with lean's 3 amendments), range minima E5.
  - X.lean: readCut, decX/decXV cut + fam 011110, decodeX P Ts, XTab.noNaN in XTab.ok, tabQueryExt/tabQueryC (test hook).
    Roots.lean: decTop/topTreeX (chunk top 1 / 01 cut / 00 record). Sound: XTab.ok_hdr; checkX_sound unchanged (cuts = explicit splits).
    grid_x.c: read_cut (both contexts), fam prefix, per-row sparse-table range minima (cache keyed by L object, lean_inc), rfg_x_tabq.
  - Tests X3: demoCut (end to end with s=3 cut), 120x120 cut tree (4 peels, 8 table cuts) + 1000 C/spec agree, mono-subtree cuts,
    demoTop (top with rule split + cut, mode A), RMQ vs tabScan 4x3000 (tiny, 120, vacuous copy, NaN table).
  - N6 audit 185 theorems (68 native_decide, Tests only); default lake build passes (4542 / audit). docs: DRAFT 3.
  - Next (lower priority): port math's real N=6 problem to XProb (parametrized goal constant), emit problemTextX.
- Stage 5 (item 4, 2:5x PM PST): the real N=6 problem as a Lean XProb.
  - RealFPGridN6/Problem6.lean (n6Prob (g : Goals), table6, box6, problemText6; not in the default roots), Problem6Rows.lean (4320 rows, generated),
    grid/n6/gen_problem6.py (rows + sample data; reads math's src read-only, cross-checks rows/box vs problem5.txt), grid/n6/EmitProblem6.lean.
  - grid/n6/n6.problem = byte-identical to math's data/problem5.txt (fnv 7f22e4c5bf7fbd96). Tests/Problem6.lean + Problem6Samples.lean:
    counts, goal bits (D2), header ok, xData fits, 14 sample points x (17 + 105 + 5) enclosures contain mpmath values.
  - N6 audit 198 theorems (78 native_decide, Tests only). Questions for math: /workspace/realfp-notes/n6mvs/questions-for-math.md


## Stage 6 (DRAFT 4 [D4]), 2026-12-12 PST
- Auto leaf: `auto 1` header flag (XProb.auto), 010 = auto at act = none (plain natural leaves, then tab leaves, problem order); flagged problem with ord>=2 atom invalid (XProb.autoValid). Spec (autoOK, checkX case, decX), C (xmeta 8th word, walkX branch), soundness (checkX_sound auto case, autoOK_cases), checkGridXT_eq still rfl. Tests XAuto.lean (C = spec on mutations/random with and without flag, demoA end to end, invalid_rejected, noflag_old, text_flag). Problem6: n6Prob g (auto) / problemText6 g sha (auto), default text byte-identical (fnv 7f22e4c5bf7fbd96); grid/n6/n6.auto.problem (fnv 13793bbb8e0081e6).
- Per-root depth: leavesD, openRootsD (+ leavesD_map, openRootsD_boxes), campaignLeavesD + campaign_soundXD, roots draft 2 (rootsTextD/parseRootsD); tests demoD, rootsD_roundtrip, roots_drafts_distinct, roots_are_openD.
- Real path: RealFPGridN6/RealPath.lean + grid/n6/RealPath.lean (lake lean). Results: table load 0.37 s, XData.build 0.5 s, rmq cache 0.1 s; s200_d3_cuts 100/100, 2.8 us/node; s200_d3_auto 100/100, 28 us/node; spec agrees 10/10 each; flips 9/9 rejected each; cuts.chunk decoded (topTreeX 0.7 s), openRootsD = cuts.open.f64/.depth bit for bit (46572 roots, depths 23-86); all 1161395 job depths match; 400 sampled jobs accepted, 38 us/record. Total run 42 s.
- Q1 decided: keep collar 3feffb0278c89d3d. Q3: rowsSource / rowsComment in Problem6, comment line in roots/chunks.
- Docs: N6-draft.md DRAFT 4, [D4] marks, new §3.6, §6.4, §12.
- Audit: N6 225 theorems, 96 native_decide (Tests only); default audits 4542 / 3994 pass; no sorry.



## Stage 7: full table-cell check (Roger approved 3:41 PM), 2026-12-12 PST
- Table tab_d2.table: sha256 (format digest) 9c8719bd…dadaa verified; header == hdr6 and TabHdr.ok.
- tab.py jobs (8 threads, 24-row blocks) + Lean checkTabRows per row (TabRun.lean), one pipeline instance, 15:44:02-16:11:00 PST.
- **PASS: 1200/1200 rows, 1,439,906 non-vacuous cells + 94 vacuous = 1,440,000; 0 failing cells.** Wall 1618 s, CPU 6039.6 s user + 958.0 s sys. Matches math's 7200 sampled job cells exactly.
- Evaluation only; the native_decide Rows modules / TabCert for the full table are not generated yet.
- Notes: docs/N6-tab-certificate.md, notes/tabcheck/ (logs, driver); jobs under /workspace/realfp-notes/n6mvs/tabcheck/jobs (not committed).

