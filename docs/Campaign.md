# Long searches: crash-safe files, resume, campaigns

realfp's many-box proofs (`interval_grid`, the `realfp-grid` tool, [docs/GPU.md](GPU.md)) can
run for hours or days. This page describes the parts of the tool that make long runs safe to
kill, resume, move between machines, and audit. The ideas come from the certified four-squares
search in `schlafly1/sphere-packing` (`programs/squares_cert/`, `lean/FourSquares/Tree.lean`),
adapted to realfp's certificates.

Nothing on this page is part of the trust base. The files are checked by Lean
(`native_decide` on the C checker) whatever their history; the hashes, locks and journals only
make sure that a crash, a full disk or two writers cannot leave a corrupt file that wastes a
long Lean build, and that an audit can see exactly which files were used.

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
   cache key for format-4 goals), and the tree is decoded exactly as the Lean checker decodes it
   (split variable, binary64 midpoints, leaf kinds, atom indices, monotonicity faces). It reports
   the number of splits, leaves (natural, centred, second order), monotonicity nodes, jobs, open
   leaves and the maximum depth. A tree that runs past the end of its hex digits is rejected:
   the checker would read the missing bits as zeros (leaves), so this is how a truncated
   unsealed file is detected.
3. With `--replay`: every leaf test and monotonicity test is re-run with the tool's CPU
   arithmetic, the same tests as the checker (elementary functions use libm widened by 4 ulp, so
   the replay can only be stricter than the checker).

Exit codes: 0 valid and complete, 1 valid with open leaves (campaign chunks), 3 rejected, 2
usage or I/O errors. It handles single certificates (formats 1–4), split certificates
(formats 1–3) and campaign chunk files (format 4).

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
