# paper/bench

Inputs and raw logs of benchmark runs made on 2026-11-25 while writing the paper.

- `goals-kn/`: kernel-vs-native goals (`*_kernel.lean`, `*_native.lean`, `base.lean`); results
  in `kernel-vs-native-2026-11-25.txt`.
- `goals-floatlib/`: problems for the FloatLib comparison (these files import FloatLib, not
  realfp); results in `floatlib-shared-*.txt`, and the realfp side in
  `realfp-shared-2026-11-25.txt`.
- `KernelCellRealfp.lean`, `kernel-*.log` / `.md`: kernel reduction measurements.

**`maxHeartbeats 0`.** 52 of the 55 `.lean` files here start with `set_option maxHeartbeats 0`. The
runs time each file, and a heartbeat limit could abort the slow side of a comparison instead of
timing it. The files are kept exactly as they were run, so the recorded numbers stay
reproducible; they are not part of any build or CI job.
