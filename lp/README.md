# realfp-lp: exact LP certificates

`realfp_lp.py` finds the rational multipliers that the `realfp_lp` tactic checks in Lean
(see [docs/LP.md](../docs/LP.md)). Python 3 standard library only.

```bash
python3 realfp_lp.py tests/box.problem          # certificate on stdout
python3 realfp_lp.py PROBLEM -o CERT            # or to a file
./test_tool.sh                                  # problem files and randomized unit tests
python3 gen_bench.py 50 50 lp50 > LP50.lean     # the 50 × 50 benchmark (Examples/LP50.lean)
```

`tests/*.problem` must get a certificate, `tests/*.fail` must not (the tool explains why:
best bound and a point attaining it, or unboundedness).
