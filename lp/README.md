# realfp-lp: exact and floating-point LP certificates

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

**Float mode (phase 2).** A file starting with `realfp-lp-data 1` (box-bounded LP data) gets
binary64 duals and a rigorous Neumaier–Shcherbina bound (`realfp-lpf-cert 1`), re-checked in
Lean by `native_decide`. HiGHS (via scipy) is used when installed; otherwise a built-in
bounded-variable float simplex (standard library only).

```bash
python3 gen_float_bench.py 500 500 10 5 > lp500.lp   # = RealFP.LP.F.randomLP 500 500 10 5
python3 realfp_lp.py lp500.lp -o lp500.cert          # upper bound (--sense ge: lower bound)
python3 realfp_lp.py tests/infeasible12.inf.lp --sense inf
python3 realfp_lp.py lp500.lp --solver simplex       # force the built-in solver
```

**lp2.** Data may use `-inf` / `inf` bounds and `free j`; the float bound then needs a sign on
each one-sided reduced cost (the tool re-solves with perturbed costs to get it). Exact point
certificates (`realfp-lpp-cert 1`):

```bash
python3 realfp_lp.py tests/halfline2.lp --sense feas       # a feasible point x
python3 realfp_lp.py tests/halfline2.lp --sense opt        # an optimal point (value line)
python3 realfp_lp.py tests/halfline2.lp --sense encl       # point + dual: opt ∈ [a, b]
python3 realfp_lp.py tests/free3.unb.lp --sense unb        # point x0 + ray d (unb-min: below)
python3 realfp_lp.py tests/free3.unb.lp --sense unb --check c.cert   # exact re-check
python3 realfp_lp.py goal.problem --sense point            # a point for a hypothesis system
```

`tests/*.unb.lp` must get a ray, every other `tests/*.lp` a feasible point;
`tests/test_points.py` tests the point and ray checks (including rejected certificates).

`tests/*.lp` must get a bound, `tests/*.inf.lp` an infeasibility certificate;
`tests/test_float.py` compares the bounds with exact optima.

### Interval data, batches, split trees

See `docs/LP.md` ("Interval data, batches and split trees").

```bash
python3 widen_lp.py data.lp --rel 1e-12 -o wide.lp           # interval data [lo,hi]
python3 realfp_lp.py --batch a.lp b.lps -o all.certs         # one process, concatenated certs
python3 realfp_lp.py --batch leaves.lps --out-dir certs --duals my_duals.txt
python3 realfp_lptree.py data.lp --auto -o t.lpt             # linear split tree (bisection)
python3 realfp_lptree.py data.lp --check t.lpt
```

`tests/test_kepler.py` tests intervals, trees and the API.
