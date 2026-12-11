# realfp-milp: branch-and-bound certificates for mixed-integer LPs

`realfp_milp.py` finds the tree certificates that the `realfp_milp` tactic checks in Lean
(see [docs/Optimization.md](../docs/Optimization.md)). Standard library only; with scipy it
uses HiGHS for the node LPs and scipy's MILP solver for the starting incumbent (recommended for
anything but tiny problems).

```bash
python3 realfp_milp.py tests/knap10.milp                  # max c·x: tree + incumbent on stdout
python3 realfp_milp.py tests/setcover.milp --sense ge     # min c·x
python3 realfp_milp.py tests/infeas.milp --sense inf      # no integral feasible point
python3 realfp_milp.py tests/knap10.milp --mode exact     # rational leaf duals (decide +kernel)
python3 realfp_milp.py DATA --check CERT                  # re-check a certificate
./test_tool.sh [python]                                   # smoke tests
python3 gen_milp.py knapsack 30 1 > knap30.milp           # random instances (knapsack,
                                                          # setcover, facility)
```

Data (`realfp-milp-data 1`): the lines of `realfp-lp-data 1` (`vars`, `box`, `boxall`, `free`,
`row le|eq`, `obj`) plus `int j j …` or `intall`. The search is a depth-first branch and bound on
the most fractional integer variable; each leaf gets the LP duals of its sub-box (Neumaier–
Shcherbina bound, or a Farkas certificate when the sub-box is infeasible). With an integral
objective (integer coefficients on integer variables) a leaf is closed once its certified bound
is `< incumbent + 1`, so the certified bound is the exact optimum. Otherwise leaves are closed
at `incumbent + gap·(1 + |incumbent|)` (`--gap`, default `1e-9`) and the certified bound is the
largest leaf bound rounded up to a short decimal.
