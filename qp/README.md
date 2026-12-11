# realfp-qp: certified bounds for convex QPs and SOCPs

`realfp_qp.py` solves a convex quadratic / second-order cone program with Clarabel (through
cvxpy) and writes a certificate that Lean re-checks (`RealFP.QP.checkQP`, `native_decide`;
tactic `realfp_qp`). Nothing here is trusted. See `docs/Optimization.md`.

```
python3 realfp_qp.py data.qp [--sense min|inf] [--no-point] [-o CERT]
python3 realfp_qp.py data.qp --check CERT          # Python re-check (Lean is the judge)
python3 gen_qp.py portfolio|fermat|boxqp N SEED    # test problems
./test_tool.sh [python]                            # smoke tests (needs cvxpy, clarabel)
```

Data (`realfp-qp-data 1`): the `realfp-lp-data 1` lines (`vars`, `box`/`boxall`/`free`, `row`,
`obj`) plus `quad i j v` (adds `v x_i x_j` to the objective), `soc d j:a ...` (a cone whose right
side is `Σ a x_j + d`) and `socrow b j:a ...` (a component `Σ a x_j + b` of its left side).
The objective is minimized and must be convex.

Certificate (`realfp-qp-cert 1`): `bound` (rational lower bound), `s` (curvature: `q(w) ≥ s‖w_S‖²`
on the support `sup`), binary64 `y` (rows), `z` (centre ≈ `-x*`), `t` and `u k` (cone multipliers,
`‖u_k‖ ≤ t_k` checked exactly), `sq` (variables whose residual is bounded by completing the
square instead of the box), and an optional exactly feasible `point` with `value ≥ f(point)`.
