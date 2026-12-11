# Certified optimization: MILP, convex QP/SOCP, nonlinear minima, Lyapunov

The pattern is the same throughout realfp: an **untrusted** solver (HiGHS, Clarabel, scipy,
Lean's own `#realfp_min` search) finds a certificate, and **Lean checks it**. A wrong or
stale certificate means the proof fails. It cannot produce a false theorem.

| Problem | Lean entry point | Certificate from | Check | Axioms |
|---|---|---|---|---|
| Mixed-integer LP | `realfp_milp` | `milp/realfp_milp.py` (B&B, HiGHS) | float: `native_decide`; exact: `decide +kernel` | float: + `Lean.ofReduceBool` (`Lean.trustCompiler`); exact: standard |
| Convex QP / SOCP | `realfp_qp` | `qp/realfp_qp.py` (Clarabel via cvxpy) | `native_decide` | + `Lean.ofReduceBool` (`Lean.trustCompiler`) |
| `min`/`max` of `f` over a box | `RealFP.NL.sInf_image_mem_Icc_of` + `realfp` / `realfp_sos` | `#realfp_min` estimate, SOS tool | kernel | standard |
| Hurwitz / Schur stability | `RealFP.Lyap.hurwitz_of_lyapunov` / `schur_of_stein` + `pos_def` | scipy Lyapunov solver | kernel | standard |
| Eigenvalue / singular value bounds | existing `realfp.eigenvalues`, `singular_values`, `pos_def`, `stability` ([LINALG](LINALG.md)) | numpy | see LINALG | see LINALG |

"Standard" means `propext`, `Classical.choice` and `Quot.sound` only. The axiom audits
(`AxiomAudit`, `AxiomAuditCore`) allow `native_decide` only in `RealFP.Examples.*` /
`RealFP.Demo.*`. Native-checked tests therefore live in `RealFP.Examples.MILPTests` and
`RealFP.Examples.QPTests`.

## Mixed-integer LP (`realfp_milp`)

`RatMILP` is a `RatLP` (box, `≤`/`=` rows, objective; `docs/LP.md`) plus a set of integer
variables. Its semantics are `inBox`, `feasible`, `integral`, `objVal`, `optVal` (`sSup` of
`c·x` over integral feasible points) and `minVal`.

The certificate (`realfp-milp-cert 1`) is a branch-and-bound tree, `split j k` (`x_j ≤ k` |
`x_j ≥ k+1`). Each leaf is an LP dual vector for its sub-box:

* a Neumaier–Shcherbina bound (float mode: binary64 duals with interval residuals, or exact
  mode: rational duals), or
* a Farkas certificate when the sub-box is infeasible.

The certificate also carries an optional integral incumbent `point` and its `value`. With an
integral objective a leaf closes once its bound is `< incumbent + 1`, so the theorem is an
exact `optVal = v`.

Soundness (`MILP/Basic.lean`): `le_of_checkF`/`le_of_checkQT`, `ge_of_check…`,
`infeasible_of_checkInf…`, `exists_of_checkPoint`, `optVal_mem`, `minVal_mem`, `optVal_eq`,
`minVal_eq`.

```lean
def knap30 : RatMILP := parseMILP (include_str "milpdata/knap30.milp")
theorem knap30_opt : knap30.optVal = 910 := by realfp_milp (cert := "milpdata/knap30.cert")
theorem parity_empty : ¬ ∃ x, parity.inBox x ∧ parity.feasible x ∧ parity.integral x := by
  realfp_milp (cert := "milpdata/parity.cert")
theorem knap10Q_opt : knap10Q.optVal = 92 := by
  realfp_milp (exact := true) (cert := "milpdata/knap10Q.cert")
```

Goal shapes: `optVal = v`, `minVal = v`, `optVal/minVal ∈ Set.Icc a b`, `∀ x, inBox → feasible
→ integral → objVal ≤ v` (or `≥`), and `¬ ∃ x, …` (infeasible). Without `(cert := …)` the
tactic runs the tool. Data format and tool: [milp/README.md](../milp/README.md).

Python and CLI:

```python
m = realfp.MILP(c=[...], A_ub=[...], b_ub=[...], bounds=(0, 1), integrality="all")
cert = m.certificate(sense="le")          # or "ge", "inf"; mode="exact"
m.verify(cert); m.prove(cert)             # Python re-check / Lean proof
```

```bash
realfp milp knap30.milp [--sense le|ge|inf] [--exact] [--prove]
```

Examples are in `Examples/MILP.lean`: knapsack with 10, 30 and 60 items, set cover with 30 and 60,
facility location, a mixed problem, and parity infeasibility, plus exact-mode variants. Tests are
in `Tests/MILPTest.lean` and `python/tests/test_milp.py`. Timings: knap30 (513 nodes) and knap60
(425 nodes) check in well under a second (native). Exact mode is meant for small trees.

## Convex QP and SOCP (`realfp_qp`)

`RatQP`: minimize `½xᵀPx + q·x` (`quad i j v` terms) subject to the LP part plus second-order
cones `‖A_k x + b_k‖₂ ≤ c_k·x + d_k`. Its semantics are `feasible`, `objVal` and `minVal`
(`sInf`).

The certificate (`realfp-qp-cert 1`) comes from Clarabel's duals. It contains the row multipliers
`y`, a centre `z ≈ -x*`, and cone multipliers `t`, `u`, with `‖u_k‖ ≤ t_k` checked **exactly
in ℚ**. It also contains a curvature bound `s` with `q(w) ≥ s‖w_S‖²` on a support set `sup`,
checked by interval Cholesky (`posDef_sub_of_lamMinGt`). Finally, `sq` lists the variables
bounded by completing the square, and an optional rational feasible `point` gives the upper end
of the enclosure.

Lean verifies a weak-duality lower bound with interval arithmetic: `ge_of_checkQP`,
`infeasible_of_checkInfQP`, `exists_of_checkPointQP` and `minVal_mem_of_check`, all in
`QP/Basic.lean` with standard axioms. The `native_decide` step only evaluates the checker.

```lean
theorem boxqp150_min : boxqp150.minVal ∈ Set.Icc (-249.0908 : ℝ) (-249.0907) := by
  realfp_qp (cert := "qpdata/boxqp150.cert")
theorem fermat6_min : fermat6.minVal ∈ Set.Icc (73.006121 : ℝ) 73.006122 := by
  realfp_qp (cert := "qpdata/fermat6.cert")          -- SOCP (Fermat–Weber, 6 points)
theorem discInf_empty : ¬ ∃ x, discInf.lp.inBox x ∧ discInf.feasible x := by
  realfp_qp (cert := "qpdata/discInf.cert")
```

Python and CLI:

```python
qp = realfp.QP(P=[[2, 1], [1, 2]], q=[-2, -4], A_ub=[[1, 1]], b_ub=[2], bounds=(0, 3),
               cones=[])                     # cones: [(A_k, b_k, c_k, d_k), ...]
cert = qp.certificate(); qp.verify(cert); qp.prove(cert)
```

```bash
realfp qp data.qp [--sense min|inf] [--no-point] [--prove]
```

Examples are in `Examples/QP.lean`: small, least squares, free variables, a 20-asset portfolio,
box QPs with 60 and 150 variables, a disc, Fermat–Weber, and an infeasible case. Tests are in
`Tests/QPTest.lean` and `python/tests/test_qp.py`. Timings: boxqp150 checks in 0.2 s, boxqp400
in about 0.9 s, and a dense 100-asset portfolio in about 1 s.

Limits:

* The objective must be convex. A nonconvex `P` gives `s < 0` only on its support, and the check
  fails.
* Free variables outside the support need exact stationarity.
* Precision is limited by binary64 duals. Enclosures are typically 1e-6 to 1e-8 relative.

## Nonlinear minima over a box (`realfp.enclose_min`)

This proves one Mathlib statement giving a two-sided enclosure:

```lean
sInf ((fun x : ℝ => x ^ 4 - x) '' Set.Icc 0 1) ∈ Set.Icc (-2953/6250) (-47247/100000)
sInf ((fun p : Fin 2 → ℝ => (fun x y => x^2 + y^2 - x*y + x) (p 0) (p 1)) ''
      Set.univ.pi ![Set.Icc (-1) 1, Set.Icc (-1) 1]) ∈ Set.Icc (-1667/5000) (-3333/10000)
```

`sSup` is used for `enclose_max`. The lemma `RealFP.NL.sInf_image_mem_Icc_of` (`NLOpt.lean`)
combines two facts:

* an **inner side**, `∀ x ∈ box, lo ≤ f x`, proved by `realfp` (branch and bound with interval
  and centred-form enclosures, kernel) or, for polynomials, by an **SOS certificate** under the
  box constraints (`realfp_sos`, exact, kernel), and
* an **outer side**, `∃ x ∈ box, f x ≤ hi`, a witness proved by `realfp`.

`RealFP.NL.exists_isMinOn_of` also gives a minimizer with value in `[lo, hi]` (by compactness).

```python
e = realfp.enclose_min("x**2 + y**2 - x*y + x", {"x": (-1, 1), "y": (-1, 1)}, digits=4)
e.proved, e.lo, e.hi, e.statement, e.lean_source
realfp.enclose_max("x*exp(-x)", {"x": (0, 3)}, digits=5)
realfp.enclose_min("x**4 - 3*x**2 + y**2 + x*y", {"x": (-2, 2), "y": (-2, 2)},
                   method="sos", digits=4)              # inner side by an SOS certificate
realfp.enclose_min(expr, box, lo=..., hi=...)           # your own bounds, no estimate
```

```bash
realfp enclose "x**4 - x" --var x=0:1 --digits 5 [--max] [--method sos] [--emit file.lean]
```

When `lo`/`hi` are missing, they come from Lean's untrusted `#realfp_min` estimate, rounded
outward to `digits` decimals. Tactic options (`depth`, `maxBoxes`, `precision`, `trust`) are
passed to `realfp`.

Timings: the 1-D, 2-D and SOS examples take 25–70 s end to end, mostly for the estimate.
`Examples/NLOpt.lean` checks in about 20 s. The 3-variable `x²+y²−xy+x+sin(yz)` example took
3.5 min, because the kernel-checked inner side is the bottleneck. Use `trust="native"` or the
grid tools (`interval_grid`, [GPU](GPU.md)) for larger boxes.

Limits:

* Boxes only (constraints: use QP/SOCP or SOS hypotheses).
* Tight enclosures in more than about 3 variables are slow in kernel mode.
* `method="sos"` needs a polynomial, and gives the best SOS bound for the chosen degree, which
  may be below the true minimum.

## Lyapunov / Stein stability (`realfp.lyapunov`)

`Lyapunov.lean` proves two theorems for any real `n × n` matrix, with standard axioms:

* `RealFP.Lyap.hurwitz_of_lyapunov`: if `P ≻ 0` and `-(AᵀP + PA) ≻ 0`, then every complex
  eigenvalue `μ` of `A` has `μ.re < 0`.
* `RealFP.Lyap.schur_of_stein`: if `P ≻ 0` and `P - AᵀPA ≻ 0`, then `‖μ‖ < 1`.

The eigenvalue statement is `Module.End.HasEigenvalue (Matrix.toLin' (A.map (↑))) μ`. The proof
splits a complex eigenvector into real and imaginary parts and uses the real quadratic forms.

`realfp.lyapunov(A, kind="hurwitz"|"schur", P=None)` works in three steps:

1. Python (scipy `solve_continuous_lyapunov` / `solve_discrete_lyapunov`) finds `P`. Python
   rounds it to rationals and pre-checks `P ≻ 0` and `Q ≻ 0` by exact `LDLᵀ`.
2. Lean proves `P ≻ 0` and `Q ≻ 0` with `pos_def` (exact congruence, kernel), and checks the
   identity `Q = -(AᵀP+PA)` over `ℚ` by `decide +kernel`, then casts it to `ℝ`.
3. The theorem above gives the conclusion. `Result.extra["P"]` holds the certificate.

```python
realfp.lyapunov([[0, 1, 0], [0, 0, 1], [-6, -11, -6]])               # Hurwitz
realfp.lyapunov([["0.5", "0.4"], ["-0.3", "0.6"]], kind="schur")
```

```bash
realfp lyapunov -- "-1,2;0,-3" [--kind schur]
```

Timings (kernel, end to end): 2×2–3×3 about 5–8 s, 4×4 9 s, 6×6 17 s, 8×8 34 s, 10×10 70 s.
Examples are in `Examples/Lyapunov.lean` and tests in `python/tests/test_lyapunov.py`.

Limits:

* Only strict (asymptotic) stability is covered. A marginally stable `A` has no certificate.
* Larger `n` grows roughly cubically in the `pos_def` and cast steps.

For **eigenvalue and norm bounds**, the existing tools still apply ([LINALG](LINALG.md)):

* `realfp.eigenvalues` (symmetric enclosures),
* `realfp.singular_values` (`σ_max < u`, `σ_min > l`, i.e. operator-norm bounds),
* `realfp.pos_def`, and
* `realfp.stability` (`hurwitz`, `schur`, spectral radius, `max Re λ`, by eigen-certificates
  under `native_decide`).

`lyapunov` is the kernel-checked alternative for stability.

## Files

```
RealFPMathlib/RealFPMILP.lean, RealFPQP.lean       precompiled checkers (lean_lib RealFPLPNative)
RealFPMathlib/RealFPMathlib/MILP/{Basic,Tactic}.lean
RealFPMathlib/RealFPMathlib/QP/{Basic,Tactic}.lean
RealFPMathlib/RealFPMathlib/NLOpt.lean, Lyapunov.lean
RealFPMathlib/RealFPMathlib/Examples/{MILP,QP,NLOpt,Lyapunov}.lean (+ milpdata/, qpdata/)
RealFPMathlib/RealFPMathlib/Tests/{MILPTest,QPTest}.lean
milp/, qp/                                          search tools (untrusted)
python/src/realfp/{milp,qp,nlopt,lyapunov}.py       Python API; CLI: milp, qp, enclose, lyapunov
```
