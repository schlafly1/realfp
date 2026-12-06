# Verified ODE enclosures

*On `main`, not yet in a release.*

Given a first-order system `x' = f(t, x)`, `x ∈ ℝⁿ`, an initial box for `x(t₀)` and a time `t₁`, the
checker proves bounds on `x(t₁)` — and on `x(t)` for **all** `t ∈ [t₀, t₁]` — for **every**
solution, as a theorem about Mathlib's `HasDerivAt`:

```lean
theorem RealFP.ode_sound {fs : List IExpr} {ord iters : Nat} {t0 : ℚ} {bs0 : List (ℚ × ℚ)}
    {ts : List ℚ} {t1 : ℚ} {goal tube : List (ℚ × ℚ)}
    (h : odeCheck fs ord iters t0 bs0 ts t1 goal tube = true) {n : ℕ} (hn : fs.length = n)
    (x : ℝ → Fin n → ℝ)
    (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : ∀ i : Fin n, bs0[i].1 ≤ x t0 i ∧ x t0 i ≤ bs0[i].2) :
    (∀ i : Fin n, goal[i].1 ≤ x t1 i ∧ x t1 i ≤ goal[i].2) ∧
    (tube ≠ [] → ∀ t ∈ Icc t0 t1, ∀ i : Fin n, tube[i].1 ≤ x t i ∧ x t i ≤ tube[i].2)
```

No existence is claimed and none is needed (the statement is about any differentiable `x`);
no Lipschitz condition is used. Systems are written as `fs : List IExpr` over the variables
`var 0 = t`, `var (i+1) = xᵢ` (the same expression language as `interval`, including `exp`, `sin`,
`cos`, `sqrt`, `log`, …, and registered extension functions). `f` must be differentiable on the
boxes used for the second-order step (the checker verifies this with `domOK`); otherwise it uses
the first-order step only.

## User guide

This is the short path through the rest of the page. Every Lean snippet below is taken from
[`Examples/ODEGuide.lean`](../RealFPMathlib/RealFPMathlib/Examples/ODEGuide.lean) (compiled and in
the axiom audit) or from one of the other `Examples/ODE*.lean` files named next to it. The one
exception is the general `exists_unique` statement in section 5, which is the statement of those
theorems with the example's names replaced by variables.

### 1. State the system

A system is `fs : List IExpr`, one right-hand side per component. In `fs[i]`, `var 0` is the time `t`
and `var (j+1)` is `xⱼ`. `IExpr` has `rat q`, `add`, `sub`, `mul`, `neg`, `pow e n` (natural `n`),
`div`, `sqrt`, `exp`, `sin`, `cos`, … The high-order checkers (`lohCheckP`, `lohCheckPD`,
`tmCheckP`, splits and cuts) accept **polynomial fields only**: `var`, `rat`, `+`, `-`, `·`,
negation and natural powers (anything else makes the check return `false`). Transcendental
fields go through `odeCheck`, `lohCheck` or `lohCheckV` (above), which are slower and lower order.

```lean
/-- `x' = x (1 - x)`; `var 0` is `t`, `var 1` is `x`. -/
def logFs : List IExpr := [.mul (.var 1) (.sub (.rat 1) (.var 1))]
```

A second-order equation `y'' = g(t, y, y')` is `ode2Fs g`, the system for `(y, y')`:

```lean
/-- `y'' = -y - y³` as a first-order system for `(y, y')`. -/
def duffFs : List IExpr := ode2Fs (.neg (.add (.var 1) (.pow (.var 1) 3)))
```

Other systems: `hoFs` (harmonic oscillator), `vdpFs` (Van der Pol, `μ = 1`), `pendFs`,
`lorenzFs` (all in `Examples/ODELohner.lean`).

The problem data are exact rationals: the initial box `bs0 : List (ℚ × ℚ)` (one `(lo, hi)` per
component; a point is `(a, a)`), the time interval `[t₀, t₁]`, and the **goal** box that must contain
`x(t₁)`. A **tube** is a box that must contain `x(t)` for all `t ∈ [t₀, t₁]`; it is required for
existence and uniqueness (below). The step sizes are `hs = dyadicSteps H J = [H, H/2, …, H/2^J]`;
`t₁ − t₀` must be a multiple of `H/2^J`.

### 2. Choose a checker

| situation | checker (`Interval64.KF`) | certificate | kernel? |
|---|---|---|---|
| point or small box, polynomial field, moderate length | `lohCheckP fs p t0 hs bs0 cs t1 goal tube` | `List LStepV`, search `lohSearchP`, elaborator `loh_certP%` | **yes** |
| the same, long or chaotic runs (floor `~1e-15`) | `lohCheckPD` | `List LStepV`, search `lohSearchPD` | native only |
| the same, goal below `1e-15` (double-double output) | `lohCheckPQ`, `lohSplitCheckPQ` | as `lohCheckPD` (`lohSearchPD`, `lohSplitSearchPD`) | native only |
| Taylor models with double-double coefficients and goal | `tmCheckPD`, `tmTreeCheckD`, `tmTreeSplitCheckD`, `tmSplitCheckD` | as `tmCheckP` / `tmTreeCheck` / … (searches `tmSearchD`, `tmCutSearchD`, `tmSplitSearchD`) | native only |
| wide initial box (the nonlinear terms wrap in a box) | `tmCheckP fs p M t0 hs bs0 cs t1 goal tube` (Taylor model, degree `M`) | `List TStepV`, search `tmSearch` | native only |
| a wide box that still blows up | `lohSplitCheckP`, `lohSplitCheckPD`, `tmSplitCheck` (initial-box splits, `splitCheck`) | `SplitCert (List LStepV)` / `SplitCert (List TStepV)`, searches `lohSplitSearchP`, `lohSplitSearchPD`, `tmSplitSearch`, elaborator `loh_splitP%` | `lohSplitCheckP` yes, others native |
| the Taylor model's own remainder grows | `tmTreeCheck fs p M t0 hs bs0 tr t1 goal tube` (domain cuts in the middle of the run) | `TmTree`, search `tmCutSearch` | native only |
| cuts and initial splits together | `tmTreeSplitCheck fs p M t0 hs bs0 cert t1 goal tube` | `SplitCert TmTree` | native only |
| transcendental field, or a first try | `odeCheck`, `lohCheck`, `lohCheckV` (above) | | `odeCheckC`, `lohCheck` with a cert: yes |

A rule of thumb that matches the measurements below: start with `lohCheckP` (order 8–16); if the
enclosure is wide because the initial box is wide, use `tmCheckP` (degree 3–4); if a single Taylor
model fails (a wide box and a long time), cut it: `tmTreeCheck` with `tmCutSearch`, or an
initial split (`tmSplitCheck`); if you need a floor below `1e-11` on a chaotic system, use
`lohCheckPD`, and `lohCheckPQ` (same certificate) for a goal below `1e-15`. The double-double
Taylor-model checkers do not make wide-box enclosures narrower (see "Double-double Taylor models"
below); use them for a narrow box or a point with a goal below `1e-15`. Splitting multiplies the work by the number of leaves but each leaf is independent
(see "Running time" below).

### 3. Run the search, pick the goal, check

The searches are ordinary (untrusted) Lean functions. They return a certificate; the checker
re-computes everything from it and only accepts if every inclusion holds. A bad parameter makes the
check fail (return `false`), never a wrong theorem. To pick a goal, print the box the search ends
in and round it outward:

```lean
/-- Decimal view of a rational box. -/
def showBox (b : List (ℚ × ℚ)) : List (Float × Float) :=
  b.map fun p => (Float.ofInt p.1.num / p.1.den.toFloat, Float.ofInt p.2.num / p.2.den.toFloat)

-- `#eval showBox (ratBox (tmSearch duffFs 12 4 1 8 0 1 duffSteps 1e-14 duffBox 10000).getLast!.2.2.1)`
-- prints the box the search ends in; round it outward to get `duffGoal`. For a split or cut
-- certificate use `splitHull` / `tmTreeHull`.
#eval showBox (splitHull (·.2.2.1) duffSplit)
#eval showBox (tmTreeHull duffTree (duffBox.map fun _ => KI.ofRat 0))
```

(`lake lean` loads the compiled C kernels; plain `lean` does not.) Search parameters:

| name | meaning |
|---|---|
| `p` | Taylor order of a step (8–16 for `lohCheckP`, 12 for Taylor models; 24–28 with `lohCheckPD`) |
| `M` | Taylor-model degree in the initial-box variables (3–4; terms above `M` go into the remainder) |
| `mode` | `1` = Gram–Schmidt (QR) Lohner matrix (use this), `0` = midpoint Jacobian |
| `iters` | iterations of the a priori box search per step (`8`) |
| `t0`, `t1` | start and end time (`ℚ`) |
| `hs` | step sizes, `dyadicSteps H J`; the search takes the largest one that works, so `H` is the maximum step and `H/2^J` the minimum |
| `tol` (`Float`) | a step is shrunk when its remainder box is wider than `tol·h` (`1e-10` to `1e-14` for `lohSearchP`/`tmSearch`, down to `1e-26` with `lohSearchPD`) |
| `bs0` | initial box |
| `maxSteps` | give up after this many steps (e.g. `100000`) |
| `wmax` (`Float`; splits) | a leaf is accepted when it reaches `t₁` with every final width `≤ wmax` |
| `wcap` (`Float`; splits, cuts) | a run is abandoned at the first step whose box is wider than `max wmax wcap` (splits) or `wcap` (cuts). Intermediate boxes may grow past `wmax` as long as the end is narrow |
| `smode` (splits) | `0` = a rejected run bisects the initial box along its widest coordinate and restarts both halves from `t₀`; `1` = time re-splitting (sound, but not useful in practice, see the split measurements) |
| `depth` (splits, cuts) | at most this many nested splits (`splitSearch`) or cuts per path (`tmCutSearch`) |
| `rlim0`, `grow` (cuts) | cut before a step when the remainder width `|A·R|` exceeds `rlim`; after a cut `rlim := max(rlim, |A·R|)·grow`. `rlim0 = 1e-30` cuts at once, i.e. an initial split in `u` (as in `duffTree`); the benchmarks below used `rlim0 = 1e-9`, `grow 8`, `depth 4` for Van der Pol `0.5` and `rlim0 = 1e-4`, `grow 4`, `depth 4` for `0.1` to `t = 10` |

There is no thread-count parameter. The searches are single-threaded. In compiled code
(`native_decide`) the two halves of every split node (`splitCheck`) and cut node (`tmTreeGo`) are
**checked in parallel** (`parAnd`, a `Task.spawn`): the number of cores is the only knob. It is
`a && b` by `rfl` (`parAnd_eq`), so the kernel and all proofs see an ordinary conjunction.

### 4. Kernel mode or `native_decide`

- **Kernel mode** (`decide +kernel`): the certificate is a literal (`loh_certP%` for `lohCheckP`,
  `loh_splitP%` for `lohSplitCheckP`, `loh_certV%`, `loh_cert%`, `ode_cert%` for the lower-order
  checkers). The search runs natively at elaboration time; the kernel checks the literal. The theorem
  depends on `propext`, `Classical.choice`, `Quot.sound` only. Practical for polynomial fields and tens
  to a few hundred steps.
- **`native_decide`**: the search runs inside the checked term and the compiled checker evaluates it.
  The theorem additionally depends on `Lean.ofReduceBool` and trusts the compiler and the C kernels (and,
  for the parallel checks, the Lean task runtime); see [SOUNDNESS.md](SOUNDNESS.md). Needed for
  `tmCheckP`, `lohCheckPD` and everything built on them, for transcendental fields, and for long runs.
  Use it only in examples and downstream projects that accept that trust; the library itself uses it
  in `Examples/` and `Demo` only.

Kernel mode, `x' = x (1 - x)` from `[0.30, 0.35]` to `t = 1`:

```lean
def logBox : List (ℚ × ℚ) := [(3 / 10, 7 / 20)]
def logGoal : List (ℚ × ℚ) := [(537 / 1000, 597 / 1000)]
def logTube : List (ℚ × ℚ) := [(0, 1)]

/-- Order 8, steps `1/4, 1/8, 1/16, 1/32`, certificate inserted by `loh_certP%`. -/
theorem log_check : lohCheckP logFs 8 0 (dyadicSteps (1 / 4) 3) logBox
    (loh_certP% logFs 8 1 8 0 1 (dyadicSteps (1 / 4) 3) 1e-10 logBox 100) 1 logGoal logTube =
    true := by
  decide +kernel

theorem log_lip : lipOK logFs 0 1 logTube 2 2 = true := by
  decide +kernel
```

`lipOK fs t0 t1 tube M L` checks the Lipschitz data needed for uniqueness: every `fᵢ` is bounded by
`L` and every `∂fᵢ/∂xⱼ` by `M` on `[t0, t1] × tube`. Take any `M`, `L` that make it return `true`
(`Interval64.KF.lipFind fs t0 t1 tube` is an untrusted helper that returns the smallest powers of two `(M, L)` that `lipOK` accepts; it gives `(1, 1)` for `logTube`).

Native mode, Taylor model for `y'' = -y - y³` from `[0.9, 1.1] × [-0.1, 0.1]`:

```lean
def duffBox : List (ℚ × ℚ) := [(9 / 10, 11 / 10), (-1 / 10, 1 / 10)]
def duffGoal : List (ℚ × ℚ) := [(13 / 100, 34 / 100), (-140 / 100, -100 / 100)]
def duffTube : List (ℚ × ℚ) := [(-2, 2), (-2, 2)]
def duffSteps : List ℚ := dyadicSteps (1 / 20) 6

/-- Order 12, degree 4, search inside the checked term. -/
theorem duff_check : tmCheckP duffFs 12 4 0 duffSteps duffBox
    (tmSearch duffFs 12 4 1 8 0 1 duffSteps 1e-14 duffBox 10000) 1 duffGoal duffTube = true := by
  native_decide

theorem duff_lip : lipOK duffFs 0 1 duffTube 16 16 = true := by
  decide +kernel
```

With a domain cut and with an initial-box split (same goal, same tube, same `duff_lip`):

```lean
/-- Taylor-model tree: at most one cut per path (`depth = 1`), `rlim0 = 1e-30` cuts at once. -/
def duffTree : TmTree :=
  tmCutSearch duffFs 12 4 1 8 0 1 duffSteps 1e-14 duffBox 10000 1 1e-30 4 1e3

theorem duff_cutCheck : tmTreeCheck duffFs 12 4 0 duffSteps duffBox duffTree 1 duffGoal duffTube =
    true := by
  native_decide

/-- Initial-box split: leaves are Taylor-model runs, `wmax = 1/4`, `wcap = 1/2`, `smode = 0`, `depth = 2`. -/
def duffSplit : SplitCert (List TStepV) :=
  tmSplitSearch duffFs 12 4 1 8 0 1 duffSteps 1e-14 duffBox 10000 0.25 0 2 0.5

theorem duff_splitCheck : tmSplitCheck duffFs 12 4 0 duffSteps duffBox duffSplit 1 duffGoal
    duffTube = true := by
  native_decide
```

Here the single model ends in `[0.1336, 0.3337] × [-1.3988, -1.0044]`, and both the cut and the
split (2 leaves) in `[0.1371, 0.3240] × [-1.3941, -1.0124]`.

### 5. The theorems you get

Each checker has a soundness theorem (every solution, no existence claimed) and an
existence-and-uniqueness theorem (needs a non-empty `tube`, `lipOK`, and a point `x0` of the box):

| checker | sound | `exists_unique` |
|---|---|---|
| `odeCheck`, `odeCheckC` | `ode_sound`, `odeC_sound` | — |
| `lohCheck` | `loh_sound` | — (uniform steps; use `lohCheckV` with one step size) |
| `lohCheckV` | `lohV_sound` | `lohV_exists_unique` |
| `lohCheckP` | `lohP_sound` | `lohP_exists_unique` |
| `lohCheckPD` | `lohPD_sound` | `lohPD_exists_unique` |
| `tmCheckP` | `tmP_sound` | `tmP_exists_unique` |
| `lohSplitCheckP`, `lohSplitCheckPD`, `tmSplitCheck` | `lohSplitP_sound`, `lohSplitPD_sound`, `tmSplit_sound` | `lohSplitP_exists_unique`, `lohSplitPD_exists_unique`, `tmSplit_exists_unique` |
| `tmTreeCheck` | `tmTree_sound` | `tmTree_exists_unique` |
| `tmTreeSplitCheck` | `tmTreeSplit_sound` | `tmTreeSplit_exists_unique` |
| `lohCheckPQ`, `lohSplitCheckPQ` | `lohPQ_sound`, `lohSplitPQ_sound` | `lohPQ_exists_unique`, `lohSplitPQ_exists_unique` |
| `tmCheckPD`, `tmSplitCheckD` | `tmPD_sound`, `tmSplitD_sound` | `tmPD_exists_unique`, `tmSplitD_exists_unique` |
| `tmTreeCheckD`, `tmTreeSplitCheckD` | `tmTreeD_sound`, `tmTreeSplitD_sound` | `tmTreeD_exists_unique`, `tmTreeSplitD_exists_unique` |

All of them use `propext`, `Classical.choice`, `Quot.sound` only (the `native_decide` theorems in the
examples add `Lean.ofReduceBool` through the check, not through the soundness proof). The
`exists_unique` statement, for `x0` in the initial box (`InRatBox x0 bs0`), is

```lean
∃ x : ℝ → Fin n → ℝ, x t0 = x0 ∧
  (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t) ∧
  InRatBox (x t1) goal ∧ (∀ t ∈ Icc (t0 : ℝ) t1, InRatBox (x t) tube) ∧
  ∀ y : ℝ → Fin n → ℝ, (∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt y (odeField fs t (y t)) t) →
    y t0 = x0 → EqOn y x (Icc (t0 : ℝ) t1)
```

and is used as in the examples (one line of `exists_unique`, one of `simpa`):

```lean
theorem log_exu (x0 : Fin 1 → ℝ) (hx0 : InRatBox x0 logBox) :
    ∃ x : ℝ → Fin 1 → ℝ, x 0 = x0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (odeField logFs t (x t)) t) ∧
      InRatBox (x 1) logGoal ∧ (∀ t ∈ Icc (0 : ℝ) 1, InRatBox (x t) logTube) ∧
      ∀ y : ℝ → Fin 1 → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (odeField logFs t (y t)) t) →
        y 0 = x0 → EqOn y x (Icc (0 : ℝ) 1) := by
  have h := lohP_exists_unique log_check (by simp [logTube]) log_lip (n := 1) rfl x0 hx0
  simpa using h
```

For the Taylor-model, cut and split checkers the line is
`tmP_exists_unique duff_check …`, `tmTree_exists_unique duff_cutCheck …`,
`tmSplit_exists_unique duff_splitCheck …` with the same arguments (`(by simp [duffTube]) duff_lip
(n := 2) rfl x0 hx0`). If you only want the enclosure (a solution given by hypothesis, no tube),
use the `_sound` theorem, as `lorenz_T10` does in `Examples/ODEPoly.lean`.

### 6. Worked examples

| theorem | file | what | mode |
|---|---|---|---|
| `log_exu` | `Examples/ODEGuide.lean` | logistic equation, box `[0.30, 0.35]`, `t = 1`, unique solution | kernel |
| `duff_exu`, `duff_cut_exu`, `duff_split_exu` | `Examples/ODEGuide.lean` | Duffing from a box of side `0.2` to `t = 1`: single Taylor model, one domain cut, one initial split | native |
| `sq_split_exu` | `Examples/ODESplit.lean` | `x' = x²`, `x₀ ∈ [1/4, 1/2]`, `t = 1`: 3 pieces by `loh_splitP%`; `x(1) ∈ [0.333, 1.001]` | kernel |
| `vdp_split_exu` | `Examples/ODESplit.lean` | Van der Pol from `[1.75, 2.25] × [-0.25, 0.25]` to `t = 1`, 64 `lohCheckP` leaves; `x(1) ∈ [1.082, 1.873] × [-1.043, -0.625]` | native |
| `vdp_cut_exu` | `Examples/ODETMCut.lean` | Van der Pol from `[1.95, 2.05] × [-0.05, 0.05]` to `t = 1`, one Taylor-model cut; `[1.4296, 1.5856] × [-0.8203, -0.7420]` | native |
| `vdp_exuTM`, `ho_exuTM` | `Examples/ODETM.lean` | Taylor models: Van der Pol (same box, single model, `[1.4295, 1.5868] × [-0.8204, -0.7400]`), harmonic oscillator to `t = 10` | native |
| `harmonic_exuP`, `lorenz_T10`, `lorenz_exu10` | `Examples/ODEPoly.lean` | `lohCheckP`: `cos 1`, `sin 1` to `1e-9` (kernel); Lorenz at `t = 10` to `3e-5` | kernel / native |
| `lorenz_exuD2` | `Examples/ODEPoly128.lean` | `lohCheckPD`: Lorenz at `t = 2` to `1e-13` | native |
| `lorenz_exuQ1`, `vdp_exuTMD` | `Examples/ODE128.lean` | `lohCheckPQ`: Lorenz at `t = 1` to `1e-24` (the binary64 box of `lohCheckPD` cannot, `lorenz_checkPD_floor`); `tmCheckPD`: `vdp_exuTM` again | native |
| `exp_one_bounds`, `cos_sin_one`, `pendulum_T3`, `vanderpol_T3`, `cos_sin_one_9`, `pendulum_T10`, `vanderpol_T10`, `lorenz_T1` | `Examples/ODE.lean`, `ODELohner.lean` | the lower-order checkers, transcendental fields | kernel / native |

The split and cut examples are the template for long runs: copy `vdp_split_exu` for `lohCheckP`
leaves, `vdp_cut_exu` for a tree.

### 7. Running time and widths

Order 12, `hs = dyadicSteps H 6`, compiled, wall-clock search + check, on a shared 8-core box (times
vary by about 2×). "Hull" is the hull of sampled trajectories, a lower bound for any enclosure.
Full tables, with the baselines and the failures, are in the "measurements" sections below.

| system, box side, `t₁` | method | widths | hull | search + check |
|---|---|---|---|---|
| Van der Pol `(2, 0)`, 0.1, 2 | one Taylor model, `M = 4` | 0.351, 0.367 | 0.338, 0.350 | 1.5 + 1.5 s |
| Van der Pol, 0.1, 10 | 16 leaves (cuts), `rlim0 = 1e-4`, grow 4 | 0.0151, 0.378 | 0.0107, 0.360 | 29 + 16 s |
| Van der Pol, 0.5, 5 | 16 leaves (cuts), `rlim0 = 1e-9`, grow 8 | 1.46, 1.73 | 1.26, 1.19 | 17 + 15 s |
| Lorenz `(15, 15, 36)`, 1e-2, 2 | one Taylor model, `M = 3` | 0.0817, 0.108, 0.129 | 0.0809, 0.106, 0.128 | about 1 min each |
| Lorenz, 1e-2, 2 | 2 leaves (one cut), `M = 3` | 0.0814, 0.107, 0.128 | 0.0809, 0.106, 0.128 | 43 + 29 s |
| Lorenz, 1e-2, 3 | 4 leaves (cuts, depth 2) | 1.50, 2.10, 2.72 | 1.47, 2.01, 2.69 | 83 + 53 s |
| Lorenz, 1e-3, 6 | one Taylor model | 1.16, 1.85, 1.54 | 1.09, 1.71, 1.50 | 106 + 65 s |
| Lorenz `(15, 15, 36)` point, 10 | `lohCheckP`, `p = 16` | 2.5e-6 | | 62 s |
| Lorenz point, 20 / 55 | `lohCheckPD`, `p = 24` | 7e-15 / 6e-4 | | 382 + 158 s / 1062 + 400 s |
| Lorenz point, 1 / 20 | `lohCheckPQ`, `p = 24` (double-double goal) | 2e-26 / 3e-18 | | 18 + 10 s / 320 + 114 s |

Kernel mode is slower per step (type checking, one core): about 20 s for `log_check` (32 steps, order 8, one variable); the `sq_split_exu` example is similar. Checking time of a
split or cut certificate is roughly (number of steps in all leaves) × (cost of one step), divided by
the number of cores in compiled code.

### 8. What it does not do

- Polynomial fields only for everything above `lohCheck`/`lohCheckV`; transcendental fields have
  low order and kernel mode is slow for them.
- No parameters as unknowns (put a parameter in the state with `p' = 0`); initial-value problems only.
- Splitting multiplies the work. A cut late in a run does not save a model whose remainder is already
  large; early cuts are about as good as initial splits. The chaotic cases still blow up eventually
  (Lorenz `10⁻¹` box at `t ≈ 1.7`, Van der Pol `0.5` at `t = 10` fail even with 32 leaves).
- `native_decide` modes trust the compiler, the C kernels and the task runtime ([SOUNDNESS.md](SOUNDNESS.md)).
- The result is only as tight as the goal you state: the checker accepts a goal that contains the
  computed box, so print the search's box and round it outward.

The rest of this page describes each checker and its proofs in detail.

## How it works

Search produces a certificate; a proved checker verifies it. For each step `[a, b]` of a time grid
(`h = b − a`):

1. **A priori box.** A box `B` with `X ⊂ int B` and `X + [0, h]·F([a, b], B) ⊂ int B`
   (`picardOK`, `F` = interval evaluation of `f`). `picard_sound` proves that every solution with
   `x(a) ∈ X` stays in `B` on `[a, b]`: a first-exit argument (`sInf` of the closed set of times
   where the solution is outside the open box) plus the mean value theorem.
2. **End box.** `X' = X + h·F([a, b], B)` (Euler, order 1) and, for `ord = 2`, intersected with
   `X + h·f(a, X) + h²/2·(Lf)([a, b], B)` where `Lf = ∂ₜf + Σⱼ ∂ⱼf·fⱼ` is the derivative of `f`
   along the flow (`IExpr.tdiff`). `nextXi_sound` proves `xᵢ(b) ∈ X'ᵢ` using Lagrange's mean value
   theorem and a Taylor–Lagrange lemma (`taylor2_exists`, via Cauchy's mean value theorem).
3. The `tube` is the hull of the a priori boxes.

All boxes are binary64 intervals with directed rounding (`KI`, the kernel mirror of `Interval64`);
every soundness fact is proved over `ℝ`. The untrusted part is the search for `B` (`findB`: iterate
`B ← widen(hull(X, X + [0,h]·F(B)))`) and the choice of the grid; a bad choice makes the check fail,
never the theorem wrong.

## Two ways to run the check

| | `odeCheckC` + `ode_cert%` | `odeCheck` |
|---|---|---|
| what is checked | boxes `(B, X')` per step come from `ode_cert%` (native search, inserted as a literal); the checker verifies each one | the search runs inside the checked term |
| closed by | `decide +kernel` — standard axioms only | `native_decide` |
| theorem | `odeC_sound` | `ode_sound` |
| good for | polynomial / rational right-hand sides, a few hundred steps | anything, thousands of steps |

Kernel mode is limited by the kernel's cost for transcendental enclosures (`sin`, `exp`: bit-level
specs): see the timings below. Both modes use the `Nat`-level kernel mirror only (no C kernels).

## Second-order equations

`ode2Fs g` is the system for `(y, y')` of `y'' = g(t, y, y')` (`g` over `t, y, y'`); `ode2_field`
turns a solution `y, v = y'` of the scalar equations into a solution of the system. Higher order
works the same way (state `(y, y', y'', …)`); only the second-order helper is provided.

## Examples (`RealFPMathlib/Examples/ODE.lean`)

| theorem | system | check |
|---|---|---|
| `exp_one_bounds` | `x' = x`: `2.7182 ≤ exp 1 ≤ 2.7184` | kernel, 200 steps |
| `cos_sin_one` | `y'' = -y`: `cos 1`, `sin 1` to 4 digits | kernel, 100 steps |
| `pendulum_T3` | `θ'' = -sin θ`, `θ(0)=1`: every solution at `t = 3` and on `[0, 3]` | native, 3000 steps |
| `vanderpol_T3` | Van der Pol `μ = 1`, `y(0) = 2`: every solution at `t = 3` | native, 2000 steps |

## Accuracy and wrapping

Enclosure of the state at the final time against a 40-digit `mpmath.odefun` reference
(`scripts/ode_reference.py`); order 2, `iters = 8`, uniform grid of `N` steps. "width" is `hi − lo`
of each component; the reference lies inside every enclosure listed. Time is `odeRun` under the
Lean interpreter (not precompiled, one core), so it is only indicative.

| system, `t₁` | N | widths | reference | time |
|---|---|---|---|---|
| `x' = x`, 1 (order 1) | 1000 | 3.6e-3 | e = 2.7182818285 | 0.7 s |
| `x' = x`, 1 | 100 / 1000 | 1.6e-4 / 2.0e-6 | | 0.1 / 1.4 s |
| harmonic, 1 | 100 / 1000 | (6e-5, 7e-5) / (1e-6, 1e-6) | (0.5403023059, −0.8414709848) | 0.3 / 2.9 s |
| harmonic, 2π | 1000 | (8.0e-3, 8.0e-3) | (1, 4.8e-16) | 2.9 s |
| pendulum, 1 | 1000 | < 1e-6 | (0.6000853661, −0.7549637140) | 15 s |
| pendulum, 3 | 300 / 3000 | (5.1e-4, 4.5e-4) / (5e-6, 4e-6) | (−0.9487515969, −0.2911899739) | 4.2 / 42 s |
| pendulum, 10 | 10000 | (2.4e-3, 2.0e-3) | (−0.9989498146, −0.0420333775) | 141 s |
| Van der Pol, 1 | 1000 | (2.1e-5, 6.0e-5) | (1.5081442370, −0.7802180746) | 6.8 s |
| Van der Pol, 2 | 1000 | (8.7e-4, 1.8e-3) | (0.3233166670, −1.8329745680) | 6.8 s |
| Van der Pol, 3 | 2000 | (5.4e-3, 1.8e-2) | (−1.8660739111, −1.0210603402) | 13.9 s |
| Van der Pol, 4 | 4000 | (7.7e-2, 2.6e-1) | (−1.7417683244, 0.6246661637) | 28 s |

The global error is second order: ten times more steps gives about a hundred times narrower boxes
(`x' = x`, pendulum, harmonic at `t = 1`). Growth with `t₁` is the wrapping / sensitivity of the
flow: Van der Pol width grows about 15× per unit time near `t = 3–4` (the flow is expanding in the
transverse direction), so `t₁ ≳ 5` is out of reach with boxes; the harmonic oscillator over a period
loses `8e-3` from rotating a box. With 1000 steps at `t = 1` the first-order scheme is 1000× wider
than order 2 (`3.6e-3` vs `2e-6`).

Kernel mode (`odeCheckC`, `decide +kernel`, type-checking time on one core): `x' = x` 200 steps
9 s; Van der Pol 100 steps 29 s; a 50-step pendulum (`sin`) did not finish in 10 minutes.

## Lohner-style steps and Taylor order `p` (`lohCheck`)

`odeCheck` keeps the state as a box, which loses width on rotations and unstable flows. `lohCheck`
(`Interval64/Kernel/ODELohner.lean`, soundness in `RealFPMathlib/ODELohner.lean`) keeps it as
`x(t) = c + A·r`, `r ∈ R`, with `c` a rational vector, `A` a rational matrix and `R` a box, and
uses a Taylor step of any order `p ≥ 1` on a uniform grid of step `h`:

```lean
theorem RealFP.loh_sound {fs : List IExpr} {p : Nat} {t0 h : ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStep} {t1 : ℚ} {goal tube : List (ℚ × ℚ)}
    (hc : lohCheck fs p t0 h bs0 cs t1 goal tube = true) {n : ℕ} (hn : fs.length = n)
    (x : ℝ → Fin n → ℝ) (hsol : ∀ t ∈ Icc t0 t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : ∀ i : Fin n, bs0[i].1 ≤ x t0 i ∧ x t0 i ≤ bs0[i].2) :
    (∀ i : Fin n, goal[i].1 ≤ x t1 i ∧ x t1 i ≤ goal[i].2) ∧
    (tube ≠ [] → ∀ t ∈ Icc t0 t1, ∀ i : Fin n, tube[i].1 ≤ x t i ∧ x t i ≤ tube[i].2)
```

Same statement as `ode_sound` (any solution, no existence or Lipschitz assumption). No flow
derivatives are needed. One step `[a, a+h]`, with `φₖ(y) = Σ_{q<p} h^q/q!·(L^q yₖ)(a, y)` (`L` =
`lieDeriv`, the derivative along the field) and `Eₖ = h^p/p!·(L^p yₖ)([a,b] × B)`:

1. **A priori box** `B` by `picardOK` (as before; `picard_sound`).
2. **Taylor–Lagrange of order `p`** (`taylor_exists`, `lie_taylor`): `xₖ(b) = φₖ(x(a)) + eₖ`,
   `eₖ ∈ Eₖ`. The `L^q yₖ` must be differentiable on `[a,b] × B` (`domOK`, checked).
3. **Mean value theorem on a box, one coordinate at a time** (`loh_mvt_box`, `mvt_shift`):
   `φ(x(a)) − φ(c) = J·(x(a) − c)` with `Jₖⱼ ∈ ∂φₖ/∂yⱼ ([a] × hull(X, c))` (`IExpr.deriv`), so
   `x(a) − c = A·r` gives `x(b) = φ(c) + e + J·A·r`.
4. **New state** `(c', A', R')`: `c'` ≈ midpoint of `φ(c) + E`, `A'` ≈ `mid(J)·A` or its
   Gram–Schmidt orthonormalization (QR; mode 1), `A'⁻¹` a rational matrix. The checker verifies
   `A'·A'⁻¹ = I` exactly in `ℚ` and `R' ⊇ A'⁻¹·(φ(c) − c' + E) + (A'⁻¹·J·A)·R` by interval
   arithmetic; `lohStep_sound` proves `x(b) = c' + A'·r'` with `r' ∈ R'`, using
   `x(b) − c' = A'·A'⁻¹·(x(b) − c')`. The enclosure `X'` is `c' + A'·R'` met with `φ(X) + E`.

The search (`lohSearch`, untrusted) proposes `(B, X', R', c', A', A'⁻¹)` per step; `lohCheck`
recomputes everything and only checks inclusions. Two modes as before: `loh_cert%` (the steps as a
literal, `decide +kernel`) and `lohSearch` inside the checked term (`native_decide`).

**Fast evaluation.** Compiled code evaluates the expressions with `evalKO`, which is
`@[implemented_by evalKFast]`: the hardware `Interval64` operations (C kernels) on the same
`IExpr`, converted back to bit patterns, with a fallback to `evalK` for ill-formed input or NaN.
`RealFP.evalKFast_eq` proves `evalKFast env e = evalK env e` (from `evalK_toI`), so the two agree bit
for bit; the kernel and every soundness proof use `evalK`. Only `native_decide` trusts that the C
kernels implement the `Interval64` specification (the same trust as the other native checks); the
equality of the two evaluators is a theorem, not an assumption. Speed: the
interval evaluation of the field and its derivatives is up to about 70× faster than the interpreted `evalK`
(profiled on one pendulum step at order 4: the step's interval evaluations 72 ms → 1.7 ms; the Picard search 5.5 ms). `odeCheck` /
`odeCheckC` still use `evalK`.

### Examples (`RealFPMathlib/Examples/ODELohner.lean`)

| theorem | system | check |
|---|---|---|
| `cos_sin_one_9` | `cos 1`, `sin 1` to `1e-8` from `y'' = -y` | kernel, order 6, 10 steps |
| `pendulum_T10` | `θ'' = -sin θ`, `θ(0)=1`: every solution at `t = 10` (4 digits) and on `[0, 10]` | native, order 4, 200 steps |
| `vanderpol_T10` | Van der Pol `μ = 1`, `y(0) = 2`: every solution at `t = 10` (6–7 digits) | native, order 4, 2000 steps |
| `lorenz_T1` | Lorenz `σ=10, ρ=28, β=8/3` from `(15,15,36)` at `t = 1` (4 digits) | native, order 4, 1000 steps |

### Before / after

Enclosure at the final time against the 40-digit `mpmath.odefun` reference
(`scripts/ode_reference.py`; the exact `cos`, `sin` for the harmonic oscillator); the reference
lies inside every enclosure. "width" = `hi − lo` per component. "before" is `odeRun` (boxes, order
2, `iters = 8`, `Interval64.KF.odeCheck`'s search), "after" is `lohSearch` (mode 1 = QR) plus
`lohCheck`, both compiled (`lake exe`), one core, `evalK` for before and `evalKO` for after; time
= search + check for after, search only for before.

| system, `t₁` | before: N, widths, time | after: p, N, widths, time |
|---|---|---|
| harmonic, 2π | 1000, (8.0e-3, 8.0e-3), 2.4 s | 4, 200, (2.0e-7, 3.1e-7), 0.5 s; 6, 100, (4e-10, 6e-10), 0.3 s |
| harmonic, 20 | 4000, (4.6e3, 4.6e3) (1000 steps: 7.6e4), 8 s | 4, 400, (7.4e-6, 6.3e-6), 1.4 s; 6, 200, (4e-8, 4e-8), 0.7 s |
| harmonic, 100 | not attempted (blows up) | 6, 1000, (1.9e-7, 2.1e-7), 3.1 s |
| pendulum, 10 | 10000, (2.4e-3, 2.0e-3), 114 s | 2, 2000, (1.1e-4, 1.9e-4), 6.2 s; 4, 200, (1.6e-5, 1.6e-5), 1.2 s; 4, 1000, (1.4e-8, 2.2e-8), 6.3 s |
| Van der Pol, 4 | 4000, (7.7e-2, 2.6e-1), 26 s | 2, 2000, (2.4e-4, 2.0e-4), 5.5 s; 4, 400, (2.0e-6, 1.6e-6), 2.9 s |
| Van der Pol, 5 | 5000, (1.2, 2.7), 32 s | 4, 1000, (2.4e-7, 2.3e-7), 6.9 s |
| Van der Pol, 10 | 20000: fails (70 s) | 2, 4000, (2.9e-4, 3.1e-3), 9.9 s; 4, 2000, (6.9e-8, 8.3e-7), 13 s |
| Lorenz, 1 | 10000: fails (67 s) | 2, 2000, (0.09, 0.04, 0.11), 15 s; 4, 1000, (2.4e-5, 9.5e-6, 3.0e-5), 19 s |

References: harmonic 20: (0.4080820618, −0.9129452507); harmonic 100: (0.8623188723, 0.5063656411);
pendulum 10: (−0.9989498146, −0.0420333775); Van der Pol 4: (−1.7417683244, 0.6246661637), 5:
(−0.8370774503, 1.3070889378), 10: (−2.0083407826, 0.0329070659); Lorenz 1:
(−6.9453541599, 2.9971546266, 35.1443503057). The earlier before-timings (table above) were under
the interpreter and are slower still. The "before" harmonic-20 row shows the wrapping effect in its
pure form (a box around a rotating state grows at every step); the QR step keeps the width at the
discretization error. Order 2 with the Lohner step alone is already 20–300× narrower than boxes
at half or fewer of the steps (pendulum 10, Van der Pol 4); order 4 needs 5–10× fewer steps than
order 2 and gains 3–5 more digits.

Kernel timing for `cos_sin_one_9` (order 6, 10 steps): part of the 40 s build of
`Examples/ODELohner.lean` together with three native checks.

### Limitations of `lohCheck`

- `lohCheck` uses one uniform step; `lohCheckV` (below) takes a step size per step.
- The Lie derivatives `L^q yₖ` (`q < p`, and `p` for the remainder) are symbolic `IExpr`s: their size
  grows quickly with `p` and the dimension (Lorenz at order 4 takes 10 s for 1000 steps; order 6
  costs 5–10× more per step than order 4), and `f`
  must be differentiable on the a priori box (no `atan2`, zero denominators or `|·|` of an argument
  that can be 0); otherwise the
  step is rejected (the box checker falls back to Euler instead).
- The mean value step uses the interval Jacobian of the Taylor map on `hull(X, c)` (the box, not
  `c + A·R`), so the Jacobian is slightly pessimistic when the box is much wider than the
  parallelepiped; no Taylor models. `A'` is a floating-point QR rounded to rationals, `A'⁻¹` exact.
- Kernel mode is limited by the cost of kernel evaluation of the expressions, as before
  (`sin`/`exp` fields: use native mode). In native mode the C interval kernels are trusted (as for
  the other native checks); `evalKFast_eq` shows the dispatch itself adds nothing.
- Chaotic systems still lose width exponentially (Lorenz: `2e-5` at `t = 3` with 6600 steps,
  `2e-6` at `t = 5` with 20000 steps and a tighter `tol`; see the adaptive table).

## Variable steps (`lohCheckV`)

`Interval64.KF.lohCheckV fs p t0 hs bs0 cs t1 goal tube` is `lohCheck` with a list of step sizes
`hs` (any positive rationals). Each certificate step is `(k, step)`: the step goes from `a` to
`a + hs[k]` and is checked by the same `lohStepOK` as before, with the Taylor data
`lohData fs p hs[k]` built once per step size. The check fails if `k` is out of range or the steps
do not end exactly at `t1`.

**Theorem** `RealFP.lohV_sound`: the same statement as `loh_sound` (every solution with `x(t₀)` in
`bs0` ends in `goal` and, if `tube ≠ []`, stays in `tube`). It is proved from the unchanged
`lohStep_sound` (`lohRunV_sound`), so the step proof is shared.

**Search** (untrusted): `lohSearchV fs p mode iters t0 t1 hs tol bs0 maxSteps`, with
`hs = dyadicSteps H J = [H, H/2, …, H/2^J]`. At each step it takes the largest step size not
larger than the remaining time and not larger than one level above the previous step; it moves to
the next smaller size when the Picard search fails or when the Taylor remainder box is wider than
`tol·h`, and allows the next larger size after a step whose remainder is below `tol·h/16`. `t1 − t0`
must be a multiple of `H/2^J`. Elaborator: `loh_certV% fs p mode iters t0 t1 hs tol bs0 N`
(kernel mode).

## Existence and uniqueness (`lipOK`, `RealFPMathlib/ODEExist.lean`)

`Interval64.KF.lipOK fs t0 t1 tube M L` checks, on `[t0, t1] × tube`, that every `fᵢ` is defined
(`domOK`), `|fᵢ| ≤ L`, and every partial derivative `|∂fᵢ/∂yⱼ| ≤ M` (interval evaluation of the
symbolic derivative). `lipFind` (untrusted) suggests powers of two for `M`, `L`.

Theorems (standard axioms only):

- `field_lipschitzOn`: if `lipOK` holds, for each `t ∈ [t0, t1]` the field `f(t, ·)` is
  Lipschitz on the tube with constant `n·M` (sup norm). Proof: mean value theorem on the box
  (`mvt_shift`) with the checked derivative bounds.
- `picard_stay`, `lohRunV_follow`, `lohV_follow`: a continuous `x` with `x(t₀) ∈ bs0` that satisfies
  `x' = f(t, x)` **only at times when `x(t)` is in the tube** satisfies it on all of `[t₀, t1]`,
  if `lohCheckV` passes with that tube (first-exit argument as in `picard_sound`, with the ODE
  assumed only inside the a priori boxes, which the checker puts inside the tube).
- `lohV_unique`: if `lohCheckV` passes with a nonempty tube and `lipOK` holds, two solutions on
  `[t₀, t1]` with the same start in `bs0` are equal on `[t₀, t1]`. (Both stay in the tube by
  `lohV_sound`; then Mathlib's `ODE_solution_unique_of_mem_Icc_right`.)
- `lohV_exists`: under the same hypotheses, for every `x₀ ∈ bs0` there is a solution on
  `[t₀, t1]` with `x(t₀) = x₀`. Proof: the field with `t` clamped to `[t0, t1]` and `y` clamped to
  the tube is globally Lipschitz (`n·M`), bounded (`L`) and continuous in `t`, so Mathlib's
  `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀` gives a solution `α` of the
  clamped equation on `[t₀ − 1, t1 + 1]`; where `α(t)` is in the tube it solves the real equation,
  so `lohV_follow` shows it solves it on all of `[t₀, t1]`.
- `lohV_exists_unique`: both together, plus the enclosure: there is a solution `x` with
  `x(t₀) = x₀`, it stays in the tube, `x(t1) ∈ goal`, and every solution with the same start equals
  `x` on `[t₀, t1]`.

Nothing is assumed beyond the two checks: no Lipschitz or smoothness hypothesis on `f` (the
expression language is smooth where `domOK` holds, and `lipOK` checks it on the tube). A
nonempty tube is required (with `tube = []` only `lohV_sound` applies).

Examples (`RealFPMathlib/Examples/ODEExist.lean`):

| theorem | system | check |
|---|---|---|
| `harmonic_exu` | `y'' = -y`, `y(0)=1`, `y'(0)=0`: a unique solution on `[0, 1]`, value at 1 to `2e-7` | kernel, order 6, steps from `[1/4, 1/8, 1/16]` |
| `pendulum_exu` | `θ'' = -sin θ`, `θ(0)=1`: a unique solution on `[0, 10]`, its state at 10 (5 digits), tube | native, order 4, adaptive (`dyadicSteps 1 10`, `tol = 1e-6`) |

### Adaptive steps: measurements

Same setup as the table above (compiled, one core, search + check). "uniform" is `lohSearch` +
`lohCheck`; "adaptive" is `lohSearchV` + `lohCheckV` with `hs = dyadicSteps (T/k) J`.
The reference lies inside every enclosure.

| system, `t₁` | uniform: p, N, widths, time | adaptive: p, `tol`, steps, widths, time |
|---|---|---|
| harmonic, 2π | 6, 100, (4e-10, 6e-10), 0.3 s | 6, 1e-9, 128, (9.6e-11, 1.5e-10), 0.5 s |
| harmonic, 100 | 6, 1000, (1.9e-7, 2.1e-7), 3.1 s | 6, 1e-8, 800, (7.2e-7, 8.0e-7), 2.0 s |
| pendulum, 10 | 4, 200, (1.6e-5, 1.6e-5), 1.2 s; 4, 1000, (1.4e-8, 2.2e-8), 6.3 s | 4, 1e-6, 320, (2.5e-6, 2.5e-6), 1.3 s; 6, 1e-8, 160, (4.4e-8, 4.4e-8), 4.3 s |
| Van der Pol, 5 | 4, 1000, (2.4e-7, 2.3e-7), 6.9 s | 4, 1e-6, 533, (3.4e-6, 3.4e-6), 3.2 s; 6, 1e-7, 197, (1.9e-7, 1.8e-7), 18 s |
| Van der Pol, 10 | 4, 2000, (6.9e-8, 8.3e-7), 13 s | 4, 1e-6, 1197, (4.4e-7, 9.3e-6), 7.3 s; 6, 1e-7, 430, (2.7e-8, 5.4e-7), 44 s |
| Van der Pol, 20 | 4, 4000, (9.5e-8, 1.8e-6), 21 s | 4, 1e-6, 2393, (7.2e-7, 1.9e-5), 14 s; 4, 1e-7, 3955, (7.5e-8, 1.9e-6), 24 s |
| Lorenz, 1 | 4, 1000, (2.4e-5, 9.5e-6, 3.0e-5), 19 s | 4, 1e-4, 440, (5.4e-4, 1.9e-4, 6.8e-4), 6.7 s; 4, 1e-6, 1505, (6.3e-6, 2.1e-6, 7.9e-6), 23 s; 6, 1e-5, 194, (4.3e-5, 1.5e-5, 5.5e-5), 53 s |
| Lorenz, 2 | 4, 4000, (1.5e-6, 2.0e-6, 2.5e-6), 80 s | 4, 1e-7, 4535, (5.2e-7, 7.1e-7, 8.6e-7), 69 s |
| Lorenz, 3 | not run | 4, 1e-7, 6588, (1.3e-5, 1.8e-5, 2.4e-5), 96 s |
| Lorenz, 5 | not run | 4, 1e-8, 20084, (1.2e-6, 1.8e-6, 2.4e-6), 361 s |

`H = T/k`, `J = 10` (Lorenz 5: `J = 12`). References (mpmath, 40 digits): Van der Pol 20:
(2.0081497622, −0.0425088753); Lorenz 2: (3.4397214644, 5.3048525844, 15.6242850390); 3:
(9.1558901186, 16.2085600253, 14.8595736862); 5: (1.3659218049, 2.4089439094, 16.5371315454).
The box method (`odeCheck`) fails on Lorenz already at `t = 1`.

Adaptive steps matter most where the needed step changes along the orbit (Lorenz: steps from
`T/640` to `T/5120` in one run) and for reaching longer horizons without tuning `h`; for
Van der Pol (`μ = 1`) and the pendulum a well-chosen uniform step is about as good. The step sizes
the search picked are recorded in the certificate and only checked.

## Polynomial fields, high order (`lohCheckP`, `RealFPMathlib/ODEPoly.lean`)

For chaotic systems the width of a `lohCheck`/`lohCheckV` enclosure is the accumulated local
Taylor error times the growth of the flow (Lorenz, order 4, `h = 1/1000`: the remainder box is
`1e-9 … 1e-8` per step, the rounding of `φ(c)` about `1e-14`, and the interval Jacobian adds
little). So the lever is a much higher Taylor order, and the symbolic Lie derivatives of
`lohCheck` grow too fast for that (order 6: about 10⁴ nodes for the Lorenz remainder).

`Interval64.KF.lohCheckP fs p t0 hs bs0 cs t1 goal tube` has the same inputs and meaning as
`lohCheckV`, but **only accepts polynomial fields**: every `fᵢ` must be built from `var`, `rat`,
`+`, `-`, `·`, negation and natural powers (`polyOf`; otherwise the check returns `false`).
The Lie derivatives `L^q yₖ` are then sparse polynomials with rational coefficients (collected
monomials, computed once per run), the Taylor map `φ`, the remainder `h^p/p!·L^p yₖ` and the
partials `∂φₖ/∂yⱼ` are polynomials, and each is turned into an expression whose coefficients are
variables, evaluated on `K ++ env` where `K` holds the coefficients as intervals (rounded once per
step size, not at every evaluation). The step check is otherwise that of `lohCheckV`: Picard box,
`R' ⊇ A'⁻¹(φ(c) − c' + E) + (A'⁻¹·J·A)·R`, `X'`, `A'·A'⁻¹ = I`; no domain checks are needed.
Search: `lohSearchP` (adaptive, as `lohSearchV`); elaborator `loh_certP%` (kernel mode).

Theorems (standard axioms only):

- `polyOf_sound`: the polynomial of an expression has the same real value.
- `evalP_hasDeriv` (chain rule), `poly_lie_along` (along a solution `d/dt P(t, x(t)) = (L P)(t,
  x(t))`), `poly_taylor` (Taylor–Lagrange of any order with the polynomial Lie derivatives).
- `ce_mem`: the interval evaluation with constants in the environment encloses the polynomial.
- `poly_mvt_box`, `poly_mvt_shift`: mean value theorem on a box with the polynomial partials.
- `lohStepP_sound`, `lohRunP_sound`, `lohP_sound`: the same statement as `lohV_sound` (every
  solution starting in `bs0` ends in `goal`, stays in `tube` if one is given).
- `RealFPMathlib/ODEPolyExist.lean`: `lohP_follow`, `lohP_unique`, `lohP_exists`,
  `lohP_exists_unique` (as for `lohCheckV`, with a nonempty tube and `lipOK`).

Examples (`RealFPMathlib/Examples/ODEPoly.lean`): `harmonic_exuP` (kernel, order 10, steps `1/4`,
`1/8`: `x(1)` to `1e-9`, unique solution); `lorenz_T10` (native, order 16: every Lorenz solution
from `(15, 15, 36)` is at `t = 10` in a box of width `3e-5`, the computed enclosure has width
`2.5e-6`); `lorenz_exu10` (existence, uniqueness and the tube `[-20,20]×[-25,25]×[5,45]` on
`[0, 10]`, `lipOK` with `M = 25`, `L = 700`).

### High order: measurements

Compiled, search + check (`lohSearchP` + `lohCheckP`), adaptive with `hs = dyadicSteps H 6`.
Before = best `lohCheckV`/`lohCheck` runs above (`bench_phase4`). The high-precision reference
(`scripts/lorenz_reference.py`, `scripts/rossler_reference.py`: Taylor series in mpmath, 80/60
digits; agrees with `mpmath.odefun` at Lorenz `t = 1, 2, 3, 5` to 20 digits) lies inside every box.

| system, `t₁` | before: p, steps, widths, time | `lohCheckP`: p, `H`, `tol`, steps, widths, time |
|---|---|---|
| Lorenz, 1 | 4, 1505, (6.3e-6, 2.1e-6, 7.9e-6), 23 s | 12, 1/50, 1e-14, 371, (4.4e-11, 1.6e-11, 5.6e-11), 5.6 s; 16, 1/50, 1e-16, 231, (3.0e-11, 1.1e-11, 3.8e-11), 7.4 s |
| Lorenz, 2 | 4, 4535, (5.2e-7, 7.1e-7, 8.6e-7), 69 s | 12, 734, (4.6e-11, 6.4e-11, 6.4e-11), 10 s; 16, 466, (2.6e-11, 3.6e-11, 3.9e-11), 14 s |
| Lorenz, 3 | 4, 6588, (1.3e-5, 1.8e-5, 2.4e-5), 96 s | 12, 1070, (1.1e-9, 1.5e-9, 2.0e-9), 15 s; 16, 685, (6.7e-10, 9.2e-10, 1.2e-9), 19 s |
| Lorenz, 5 | 4, 20084, (1.2e-6, 1.8e-6, 2.4e-6), 361 s | 12, 1833, (9.7e-10, 1.5e-9, 2.0e-9), 24 s; 16, 1186, (6.2e-10, 9.9e-10, 1.3e-9), 32 s |
| Lorenz, 10 | not reached | 16, 2341, (1.4e-6, 2.5e-6, 1.6e-6), 62 s |
| Lorenz, 15 | — | 16, 3560, (1.4e-5, 2.4e-5, 1.2e-5), 96 s |
| Lorenz, 16 | — | 20, 2501, (7.1e-6, 2.4e-5, 1.5e-5), 137 s |
| Lorenz, 18 | — | 20, 2810, (1.0e-4, 1.6e-4, 1.7e-4), 159 s |
| Lorenz, 17 | — | 20, 2665, (1.5e-4, 4.9e-6, 2.3e-4), 166 s |
| Lorenz, 19 | — | 20, 2954, (8.4e-4, 1.4e-3, 1.0e-3), 162 s; 24, 2134, (6.4e-4, 1.0e-3, 7.7e-4), 238 s; 28, 1896, (5.6e-4, 9.1e-4, 6.8e-4), 557 s (machine loaded) |
| Lorenz, 20 | — | 24, 2258, (1.4e-3, 3.3e-3, 3.7e-4), 252 s |
| Rössler, 10 / 20 / 50 / 100 | not run | 12, `H = 1/5`, 1e-14: 345 / 825 / 2399 steps, max width 7.7e-13 / 6.0e-12 / 7.6e-10, 7.5 / 18 / 46 s; 16, `t = 100`: 3329 steps, max width 3.4e-7, 161 s |
| Van der Pol, 20 | 4, 3955, (7.5e-8, 1.9e-6), 24 s | 12, `H = 1/2`, 986, (8.0e-14, 1.7e-12), 5.6 s |
| harmonic, 100 | 6, 800, (7.2e-7, 8.0e-7), 2.0 s | 16, `H = 2`, 200, (8.4e-14, 8.2e-14), 0.5 s |

`H = 1/50` per unit time for Lorenz (`H = T/(50T)`), `p = 20/24` use `tol = 1e-18`.
**Lorenz stays under width `1e-3` up to `t = 19`** (order 28, max width `9.1e-4`; order 20 at
`t = 18`: `1.7e-4`); at `t = 20` the best run is at `3.3e-3`. From `t ≈ 2` on the width grows like the flow's own sensitivity
(about `e^{0.9 t}`) from a floor of about `1e-11` set by double rounding (the width at `t = 1, 2`
hardly changes with `p` or `tol`); going much further needs more than double precision.
Rössler (from `(1, 1, 1)`, `a = b = 1/5`, `c = 5.7`) is mildly chaotic: `7.6e-10` at `t = 50`.
The pendulum is not polynomial (`sin`): it keeps using `lohCheckV`.

## Double-double steps (`lohCheckPD`, `RealFPMathlib/ODEPoly128.lean`)

`lohCheckP` loses about `1e-11` to binary64 rounding before the flow amplifies anything (the
Taylor polynomial `φ(c)` at the box centre and the affine update `R' ⊇ A'⁻¹(φ(c) − c' + E) +
(A'⁻¹·J·A)·R`). `Interval64.KF.lohCheckPD fs p t0 hs bs0 cs t1 goal tube` takes the same inputs and
the same certificates (`LStepV`; search `lohSearchPD`) but computes `φ(c)` and the update in
`Interval128` (double-double, about 106 bits; constants by `Interval128.ofRat`), keeping only the
remainder `E`, the Jacobian `J` and `φ(X)` in binary64 (they are multiplied by `h` or by the small
box `R`). Results are rounded outward to binary64 boxes (`hull64`) before they are compared with the
certificate.

Theorems (standard axioms only): `lohStepPD_sound`, `lohRunPD_sound`, `lohPD_sound` (same statement
as `lohP_sound`), and in `RealFPMathlib/ODEPoly128Exist.lean` `lohPD_follow`, `lohPD_unique`,
`lohPD_exists`, `lohPD_exists_unique` (nonempty tube and `lipOK`). They use the `Interval128`
enclosure theorems (`RealFPMathlib/I128Mem.lean`, `I128Sound.lean`).

Examples: `RealFPMathlib/Examples/ODEPoly128.lean`, `lorenz_exuD2` (native, about 30 s): the Lorenz
solution from `(15, 15, 36)` exists and is unique on `[0, 2]`, and `x(2)` is within `10⁻¹³` of the
reference. `RealFPMathlibSlow/ODELong.lean` (optional library, `lake build RealFPMathlibSlow`):
`lorenz_exuD20` (order 24, about 9 minutes), `x(20)` within `10⁻¹²` of the reference.

### Double-double: measurements

Lorenz from `(15, 15, 36)`, compiled, search + check, `hs = dyadicSteps (1/50) 6`. The 80-digit
reference (`scripts/lorenz_reference.py`) lies inside every box. Widths are the maximum over the
three components.

| `t₁` | `lohCheckP` (binary64): p, width, time | `lohCheckPD`: p, `tol`, steps, width, search + check |
|---|---|---|
| 1 | 16, 3.8e-11, 7.4 s | 16, 1e-18, 296, 7.1e-15, 7.1 + 3.3 s |
| 2 | 16, 3.9e-11, 14 s | 16, 1e-18, 584, 1.8e-15, 14 + 6 s |
| 10 | 16, 2.5e-6, 62 s | 24, 1e-26, 2402, 1.8e-15, 187 + 78 s; 28, 1e-28, 1.8e-15, 308 + 118 s |
| 19 | 28, 9.1e-4, 557 s | — |
| 20 | 24, 3.3e-3, 252 s | 24, 1e-26, 4906, 7.1e-15, 382 + 158 s; 28, 1e-28, 7.1e-15, 624 + 237 s |
| 25 | — | 24, 1e-26, 6089, 1.4e-14, 486 + 189 s |
| 30 | — | 24, 1e-26, 7334, 2.1e-14, 583 + 223 s |
| 40 | — | 24, 1e-26, 9779, 3.1e-10, 767 + 297 s |
| 50 | — | 24, 1e-26, 12240, 1.6e-6, 972 + 370 s |
| 55 | — | 24, 1e-26, 13469, 6.0e-4, 1062 + 400 s |

(`—`: not run; `lohCheckP` is already at `3.3e-3` at `t = 20`.) **Lorenz stays under width `1e-3`
to `t = 55`** (`6.0e-4`), against `t = 19` before.

The width now stays at the binary64 output rounding (a few ulps of the coordinates) up to about
`t = 30` and then grows with the flow's sensitivity from that floor instead of from `1e-11`. Cost:
about 2× per step against `lohCheckP` at the same order, plus the higher order that the smaller
floor makes worthwhile (order 24 instead of 16). The certificate (and the output box) is still
binary64, so `~1e-15` is the floor; `lohCheckPQ` (below, same certificate) compares the final
double-double state with the goal and removes it.

## Taylor models for wide initial boxes (`tmCheckP`, `RealFPMathlib/ODETM.lean`)

With a wide initial box, `lohCheckP` carries the initial uncertainty in the box `R` and evaluates
the Taylor map on the hull, so the nonlinear terms wrap. `Interval64.KF.tmCheckP fs p M t0 hs bs0
cs t1 goal tube` keeps the state as a Taylor model in the normalised initial-condition variables
`u ∈ [-1, 1]ⁿ`:

`x = T(u) + A·r`, `r ∈ R`, `T` a list of rational polynomials in `u` of degree `≤ M`

(start: `Tᵢ(u) = midᵢ + radᵢ·uᵢ`, `R = 0`, `A = I`). A step evaluates the order-`p` Taylor map on
`T(u)` with interval-coefficient polynomials (`IvPoly`; terms above degree `M` are bounded on the
unit box and moved to the constant term), takes the certificate's new polynomial `T'`, puts the
difference `Ψ − T'` (bounded on the unit box) together with the Lohner part of `A·r` into the new
`R'`, and checks the Picard box, `R'`, `X' = (range T' + A'·R') ∩ (φ(X) + E)` and `A'·A'⁻¹ = I`
as `lohCheckP` does. The search (`tmSearch`) is untrusted; the checker only checks.

Theorems (standard axioms only): the polynomial layer (`ipAdd_has`, `ipMul_has`, `ipEvalPoly_has`,
`ipRangeK_mem`: interval-coefficient polynomials enclose every polynomial they stand for, and their
range on the unit box), `tmStep_sound`, `tmRun_sound`, `tmP_sound` (every solution from `bs0` ends
in `goal`, stays in `tube`), and in `RealFPMathlib/ODETMExist.lean` `tmP_follow`, `tmP_unique`,
`tmP_exists`, `tmP_exists_unique` (nonempty tube and `lipOK`).

Examples: `RealFPMathlib/Examples/ODETM.lean`, `vdp_exuTM` (Van der Pol from `[1.95, 2.05] ×
[-0.05, 0.05]` to `t = 1`, degree 4, about 15 s) and `ho_exuTM` (harmonic from a box of side 1 to
`t = 10`); `RealFPMathlibSlow/ODELong.lean`, `lorenz_exuTM` (Lorenz from a cube of side `10⁻³` to
`t = 2`, about 6 minutes).

### Taylor models: measurements

Order `p = 12`, `tol = 1e-14`, `hs = dyadicSteps H 6`. Baseline = `lohCheckP` with the same
inputs. "Sampled hull" = the hull of the end points of 30–40 trajectories (the corners plus random
starts, mpmath, 30 digits; `scripts/sample_reference.py`): a lower bound for any enclosure. Every
sampled end point lies inside both boxes in every row.

| system, box side, `t₁`, `H` | baseline widths | TM (degree `M`) widths, search + check | sampled hull |
|---|---|---|---|
| Lorenz `(15,15,36)`, 1e-3, 2, 1/50 | 1.6e-2, 2.2e-2, 2.5e-2 | M3: 8.10e-3, 1.060e-2, 1.278e-2; 187 + 186 s | 8.09e-3, 1.059e-2, 1.277e-2 |
| Lorenz, 1e-2, 1, 1/50 | 0.46, 0.22, 0.58 | M3: 0.314, 0.101, 0.396; 104 + 99 s | 0.309, 0.096, 0.391 |
| Lorenz, 1e-2, 2, 1/50 | 1.38, 2.30, 0.85 | M3: 0.0817, 0.108, 0.129; 205 + 197 s | 0.0809, 0.106, 0.128 |
| Lorenz, 1e-1, 1/2, 1/50 | 0.45, 0.78, 0.12 | M3: 0.356, 0.611, 0.077; 43 + 41 s | 0.355, 0.609, 0.072 |
| Lorenz, 1e-1, 2, 1/50 | fails at `t = 0.95` | M3: fails at `t = 1.74` | — |
| Van der Pol `(2,0)`, 0.1, 1, 1/50 | 0.173, 0.108 | M4: 0.157, 0.080; 6 + 6 s | 0.154, 0.076 |
| Van der Pol, 0.1, 2, 1/50 | 0.55, 0.97 | M4: 0.351, 0.367; 12 + 12 s | 0.338, 0.350 |
| Van der Pol, 0.1, 10, 1/10 | fails at `t = 2.9` | M4: fails at `t = 7.3` | — |
| Van der Pol, 0.5, 1, 1/100 | 2.31, 10.9 | M4: 0.869, 0.532; 12 + 11 s | 0.782, 0.405 |
| Van der Pol, 0.5, 10, 1/10 | fails at `t = 1.2` | M4: fails at `t = 2.4` | — |
| harmonic `(1,0)`, 1, 10, 1/10 | 1.383, 1.383 | M1: 1.383, 1.383; 0.13 + 0.09 s | 1.383, 1.383 |

The Taylor model is within about 1% of the sampled hull on Lorenz for the `10⁻³` and `10⁻²` boxes
(against 2× and up to 20× for the baseline) and reaches 2–2.5× further before the enclosure
blows up for the widest boxes. The linear system is exact for both. The cost is the polynomial
arithmetic: about 0.25 s per step and per phase (search, check) for Lorenz at degree 3
(20 monomials), about 25–45× `lohCheckP`. The remainder still wraps (Lohner box on `r`), and the
dependence on `u` is truncated at degree `M`; for long runs on wide boxes the remainder grows and
the run fails ("fails at").

## Splitting (`splitCheck`, `RealFPMathlib/ODESplit.lean`)

A Taylor model (or a Lohner box) from a wide initial box eventually wraps or blows up because the
true set of states is large and curved. Splitting replaces one run by many smaller ones.
A **split certificate** (`Interval64.KF.SplitCert C`, `Interval128/ODESplit.lean`) is a tree:

- `leaf c`: an ordinary certificate (`List LStepV` for `lohCheckP`/`lohCheckPD`, `List TStepV`
  for `tmCheckP`) from the current box at the current start time;
- `split d m l r`: cut the current initial box at `yᵈ = m`; `l` covers `yᵈ ≤ m`, `r` covers
  `yᵈ ≥ m` (`boxSetHi`, `boxSetLo`). The halves cover the box by construction, so there is no
  separate cover check (endpoints are exact rationals);
- `seq tm X a b`: cut time at `tm` (`t₀ ≤ tm ≤ t₁` is checked): `a` must take the current box to
  the box `X` at time `tm`, and `b` continues from `X` on `[tm, t₁]`, where it may split `X`
  again (**time re-splitting**).

`splitCheck chk t0 b t1 goal cert` evaluates the tree with a leaf checker; `lohSplitCheckP`,
`lohSplitCheckPD` and `tmSplitCheck` are the instances (every leaf must end in the same `goal`,
and all leaves use the same tube). The search (`splitSearch`, instances `lohSplitSearchP`,
`lohSplitSearchPD`, `tmSplitSearch`; untrusted) accepts a leaf that reaches `t₁` with final width `≤ wmax`. The leaf
searches `lohSearchPW`, `lohSearchPDW`, `tmSearchW` abort a run after the first step wider than a
cap: `max wmax wcap` with `smode = 0` (so an intermediate enclosure may grow past `wmax` as long as
the end is narrow, e.g. Van der Pol, whose boxes widen and then contract again), `wmax` with
`smode = 1`. With `smode = 0` a rejected run bisects the initial box along its widest coordinate
and restarts both halves from `t₀`; with `smode = 1` it cuts the run at the last step under `wmax`, bisects the enclosure
there and continues both halves from that time. `depth` bounds the nesting. `splitHull` gives the
hull of the leaves' final boxes (to choose `goal`), `splitLeaves`/`splitSteps` the size.
`loh_splitP%` inserts a `lohSplitSearchP` certificate as a literal for kernel checking.

Theorems (`RealFPMathlib/ODESplit.lean`, standard axioms only):

- `inRatBox_cut`: the two halves of a cut box cover it.
- `PieceOK fs n tube t0 b t1 goal` bundles what a checked piece gives: every solution from `b`
  ends in `goal` (and stays in the tube), with a tube a continuous curve from `b` that follows the
  field while in the tube is a solution, and `b` lies in the tube. `PieceOK.cut` and `PieceOK.seq`
  show that both kinds of nodes preserve it; `splitCheck_piece` turns accepted trees into
  `PieceOK` when every accepted leaf is one (`tmP_piece`, `lohP_piece`, `lohPD_piece`).
- `PieceOK.exists`, `PieceOK.unique`, `PieceOK.exists_unique`: as `lohV_exists_unique`
  (Picard–Lindelöf on the clamped field, with `lipOK` on the tube).
- `tmSplit_sound`, `lohSplitP_sound`, `lohSplitPD_sound` (every solution from `bs0` ends in
  `goal`, stays in the tube) and `tmSplit_exists_unique`, `lohSplitP_exists_unique`,
  `lohSplitPD_exists_unique` (for every `x₀` in `bs0`).

Examples (`RealFPMathlib/Examples/ODESplit.lean`): `sq_split_exu` (kernel): for every
`x₀ ∈ [1/4, 1/2]`, `x' = x²` has a unique solution on `[0, 1]` and `x(1) ∈ [0.333, 1.001]` (the
exact range is `[1/3, 1]`; 3 pieces, order 8); `vdp_split_exu` (native): Van der Pol from
`[1.75, 2.25] × [-0.25, 0.25]` to `t = 1` with `lohCheckP` leaves (`wmax = 0.1`), end box
`[1.082, 1.873] × [-1.043, -0.625]`.

### Splitting: measurements

Order `p = 12`, `tol = 1e-14`, `hs = dyadicSteps H 6`, `smode = 0` unless noted. Bench driver
`diag10` (an IO copy of `splitSearch` with a leaf budget; it runs the top halves in parallel; the
check is `lohSplitCheckP`/`tmSplitCheck` on the whole tree). Times are wall-clock on a shared,
heavily loaded 8-core box, so they are only rough; every run had a 20-minute limit. "Before" is
the best single-box result (table above). Every sampled end point lies inside every box listed.

| system, box, `t₁`, `H` | before (single box) | split: leaves, leaf, `wmax`, widths, search + check | sampled hull |
|---|---|---|---|
| Van der Pol, 0.5, 1, 1/100 | TM 0.869, 0.532 | 64 `lohCheckP`, 0.1: 0.790, 0.417; 38 + 40 s | 0.782, 0.405 |
| Van der Pol, 0.5, 1, 1/100 | | 22 TM M4, 0.2: 0.785, 0.408; 321 + 245 s | |
| Van der Pol, 0.5, 5, 1/20 | TM fails at `t = 2.4` | 16 TM M4, 1 (`wcap` 5): 1.36, 1.31; 468 + 613 s | 1.26, 1.19 |
| Van der Pol, 0.5, 10, 1/10 | TM fails at `t = 2.4` | TM M4, budget 32: not done in 20 min (some leaves blow up) | 0.351, 2.24 |
| Van der Pol, 0.1, 10, 1/10 | TM fails at `t = 7.3` | 4 TM M4, 1/2: 0.0189, 0.383; 456 + 301 s | 0.0107, 0.360 |
| Van der Pol, 0.1, 10, 1/10 | | `lohCheckP`, 1/2, budget 128: fails | |
| Lorenz, 1e-2, 2, 1/50 | TM 0.0817, 0.108, 0.129 | `lohCheckP`, 1/30, budget 64: 84 leaves, 0.273, 0.381, 0.377; 612 + 438 s | 0.0809, 0.106, 0.128 |
| Lorenz, 1e-2, 2, 1/50 | | `smode = 1`, `lohCheckP`, 1/50: 179 leaves, 0.725, 1.07, 0.911; 478 + 285 s | |
| Lorenz, 1e-2, 3, 1/50 | — | TM M3, budget 8: no leaf in 20 min; `lohCheckP` 1/5: not done | 1.47, 2.01, 2.69 |
| Lorenz, 1e-3, 4, 1/50 | `lohCheckP` 1.49, 1.29, 2.07; TM M3 0.0525, 0.0550, 0.0336 (541 + 410 s) | `lohCheckP`, 1/50, budget 32: not done in 20 min | 0.0520, 0.0548, 0.0328 |
| Lorenz, 1e-3, 6, 1/50 | — | single TM M3: search reaches `t = 6`, 1.16, 1.85, 1.54 (check not done in 20 min) | 1.09, 1.71, 1.50 |

What this shows:

- Splitting pays off where a single Taylor model blows up: Van der Pol `0.1` reaches `t = 10` with
  4 Taylor-model leaves, and `0.5` reaches `t = 5` with 16 (within 8–10% of the sampled hull). At
  `t = 1`, 64 cheap Lohner leaves are within 1–3% of the hull where one Taylor model was 11–30%
  wider.
- On Lorenz a single Taylor model is already within 1–5% of the hull up to `t = 4` (`10⁻³`) and
  `t = 2` (`10⁻²`). Lohner leaves need each leaf box to be tiny (hundreds of leaves for a cube),
  and Taylor-model leaves cost minutes each, so within 20 minutes splitting did not improve on the
  single Taylor model there.
- When the leaf budget runs out the search finishes the remaining boxes without a width limit;
  such leaves are wide, so the hull is wide (or the check fails).
- **Time re-splitting** (`seq`, `smode = 1`) is proved sound but does not help in practice:
  restarting from the box `X` at the cut drops the Lohner frame (or the Taylor model in `u`), so
  each piece starts wrapped and regrows at once; the leaf count explodes (Van der Pol `0.1`,
  `t = 10`, `wmax = 0.05`: 256 leaves used by `t ≈ 5.6`, check fails; Lorenz `10⁻²`, `t = 2`:
  179 leaves and 6–9× wider than the single Taylor model). A useful version would have to cut the
  Taylor model itself (split `u`), not its box.

## Taylor-model domain splits (`tmTreeCheck`, `RealFPMathlib/ODETMCut.lean`)

Time re-splitting (above) re-boxes the enclosure and loses the Taylor model. `tmCutT d s T`
(`Interval128/ODETMCut.lean`) instead splits the **domain** of the model `x = T(u) + A·r`: the half
`s·uᵈ ≥ 0` (`s = ±1`) is reparametrised by `uᵈ = (vᵈ + s)/2`, `vᵈ ∈ [-1, 1]`, and `T` is composed
with this substitution exactly (rational polynomials: `pSubst` = `pScale`/`pMul`/`pPow`, then
`pClean`). `A`, `r` and `R` carry over unchanged. The halves `uᵈ ≤ 0` and `uᵈ ≥ 0` cover
`[-1, 1]`, so no cover check is needed; each half keeps the dependence on the initial point.

A certificate `TmTree` is a tree of `done`, `step s next` (one `tmStepOK` step) and `cut d l r`
(both halves continue from the same time and boxes). `tmTreeCheck fs p M t0 hs bs0 tr t1 goal tube`
checks it (every `done` must be at `t1` inside `goal`); `tmTreeSplitCheck` uses it as the leaf
checker of `splitCheck`, so initial-box splits and domain splits combine. A cut at `t₀` is an
initial split in `u`. The search `tmCutSearch` (untrusted) steps as `tmSearch` and cuts before a
step whose remainder width `|A·R|` passes `rlim` (then `rlim := max(rlim, |A·R|)·grow`), in the
`u`-coordinate with the largest coefficient mass in degree `≥ 2` (`cutDim`), up to `depth` cuts per
path.

Theorems (standard axioms only): `evalP_cut` (the substituted polynomial at
`v = u` with `vᵈ = 2uᵈ - s` equals `T(u)`), `tmIn_cut` (a point of the model lies in one of the two
reparametrised halves), `tmTreeGo_sound`, `tmTreeGo_follow`, `tmTree_piece` (a checked tree is a
`PieceOK` piece), `tmTree_sound`, `tmTree_exists_unique`, `tmTreeSplit_sound`,
`tmTreeSplit_exists_unique`. Example: `vdp_cut_exu` (`Examples/ODETMCut.lean`, native): Van der
Pol from `[1.95, 2.05] × [-0.05, 0.05]` to `t = 1` with one cut; goal `[1.4296, 1.5856] ×
[-0.8203, -0.7420]` against `[1.4295, 1.5868] × [-0.8204, -0.7400]` for one model.

### Domain splits: measurements

Order 12, `tol = 1e-14`, `hs = dyadicSteps H 6`, degree `M` as before. Bench driver `diag11` (an
IO copy of `tmCutSearch`; with `par` it runs the halves of the top cuts in parallel, and the check
can be split at those cuts too, the same conjunction as `tmTreeGo`). Same loaded box and
20-minute limit as above; every sampled end point lies inside every box listed.

| system, box, `t₁`, `H` | before | domain splits: leaves, cuts, widths, search + check | sampled hull |
|---|---|---|---|
| Van der Pol, 0.1, 1, 1/50 | TM 0.157, 0.080 (`vdp_exuTM` goal) | 2 leaves (1 cut): 0.1559, 0.0783 | 0.154, 0.076 |
| Van der Pol, 0.1, 2, 1/50 | TM 0.351, 0.367 | 4 leaves (`rlim0 = 1e-7`, depth 2): 0.343, 0.357; 48 + 48 s | 0.338, 0.350 |
| Van der Pol, 0.1, 10, 1/10 | 4 initial TM pieces: 0.0189, 0.383; 456 + 301 s | 16 leaves (`rlim0 = 1e-4`, grow 4): 0.0151, 0.378; 29 + 16 s with the faster checker (was: check not done in 20 min) | 0.0107, 0.360 |
| Van der Pol, 0.5, 5, 1/20 | 16 initial TM pieces: 1.36, 1.31; 468 + 613 s | 16 leaves (cuts from `t = 0` to `1.6`, `rlim0 = 1e-9`, grow 8): 1.46, 1.73; 4341 steps; 494 + 417 s (parallel check), 17 + 15 s with the faster checker | 1.26, 1.19 |
| Van der Pol, 0.5, 5, 1/20 | | 64 leaves, `rlim0 = 1e-3` (late cuts): every path blows up near `t = 4.2`, fails | |
| Lorenz, 1e-2, 2, 1/50 | TM 0.0817, 0.108, 0.129 | 2 leaves (one cut at `t = 0.0025`): 0.0814, 0.107, 0.128; 43 + 29 s with the faster checker (was: check not done in 20 min) | 0.0809, 0.106, 0.128 |

With the faster checker (below): Lorenz `10⁻²` at `t = 3`, 4 leaves (depth 2): 1.50, 2.10, 2.72,
83 + 53 s; Lorenz `10⁻³` at `t = 6`, single Taylor model: 1.16, 1.85, 1.54 (hull 1.09, 1.71, 1.50),
106 + 65 s (the check used to time out); Van der Pol `0.5` at `t = 10`, 32 leaves: fails (the
models blow up; not a speed problem).

What this shows:

- The substitution keeps the Taylor model, so a cut does not regrow at once as a re-boxed time cut
  does, and both are sound and cheap to check (exact rational arithmetic).
- But a cut does not shrink the remainder `R` already accumulated, and the interval Jacobian keeps
  multiplying it. Late cuts (when `R` is already large) do not save a run that is about to blow up
  (Van der Pol `0.5`, `rlim0 = 1e-3`: all 64 paths fail). Early cuts work, but then they are close
  to initial splits: on Van der Pol `0.5` at `t = 5`, 16 leaves give 1.46 × 1.73 against
  1.36 × 1.31 for 16 initial pieces (about 10% fewer steps, because early steps are shared).
- Small gains at short times (Van der Pol `0.1`: 2–3% narrower at `t = 1`, `t = 2`).
- So in these tests domain splits did not beat initial-box splits; a better cut rule (or a way
  to split or shrink `R` as well) would be needed.

### Checker speed

Profiled with stack sampling; the Taylor-model step is dominated by interval polynomial products.
Changes (results are bit-for-bit the same):

- `monoIP` read powers with `List.getD`, whose default `b^e` was computed on every lookup;
  `tabGet` matches instead (`tabGet_eq`).
- The power tables were `p + 2` long but the field polynomials need higher powers (Lorenz up to
  15); `tmTabN` sizes them by the largest exponent.
- `ipScale` converts its rational once, not once per term.
- `Interval64.mul`: `accCorner` is `@[inline]` (it allocated a boxed tuple per corner).
- `parAnd a b` (`Task.spawn` on `a`, then `b`): the two halves of a `splitCheck` split and of a
  `tmTreeGo` cut are checked in parallel in compiled code. `parAnd a b = (a () && b ())` by `rfl`
  (`parAnd_eq`), so the kernel and the proofs see `&&`.

Van der Pol `0.1` to `t = 2`, one model: 11.2 + 11.2 s → 1.5 + 1.5 s before the `accCorner` change;
Lorenz `10⁻²` to `t = 0.5`: 9.1 + 9.2 s → 4.5 + 4.6 s from that change. The table above has the
long runs (shared box, so times vary by about 2×).

## Double-double Taylor models and goals (`ODETM128`)

`Interval128/ODETM128.lean`; proofs `RealFPMathlib/ODETM128.lean`, `ODETM128Cut.lean`.

**Taylor models in double-double.** `tmCheckPD fs p M t0 hs bs0 cs t1 goal tube` takes the inputs
and certificates of `tmCheckP` (`List TStepV`). Three parts move to `Interval128`: the interval
polynomials (`IvPolyD`, coefficients `Interval128`); the step polynomial `φ(a, T(u)) − T'(u)` and
its range on the unit box (`tmDeltaD`, `ipRangeD`); and the remainder update
`R' ⊇ A'⁻¹(Δ + E) + (A'⁻¹·J·A)·R` (`tmBoxesD`, then `allSubD`). `tmTreeCheckD`,
`tmTreeSplitCheckD` and `tmSplitCheckD` are the cut and split versions; `tmCheckPD` is
`tmTreeCheckD` on a tree with no cuts (`TmTree.ofList`). The searches `tmSearchD`, `tmCutSearchD`
and `tmSplitSearchD` write `T'` with the double-double midpoints of the coefficients. The
binary64 certificates of `tmSearch` are accepted too.

**Goals in double-double.** At the end of a run the binary64 box `X` used to be the only output.
`lohCheckPQ` / `lohSplitCheckPQ` (Lohner steps exactly as in `lohCheckPD`, same certificates and
search `lohSearchPD`) and the Taylor-model checkers above also accept a goal coordinate `i` when
the final state, evaluated in double-double, lies in `goalᵢ`. For Lohner the state is
`(c + A·R)ᵢ` (`affGoalD`); for Taylor models it is `range(Tᵢ) + (A·R)ᵢ` (`tmGoalD`). The
comparison is exact, on the rational values of the double-double endpoints (`gGe`, `gLe`). Each
coordinate may use either box. `lohHullD`, `tmHullD` and `splitHullTD` return the narrower box
per coordinate, as a goal to state.

What stays binary64, and why that does not limit the result:

- The certificate boxes `X'` (and the a priori box `B`). `X'` only feeds the next step's Picard
  box and the hull on which `J` is evaluated. Both multiply the small `R`, so their `~10⁻¹⁵`
  relative width costs about `10⁻¹⁵·|R|`.
- `R'` is stored as binary64, but it is centred at `0`, so binary64 keeps it to full relative
  precision (`~10⁻²⁶` wide intervals, rounded outward by `10⁻⁴²`).
- The Taylor remainder `E`, the Jacobian `J` and `φ(X)`. `E` is `O(tol·h)` (`~10⁻²⁸`) and `J`
  multiplies `R`, so their binary64 relative error is again about `10⁻¹⁶` of quantities near
  `10⁻²⁶`. `φ(X)` only enters `X'`. Computing them in double-double would cost about 3× per step
  and gain nothing measurable.
- The precise part of the state, `c` (or `T`) and `A`, is rational.

So the width at `t₁` is set by the double-double arithmetic, the truncation `tol` and the flow's
growth, not by binary64 rounding of the coordinates.

Theorems (standard axioms only):

- step and goal: `tmStepD_sound` (same conclusion as `tmStep_sound`), `tmGoalD_sound`,
  `affGoalD_sound`; the polynomial layer `ipAddD_has`, `ipMulD_has`, `ipEvalPolyD_has`,
  `ipRangeD_mem`;
- runs: `tmTreeGoD_sound` / `_follow`, `lohGoPQ_sound` / `_follow`;
- the checkers, each a `PieceOK` piece and with the usual `_sound` and `_exists_unique`:
  `tmTreeD_*`, `tmTreeSplitD_*`, `tmPD_*`, `tmSplitD_*`, `lohPQ_*`, `lohSplitPQ_*`.

Example: `RealFPMathlib/Examples/ODE128.lean`, `lorenz_exuQ1` (native, about 70 s with the
check below). The Lorenz solution from `(15, 15, 36)` exists and is unique on `[0, 1]`, and
`x(1)` is within `10⁻²⁴` of the reference. `lorenz_checkPD_floor` shows that `lohCheckPD` rejects
the same goal with the same certificate.

### Usage

```lean
open Interval64.KF

-- Lohner, goal below 1e-15: search as for lohCheckPD, read the double-double box, check.
def cert : List LStepV :=
  lohSearchPD lorenzFs 24 1 8 0 1 (dyadicSteps (1 / 50) 6) 1e-26 [(15, 15), (15, 15), (36, 36)] 100000
#eval (lohHullD [(15, 15), (15, 15), (36, 36)] cert)   -- rational box, about 2e-26 wide
theorem chk : lohCheckPQ lorenzFs 24 0 (dyadicSteps (1 / 50) 6) [(15, 15), (15, 15), (36, 36)]
    cert 1 lorenzGoalQ1 lorenzTubeL = true := by native_decide
-- lohPQ_exists_unique chk (by simp [lorenzTubeL]) lip (n := 3) rfl x0 hx0

-- Taylor models in double-double: the arguments of tmSearch / tmCutSearch.
def tr : TmTree := tmCutSearchD fs p M 1 8 t0 t1 hs tol bs0 100000 depth rlim0 grow 1e3
#eval tmHullD bs0 tr
-- tmTreeCheckD fs p M t0 hs bs0 tr t1 goal tube = true  ⟹  tmTreeD_exists_unique …
```

Choose `p` and `tol` for the width you want. The update error per step is about
`tol · h · (local growth)`; `p = 24`, `tol = 1e-26` reaches `2·10⁻²⁶` at `t = 1` and `p = 32`,
`tol = 1e-30` reaches `6·10⁻²⁷`. The double-double rounding (`~10⁻³²` relative) is the floor
after that.

### Double-double goals and Taylor models: measurements

Lorenz from `(15, 15, 36)`, `hs = dyadicSteps (1/50) 6`, compiled, search + check (bench driver
`diag12`, the same certificate checked by `lohCheckPD` and by `lohCheckPQ`). A 45-digit reference
(two mpmath Taylor-series runs, order 40 / 80 digits and order 50 / 90 digits, agreeing to 40
digits) lies inside every box. Shared 8-core box: two benchmarks ran at once.

| `t₁` | p, `tol`, steps | `lohCheckPD` width (table above) | `lohCheckPQ` widths | search + `PD` check / `PQ` check |
|---|---|---|---|---|
| 1 | 24, 1e-26, 236 | 7.1e-15 | 1.8e-26, 6.4e-27, 2.2e-26 | 18 + 11 / 10 s |
| 1 | 32, 1e-30, 148 | 7.1e-15 | 4.5e-27, 1.6e-27, 5.7e-27 | 77 + 51 / 49 s |
| 2 | 24, 1e-26, 475 | 1.8e-15 | 1.3e-26, 1.9e-26, 2.2e-26 | 31 + 16 / 16 s |
| 2 | 32, 1e-30, 293 | 1.8e-15 | 4.3e-27, 6.1e-27, 6.6e-27 | 124 + 70 / 67 s |
| 10 | 24, 1e-26, 2402 | 1.8e-15 | 7.2e-22, 1.3e-21, 8.0e-22 | 141 + 58 / 58 s |
| 10 | 28, 1e-28, 1658 | 1.8e-15 | 2.2e-22, 4.0e-22, 2.5e-22 | 243 + 89 / 90 s |
| 20 | 24, 1e-26, 4906 | 7.1e-15 | 1.4e-18, 3.3e-18, 3.7e-19 | 320 + 113 / 114 s |

The double-double goal costs nothing measurable: the steps are those of `lohCheckPD`. The width
now follows the flow's growth from about `10⁻²⁶`: `10⁻²¹` at `t = 10`, `3·10⁻¹⁸` at `t = 20`,
against the `~10⁻¹⁵` binary64 floor before.

Wide boxes, Taylor models, order 12, `tol = 1e-14`, the parameters of the domain-split table
(`diag12`, `tm64` = `tmTreeCheck`, `tm128` = `tmTreeCheckD`; same box load for both):

| system, box, `t₁` | binary64: widths, search + check | double-double: widths, search + check |
|---|---|---|
| Van der Pol, 0.1, 10 (16 leaves) | 0.0151, 0.378; 58 + 54 s | 0.0151, 0.378; 70 + 66 s |
| Van der Pol, 0.5, 5 (16 leaves) | 1.46, 1.73; 62 + 60 s | 1.46, 1.73; 75 + 74 s |
| Van der Pol, 0.5, 10 (32 leaves) | fails (blows up) | fails (blows up at `t ≈ 7.7`) |
| Lorenz, 1e-2, 2 (2 leaves) | 0.0814, 0.107, 0.128; 52 + 48 s | 0.0815, 0.107, 0.128; 68 + 65 s |
| Lorenz, 1e-2, 3 (4 leaves) | 1.50, 2.10, 2.72; 150 + 145 s | 1.50, 2.11, 2.72; 347 + 350 s |
| Lorenz, 1e-3, 6 (one model) | 1.16, 1.85, 1.54; 69 + 65 s | 1.16, 1.85, 1.54; 78 + 100 s |

With a wide box the widths are the same. They are set by the degree-`M` truncation (terms above
`M` bounded on the unit box) and by the Lohner remainder wrapping under the interval Jacobian.
Both are many orders of magnitude above binary64 rounding (`|R| ~ 10⁻³…1` against `10⁻¹⁶`
relative). Double-double removes an error that was not there and costs 1.2–2.3× per step. Van der
Pol `0.5` to `t = 10` still blows up. The double-double Taylor-model checker is useful for narrow
boxes or points with a goal below `10⁻¹⁵` (test: `x' = x` from `1` to `e ± 10⁻²⁷`).

## Limitations

- **Wrapping effect.** The state is an axis-aligned box and each step is an Euler / Taylor-2 box,
  so the error grows with the sensitivity of the flow: the global error is `O(h²)` per unit time
  (order 2) times the growth of the box under the dynamics. Rotations (harmonic oscillator) gain
  width from the box wrapping, and unstable or chaotic systems blow up quickly (see the table).
  `odeCheck` keeps this behaviour; the remedy is `lohCheck` (above), which keeps `x = c + A·r`.
- `odeCheck`: fixed steps from a grid (`odeGrid`; the grid is an input, so an untrusted search can
  pick it). `lohCheckV` takes per-step sizes chosen by an adaptive search.
- `odeCheck`: order 1 or 2 only (`lohCheck`: any order). The second-order step needs `f` to be differentiable on the whole a priori box
  (no `atan2`, no zero denominators, no `|·|` of an argument that can be 0); otherwise the order-1 enclosure is used.
- Initial value problems with a box of initial data (or a point); parameters are not boxed
  (put a parameter in the state with `p' = 0`).
- Kernel mode is slow for transcendental right-hand sides (see above); use native mode.
- `lohCheckP` (high order) accepts polynomial fields only; transcendental fields use
  `lohCheckV` (symbolic Lie derivatives, practical to order about 6).
- Chaotic systems: with `lohCheckP` the width starts at about `1e-11` (double rounding) and then
  grows with the flow's sensitivity; Lorenz from `(15, 15, 36)` stays under `1e-3` to `t = 19`.
  `lohCheckPD` (double-double step) lowers the floor to the binary64 output rounding (`~1e-15`):
  `2e-14` at `t = 30`, `3e-10` at `t = 40`, under `1e-3` to `t = 55`. `lohCheckPQ` (same
  certificate, double-double goal) removes that floor: `2e-26` at `t = 1`, `1e-21` at `t = 10`,
  `3e-18` at `t = 20`.
- Wide initial boxes: `tmCheckP` (Taylor models) keeps the dependence on the initial point up to
  degree `M` and is near the true hull on the tested cases, but the Lohner remainder still wraps
  and the polynomial arithmetic is slow (about 25–45× `lohCheckP` per step, before the checker
  speed-up below); no symbolic parameters. Initial-box splits (`splitCheck`) and Taylor-model domain
  cuts (`tmTreeCheck`) reach further, at the price of one run per leaf; a cut made late, when the
  remainder is already large, does not help. `lohCheckPD`, `tmCheckP` and the cut and split
  checkers built on them need `native_decide` (they run on the C kernels); only `lohSplitCheckP`
  with `loh_splitP%` is kernel-checkable.
- Existence and uniqueness are proved for `lohCheckV`, `lohCheckP`, `lohCheckPD` and `tmCheckP` with a tube and `lipOK`
  (`lohV_exists_unique`, `lohP_exists_unique`); not for `odeCheck`/`odeCheckC`/`lohCheck` (uniform steps), though the
  same proof applies (a uniform run is a `lohCheckV` run with one step size).
