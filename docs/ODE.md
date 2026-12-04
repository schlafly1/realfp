# Verified ODE enclosures

*On `main` after merge, not yet in a release.*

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

## Limitations

- **Wrapping effect.** The state is an axis-aligned box and each step is an Euler / Taylor-2 box,
  so the error grows with the sensitivity of the flow: the global error is `O(h²)` per unit time
  (order 2) times the growth of the box under the dynamics. Rotations (harmonic oscillator) gain
  width from the box wrapping, and unstable or chaotic systems blow up quickly (see the table).
  The remedy is a Lohner / QR step or Taylor models (not implemented), or smaller steps.
- Fixed steps from a uniform grid (`odeGrid`); no adaptive step control (the grid is an input, so
  an untrusted search can pick it).
- Order 1 or 2 only. The second-order step needs `f` to be differentiable on the whole a priori box
  (no `|·|`, no `atan2`, no zero denominators); otherwise the order-1 enclosure is used.
- Initial value problems with a box of initial data (or a point); parameters are not boxed
  (put a parameter in the state with `p' = 0`).
- Kernel mode is slow for transcendental right-hand sides (see above); use native mode.
- No existence or uniqueness theorem is proved (not needed for the enclosure). Uniqueness of the
  solution would follow from Mathlib's `IsPicardLindelof` / `ODE_solution_unique` when `f` is
  Lipschitz on the tube; not wired up.
