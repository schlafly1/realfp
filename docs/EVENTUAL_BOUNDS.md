# Eventual bounds (`eventually_bound`, `#realfp_eventually`)

`eventually_bound` proves inequalities **for all sufficiently large** `n : ℕ` or `x : ℝ`:

```lean
import RealFPMathlib.EventualTactic

example : ∀ x : ℝ, 10 ≤ x → 1 / x ^ 2 ≤ 1 / 100 := by eventually_bound
example : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ Real.sqrt x := by eventually_bound
example : ∀ n : ℕ, 10 ≤ n → (n : ℝ) ^ 3 ≤ 2 ^ n := by eventually_bound
example : ∀ n : ℕ, 4 ≤ n → (2 : ℝ) ^ n ≤ (n.factorial : ℝ) := by eventually_bound
example : ∀ n : ℕ, 1 ≤ n →
    ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by eventually_bound
example : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 2 ≤ 2 ^ n := by eventually_bound
example : ∃ N : ℕ, ∀ n ≥ N, (100 : ℝ) * n ≤ (n : ℝ) ^ 2 := by eventually_bound

#realfp_eventually fun n : ℕ => (n : ℝ) ^ 3 ≤ 2 ^ n
-- least certified N = 10 … ; at n = 9 the claim is false (refuted by norm_num)
```

The tactic is in `RealFPMathlib/EventualTactic.lean` (imported by `import RealFPMathlib`; the
`realfp` front tactic does not route to it). The soundness lemmas are in `RealFPMathlib/Eventual.lean`. Tests:
`RealFPMathlib/Tests/EventualTest.lean`; examples: `RealFPMathlib/Examples/Eventual.lean`.

## Goal shapes

| Goal | Notes |
|---|---|
| `∀ x : ℝ, X ≤ x → f x ≤ g x` (also `<`, `≥`, `>`, `x ≥ X`) | `X` a rational numeral |
| `∀ n : ℕ, N ≤ n → f n ≤ g n` (also `n ≥ N`) | `n` may occur as `(n : ℝ)`, as the exponent of `a ^ n` (`a > 0`), and inside `Finset.range n` / `Finset.Icc a n` sums and `n.factorial` (step method) |
| `… → f ∈ Set.Icc a b` and conjunctions `P ∧ Q` | split into separate bounds |
| `∀ᶠ n in Filter.atTop, P n` (ℕ or ℝ) | rewritten to `∃ N, ∀ n ≥ N, P n` |
| `∃ N, ∀ n ≥ N, P n` | cut-offs 1, 2, 4, …, 2³⁰ are tried in turn (`(cutoff := N)` fixes it); the first that is proved is used, not necessarily the least |

`#realfp_eventually (opts)* fun n : ℕ => P n` reports the **least** `N` for which
`∀ n ≥ N, P n` is certified: doubling finds a provable cut-off `N₀`, the points below `N₀` are
then decided one by one (downwards) until one fails, and that point is reported as evidence
(`refuted by norm_num` when it is provably false). Finally the statement at the reported `N` is
proved again by `eventually_bound`. `(max := m)` bounds the doubling (default `2²⁰`).

## Options

| Option | Default | Meaning |
|---|---|---|
| `(trust := kernel \| native)` | inherit (`kernel` unless `set_option realfp.native true`) | `decide +kernel` or `native_decide` for the certificate checks |
| `(cutoff := N)` | searched | cut-off for `∃ N` / `∀ᶠ` goals (LeanCert: `eventual_bound using N`) |
| `(points := m)` | 64 | how far above `N` the tail may start, the points in between being checked one by one (`interval_cases`) |
| `(strategy := s)` | `all` | `poly`, `plain`, `log`, `exp`, `inv`, or `all` |
| `(steps := false)` | on | disable the step method |
| `(timeout := s)` | 120 | wall-clock budget in seconds (`0`: none), checked between strategies and cut-offs |
| `(budget := b)`, `(depth := d)`, `(order := k)` | 4000, as `interval` | interval search budget and box depth / derivative order |

`set_option trace.eventually true` shows which strategy succeeded and how long each one took.

## How it works

**Proved once in Lean (`Eventual.lean`), standard axioms only.**

* *Half-line certificates.* realfp intervals may have infinite endpoints (`Unbounded.lean`), so a
  derivative certificate (`checkD`, `IntervalDeriv.lean`) on the one-variable box `[X, +∞]`
  (`halfK X`) proves `∀ x ≥ X, e x ≤ c` (`tail_le`, `tail_lt`, `tail_ge`, `tail_gt`). No new
  checker was needed: `checkD_sound` holds for any well-formed environment.
* *Monotone tails.* When `e` does not stay below `c` with any margin (e.g. `1/x² ≤ 1/100` at
  `x = 10`), a certificate that `e' ≤ 0` on `[X, +∞]` plus an exact check at `X` (`evalQ`, exact
  rational evaluation, else an interval at the point) gives the bound (`tail_antitone`,
  `le_of_mono`, `pt_le`, …).
* *Glue lemmas* for the strategies: `nat_of_real` (a real tail gives the natural tail),
  `nat_split` (finitely many points plus a later tail), `of_exp_subst` (`x = exp u`),
  `of_inv_subst` (`x = 1/t`), `tail_log_le` (compare logarithms of positive sides),
  `pow_eq_exp_log`, `tail_and`, `eventually_of_tail_nat`.
* *Step method* (induction from `N`): `le_of_step_incr` (`f N ≤ g N` and
  `f(n+1) − f n ≤ g(n+1) − g n`) and `le_of_step_ratio` (positive `f, g`, `f N ≤ g N` and
  `f(n+1)/f n ≤ g(n+1)/g n`), with strict versions.

**Untrusted (`EventualTactic.lean`).** Everything else is search and glue: it may fail, but any
proof it produces is checked by Lean. The strategies, tried in order:

1. `poly` — rational functions, even when tight at infinity: substitute `x = X + z²`, clear
   denominators (`field_simp`), expand (`ring_nf`) and close by `positivity` (all coefficients
   nonnegative). Fast (≈0.1 s) and fails fast.
2. `plain` — interval certificate on `[X, +∞]`: split `[a, 2a]` pieces off the half-line
   (bounded pieces use the ordinary `interval` search), then a direct or monotone tail. This
   strategy also **refuses** false claims: it evaluates rigorously at `X, X+1, 2X+1, 10X+10,
   1000X+1000` and reports a point where the claim fails.
3. `log` — positive sides compared through `log` (simplified with `Real.log_*`), then `plain`.
4. `exp` — `x = exp u` (polynomial vs. exponential growth becomes linear vs. exponential).
5. `log ∘ exp`, `inv` (`x = 1/t`, then `field_simp` and `interval` on `(0, 1/X]`), `log ∘ inv`.

For `n : ℕ`: powers `a ^ n` are rewritten to `exp (n * log a)`, `(n : ℝ)` is abstracted to a real
variable `x ≥ N` (`nat_of_real`), and the real strategies run. If the tail from `N` fails, the
tail from `N + 1, N + 4, N + 16, N + 64` is tried with the points in between proved one by one
(`interval_cases`, then `norm_num` or an interval point check). If `n` occurs other than as
`(n : ℝ)` (sums, factorials), the step method unfolds one step (`Finset.sum_range_succ`,
`Finset.sum_Icc_succ_top`, `Nat.factorial_succ`, `pow_succ`), cancels, and proves the resulting
real-variable bound by the strategies above; the base case at `N` is a closed check.

## Speed (Linux x86-64, one `lean` process, December 2026)

| | C backend (AVX-512) | pure Lean (`IV64_BACKEND=pure`) |
|---|---|---|
| `Tests/EventualTest.lean` (15 goals, kernel unless marked) | 37 s | 60 s |
| `Examples/Eventual.lean` (11 theorems, 2 `#realfp_eventually`) | 25 s | 45 s |

Single goals (C backend, `lake lean`, including ≈3.5 s of imports): `2ⁿ ≤ n!` 4.3 s, Basel
partial sums 4.0 s, `n³ ≤ 2ⁿ` 7.2 s, `1 − n/(n+1) ≤ 1/n` 4.2 s, `x³ ≤ eˣ` 4.4 s, `log x ≤ √x`
10.4 s, `1/x² ≤ 1/100` 10.1 s, false claims refused in 4–9 s, `#realfp_eventually` for `n³ ≤ 2ⁿ`
7.3 s.

## Limits (honest)

* **Speed of transcendental tails.** The search evaluates the kernel functions (pure Lean,
  correctly-rounded `exp`/`log` on bit patterns) in the interpreter: about 4 ms per evaluation for
  rational expressions and about **35 ms per evaluation** when `exp`/`log` occur. A failing
  `plain` search with the default budget can take a minute or more; `(timeout := …)` bounds the
  whole tactic but a single search is not interrupted. Pick `(strategy := …)` when you know it.
* **Tight at infinity.** Interval arithmetic on `[X, +∞]` cannot prove bounds whose two sides have
  the same limit unless monotonicity or `poly` applies. Examples that are **not** proved:
  `arctan x ≤ π/2`; `log (1 + 1/n) ≤ 1/n`, `1/(n+1) ≤ log (1 + 1/n)`, `H_n ≥ log (n+1)` (the step
  increment `log(n+2) − log(n+1) ≤ 1/(n+1)` is tight at infinity); `(1 + 1/n)^n ≤ e`;
  `n^(1/n) ≤ 3/2` (all time out or fail at the default budget).
* **Exists / ∀ᶠ** use the first doubling cut-off that works, not the least one; use
  `#realfp_eventually` for the least.
* **Step method** handles one level of `Finset.range n` / `Finset.Icc a n` sums, `n.factorial`
  and `a ^ n` products, when one step simplifies to an expression in `(n : ℝ)` only (increments
  for sums, ratios for products). Nested sums, `Finset.prod` with irregular factors and
  sum-of-factorials are not handled.
* **Kernel cost.** Kernel checks of large `exp`/`log` certificates are slow (≈0.5 s per
  transcendental term); use `(trust := native)` for big ones.
* Heartbeats: each strategy has its own budget (`attemptHB`), but the whole tactic still counts
  against the surrounding declaration's `maxHeartbeats` (the Lean default is 200000). Raise
  `set_option maxHeartbeats N in` if a search (or a search followed by more work in the same
  declaration) hits a `(deterministic) timeout`.

## Comparison with LeanCert `eventual_bound` (alerad/leancert `44b323a`)

| | LeanCert `eventual_bound` | realfp `eventually_bound` |
|---|---|---|
| Goal family | `q / (n : ℝ) ^ k ≤ c` over `ℕ` (upper bounds of nonnegative rational multiples of reciprocal powers) | any `≤ < ≥ >`, `Set.Icc`, `∧` of expressions realfp evaluates (`+ − × ÷`, powers, `exp`, `log`, `sqrt`, `atan`, `rpow`, …), over `ℕ` and `ℝ`; sums and factorials by the step method |
| Checker | exact rationals (`checkReciprocalPowerUpper`) | interval derivative certificates on half-lines (`checkD`), exact `evalQ` endpoints |
| Infinite tail | symbolic monotonicity of `q/n^k` | half-line interval arithmetic, monotone tails, substitutions, induction |
| Cut-off for `∃ N` | exponential then binary search, replayed exactly; `eventual_bound using N` | doubling (first that works); `(cutoff := N)`; least `N` via `#realfp_eventually` |
| Reports | `eventual_bound?`, `leancert?` | `#realfp_eventually` (least `N`, evidence at `N − 1`), `trace.eventually` |
| False claims | not certified | refused with a rigorously evaluated counterexample point |
| Trust | kernel | kernel by default, `(trust := native)` |
