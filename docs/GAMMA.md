# Gamma and log-Gamma

<!-- Copyright Roger Schlafly. Apache-2.0. -->

`RealFPMathlib/Extensions/Gamma.lean` registers Mathlib's `Real.Gamma` and
`RealFP.lgamma x = Real.log (Real.Gamma x)` for the `interval` tactic.
Import `RealFPMathlib`, or import `RealFPMathlib.Extensions.Gamma` together with
`RealFPMathlib.Front`.

```lean
theorem gamma_half :
    (1.772453850905 : ℝ) < Real.Gamma (1/2) ∧ Real.Gamma (1/2) < 1.772453850906 := by
  interval

theorem gamma_minimum :
    ∀ x ∈ Set.Icc (1 : ℝ) 2, 0.885 ≤ Real.Gamma x := by
  interval
```

## Method

For `x > 0`, let
`g(x) = log Γ(x) − ((x − 1/2) log x − x + (1/2) log (2π))`.
The theorems `RealFP.GammaProof.stirlingS6_le_stirlingRem` and
`RealFP.GammaProof.stirlingRem_le_stirlingS7` prove
`S₆(x) ≤ g(x) ≤ S₇(x)`, where

- `S₆(x) = 1/(12x) − 1/(360x³) + 1/(1260x⁵) − 1/(1680x⁷) + 1/(1188x⁹) − 691/(360360x¹¹)`
- `S₇(x) = S₆(x) + 1/(156x¹³)`.

The second derivatives of the corresponding differences over a unit step are rational functions
whose numerators have nonnegative coefficients for `x > 0`. Integrating twice from infinity
and telescoping the unit steps gives the bounds. The limit `g(x) → 0` follows from Mathlib's
Stirling theorem and the Bohr–Mollerup theorem. For `x ≥ 16`, the gap between the two Stirling
bounds is less than `1.4 × 10⁻¹⁸`.

Positive arguments are shifted by an integer `k` to `y = x + k ≥ 16`, using
`Γ(x) = Γ(x+k) / ∏_{j<k} (x+j)`. Negative non-integers are shifted into `(0, 1)` by the
same recurrence, reversing the endpoints when the product is negative. The rational bounds are
rounded outwards.

On an interval, the evaluator uses that Gamma decreases on `(0, 1]` and increases on `[2, ∞)`.
Across the minimum in `(1, 2)`, the upper bound comes from the endpoints, and the lower bound
comes from secant slopes of the convex function `log Γ`.

## Implementations and trust

| File | Contents |
|---|---|
| `Interval64/Gamma.lean` | Rational specification, binary64 enclosures, `Interval64.gamma`, `Interval64.lgamma`, and `Interval64.Directed` point bounds |
| `c/iv64_transc.c` | Directed-rounding C implementation using the same Stirling bounds and CORE-MATH `log`/`exp` |
| `RealFPMathlib/Extensions/Gamma.lean` | Soundness proofs and registration with `@[realfp_fn]` |
| `RealFPMathlib/Examples/Gamma.lean` | Kernel-checked examples with timings |
| `RealFPMathlib/Tests/GammaTest.lean` | Poles, integers, negative intervals, and the minimum |

Default kernel proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`.
The four C hooks are listed in `scripts/native_hooks.json`. Compiled code uses these hooks.
Native proofs additionally depend on the compiler and native evaluation mechanism.

From the repository root:

```sh
python3 scripts/check_native_hooks.py
lake build interval64_tests
lake exe interval64_tests
```

`gammaTests` in `tests/lean/Interval64Test.lean` compares the C hooks with the Lean specification
on fixed and seeded random inputs, checks the closeness of corresponding endpoints, and checks
intervals. The comparison requires the independently computed enclosures to overlap and their
endpoints to be close; it does not require bit-identical endpoints.

The rational functions `Interval64.Gamma.gammaPosBounds` and
`Interval64.Gamma.lgammaPosBounds` accept a precision argument. Above 64 bits they shift to
`16 + p/2` to reduce the Stirling error.

In Python, expressions passed to the proof interface accept `gamma(x)` and `lgamma(x)`,
which translate to `Real.Gamma x` and `RealFP.lgamma x`.

## Timings

All examples below use the default kernel mode. Wall-clock times for elaborating and checking
each theorem (excluding imports), measured with synchronous elaboration:

| Theorem | Statement | Time |
|---|---|---|
| `gamma_half` | 12 decimal places for Γ(1/2) | 0.406 s |
| `gamma_half_sqrt_pi` | Γ(1/2) compared with √π | 0.285 s |
| `gamma_half_to_three` | Γ(x) on [0.5, 3] | 2.865 s |
| `gamma_two_to_three` | Γ(x) on [2, 3] | 0.311 s |
| `gamma_minimum` | Γ(x) ≥ 0.885 on [1, 2] | 2.574 s |
| `gamma_neg_half` | Γ(−1/2) | 0.364 s |
| `gamma_neg_three_halves` | Γ(−3/2) | 0.360 s |
| `lgamma_half` | log Γ(1/2) | 0.273 s |
| `lgamma_thousand` | log Γ(1000) | 0.190 s |
| `gamma_half_rational` | 15 decimal places for Γ(1/2), direct rational bounds | 0.342 s |

## Limitations

- **Gamma and log-Gamma:** the kernel interval evaluator returns `KI.whole` for intervals containing a pole (zero or a negative integer), and for NaN or infinite input endpoints; proofs over such intervals fail. Negative intervals are supported only when strictly inside `(−m, −m+1)` for `1 ≤ m ≤ 170`. Point evaluation of negative arguments below −172 returns an unbounded enclosure.
- **Gamma range:** `log Γ` (`RealFP.lgamma`) supports only positive arguments. For `x ≥ 172`, the binary64 enclosure of `Γ(x)` is `[MaxFinite, +∞]`; use `RealFP.lgamma` for large arguments.
- **Gamma derivatives:** no derivative is registered for `Real.Gamma` or `RealFP.lgamma`, so derivative-based tactics (including `integral_bound`, centred forms and Taylor models) do not automatically handle them.
- **Gamma bindings:** Python proof expressions accept `gamma` and `lgamma`. The separate Python `realfp.Interval64` API and the JavaScript `@realfp/interval` package do not expose Gamma.
