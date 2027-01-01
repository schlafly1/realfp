# Riemann zeta and Bessel functions

`RealFPMathlib/Extensions/Zeta.lean` and `RealFPMathlib/Extensions/Bessel.lean` register
the following real-valued functions for the `interval` tactic. Import `RealFPMathlib`, or
import both extensions together with `RealFPMathlib.Front`. Use `open RealFP` for the short names.

- `RealFP.zeta s = (riemannZeta (s : ℂ)).re`, from Mathlib's `riemannZeta`.
  For `s > 1`, `RealFP.ZetaProof.ofReal_zeta` proves that its complex cast equals
  `riemannZeta (s : ℂ)`.
- `RealFP.besselJ n x = (Complex.besselJ (n : ℂ) (x : ℂ)).re` for `n : ℕ`, from Mathlib's
  `Complex.besselJ`, with `RealFP.besselJ0 = RealFP.besselJ 0` and
  `RealFP.besselJ1 = RealFP.besselJ 1`. `RealFP.BesselProof.ofReal_besselJ` relates the
  real function to Mathlib's complex function.

```lean
open Real RealFP

theorem zeta_two :
    |zeta 2 - π ^ 2 / 6| < (1e-14 : ℝ) := by
  interval

theorem zeta_three :
    (1.20205690315959 : ℝ) < zeta 3 ∧ zeta 3 < (1.20205690315960 : ℝ) := by
  interval

theorem bessel_zero_sign_change :
    (0 : ℝ) < besselJ0 (2.404 : ℝ) ∧ besselJ0 (2.405 : ℝ) < (0 : ℝ) := by
  interval

theorem bessel_one :
    (0.44005058574493 : ℝ) < besselJ1 1 ∧ besselJ1 1 < (0.44005058574494 : ℝ) := by
  interval
```

The sign change, together with continuity, gives a zero of `J₀` in `(2.404, 2.405)` by the
intermediate value theorem. The example itself only proves the sign change.

## Zeta method

For real `s > 1`, `ζ(s) = ∑_{n ≥ 1} n⁻ˢ`.

- For `1 < s < 25`, the evaluator sums the first 23 terms and uses two Euler–Maclaurin
  expansions starting at `N = 24`. Let `f(t) = t⁻ˢ` and
  `B = ∑_{n=1}^{N-1} n⁻ˢ + N¹⁻ˢ/(s − 1) + N⁻ˢ/2`.
  `RealFP.ZetaProof.zeta_em_bounds` proves
  `B + C₄ ≤ ζ(s) ≤ B + C₄ − f⁽⁹⁾(N)/47900160`, where
  `C₄ = −f′(N)/12 + f⁽³⁾(N)/720 − f⁽⁵⁾(N)/30240 + f⁽⁷⁾(N)/1209600`.
  The proof uses explicit Bernoulli polynomials on each unit interval and telescopes the result.
- For `25 ≤ s < 64`, the first seven terms are combined with an integral bound on the tail:
  `∫₈^∞ t⁻ˢ dt ≤ ∑_{n ≥ 8} n⁻ˢ ≤ 8⁻ˢ + ∫₈^∞ t⁻ˢ dt`.
- For `s ≥ 64`, the result is within `[1, 1 + 2⁻⁶⁰]`.

The powers `n⁻ˢ` are enclosed using logarithm and exponential bounds.
On an interval `[a, b] ⊂ (1, ∞)`, monotonicity gives the enclosure from the lower bound at
`b` and the upper bound at `a`. If the interval contains `1` or values below `1`, the
evaluator returns `KI.whole`.

## Bessel method

For `|x| ≤ 32`, the evaluator uses the power series

`Jₙ(x) = (x/2)ⁿ ∑_{k ≥ 0} (−1)ᵏ (x²/4)ᵏ / (k! (n + k)!)`

in outward-rounded fixed-point arithmetic. It stops after an even index, once the term
magnitudes decrease. The alternating-series bound says that the remaining sum lies between
the negative of the next term and zero.

The integral representations
`J₀(x) = (1/π) ∫₀^π cos(x sin θ) dθ` and
`J₁(x) = (1/π) ∫₀^π sin θ sin(x sin θ) dθ`
show that both functions lie in `[−1, 1]`, and that
`|J₀(x) − J₀(y)| ≤ |x − y|` and `|J₁(x) − J₁(y)| ≤ |x − y|/2`.
On a nondegenerate interval contained in `[−32, 32]`, the evaluator widens the enclosure at
a midpoint by these Lipschitz bounds and intersects with `[−1, 1]`. If the input is outside
`[−32, 32]` or extends beyond it, the result is the globally sound bound `[−1, 1]`.

## Implementations and trust

| File | Contents |
|---|---|
| `Interval64/Zeta.lean` | Rational specification, binary64 enclosures, `Interval64.zeta`, and `Interval64.Directed` point bounds |
| `Interval64/Bessel.lean` | Fixed-point specification, binary64 enclosures, `Interval64.besselJ0`, `Interval64.besselJ1`, and `Interval64.Directed` point bounds |
| `c/iv64_transc.c` | Directed-rounding C implementations: binary64 Euler–Maclaurin for zeta, and 256-bit fixed point (128 fractional bits) for Bessel functions |
| `RealFPMathlib/Extensions/Zeta.lean`, `RealFPMathlib/Extensions/Bessel.lean` | Soundness proofs and registration with `@[realfp_fn]` |
| `RealFPMathlib/Examples/ZetaBessel.lean` | Kernel-checked examples with timings |
| `RealFPMathlib/Tests/ZetaBesselTest.lean` | Pole, domain, negative arguments, and fallback cases |

Default kernel proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`.
The six C hooks are listed in `scripts/native_hooks.json`. Compiled code uses these hooks.
Native proofs additionally depend on the compiler and native evaluation mechanism.

From the repository root:

```sh
python3 scripts/check_native_hooks.py
lake build interval64_tests
lake exe interval64_tests
```

`zetaBesselTests` in `tests/lean/Interval64Test.lean` compares the C hooks with the Lean
specification on fixed and seeded random inputs, including the zeta pole, the transitions
between evaluation methods, negative arguments, and the smallest subnormal arguments.
As for Gamma, the general comparison requires overlapping enclosures with close endpoints.

In Python, expressions passed to the proof interface accept `zeta(x)`, `besselJ0(x)` and
`besselJ1(x)`. The aliases `j0(x)` and `j1(x)` are also accepted.

## Timings

TIMINGS_PLACEHOLDER

## Limitations

- **Zeta:** only real arguments greater than 1 are supported. If an interval contains 1 or any value below 1, or has a NaN or infinite endpoint, the interval evaluator returns \`KI.whole\`; proofs that need a bounded enclosure fail. Complex arguments and real arguments below 1 (via the functional equation) are not implemented. The tactic recognizes \`RealFP.zeta\`; rewrite \`riemannZeta\` using \`RealFP.ZetaProof.ofReal_zeta\` first.
- **Zeta precision:** for \`s ≥ 64\`, the enclosure is the coarse bound near \`[1, 1 + 2⁻⁶⁰]\` (rounded outward to a slightly wider binary64 interval in C). Binary64 tactic proofs are limited to binary64 precision.
- **Bessel range:** \`J₀\` and \`J₁\` use the power series only on \`[−32, 32]\`. For finite points or intervals outside this range, the result is \`[−1, 1]\`; no asymptotic expansion is used. NaN or infinite interval endpoints give \`KI.whole\`. On wide intervals the midpoint Lipschitz bound can be loose.
- **Bessel orders:** only \`RealFP.besselJ0\` and \`RealFP.besselJ1\` are registered for the tactics and have proved enclosures. \`RealFP.besselJ n\` is defined for every \`n : ℕ\`, but higher orders are not registered. Bessel functions of the second kind and non-integer orders are not supported.
- **Zeta and Bessel derivatives:** no derivatives are registered for \`RealFP.zeta\`, \`RealFP.besselJ0\` or \`RealFP.besselJ1\`, so derivative-based tactics (including \`integral_bound\`, centred forms and Taylor models) do not automatically handle them.
- **Zeta and Bessel bindings:** Python proof expressions accept \`zeta\`, \`besselJ0\`, \`besselJ1\`, \`j0\` and \`j1\`. The separate Python \`realfp.Interval64\` API and the JavaScript \`@realfp/interval\` package do not expose these functions.
