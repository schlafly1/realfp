# Finite sums (`sum_bound`, `#realfp_sum`)

`sum_bound` proves rigorous bounds on **finite sums of real numbers with concrete numeral
ranges** (`∑ i ∈ Finset.range N, f i ≤ c`, `≥`, `<`, `>`, `∈ Set.Icc a b`, conjunctions, and
arithmetic or comparisons between several sums and closed constants such as `π` or `log 100`).
The sum is not unrolled into a goal with `N` terms: the interval evaluator adds the term
enclosures in a **pairwise tree** and a single checked computation, whose soundness is proved
once (`RealFPMathlib/FiniteSum.lean`), decides the bound. The same design as `integral_bound` and
`interval`: kernel (`decide +kernel`, standard axioms only) by default, `native_decide` on request
for large `N`. Nothing new is trusted in the default mode.

```lean
import RealFPMathlib

open Real

example : (∑ i ∈ Finset.range 100, 1 / ((i : ℝ) + 1)) ∈ Set.Icc (5.18737751 : ℝ) 5.18737752 := by
  sum_bound

-- integral test: π²/6 - 1/N < ∑_{i ≤ N} 1/i² < π²/6 - 1/(N+1)
example : Real.pi ^ 2 / 6 - 1 / 100 < ∑ i ∈ Finset.Icc (1 : ℕ) 100, 1 / (i : ℝ) ^ 2 := by sum_bound

-- a million terms: compiled evaluation
example : (∑ i ∈ Finset.range 1000000, 1 / ((i : ℝ) + 1)) ∈
    Set.Icc (14.39272672286 : ℝ) 14.39272672287 := by
  sum_bound (trust := native)

#realfp_sum ∑ i ∈ Finset.range 100, 1 / ((i : ℝ) + 1)    -- prints [5.18737751763962…, …]
```

Contents: [Syntax](#syntax) · [What is supported](#what-is-supported) · [How it works](#how-it-works)
· [Trust](#trust) · [Speed](#speed) · [Blocks](#block-size-and-tight-bounds) ·
[Limitations](#limitations) · [Examples and tests](#examples-and-tests)

## Syntax

| | |
|---|---|
| `sum_bound` | prove the goal; kernel check (`decide +kernel`) |
| `sum_bound (trust := native)` | same, checked by `native_decide` (compiled evaluation; adds the compiler-trust axiom) |
| `sum_bound (block := b)` | leaf block size of the summation tree (default 4), see [below](#block-size-and-tight-bounds) |
| `#realfp_sum e` | print a rigorous enclosure `[lo, hi]` of the real expression `e` (sums, constants, arithmetic) |
| `realfp` | a goal containing `Finset.sum` is routed to `sum_bound` (options after `realfp` are passed on) |

The `native` mode can also be switched on globally with `set_option realfp.native true`.
When a bound is not provable the tactic fails with the computed enclosure, so a wrong constant
is easy to fix: `sum_bound: cannot prove ``… ≤ 44.9``: the enclosure of the expression is [45, 45]`.

**Write the index type.** In `Finset.Icc (1 : ℕ) 100` the numeral must be typed: with
`(i : ℝ)` in the summand and an untyped `Finset.Icc 1 100`, Lean elaborates the index as a real
and `Finset.Icc` has no instance for `ℝ`. `Finset.range 100` needs no annotation.

## What is supported

* **Index sets** (over `ℕ`, bounds numerals): `Finset.range N`, `Finset.Ico a b`, `Finset.Icc a b`,
  `Finset.Ioc a b`, `Finset.Ioo a b`. Empty and degenerate ranges are fine.
* **Summand**: any expression of the interval evaluator's language (`+ - * /`, `⁻¹`, `√`, `|·|`, `^`
  with a numeral exponent, `exp log sin cos atan sinh cosh tanh`, `π`, registered extension functions such as
  `arsinh`, …) in the index `i` and rational constants. Besides the index `(i : ℝ)` the summand
  may contain the **atoms** `q ^ i` for a rational constant `q` (so `(-1) ^ i`, `(1/2) ^ i`,
  `(3/4) ^ i`) and `(i ! : ℝ)` (`(i.factorial : ℝ)`); casts of natural-number expressions such as
  `((i + 1 : ℕ) : ℝ)` are normalised by `push_cast`.
* **The goal**: `l ≤ r`, `l < r`, `l ≥ r`, `l > r`, `x ∈ Set.Icc a b`, `∧` of these. A side that is
  not a numeral may combine several sums and closed constants (`2 * S₁ + S₂`, `π / 4 - S`,
  `S₁ < S₂`, `Real.log 100 < S`). It is checked as the enclosure of `l - r`, so shared terms
  between two *separate* sums are not cancelled (see [limitations](#limitations)).

## How it works

1. **Reflection.** For each `∑ i ∈ Finset.Ico lo (lo + n), f i` the tactic builds a `SumSpec`
   (`Interval64/Kernel/Sum.lean`, no Mathlib): the summand as an `IExpr`, its rational constants
   (hoisted: each is enclosed once, not once per term), the atoms at the index, `lo`, `n`, and the
   block size. `Finset.range N`, `Icc`, `Ioc`, `Ioo` are converted to this form.
2. **Evaluation.** `SumSpec.encK` (kernel, bit patterns) and `SumSpec.encI` (compiled `Interval64`)
   add the term enclosures `evalK`/`evalI (consts ++ atoms i) f` with `treeG`: a **pairwise tree**
   that halves the range down to leaves of at most `blk` terms. The enclosure of a sum of `N`
   terms therefore accumulates `O(log N)` roundings instead of `N`, and the kernel
   evaluation stack is `O(log N + blk)` deep (a plain `N`-deep left fold is a deep recursion for the kernel). The goal's outer arithmetic is an `IExpr` in the sums (one variable per sum), evaluated
   on the sum enclosures, and compared with the numeral by the existing `gLe`/`gLt`/`gGe`/`gGt`.
3. **Soundness, proved once** (`RealFPMathlib/FiniteSum.lean`, standard axioms only):
   * `treeG_rel`: for any relation between two accumulators that is preserved by `+`, the tree of
     related summands is related; `treeG_sum`: the tree of the real terms equals the real sum
     `∑ i ∈ Ico lo (lo + n)` (`Finset.sum_Ico_consecutive`);
   * `val_mem_encI`: the real sum lies in the `Interval64` enclosure `SumSpec.encI`;
   * `encK_toI`: the kernel enclosure converts to exactly `SumSpec.encI` and is well formed;
   * `sum_le_K`, `sum_lt_K`, `sum_ge_K`, `sum_gt_K` (kernel) and `sum_le_I`, … (native): if the
     check on the enclosure of the outer expression is `true`, the real inequality holds.
   They reuse the existing `eval_sound`, `evalK_toI`, `add_toI`, `gLe_sound`, … (the same
   reflection that proves `interval`), so the only new proof obligation is the summation tree.
4. **The tactic** (`RealFPMathlib/FiniteSumTactic.lean`) is untrusted glue: it proves, for each sum,
   `term = SumSpec.val spec` (by `Finset.sum_congr`: equal index sets by `omega`, equal summands by
   `simp`/`push_cast`/`ring_nf`), applies `sum_*_K` or `sum_*_I`, and closes the check with
   `decide +kernel` or `native_decide`. If a step fails, there is an error, never a wrong proof.

## Trust

* **Default (`kernel`)**: the Lean kernel evaluates `SumSpec.encK`; the proof uses only the
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), checked by the build-time
  [axiom audit](SOUNDNESS.md).
* **`native`**: `native_decide` evaluates `SumSpec.encI` in compiled code (C kernels or the
  [pure-Lean backend](PURE_LEAN.md)) and trusts it, exactly as `interval (trust := native)` does:
  the added axiom is the compiler-trust axiom of `native_decide`. The only code that is *not*
  covered by the proofs is `SAtom.encIFast`, an `implemented_by` replacement of the atom `i` that
  converts the index with `Nat.toFloat` (exact below `2^53`; `ofRat i` above) instead of rounding the
  rational `i`; the tests check it against the specification at `0, 1, 2^53 - 1, 2^53, 2^60, …`
  and `SumSpec.encK = ofI SumSpec.encI` bit for bit for several summands, ranges and block
  sizes (`Tests/FiniteSumTest.lean`). Kernel-mode proofs never use it.
* `native_decide` is only used in `RealFP.Demo.*`, `RealFP.Examples.*` and anonymous `example`s;
  the audit rejects it in any other `RealFP.*` theorem.

## Speed

Measured on the development box (single thread). Each conjunct is checked once in the tactic's
pre-check (to give the diagnostic), once by `decide`/`native_decide` and, in native mode, once more
by the kernel's `Lean.reduceBool`.

| | C backend | pure-Lean backend |
|---|---|---|
| kernel, `1/(i+1)` | about 17–20 ms per term (N = 100: 2 s per check, N = 1000: 19 s) | same (the kernel does not run the kernels) |
| kernel, `exp(-i/10)` | about 0.5 s per term | same |
| kernel, `sin(i/10)` | seconds per term (use `native`) | same |
| native evaluation, `1/(i+1)`, N = 10⁵ | 51 ms | 0.93 s |
| native evaluation, `1/(i+1)`, N = 10⁶ | 0.51 s | 9.1 s |
| native evaluation, `exp(-i/10⁴)`, N = 10⁵ | 71 ms | 99 s |
| native evaluation, `exp(-i/10⁴)`, N = 10⁶ | 0.70 s | (about 17 min, not run) |
| native evaluation, `sin i`, N = 10⁵ | 1.6 s | 212 s |
| native evaluation, `sin i`, N = 10⁶ | 17 s | (about 35 min, not run) |
| `sum_bound (trust := native)` end to end, `H_{10⁶}` | about 4 s | about 84 s |
| `sum_bound (trust := native)` end to end, `H_{10⁵}` | under 1 s | about 16 s |

(The "evaluation" rows time `SumSpec.encI` once; the tactic evaluates each conjunct about three
times. End-to-end times exclude the 5–7 s of loading Mathlib.) The enclosures of the two backends
are bit-identical. The pure-Lean backend has no C kernels, so `exp`/`sin` are about 1–2 ms per
term (against 0.7–17 µs): fine for a few thousand terms, use the C backend for 10⁵ or more. In the
pure backend the interpreter's allocations count as heartbeats, so a native `sum_bound` with
`N ≥ 10⁵` may need a raised `set_option maxHeartbeats N in` there (this was not re-measured for
the pure backend; the examples and tests carry budgets measured with the C backend, about 3× the
count from `#count_heartbeats in`). `sum_bound` uses the surrounding declaration's `maxHeartbeats`
(the Lean default is 200000); it no longer clears that limit.

So the kernel is practical up to a few hundred terms of rational summands and tens of terms of
transcendental ones; use `(trust := native)` for thousands to millions of terms
(`H_{10⁶} ∈ [14.39272672286, 14.39272672287]` in about 4 s end to end).

## Block size and tight bounds

Floating-point enclosures widen by about one ulp per addition. The default block of 4 terms with a
pairwise tree gives a width of about `3·10⁻¹⁴` for `H_{10⁶}` (a left-to-right pass,
`(block := 1000000)`, gives `1.8·10⁻⁹`). The tests check that a window of `10⁻¹⁰` around `H_{10⁵}`
is provable with the default and refused with `(block := 100000)`. `block` is therefore only a
speed knob: smaller leaves tighten the sum slightly, larger leaves save a few additions;
`block := 1` is the most precise.

For a bound that is tighter than the enclosure width, split by hand into pieces
(`Finset.sum_range_add_sum_Ico`, `Finset.sum_Ico_consecutive`) or compare the *difference* of two
expressions in one call (the outer expression is enclosed as a whole, with one sum enclosure per
`∑`).

## Limitations

* Sums over **`ℕ` with numeral bounds** only: no symbolic `N`, no nested sums, no `Fin n`, no sums
  over other types, no `Finset.filter`. A goal about all `N` needs a real proof (induction, comparison with an integral); `sum_bound`
  can then be used for the finite part.
* The summand may contain only the index, the atoms `q ^ i` and `i !`, and rational constants.
  `x ^ i` for a non-constant `x`, `i ^ i`, Gamma/binomial terms of `i` etc. are rejected. Real
  `(i : ℝ) ^ 2` is fine (numeral exponents).
* Bounds are interval sums: a telescoping sum is **not** simplified (`∑ 1/(i(i+1))` is bounded
  term by term; the dependency problem applies across terms). Prove the telescoping identity
  by hand if you need an exact value. Likewise `(-1)^i` terms are not paired: an alternating
  series is enclosed term by term, which is fine for moderate `N` and for bounds that leave a margin
  larger than the accumulated rounding (`~10⁻¹³` at `N = 10⁶`).
* Division by an interval containing 0 (e.g. `1 / (i : ℝ)` at `i = 0`) gives the enclosure
  `[-∞, ∞]`, so nothing can be proved; start the sum at `1`.
* `(trust := native)` runs the evaluation several times (tactic pre-check, `native_decide`,
  kernel `reduceBool`): at `N = 10⁶` with `sin` terms expect about a minute.
* Binary64 only (no precision-128 variant); `#realfp_sum` uses the empty extension table (registered
  functions work in `sum_bound`, not in the command).

## Examples and tests

* `RealFPMathlib/Examples/FiniteSum.lean`: harmonic sums (`H₁₀₀`, `log N < H_N`, `H₁₀⁶`), Basel
  partial sums with the tail bound `π²/6 - 1/N < S_N < π²/6 - 1/(N+1)` (kernel `N = 100`, native
  `N = 10⁵`), `ζ(3)`, `exp`/`sin`/`cos²`/`arctan` sums, `∑ 1/i! → e`, Leibniz `π/4 - 1/(2N) < S_N < π/4`,
  geometric sums, all index sets, comparisons of two sums, `block`.
* `RealFPMathlib/Tests/FiniteSumTest.lean`: kernel vs compiled agreement (differential `#guard`s),
  `encIFast` vs the spec, every relation and index set, empty ranges, false bounds refused in both
  trust modes, unsupported forms rejected, block-size effect.
