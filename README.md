# realfp

[![CI](https://github.com/schlafly1/realfp/actions/workflows/ci.yml/badge.svg)](https://github.com/schlafly1/realfp/actions/workflows/ci.yml)
[![Python](https://github.com/schlafly1/realfp/actions/workflows/python.yml/badge.svg)](https://github.com/schlafly1/realfp/actions/workflows/python.yml)

**realfp** is a Lean 4 library for proving facts about real numbers with interval
arithmetic. It uses hardware directed rounding (IEEE 754 binary64), so bounds
are both fast and rigorous, and `(precision := 128)` switches to 128-bit
dyadic arithmetic when more precision is needed. Typical uses are inequalities
over a box, existence or uniqueness of roots, integral bounds, positive
definiteness, and minima or maxima. See the [features overview](docs/FEATURES.md)
for a longer list and the [CHANGELOG](CHANGELOG.md) for recent changes.

## Install

New to Lean, or starting from scratch? Follow [Getting started](docs/GETTING_STARTED.md).
realfp targets Lean `leanprover/lean4:v4.37.1` and Mathlib `v4.37.1`; your
project must use the same toolchain (copy `RealFPMathlib/lean-toolchain`).
Add one of these to your `lakefile.lean`, then run `lake update`, `lake exe cache get` and `lake build`:

```lean
-- Theorems about ℝ and the tactics; brings the core and Mathlib with it.
require realfp_mathlib from git
  "https://github.com/schlafly1/realfp" @ "v0.3.2" / "RealFPMathlib"
```

```lean
-- Interval computation only, without Mathlib.
require realfp_core from git
  "https://github.com/schlafly1/realfp" @ "v0.3.2"
```

Python and JavaScript:

```bash
pip install realfp
npm install @realfp/interval
```

For compiler and backend options, building this repository, and
local clones, see [build details](docs/FEATURES.md#install). Stick to this
toolchain for now; see the warning there about Lean `v4.38.0-rc2`.

## Examples

**Kernel-checked inequality** (the default). From [LogIneq.lean](RealFPMathlib/RealFPMathlib/Examples/LogIneq.lean):

```lean
import RealFPMathlib

theorem log_one_add_le :
    ∀ x ∈ Set.Icc (0 : ℝ) 10, Real.log (1 + x) ≤ x := by
  realfp
```

**Native grid proof.** From [QuickStart.lean](RealFPMathlib/RealFPGridExamples/QuickStart.lean):

```lean
import RealFPGrid

theorem small : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, x * y - x ^ 2 ≤ 1 / 4 + 1 / 1000 := by
  interval_grid (tool := none)
```

**Complex bound** (kernel-checked). From [Complex.lean](RealFPMathlib/RealFPMathlib/Examples/Complex.lean):

```lean
import RealFPMathlib

theorem interval_point_exp_I : ‖Complex.exp Complex.I‖ ≤ 11 / 10 := by
  interval
```

## Trust

**Kernel** (the default for most tactics) means Lean's kernel checks the proof, which depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). **Native**, for example `(trust := native)`, uses `native_decide` and is faster: it additionally trusts the Lean compiler and realfp's compiled C/native code, and it is needed for big grids, large-matrix linear algebra and GPU checking (GPU grid checks add an explicit GPU axiom). Some native checks run compiled Lean code without C, as in the pure-Lean backend. See [Soundness](docs/SOUNDNESS.md#two-trust-tiers) for the details and a table of all trust models.

## Documentation

- [Getting started](docs/GETTING_STARTED.md)
- [Tutorial](docs/TUTORIAL.md)
- [Reference](docs/REFERENCE.md) and [API reference](https://schlafly1.github.io/realfp/)
- [Features](docs/FEATURES.md) and [documentation index](docs/README.md)
- [Soundness](docs/SOUNDNESS.md)
- [Limitations](docs/LIMITATIONS.md)
- [GPU / many-box proofs](docs/GPU.md)
- [Sum-of-squares certificates](docs/SOS.md)
- [JavaScript / WebAssembly](docs/WASM.md)
- [Python](docs/PYTHON.md) and [PyPI releases](docs/PYPI.md)
- [Changelog](CHANGELOG.md)
- [Paper](paper/realfp-v0.3.2.pdf)
- [Citation](CITATION.cff)

## License

realfp is licensed under the [Apache License 2.0](LICENSE). It includes
MIT-licensed code from CORE-MATH and FloatLib; see [NOTICE](NOTICE).
[CONTRIBUTING](CONTRIBUTING.md) explains how to report bugs and contribute.
