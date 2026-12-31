# realfp

[![CI](https://github.com/schlafly1/realfp/actions/workflows/ci.yml/badge.svg)](https://github.com/schlafly1/realfp/actions/workflows/ci.yml)
[![Python](https://github.com/schlafly1/realfp/actions/workflows/python.yml/badge.svg)](https://github.com/schlafly1/realfp/actions/workflows/python.yml)

**realfp** is a Lean 4 library for proving facts about real numbers with interval
arithmetic. It uses hardware directed rounding (IEEE 754 binary64), so bounds
are both fast and rigorous, and `(precision := 128)` switches to 128-bit
dyadic arithmetic when more precision is needed. Its interval arithmetic is also
available as a library for Python and JavaScript.

- **[Proving numerical lemmas in Lean](#proving-numerical-lemmas-in-lean)**: you already use Lean and need a rigorous numerical fact.
- **[Math programs in Python and JavaScript](#math-programs-in-python-and-javascript)**: you want a library that computes guaranteed bounds.
- **[Large computer-assisted proofs](#large-computer-assisted-proofs)**: your proof depends on millions or billions of interval checks.

See the [features overview](docs/FEATURES.md) for a longer list and the
[CHANGELOG](CHANGELOG.md) for recent changes.

## Proving numerical lemmas in Lean

Typical uses are inequalities over a box, existence or uniqueness of roots,
integral bounds, positive definiteness, and minima or maxima. The tactics prove
statements about Mathlib's real and complex numbers, so the resulting lemmas can
be used like any other Lean theorem.

<a id="install"></a>

### Install for Lean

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

<<<<<<< HEAD
### Examples
=======
Python and JavaScript:

```bash
pip install realfp
npm install @realfp/interval
```

For compiler and backend options, building this repository, and
local clones, see [build details](docs/FEATURES.md#install). Stick to this
toolchain for now; see the note there about Lean `v4.38.0-rc2`.

## Examples
>>>>>>> origin/main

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

## Math programs in Python and JavaScript

Ordinary floating-point arithmetic returns a rounded approximation and does not
tell you how far it is from the exact answer. realfp returns an **interval
guaranteed to contain the exact result**: lower bounds are rounded down and upper
bounds are rounded up. You can also start from a whole range of inputs, such as
measurements with tolerances, and enclose every value over that range in one
computation. If the resulting interval is entirely positive or entirely negative,
you know the sign for certain.

```bash
pip install realfp
npm install @realfp/interval
```

Neither package needs Lean for standalone interval arithmetic. Both follow
Lean's `Interval64` definitions, whose enclosure properties are proved in Lean,
and their results are tested bit for bit against Lean. This makes your program's
bounds consistent with those used in Lean proofs, although a Python or JavaScript
computation is not itself a proof.

**Python.** The following encloses `x² + 1/10` for every `x` in `[-1, 2]`.
A string input is read as an exact decimal or rational number, rather than as the
nearest floating-point value.

```python
from realfp import Interval64 as I

x = I("-1", "2")
y = I("0.1")
z = x.sqr() + y
print(z.lo, z.hi)  # 0.09999999999999999 4.1000000000000005
assert z.lo > 0    # the expression is positive on the whole range
```

Python provides a C extension and a pure-Python fallback, and needs no additional
Python packages. Besides scalar arithmetic it has batch operations on arrays and
robust geometric predicates. See [Python intervals](docs/PYTHON_INTERVAL64.md).

When you need a formal proof, Python can generate one for Lean to check:
`realfp.certify.enclosure` certifies an enclosure, and `realfp.certify.trace`
records a sequence of operations. You can also search for certificates with
NumPy or other solvers and have Lean check bounds, roots, integrals, and linear
or semidefinite programming results. See [Python](docs/PYTHON.md).

**JavaScript / TypeScript.** The same computation in a Node.js ES module:

```js
import { RealFP, Interval64 as I } from "@realfp/interval";

await RealFP.load();
const x = new I("-1", "2");
const z = x.sqr().add(new I("0.1"));
console.log(z.toString());
```

The npm package is the realfp C core compiled to WebAssembly. It runs in Node.js
and browsers, includes TypeScript declarations, and has no dependencies, which
makes it easy to add rigorous bounds to a web application or to share numerical
results between a server and a browser. It also offers batch operations and exact
geometric predicates (orientation, in-circle and similar tests), useful when a
geometry program must not take a wrong branch because of rounding.
See [JavaScript / WebAssembly](docs/WASM.md).

## Large computer-assisted proofs

realfp is not only for small lemmas. It has been used to give Lean proofs of
theorems whose computations would not be practical to carry out by hand or
directly in the Lean kernel. Some inequalities hold only by a narrow margin, and
proving them takes millions or billions of enclosure checks. An untrusted search
produces certificates, which Lean then checks; very large certificates can be
split across modules that build in parallel, with optional GPU acceleration.

- **[Sphere packing](https://github.com/schlafly1/sphere-packing)** contains optimal
  packings of congruent polygons on a sphere and their proofs. realfp was developed in part for
  six equilateral triangles: its grid certificates are used in the Lean proof that
  the optimal packing is the D₃ antiprism, up to isometry and relabeling.
  Regenerating the data for that proof takes about 22 CPU hours
  ([six triangles](https://github.com/schlafly1/sphere-packing/tree/main/n6)).
  realfp also checks the certificates in the Lean proof of the optimal packing of
  four squares, whose global cover alone has about 551 million nodes
  ([four squares](https://github.com/schlafly1/sphere-packing/tree/main/lean-n4)).
- **[Kepler](https://github.com/schlafly1/kepler)** is a Lean formalization of
  Hales's proof of the Kepler conjecture, following the Flyspeck project.
  realfp proves the nonlinear inequalities, originally 812 inequalities in at most
  six variables, a run that took 133 CPU hours
  ([inequalities](https://github.com/schlafly1/kepler/tree/main/inequalities)).
  It also solves linear programs and checks certificates that they are infeasible;
  the first version of that step covered 42,501 linear programs
  ([linear programs](https://github.com/schlafly1/kepler/tree/main/linear_programs)).
  The final theorem has no hypotheses and no `sorry`.

These large proofs use the native trust tier described below. For your own
computation, start with [GPU / many-box proofs](docs/GPU.md) (the grid tools also
run on CPUs), and see [sum-of-squares certificates](docs/SOS.md),
[linear programming](docs/LP.md), [semidefinite programming](docs/SDP.md) and
[linear algebra](docs/LINALG.md).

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
- [Python](docs/PYTHON.md), [Python intervals](docs/PYTHON_INTERVAL64.md) and [PyPI releases](docs/PYPI.md)
- [Changelog](CHANGELOG.md)
- [Paper](paper/realfp-v0.3.2.pdf)
- [Citation](CITATION.cff)

## License

realfp is licensed under the [Apache License 2.0](LICENSE). It includes
MIT-licensed code from CORE-MATH and FloatLib; see [NOTICE](NOTICE).
[CONTRIBUTING](CONTRIBUTING.md) explains how to report bugs and contribute.
