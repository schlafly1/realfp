# JavaScript / WebAssembly API (`@realfp/interval`)

Binary64 interval arithmetic with outward directed rounding, from JavaScript or
TypeScript, in Node.js and in browsers. It is the realfp C core (`c/interval64.c`,
`c/iv64_rnerr.h`) compiled to WebAssembly, with a small ES-module wrapper in `wasm/`.
Results follow Lean's `Interval64` bit for bit, including signed zeros (NaN results
are compared as "both NaN"; see [NaN and signed zeros](#nan-and-signed-zeros)).

Status: since v0.3.0 (`wasm/`).

## Contents

- [Architecture](#architecture)
- [Building](#building)
- [Usage: Node.js](#usage-nodejs)
- [Usage: browser](#usage-browser)
- [Scalar API](#scalar-api)
- [Batch API](#batch-api)
- [Geometric predicates](#geometric-predicates)
- [Memory management](#memory-management)
- [Semantics](#semantics)
- [Verification](#verification)

## Architecture

```
c/interval64.c, c/iv64_rnerr.h, c/iv64_softdir.h     the C core (rn+err backend)
wasm/realfp_wasm.c                                   WASM exports (scalar, interval, batch, alloc)
        |  wasm/build.sh  (clang --target=wasm32-wasi)
wasm/realfp.wasm                                     ~28 KB, no WASI runtime needed
wasm/index.mjs + wasm/index.d.ts                     ES module and TypeScript declarations
```

* **Backend.** WebAssembly arithmetic is IEEE 754 binary64, round-to-nearest,
  ties to even, and WebAssembly has **no directed rounding modes** and no `fenv`.
  So only the portable *round-to-nearest + exact error term* backend
  (`rn+err`, `c/iv64_rnerr.h`) can be used. The `fesetround` kernels cannot, and the
  AVX-512 backend is x86 only.
* **Why a software slow path.** The `rn+err` kernels compute the error term of a
  product or quotient with `fma`. For tiny results (products below `2^-968`, quotients
  below `2^-1022`, subnormal divisors, numerators below `2^-968`) that error term could
  itself underflow, and the native code falls back to a save/set/restore
  `fesetround`. In wasi-libc `FE_UPWARD` / `FE_DOWNWARD` do not exist, and even if they
  are defined `fesetround` cannot change the mode, so the unmodified sources either
  do not compile for `wasm32-wasi` or silently compute those tiny cases in
  round-to-nearest, which can put a result on the wrong side of the exact value
  (for example min-subnormal × min-subnormal rounded up gave `+0`).
  Under `__wasm__`, `c/iv64_rnerr.h` therefore uses the exact software directed
  rounding in `c/iv64_softdir.h` (integer significands, 128-bit products and
  quotients, sticky remainder, then directed rounding including subnormals,
  underflow and overflow). Native builds are unchanged and keep `fesetround`.
  `c/interval64.c` also compiles for `wasm32-wasi`: its `fesetround` reference kernels
  `iv64_fe_*` are provided there by the software oracles `iv64_soft_*`, and the two
  batched `FE_UPWARD` benchmark helpers are left out.
* **`fma`.** WebAssembly has no scalar fused multiply-add, so `fma` is wasi-libc's
  correctly rounded software implementation. The relaxed-SIMD `relaxed_madd`
  instruction is allowed to be fused or not depending on the hardware, so it is
  not used.
* **Interval policies** are those of `iv64_rn_interval_*` in `c/interval64.c`, i.e.
  Lean's `Interval64`. The batch kernels call them in C, so batch and scalar results
  are identical.

## Building

Requirements: `clang` with the WebAssembly target and `wasm-ld` (tested with clang
19.1.7), and `wasi-libc` (tested with the Debian package `wasi-libc`
0.0~git20241209). `wasm-opt` (binaryen) is optional. Emscripten is not needed and
was not tested.

```sh
sh wasm/build.sh          # writes wasm/realfp.wasm (about 28 KB)
node wasm/test.mjs        # API tests + bit-for-bit parity with the native C build
```

`wasm/realfp.wasm` is a build product and is not committed (`wasm/.gitignore`), like
the compiled libraries of `c/` and `python/`. The build compiles with
`-O2 -ffp-contract=off -fno-math-errno -fno-fast-math` and links a reactor module
(no `main`). `-frounding-math` is not passed because WebAssembly has no rounding
modes and clang warns about it.

The module imports four WASI functions (`fd_close`, `fd_fdstat_get`, `fd_seek`,
`fd_write`) that wasi-libc uses only on abort paths. `index.mjs` supplies stubs, so
neither Node.js nor a browser needs a WASI runtime.

## Usage: Node.js

```js
import { RealFP, Interval64 as I } from "./wasm/index.mjs";

const m = await RealFP.load();          // loads wasm/realfp.wasm next to index.mjs
const x = I.fromRational(1n, 10n);      // tightest enclosure of 1/10
const y = new I(1, 2);
const z = x.add(y).mul(y);
console.log(z.toString(), z.bits);

const a = m.intervals(1000);            // 1000 intervals in WASM memory
a.lo.fill(1); a.hi.fill(2);
const r = m.intervals(1000);
m.batch.mul(a, a, r);
console.log(r.get(0).toString());       // [1, 4]
a.free(); r.free();
```

`RealFP.load(source)` also accepts a file path, a `file:`/`http(s):` URL, a
`Response`, an `ArrayBuffer` or typed array, or a compiled `WebAssembly.Module`.
Call `RealFP.load` before using arithmetic on `Interval64` (scalar methods call into
the most recently loaded module).

## Usage: browser

```html
<script type="module">
  import { RealFP, Interval64 as I } from "./wasm/index.mjs";
  const m = await RealFP.load(new URL("./wasm/realfp.wasm", import.meta.url));
  console.log(new I(1).add(new I(-1)).bits);   // [-0, +0]
</script>
```

Serve `realfp.wasm` as `application/wasm`; the loader uses
`WebAssembly.instantiateStreaming` when the server sets that type and falls back to
`instantiate` otherwise. For large batches, a Web Worker keeps the page responsive.

## Scalar API

`Interval64` is immutable. A number operand of an arithmetic method is an exact
binary64 point interval.

| Member | Meaning |
|---|---|
| `new Interval64(x)` | point interval `[x, x]` (Lean `point`) |
| `new Interval64(lo, hi)` | endpoints as floats, taken as given (no `lo <= hi` check) |
| `Interval64.point(x)` | point interval |
| `Interval64.fromBits(lo, hi)` | endpoints as `bigint` uint64 bit patterns |
| `Interval64.fromRational(num, den)` | tightest enclosure of `num/den` (Lean `ofRat`), exact `BigInt` arithmetic; `den = 0` throws `RangeError` |
| `Interval64.whole`, `invalid`, `zero` | `[-inf, +inf]`, `[NaN, NaN]`, `[+0, +0]` |
| `x.lo`, `x.hi` | endpoints as numbers |
| `x.bits` | `[loBits, hiBits]` as `bigint`s |
| `add sub mul div` | `x.add(y)` etc.; `div` is Lean's division (tight IEEE 1788 style when the divisor contains 0) |
| `neg() abs() sqr() sqrt()` | unary operations (`sqr` is the dependency-aware square) |
| `hull(y) intersect(y)` | hull; intersection (empty intersection gives invalid) |
| `min(y) max(y)` | endpoint-wise minimum / maximum |
| `Interval64.fromString(s)` | tightest enclosure of an exact decimal / rational string |
| `contains(v)` | `v` a number, a `bigint` integer (compared exactly) or an interval (subset) |
| `overlaps(y)`, `width()` | overlap test; `hi - lo` rounded up |
| `isInvalid`, `isWhole`, `containsZero` | predicates |
| `sameBits(y)` | bit equality of both endpoints; all NaNs compare equal (Lean `BEq`) |
| `toString()` | `[lo, hi]`, showing `-0` |

String endpoints (exact decimal or rational text, rounded outward):
`new Interval64("0.1")` and `Interval64.fromString("0.1")` give the tightest
enclosure of the exact value; `new Interval64("0.1", "0.2")` rounds the lower
endpoint down and the upper endpoint up. `"1/3"`, exponents (`"1.5e-1"`),
`"inf"`, `"-inf"` and `"nan"` are accepted. `min(y)` and `max(y)` return
`[min(lo), min(hi)]` and `[max(lo), max(hi)]` (invalid if either is invalid).
Like Python's `realfp.Interval64` `/`, the JavaScript `div` follows Lean's
`Interval64.div`: tight (IEEE 1788 style) division when the divisor contains 0
(e.g. `[1,2]/[0,4] = [0.25, +inf]`; a `[0,0]` divisor gives invalid).

## Batch API

Buffers live in WASM linear memory, structure of arrays: `b.lo` and `b.hi` are
`Float64Array`s of length `n`.

```js
const a = m.intervals(n), b = m.intervals(n), r = m.intervals(n);
a.set(loArray, hiArray);                 // or a.lo.set(...), a.hi.set(...)
m.batch.add(a, b, r);                    // also sub, mul, div
m.batch.sqrt(a, r);                      // also sqr, neg
const [lo, hi] = r.toArrays();           // copies, independent of WASM memory
r.get(i);                                // Interval64
```

The output may be the same buffer as an input (in place). Results are
bit-identical to the scalar methods.

Geometry kernels, with a fixed evaluation order (interval arithmetic is not
associative, so the order is part of the definition):

| Call | Expression |
|---|---|
| `m.batch.dot3(ax, ay, az, bx, by, bz, r)` | `(ax*bx + ay*by) + az*bz` |
| `m.batch.cross3(ax, ay, az, bx, by, bz, rx, ry, rz)` | `rx = ay*bz - az*by`, `ry = az*bx - ax*bz`, `rz = ax*by - ay*bx` |
| `m.batch.plane(plane, x, y, z, r)` | `((a*x + b*y) + c*z) + d`; `plane` holds `[a, b, c, d]` (length ≥ 4) |
| `m.batch.classify(plane, x, y, z, labels)` | the plane value above; label `+1` (IN) if `lo >= 0`, `-1` (OUT) if `hi < 0`, `0` (UNCERTAIN) otherwise, including invalid values |

`labels` comes from `m.labels(n)` (an `Int8Array` view `labels.values`).

## Geometric predicates

The module exports the robust predicates of `c/iv64_predicates.h` (interval
filter in a fixed evaluation order, then an exact big-integer fallback). Points
are arrays `[x, y]` or `[x, y, z]`; scalar results are `-1`, `0` or `+1`.

| Call | Meaning |
|---|---|
| `m.orient2d(a, b, c)` | sign of `det([a - c, b - c])`; `+1` iff `(a, b, c)` are counterclockwise |
| `m.orient3d(a, b, c, d)` | sign of `det([a - d, b - d, c - d])` |
| `m.incircle(a, b, c, d)` | sign of the incircle determinant; `+1` iff `d` is inside the circle through `a, b, c` when `orient2d(a, b, c) > 0` |
| `m.insphere(a, b, c, d, e)` | sign of the insphere determinant with rows `(p - e, abs(p - e)^2)` for `p = a, b, c, d`; `+1` iff `e` is inside the sphere through `a, b, c, d` when `orient3d(a, b, c, d) > 0` |
| `m.planeSide(plane, pt)` | sign of `((a*x + b*y) + c*z) + d` |

NaN or infinite point coordinates throw `RangeError`.

Interval inputs: `m.orient2dIv`, `m.orient3dIv`, `m.incircleIv`, `m.insphereIv`,
`m.planeSideIv` take points whose coordinates are `Interval64`, `[lo, hi]` pairs
or numbers, and return `{ sign, uncertain }`.

Batch: `m.orient2dBatch(a, b, c)`, `m.orient3dBatch(a, b, c, d)`,
`m.incircleBatch(a, b, c, d)`, `m.insphereBatch(a, b, c, d, e)` take flat
`Float64Array`s of `(n, dim)` points (one point of length `dim` broadcasts) and
return an `Int8Array` of signs. The interval-input batches
`m.orient3dIvBatch(alo, ahi, blo, bhi, clo, chi, dlo, dhi)` (and the `orient2d`,
`incircle`, `insphere` versions) return int8 values with `2` for uncertain.
The same functions are also grouped as `m.predicates`.

`RealFP.loadSync(bytesOrModule)` instantiates the module synchronously (for
Web Workers and Node.js).

`node wasm/test.mjs` also checks WASM against the shared Lean golden file
`python/tests/data/iv64_lean_golden.txt.gz` (generated by Lean's own
`Interval64` operations). The CI workflow is in `.github/workflows/wasm.yml`.

## Memory management

* `m.intervals(n)` / `m.labels(n)` allocate in WASM memory, which is not garbage
  collected. Release buffers with `free()`; accessing a freed buffer throws.
* A `Float64Array` view of WASM memory becomes **detached** when the memory grows.
  The `lo` / `hi` (and `values`) properties therefore create a fresh view on every
  access, so `b.lo.set(...)` is always safe. Do not keep a view in a variable
  across a call that may allocate (`m.intervals`, or anything that grows memory);
  read `b.lo` again afterwards. `toArrays()` returns copies that never detach.
* Buffers must start at multiples of 8 bytes; the allocator guarantees this.
* If an allocation fails or `n` is too large, `intervals` / `labels` throw
  `RangeError`.

## Semantics

The policies are Lean's (`Interval64/Interval.lean`):

* any NaN endpoint makes the result invalid `[NaN, NaN]`;
* `div` is tight IEEE 1788 style when the divisor contains 0: it encloses
  `{x / y : x in a, y in b, y != 0}`. A `[0,0]` divisor gives invalid; a divisor
  strictly containing 0, or a numerator strictly straddling 0, gives whole
  `[-inf, +inf]`; a `[0,0]` numerator gives `[+0,+0]`; a divisor touching 0 at one
  endpoint with a one-signed numerator gives the corresponding half-line
  (e.g. `[1,2]/[0,4] = [0.25, +inf]`, `[1,2]/[-4,0] = [-inf, -0.25]`);
* `sqrt` with `hi < 0` is invalid; with `lo < 0 <= hi` the domain is clipped to `+0`;
* `0 * inf` corners of multiplication are skipped; if all corners are skipped the
  result is whole.

### NaN and signed zeros

Signed zeros are deterministic in WebAssembly and match native results bit for
bit: an exact zero sum rounded down is `-0` unless both operands are `+0`, so
`[1,1] + [-1,-1] = [-0, +0]`.

NaN sign and payload bits are not portable: WebAssembly may return a canonical
NaN or one propagated from an input. Invalid intervals are the fixed quiet NaN
`0x7ff8000000000000` on both native x86_64 and WASM in the tests here, but code
comparing raw bits should treat NaN endpoints as equal when both are NaN, as
Lean's `BEq` does. The parity test does this.

### Relation to certificates

JavaScript results are computed by the same C kernels that Lean's
`native_decide` uses, but a JavaScript computation is not itself a proof. To
certify a result, write the inputs and the claimed result into Lean and check it
there, as for the Python API.

## Verification

Measured on the box (x86_64, Node.js v24.22.3, clang 19.1.7 `wasm32-wasi`):

* `node wasm/test.mjs`: 142 checks passed, 0 failed (scalar API, edge cases,
  `fromRational`, batch and geometry kernels, labels, memory growth, allocation
  failure, loading from bytes and from a path).
* Bit-for-bit parity against the native C build (`wasm/parity_native.c`, `rn+err`
  backend with the `fesetround` slow path): 1,350,576 scalar records and 155,566
  interval records, plus the batch kernels on the interval records;
  **18,172,740 endpoint results, 0 mismatches**. Inputs: all pairs of 24 special
  values (signed zeros, subnormals, infinities, NaNs with payloads), random bit
  patterns, tiny products and quotients, subnormal divisors, near-overflow,
  cancellation, and interval cases with divisors touching 0, `0 * inf` corners and
  square-root domain clipping. Non-NaN endpoints, including signed zeros, are
  compared bit for bit; NaN endpoints are equal if both are NaN.
* `Interval64.fromRational` against Python `realfp.Interval64.from_rat`: 20,008
  rationals, 0 mismatches.
* The software directed mul/div (`c/iv64_softdir.h`) against native `fesetround`:
  9,600,280 directed results over special values, subnormals, tiny and
  near-overflow cases and random bit patterns, 0 mismatches.
* Native regression: `scripts/run_native_tests.sh` passes for the AVX-512 and the
  portable backends; `grid/tests/persist_test.sh` 48/48 and
  `grid/tests/shard_verify_test.sh` 81/81.

Not yet tested: browsers (only Node.js was run), Emscripten builds, and
WebAssembly SIMD.

## Publishing to npm

The npm package is `wasm/` (`@realfp/interval`; see `wasm/README.md`).
`realfp.wasm` is not committed, so it is built before packing; the `prepack`
script fails if `wasm/realfp.wasm` is missing. The tarball contains
`package.json`, `index.mjs`, `index.d.ts`, `realfp.wasm`, `README.md`,
`LICENSE` (a copy of the repository `LICENSE`), `realfp_wasm.c` and `build.sh`.

The release workflow
[`.github/workflows/publish-npm.yml`](../.github/workflows/publish-npm.yml)
runs when a GitHub Release is published. It checks that the tag `vX.Y.Z`
matches `wasm/package.json`'s version, builds `realfp.wasm` with the same
toolchain as `wasm.yml`, runs `node wasm/test.mjs`, checks the tarball with
`npm pack --dry-run`, and publishes the packed tarball. A manual run publishes
only if `confirm` = `publish`; otherwise it is a dry run. It authenticates with
npm Trusted Publishing (OIDC, `id-token: write`) unless the repository secret
`NPM_TOKEN` is set, in which case it uses that token.

One-time setup on npm:

1. The name `@realfp/interval` needs an npm organization (or user) named
   `realfp`. Alternatively, rename the package to the unscoped `realfp`.
2. A trusted publisher can only be added to a package that already exists on
   npm. For the first version, either publish once with an npm token stored as
   the GitHub secret `NPM_TOKEN`, or create the package by staging a
   placeholder (`npm stage publish --access public` from `wasm/` with version
   `0.0.0`; do not approve it, and reject it after the first real release).
3. Add a trusted publisher for the package: GitHub Actions, owner `schlafly1`,
   repository `realfp`, workflow `publish-npm.yml`, and allow `npm publish`
   (new configurations allow only staged publishing by default). A new trusted
   publisher expires if it does not publish successfully within 2 days.

Changing `.github/workflows/` needs a token with the `workflow` scope.
