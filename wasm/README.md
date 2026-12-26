# @realfp/interval

Binary64 interval arithmetic with outward directed rounding, for JavaScript and
TypeScript in Node.js and in browsers. This is the [realfp](https://github.com/schlafly1/realfp)
C core (`c/interval64.c`) compiled to WebAssembly, with a small ES-module wrapper
and TypeScript declarations. There are no dependencies and no WASI runtime is needed.

Results follow Lean's `Interval64` bit for bit, including signed zeros (NaN
endpoints compare equal when both are NaN). WebAssembly has no directed rounding
modes, so the outward rounding is done by the portable round-to-nearest plus exact
error-term kernels, with an exact software directed-rounding path for tiny results.

A JavaScript computation is not itself a proof. To certify a result, check it in
Lean with realfp.

## Install

```sh
npm install @realfp/interval
```

## Node.js

```js
import { RealFP, Interval64 as I } from "@realfp/interval";

const m = await RealFP.load();          // loads realfp.wasm from the package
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

Call `RealFP.load` before using arithmetic on `Interval64`. `RealFP.load(source)`
also accepts a file path, a `file:`/`http(s):` URL, a `Response`, an
`ArrayBuffer` or typed array, or a compiled `WebAssembly.Module`.
`RealFP.loadSync(bytesOrModule)` instantiates synchronously (Web Workers, Node.js).

## Browser

```html
<script type="module">
  import { RealFP, Interval64 as I } from "https://cdn.jsdelivr.net/npm/@realfp/interval/index.mjs";
  const m = await RealFP.load();              // fetches realfp.wasm next to index.mjs
  console.log(new I(1).add(new I(-1)).bits);   // [-0, +0]
</script>
```

With a bundler, import from `"@realfp/interval"` and, if the bundler moves the
files, pass the `realfp.wasm` URL explicitly:
`await RealFP.load(new URL("@realfp/interval/realfp.wasm", import.meta.url))`
(or the URL your bundler emits). Serve `realfp.wasm` as `application/wasm`; the
loader uses `WebAssembly.instantiateStreaming` when the server sets that type and
falls back to `instantiate` otherwise.

## What is included

* **Scalar `Interval64`** (immutable): `add`, `sub`, `mul`, `div`, `neg`, `abs`,
  `sqr`, `sqrt`, `hull`, `intersect`, `min`, `max`, `contains`, `overlaps`,
  `width`, `sameBits`, `toString`; `Interval64.fromRational(num, den)` (exact
  `BigInt` arithmetic), `fromString`, `fromBits`, `point`, and the constants
  `whole`, `invalid`, `zero`. Endpoints are available as numbers (`lo`, `hi`)
  or as `bigint` bit patterns (`bits`). Decimal and rational strings are rounded
  outward, e.g. `new Interval64("0.1")`.
* **Batch kernels** on buffers in WASM memory (`m.intervals(n)`, structure of
  arrays with `Float64Array` views `lo` and `hi`): `m.batch.add/sub/mul/div`,
  `sqrt`, `sqr`, `neg`, and the geometry kernels `dot3`, `cross3`, `plane` and
  `classify` (labels `+1` IN, `-1` OUT, `0` UNCERTAIN from `m.labels(n)`).
  Batch results are bit-identical to the scalar methods. Release buffers with
  `free()`.
* **Robust geometric predicates** (interval filter, then an exact big-integer
  fallback): `m.orient2d`, `m.orient3d`, `m.incircle`, `m.insphere`,
  `m.planeSide`, returning `-1`, `0` or `+1`; interval-input versions
  (`orient2dIv`, ...; return `{ sign, uncertain }`) and batch versions
  (`orient2dBatch`, ...). Also grouped as `m.predicates`.

## Semantics

The interval policies are Lean's `Interval64`:

* any NaN endpoint makes the result invalid `[NaN, NaN]`;
* `div` is tight (IEEE 1788 style) when the divisor contains 0, e.g.
  `[1,2]/[0,4] = [0.25, +inf]`; a `[0,0]` divisor gives invalid;
* `sqrt` with `hi < 0` is invalid; with `lo < 0 <= hi` the domain is clipped to `+0`;
* `0 * inf` corners of multiplication are skipped;
* signed zeros are deterministic, e.g. `[1,1] + [-1,-1] = [-0, +0]`.

## Documentation

* Full API, memory management and verification: [docs/WASM.md](https://github.com/schlafly1/realfp/blob/main/docs/WASM.md)
* Project: [github.com/schlafly1/realfp](https://github.com/schlafly1/realfp)

## License

Apache-2.0. Copyright Roger Schlafly.
