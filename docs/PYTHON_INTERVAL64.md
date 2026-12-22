# realfp.Interval64 (Python)

Binary64 interval arithmetic with outward directed rounding, from Python, using the
same directed kernels as Lean's `Interval64` backend (`native_decide`, `#eval`).
No Lean is needed for this part of the package.

```python
import realfp
from realfp import Interval64 as I

x = I("0.1")                 # tightest enclosure of 1/10 (Lean ofRat)
y = I(1.0, 2.0)              # floats are exact endpoints
z = (x + y) * y / I(0.0, 4.0)   # divisor touching 0: a tight half-line
z.lo, z.hi, z.bits           # floats, and the IEEE bit patterns
realfp.backend()             # "avx512" | "rn+err" | "ctypes:..." | "python"
```

Status: since v0.3.0 (the PyPI package 0.2.0 does
not have `Interval64`; 0.3.0 reaches PyPI when its GitHub Release is published).  Besides the scalar type, batch buffers, invalid
policy, fallbacks and wheel configuration, `main` adds outward-rounded trig/arc
primitives and `hypot`, exact export helpers, centered (mean-value) form, 2D/3D
geometry distance and intersection kernels, and 2x2 / 3x3 interval linear solves
(see "Geometry batch kernels" below).

## Semantics

Each operation mirrors the Lean definition named below (Interval64/Interval.lean,
Interval64/Ops.lean), bit for bit, and is tested against a golden file produced
by Lean itself (`python/tests/data/iv64_lean_golden.txt.gz`, generator
`python/tests/data/GoldenIv64.lean`).

| Python | Lean | notes |
|---|---|---|
| `I(x)`, `I.exact(x)`, `I.from_rat(n, d)` | `point` (float) / `ofRat` | float exact; int, Fraction, Decimal, `"0.1"`, `"1/3"` rounded outward; `ofRat 0 = [+0, +0]` |
| `I(lo, hi)` | `ofRatInterval` | lo rounded down, hi up; `ValueError` if lo > hi |
| `I.from_bits(l, h)`, `x.to_bits()`, `x.bits`, `x.lo_bits` | `Float.ofBits` | exact bit patterns, kept as given; `from_bits` does **not** check lo ≤ hi |
| `+ - *` | `add sub mul` | `0·∞` corners skipped; all skipped → whole |
| `/`, `x.div(y)` | `div` | tight IEEE 1788 style division (below) |
| `x.div_whole(y)` | `invTotal` route | whole whenever 0 ∈ y (former Lean `div`) |
| `x.sqrt()` | `sqrt` | invalid if hi < 0; lo < 0 clipped to +0; `sqrt(-0) = -0` |
| `x.sqr()`, `x ** n`, `x.pown(n)` | `square`, `pown` | dependency-aware; n ≥ 0 |
| `-x`, `abs(x)`, `x.abs()` | `neg`, `abs` | exact |
| `x.hull(y)`, `x.intersect(y)` | `hull`, `intersect` | empty intersection → invalid (never raises); `hull` ignores an invalid operand (returns the other one, or invalid if both are invalid) |
| `x.width() mid() mag() mig()` | same names | floats |
| `x.contains(v)`, `v in x`, `x.subset(y)`, `x.overlaps(y)` | `contains`, `subset` | exact comparison for int / Fraction / Decimal / str |
| `is_invalid is_valid is_empty is_finite is_whole contains_zero` | `isInvalid`, ... | properties |
| `x == y`, `hash(x)` | — | **value** equality: `-0.0 == +0.0`, invalid == invalid |
| `x.same_bits(y)` | `BEq` (`sameBitsOrNaN`) | bit equality, for certificates |

Arithmetic accepts an `Interval64`, a float (exact point) or an exact number (int,
Fraction, Decimal, numpy scalars) on either side; strings are only accepted by the
constructors.  `Interval64` is immutable and picklable (by bit pattern).

### Signed zero

Endpoints follow IEEE 754 directed rounding, as Lean does: an exact zero sum
rounds down to `-0` unless both operands are `+0`, so `I(1.0) + I(-1.0)` is
`[-0.0, +0.0]`.  Since `-0 = +0` as real numbers (Lean's `MemIv` uses the rational
value), this never affects enclosure, and Python `==` / `hash` ignore the sign of
zero.  Only bit-level checks see it: use `same_bits` / `to_bits` when writing
values that a Lean certificate compares with `BEq`.

### Division when the divisor touches 0

`x / y` is tight when 0 is an endpoint of `y` (IEEE 1788 style, as in rlp), and
always encloses `{a / b : a ∈ x, b ∈ y, b ≠ 0}`:

| x | y | x / y |
|---|---|---|
| any | 0 ∉ y | Lean `div` (four corners) |
| any | `[0, 0]` | invalid (no quotient exists) |
| any | lo < 0 < hi | whole |
| `[0, 0]` | touches 0 | `[0, 0]` |
| x ≥ 0 | `[0, d]` | `[x.lo / d ↓, +∞]` — e.g. `[1,2]/[0,4] = [0.25, ∞]` |
| x ≥ 0 | `[-d, 0]` | `[-∞, x.lo / -d ↑]` — `[1,2]/[-4,0] = [-∞, -0.25]` |
| x ≤ 0 | `[0, d]` | `[-∞, x.hi / d ↑]` — `[-2,-1]/[0,4] = [-∞, -0.25]` |
| x ≤ 0 | `[-d, 0]` | `[x.hi / -d ↓, +∞]` — `[-2,-1]/[-4,0] = [0.25, ∞]` |
| x.lo < 0 < x.hi | touches 0 | whole |

Lean's `Interval64.div` (and kernel `KI.div`) now use the same tight rule, so
`x / y` agrees with Lean bit for bit.  `x.div_whole(y)` / `batch_div_whole` keep the
former Lean rule (whole whenever 0 ∈ y), which Lean's interval evaluators and
grid/tape checkers still use internally as `a * invTotal b`.

### Invalid operations (NaN)

By default an invalid operation returns `Interval64.invalid()` (`[nan, nan]`)
silently, as in Lean.  A context-local policy can turn that into a warning or an
exception, like `numpy.errstate`:

```python
with realfp.errstate(invalid="raise"):      # "ignore" (default) | "warn" | "raise"
    I(-2.0, -1.0).sqrt()                    # FloatingPointError
realfp.set_invalid_policy("warn")           # returns the old policy
realfp.get_invalid_policy()
```

The policy is a `contextvars.ContextVar`, so it is per thread and per asyncio
task; `errstate` also works as a decorator.  Only operations that *create* an
invalid result from valid operands count: `inf - inf` endpoints, `sqrt` of an
interval with hi < 0, division by `[0, 0]`.  Propagating an operand that is already
invalid, and an empty `intersect`, do not.  `FloatingPointError` is what numpy
raises for `invalid="raise"`, and it is a subclass of `ArithmeticError`.  Batch
functions raise after the whole output has been written; the message gives the
count.

## Batch functions (structure of arrays)

```python
lo, hi = realfp.batch_mul(a_lo, a_hi, b_lo, b_hi)            # new arrays
realfp.batch_add(a_lo, a_hi, b_lo, b_hi, out_lo=a_lo, out_hi=a_hi)   # in place
```

`batch_add sub mul div div_whole hull intersect` take four buffers,
`batch_sqrt sqr neg abs` two.  Any C-contiguous float64 buffer works: numpy
`float64` arrays (any shape; flattened), `array.array('d')`,
`memoryview(...).cast('d')` (wrap `bytes` that way).  The C code never imports
numpy.  A length-1 input broadcasts.  Without `out_lo` / `out_hi` the result is a
pair of new numpy arrays when an input is a numpy array (same shape), otherwise
`array.array('d')`.  Outputs may alias inputs, but only **exact** aliasing is safe: `out_lo` may be
identical to `a_lo` or `b_lo`, and `out_hi` identical to `a_hi` or `b_hi`, with
`out_lo` and `out_hi` disjoint (the loop reads element i of every input before it
writes element i of the outputs).  Shifted or partial overlaps (for example
`out_lo` a slice of `a_lo` offset by one element) or `out_lo` overlapping
`out_hi` give undefined / wrong results.  The `batch_*` functions, like
`Interval64.from_bits`, do not validate `lo <= hi` on their inputs.  Results are bit-identical to the
scalar operations; the GIL is released for n ≥ 256.  Wrong item type, wrong length
or non-contiguous input raise `TypeError` / `ValueError`.

Measured on the box (x86_64, rn+err backend, Python 3.12): scalar `+` ~50 ns,
`*` / `/` ~70 ns; batch add ~20 ns/element, mul/div ~45 ns/element (1e6 elements,
numpy inputs, including allocation).

## Geometry batch kernels, `IntervalArray`, predicates, and result certificates

* **Additional scalar methods:** `x.sign()` returns `+1` (`lo > 0`), `-1` (`hi < 0`), `0` (exact `[0, 0]`), or `None` (straddles 0 or invalid); `x.rad()` returns `max(mid - lo, hi - mid)` rounded up (overflow-free on finite intervals).
* **`IntervalArray` and `realfp.interval.batch`:** `IntervalArray(lo, hi=None)` wraps structure-of-arrays float64 buffers (numpy arrays or `array.array('d')`) with operator overloads (`+ - * / -x abs sqrt sqr div_whole hull intersect`) and scalar broadcasting. `realfp.interval.batch` exposes all elementwise and geometry batch kernels under short names (`batch.add`, `batch.dot3`, ...).
* **Geometry batch kernels (fixed evaluation order, bit-identical across C, Python, and WASM):**
  * `batch_dot3(ax_lo, ax_hi, ..., bz_lo, bz_hi)`: `((ax*bx) + (ay*by)) + (az*bz)`
  * `batch_cross3(ax_lo, ax_hi, ..., bz_lo, bz_hi)`: `rx = ay*bz - az*by`, `ry = az*bx - ax*bz`, `rz = ax*by - ay*bx`
  * `batch_plane(a_lo, a_hi, ..., z_lo, z_hi)`: `(((a*x) + (b*y)) + (c*z)) + d` (length-1 plane broadcasts)
  * `batch_plane_classify(..., return_fraction=False)`: int8 labels `PLANE_IN (+1, lo >= 0)`, `PLANE_OUT (-1, hi < 0)`, `PLANE_UNCERTAIN (0)`, and optional fuzzy fraction `hi / (hi - lo)`
  * `batch_triangle_volume(ax_lo, ..., cz_hi)`: `dot(a, cross(b, c)) / 6`
  * `batch_triangle_area(ax_lo, ..., cz_hi)`: `sqrt((sqr(nx) + sqr(ny)) + sqr(nz)) * 0.5` where `n = (b - a) x (c - a)`
* **Robust geometric predicates (`realfp.predicates` and C header `c/iv64_predicates.h`):**
  * Point predicates `orient2d`, `orient3d`, `incircle`, `insphere`, `plane_side` return the exact sign (`-1`, `0`, `+1`) using an outward-rounded Interval64 filter in a fixed evaluation order with an exact scaled big-integer / `Fraction` fallback (handles subnormals, exact degeneracies, and extreme exponents; raises `ValueError` on NaN/Inf).
  * Interval-input variants `orient2d_iv`, `orient3d_iv`, `incircle_iv`, `insphere_iv`, `plane_side_iv` return `+1`, `-1`, `0`, or `"uncertain"`.
  * Batch variants `orient2d_batch`, `orient3d_batch`, `incircle_batch`, `insphere_batch` and `*_iv_batch` accept C-contiguous `(n, dim)` float64 buffers (length `dim` broadcasts) and return int8 arrays (`2` = `UNCERTAIN` in `*_iv_batch`).
* **Lean result certificates (`realfp.certify.enclosure`):**
  * `certify.enclosure(expr, inputs, result=None, claim=None, mode="kernel"|"native")` emits a Lean 4 file with exact IEEE bit patterns for inputs and result, proved by `decide +kernel` (`Interval64.KF.KI`, kernel-only trust) or `native_decide` (`Interval64`), with `.write(path)` and `.check()` returning a `realfp.Result`.
* **Scalar `min` / `max` and `of_rational`:** `x.min(y)` returns `[min(x.lo, y.lo), min(x.hi, y.hi)]` and `x.max(y)` returns `[max(x.lo, y.lo), max(x.hi, y.hi)]` (invalid if either argument is invalid), in both the C and pure-Python backends. `Interval64.of_rational(n, d=None)` is an alias for `from_rat`.
* **Real-number lifting (`lift_real=True`):** `certify.enclosure(..., lift_real=True)` additionally imports `RealFPMathlib`, defines `realExpr` (the expression over ℝ, with numeric literals as the exact values of the floats), and proves `real_enclosure` (`realExpr r_x ...` is in `evalResult`, where `r_x` is in `v_x` for each input; `toI` in kernel mode). For a zero-bound `claim` (`"hi < 0"`, `"lo > 0"`, `"hi <= 0"`, `"lo >= 0"`) it also proves `real_claim`, the same sign statement about `realExpr`. Division in the lift needs the side hypothesis `denominator != 0` and works in both `mode="native"` and `mode="kernel"` (kernel mode rewrites `toI (KI.div a b)` with `div_toI` / `div_wf` from `Interval64Proofs.KernelInterval`); `sqrt` adds `0 <= argument`. Default `lift_real=False` emits the previous file unchanged.
* **Trace / tape certificates (`certify.trace`, alias `certify.tape`):** `certify.trace(name, mode="kernel"|"native", lift_real=False)` returns a `TraceRecorder` (usable as a context manager). `tr.input(name, value)` records a named input, and `TracedInterval` values support `+ - * /`, unary `-`, `abs`, `sqr`, `sqrt`, `pown(n)` and `**n`. `tr.certificate(output=None, claim=None)` emits one Lean definition `s_i` per recorded step and one theorem `step_i` per operation, checking that step against its recorded bits (`decide +kernel` in kernel mode, `native_decide` in native mode). Shared subexpressions are checked once, so the certificate grows linearly with the number of operations. With `lift_real=True` it also proves `real_enclosure` (and `real_claim` for zero-bound claims) by chaining the enclosure lemmas along the trace. Division with `lift_real=True` works in both modes; an interval constant that is not an exact point is recorded as an unnamed input.
* **Lean geometric predicates:** `Interval64/Predicates.lean` defines `Interval64.orient2dIv`, `orient3dIv`, `incircleIv`, `insphereIv`, `planeSideIv` and the kernel versions `Interval64.KF.*K`, in the same fixed evaluation order as C, Python and WASM. `RealFPMathlib/RealFPMathlib/Predicates.lean` defines the real determinants `orient2dR`, `orient3dR`, `incircleR`, `insphereR`, `planeSideR`, proves they equal the corresponding `Matrix.det` expressions, and proves filter soundness: if the interval result has `lo > 0` (`kiIsPos` in kernel mode) the exact real determinant is positive, and likewise for `hi < 0` (`kiIsNeg`).
* **Outward-rounded trig, arc, and hypot primitives (scalar, `IntervalArray`, and `batch_*`):**
  * `sin(x)`, `cos(x)`, `acos(x)`, `atan2(y, x)`, `hypot(x, y)` (also `Interval64.sin/cos/acos`, `IntervalArray.sin/cos/acos/atan2/hypot`, and `batch_sin`, `batch_cos`, `batch_acos`, `batch_atan2`, `batch_hypot`).
  * `sin` and `cos` enclose `±1` whenever the interval spans `>= 2*pi`, exceeds the range-reduction bound, or overlaps a multiple of `pi/2` corresponding to an extremum (checked with certified `pi/2` enclosures).
  * `acos` matches `sqrt` and the IEEE-1788 bare-decoration convention: when `x` overlaps `[-1, 1]`, it intersects `x` with `[-1, 1]` and returns a valid enclosure in `[0, pi]` without signaling invalid; only when `x` is strictly outside `[-1, 1]` does it return `invalid` (`[nan, nan]`) and invoke the `errstate(invalid=...)` policy.
  * `atan2(y, x)` is strictly sound on `(-pi, pi]`: when `x.lo > 0`, `y.lo > 0`, or `y.hi < 0` it evaluates the monotonic extremum corners; whenever the box meets the branch cut `{y = 0, x <= 0}` (including the origin), it returns `[-pi_up, pi_up]`.
  * `hypot(x, y)` is non-negative (`lo >= 0.0`) and overflow/underflow-safe via exact power-of-2 scaling.
* **Exact rational and scaled-integer export helpers:**
  * `iv.to_rat_bounds() -> ((lo_num, lo_den), (hi_num, hi_den))` returns exact reduced rational bounds (`den > 0`, `gcd(|num|, den) == 1`) for finite `Interval64`; raises `ValueError` on `NaN` or `±inf`.
  * `iv.to_scaled_int(scale: int) -> (lo_int, hi_int)` returns exact outward-rounded `(floor(lo * scale), ceil(hi * scale))` using exact binary-float rational arithmetic (no float-multiply rounding error) for positive `int` `scale` (rejects `bool`/non-`int` with `TypeError`, `scale <= 0` or non-finite bounds with `ValueError`).
* **Additional 3D geometry scalar & batch kernels:**
  * `batch_norm2(vx_lo, ..., vz_hi)` (`lo >= 0.0`) and overflow/underflow-safe `batch_hypot3(vx_lo, ..., vz_hi)` (`lo >= 0.0`).
  * `batch_det3x3(ax_lo, ..., cz_hi)` (alias `batch_triple_product`): `a · (b × c)`.
  * `batch_sum(a_lo, a_hi) -> Interval64` and `IntervalArray.sum() -> Interval64`: outward-rounded 1D reduction (empty -> `[0.0, 0.0]`).
  * `point_segment_dist2(p, a, b)` / `batch_point_segment_dist2(...)` and `point_triangle_dist2(p, a, b, c)` / `batch_point_triangle_dist2(...)`: sound non-negative `Interval64` squared distance enclosures that handle degenerate/zero-length segments and collinear/zero-area triangles without `NaN` or division by zero.
  * `segment_triangle_intersect(p0, p1, a, b, c, *, return_t=False)` / `batch_segment_triangle_intersect(...)` and `ray_triangle_intersect(origin, direction, a, b, c, *, return_t=False)` / `batch_ray_triangle_intersect(...)`: 3-state interval classification returning `DISJOINT (-1)`, `INDETERMINATE (0)`, or `INTERSECTS (+1)` (with optional enclosing parameter `t` interval; `None`/`NaN` when `DISJOINT`). Coplanar, grazing, and zero-determinant hits are conservatively classified as `INDETERMINATE`.
* **Centered (mean-value) form:**
  * `centered_form(f_mid, grad, x, *, mid=None, direct=None) -> Interval64` (alias `mean_value_form`) computes `f(m) + sum_k G_k * (X_k - m_k)` in one fused loop, optionally intersected with a direct interval evaluation `direct`. `grad` and `x` are sequences or `IntervalArray`s of equal length; `mid=None` uses `m_k = X_k.mid()`; an explicit `mid` is a sequence of binary64-exact points (float, int, `Fraction`, `Decimal`, decimal string or point `Interval64`), each of which must be finite and lie in `X_k` (otherwise `ValueError`). `X_k - m_k` is outward-rounded. Empty input returns `f_mid` (intersected with `direct`).
  * `batch_centered_form(f_mid, g_lo, g_hi, x_lo, x_hi, mid=None, direct=None) -> Interval64` (alias `batch_mean_value_form`, also `batch.centered_form`) is the buffer-protocol form; `mid` may be a float64 buffer or point `IntervalArray`. Shorthand: `batch_centered_form(f_mid, grad, x)` with two `IntervalArray`s.
  * Soundness: if `f_mid` encloses `f(m)`, each `G_k` encloses `df/dx_k` over the whole box `X`, and `m` is in `X`, then the result encloses `f(x)` for every `x` in `X` (mean value theorem). Intersecting with `direct` keeps soundness.
* **Triangle-triangle, segment-segment, and small linear solves (C and pure-Python backends bit-identical):**
  * `triangle_triangle_intersect(a0, a1, a2, b0, b1, b2) -> int` and `batch_triangle_triangle_intersect(*bufs, out_label=None)` (36 `(lo, hi)` buffers `a0x_lo, a0x_hi, ..., b2z_hi`, returns int8 labels). 3D triangles, same 3-state convention as `segment_triangle_intersect`: `DISJOINT (-1)`, `INDETERMINATE (0)`, `INTERSECTS (+1)`. Points are length-3 sequences of `Interval64`, numbers, or `(lo, hi)` pairs. `DISJOINT` is returned on 3D AABB separation, when all three vertices of one triangle lie strictly on one side of the other's plane, when all six edge-triangle tests (`segment_triangle_intersect`) are `DISJOINT`, or, when both normals and `D = nA x nB` are provably non-zero, when the outer projections of the triangles onto the plane-intersection line are strictly separated. `INTERSECTS` is returned when any of the six edge-triangle tests is `INTERSECTS`, or when both triangles provably cross the other's plane and the inner projection intervals strictly overlap (`a_inner.lo < b_inner.hi and b_inner.lo < a_inner.hi`, with inner bounds inside the true crossing interval). Coplanar, shared-edge, touching, grazing, and degenerate cases return `INDETERMINATE`; invalid inputs return `INDETERMINATE`.
  * `segment_segment_intersect_2d(a0, a1, b0, b1, *, return_params=False)` returns `int`, or `(status, t, u)` with `return_params=True`. Points are length-2 sequences. `t`, `u` are `None` for `DISJOINT`, otherwise `Interval64` enclosures clamped to `[0, 1]` of the parameters where `a0 + t (a1 - a0) = b0 + u (b1 - b0)`. 2D AABB separation gives `DISJOINT`. When `d = (a1 - a0) x (b1 - b0)` excludes 0, `t` or `u` provably outside `[0, 1]` gives `DISJOINT`, and `0 < t.lo, t.hi < 1, 0 < u.lo, u.hi < 1` gives `INTERSECTS`; otherwise `INDETERMINATE` (endpoint touching included). When `d` contains 0 (parallel, collinear, degenerate), `DISJOINT` only if the endpoints of one segment lie strictly on the same side of the other's supporting line; otherwise `INDETERMINATE` with `t = u = [0, 1]`. Invalid inputs give `INDETERMINATE`.
  * `batch_segment_segment_intersect_2d(*bufs, out_label=None, return_params=False)`: 16 `(lo, hi)` buffers `a0x_lo, a0x_hi, a0y_lo, a0y_hi, ..., b1y_hi`, optionally followed by `out_t_lo, out_t_hi, out_u_lo, out_u_hi` (all four or none). Returns int8 labels, or `(labels, t_lo, t_hi, u_lo, u_hi)` when `return_params=True` or the parameter outputs are given (`NaN` for `DISJOINT` entries).
  * `segment_segment_dist2(a0, a1, b0, b1) -> Interval64` and `batch_segment_segment_dist2(*bufs, out_lo=None, out_hi=None)` (24 buffers `a0x_lo, ..., b1z_hi`): non-negative enclosure (`lo >= 0.0`) of the minimum squared distance between two 3D segments; safe for parallel, nearly parallel, and zero-length segments (no `NaN`, no division by zero). Upper bound: minimum of the upper bounds of the four endpoint-to-segment distances, tightened by the distance at the clipped stationary point when that is usable. Lower bound: when `det = |u|^2 |v|^2 - (u·v)^2` is provably positive, the minimum of the four boundary lower bounds and (unless the stationary point is provably outside `[0, 1]^2`) the skew-line distance lower bound `(w · (u x v))^2 / |u x v|^2`; when the stationary point is provably inside, the interior lower bound alone. When `det` may contain 0, some realization may be slightly skew with an interior minimum, so the lower bound is the squared separation of the segments' axis-aligned bounding boxes (0 if they overlap).
  * `solve2x2(A, b)` and `solve3x3(A, b)`: `A` is a nested `n x n` sequence (rows), `b` a length-`n` sequence; entries may be `Interval64`, `(lo, hi)` tuples, or numbers. Return a tuple of `n` `Interval64` enclosing every solution `A_r^-1 b_r` for `A_r` in `A`, `b_r` in `b`, or `None` if `0` is in `det(A)`, `det(A)` is non-finite, or any input is invalid or non-finite (wrong shapes raise `ValueError`). The result is Cramer's rule (2x2 determinants; 3x3 adjugate) intersected with the residual-centered enclosure `x0 + A^-1 (b - A x0)`, `x0 = mid(x_cramer)`, which is sound because `A_r^-1 (b_r - A_r x0) = x_r - x0`, and is often much tighter for widened inputs.
  * `batch_solve2x2(*bufs, out=None)`: 12 `(lo, hi)` buffers, row-major `A` then `b` (`a00_lo, a00_hi, a01_lo, a01_hi, a10_lo, a10_hi, a11_lo, a11_hi, b0_lo, b0_hi, b1_lo, b1_hi`); returns `(x0_lo, x0_hi, x1_lo, x1_hi)`. `batch_solve3x3(*bufs, out=None)`: 24 buffers, row-major `A` (9 entries) then `b` (3); returns `(x0_lo, x0_hi, x1_lo, x1_hi, x2_lo, x2_hi)`. `out` may supply the writable output buffers. Singular or invalid systems write invalid `[nan, nan]` and count toward `errstate(invalid=...)`, as `batch_div` does.
  * `realfp.interval.batch` also exposes `batch.triangle_triangle_intersect`, `batch.segment_segment_intersect_2d`, `batch.segment_segment_dist2`, `batch.solve2x2`, and `batch.solve3x3`.
* **Optional NumPy:** `numpy` is no longer a hard dependency in `python/pyproject.toml` (available as `pip install realfp[numpy]`). `import realfp`, `Interval64`, `IntervalArray`, all `batch_*` kernels, `realfp.predicates`, and `realfp.certify` work without NumPy installed.

## Backends and fallbacks

`realfp.backend()` reports the active implementation:

* `"rn+err"` / `"avx512"` — the C extension `realfp._iv64`.  Built by
  `pip install` from source when a C compiler is present.  Portable RN + exact
  error-term kernels (`c/iv64_rnerr.h`, vendored in `python/src/realfp/_csrc/`) by
  default; `REALFP_AVX512=1 pip install ...` compiles AVX-512 embedded rounding
  instead (x86_64 with AVX-512 only).  Both are bit-identical to IEEE directed
  rounding and to Lean's backend.
* `"ctypes:rn+err"` / `"ctypes:avx512"` — no extension, but a shared library built
  from `c/interval64.c` (Lean's own `iv64_dir_*` kernels), found through
  `REALFP_IV64_LIB` or next to `realfp/_iv64_ctypes.py`:
  `cc -O2 -shared -fPIC -ffp-contract=off -frounding-math -fno-math-errno -Ic c/interval64.c -o librealfp_iv64.so -lm`.
* `"python"` — exact pure Python (`realfp/_iv64_exact.py`, Fraction arithmetic):
  correct and slow (~7 µs per add), so `pip install realfp` always works.

`REALFP_IV64_BACKEND=c|ctypes|python` forces one; a forced backend that does not
load raises `ImportError` with instructions.  The extension is optional at build
time (`Extension(optional=True)`); `REALFP_REQUIRE_EXT=1` makes a build failure
fatal (used for wheels).

The RN + error kernels assume the thread's rounding mode is round-to-nearest.
realfp checks `fegetround()` at import (warning) and before every batch call
(`RuntimeError`); `realfp.check_rounding()` raises if some other library has
changed it.  The AVX-512 kernels do not depend on the rounding mode.

## Build flags and portability

The extension (`python/src/realfp/_iv64module.c`) is portable C11: no `__int128`,
no GCC builtins required, `DBL_MAX` instead of hex-float constants in the module
itself.  It refuses to compile under `-ffast-math` or with x87 excess precision
(`FLT_EVAL_METHOD != 0`).

* GCC / Clang: `-std=c11 -O2 -ffp-contract=off -frounding-math -fno-math-errno -fno-fast-math`
  (and `#pragma STDC FP_CONTRACT OFF` for Clang).
* MSVC: `/O2 /fp:precise`, plus `#pragma fp_contract(off)` and
  `#pragma fenv_access(on)` in the source.

## Wheels (cibuildwheel)

`python/pyproject.toml` has a `[tool.cibuildwheel]` block: CPython 3.9–3.13 on
Linux x86_64 / aarch64 (manylinux), macOS x86_64 / arm64 and Windows AMD64 /
ARM64, with `REALFP_REQUIRE_EXT=1` and `python/tests/test_interval64.py` run
against the installed wheel (`REALFP_TEST_INSTALLED=1` makes `conftest.py` use the
installed package instead of `python/src`).  From the repository root:

```sh
pipx run cibuildwheel python --output-dir wheelhouse          # Linux (Docker) / macOS / Windows host
```

A manual (`workflow_dispatch`) GitHub Actions workflow for this is in
`.github/workflows/wheels.yml` ("Wheels"). It runs `cibuildwheel` on six runners, one per
platform and architecture: `ubuntu-latest` (Linux x86_64), `ubuntu-24.04-arm` (Linux aarch64),
`macos-15-intel` (macOS x86_64), `macos-15` (macOS arm64), `windows-latest` (Windows AMD64) and
`windows-11-arm` (Windows ARM64). Each runner builds only its native architecture (`CIBW_ARCHS`),
and each wheel job stops after 60 minutes. The dry run on 21 December 2026 built all 30 wheels
(CPython 3.9 to 3.13 on each of the six platforms) plus the sdist, and `cibuildwheel` ran
`test_interval64.py` against every wheel. The wheels are workflow artifacts; nothing is uploaded
to PyPI by that workflow. See [PYPI.md](PYPI.md#wheels-for-different-platforms).

Windows (verified 2026-12-17 on cyber1, Windows AMD64, Python 3.13.5, MSVC 14.52 from Visual Studio 18 Insiders, `/O2 /fp:precise`): `REALFP_REQUIRE_EXT=1 pip install --no-build-isolation -e python` built `realfp._iv64.cp313-win_amd64.pyd` with no compiler warnings, `realfp.backend()` returned `rn+err`, and `pytest python/tests/test_interval64.py` gave 102 passed, 47 skipped (the ctypes-backend cases, which the test fixture skips on Windows because it builds the ctypes library with `cc`/`gcc`/`clang`).  The MSVC hex-float, `fma` and `/fp:precise` questions are therefore answered for this compiler.  macOS is still unverified.  Three CLI tests (`test_lp_sdp.py`, `test_block_sdp.py`) failed on Windows only because `subprocess.run(text=True)` decoded the CLI's UTF-8 Lean output (`\u2200`, `\u2192`) with the cp1252 locale; they now pass `encoding="utf-8"` and `PYTHONIOENCODING=utf-8`.  With that fix the full `pytest python/tests` gave 265 passed, 118 skipped on Windows (skips: Lean/Mathlib, scipy/cvxpy and the ctypes backend).

ARM64 (2026-12-17, branch `wip-python-iv64` at `62703a0`).  `kepler` (Windows 11 ARM64 and its WSL) was offline on Tailscale (last seen about 13 h earlier; SSH timed out), so Linux ARM64 was tested on `gx10` and on WSL on `proart` instead:

| Host | Platform | Python / compiler | `realfp.backend()` | `test_interval64.py` | `pytest python/tests` (without `test_lean.py`, `REALFP_LAKE=/bin/false`) | C self-test / soft oracle |
|---|---|---|---|---|---|---|
| gx10 | Ubuntu 24.04.5, aarch64 | Python 3.12.3, gcc 13.3.0 | `rn+err` (`_iv64.cpython-312-aarch64-linux-gnu.so`) | 149 passed | 312 passed, 33 skipped | PASS, 0 mismatches / PASS, 200000 pairs, 0 mismatches |
| proart (WSL) | Ubuntu 26.04.1, aarch64 | Python 3.14.4, gcc 15.2.0 | `rn+err` (`_iv64.cpython-314-aarch64-linux-gnu.so`) | 149 passed | 312 passed, 33 skipped | PASS, 0 mismatches / PASS, 200000 pairs, 0 mismatches |

On both, `REALFP_REQUIRE_EXT=1` built the C extension (neither machine has the `python3-dev` headers installed system-wide and sudo needs a password, so the matching `python3.*-dev` .deb packages were downloaded with `apt-get download` and unpacked under the test directory, with `CPATH` pointing at them).  `test_interval64.py` ran the C, ctypes and pure-Python backends, including all 22,934 Lean golden cases.  `REALFP_LAKE=/bin/false` keeps `find_lake()` from falling back to `~/.elan/bin/lake`, which on gx10 would make elan try to download the Lean v4.36.0 toolchain.  The C self-test (`tests/selftest_main.c`) and `tests/test_soft_oracle.c 200000` were built with `cc -O2 -ffp-contract=off -frounding-math -fno-math-errno`.

Windows ARM64 is still unverified: `kepler` was offline, and `proart` (Windows 11 ARM64, native ARM64 Python 3.12.10, 3.14 and 3.15) has no native Windows C compiler (no Visual Studio / Build Tools, no `cl.exe` or `clang-cl`, no Windows SDK libraries found).  No compiler was installed.

## Tests

`python/tests/test_interval64.py` (149 tests; each scalar test runs on the C,
ctypes and pure-Python backends):

* Lean golden file: 22,934 results of Lean's add, sub, mul, div, hull, intersect,
  sqrt, square, abs, neg, pown, mid, width, mag, mig and ofRat (including
  subnormal / tiny mul and div, signed zeros, infinities, NaN), bit for bit.  A
  Lean result with a NaN endpoint must be `invalid` in Python (Python always uses
  the canonical `[nan, nan]`).
* C extension vs exact pure Python on 6,000 random interval pairs, all ops.
* Directed scalar kernels vs exact Fraction rounding.
* Tight division: every sign case, `[0,0]` divisors, and soundness on sampled
  points.
* Signed zero, `==` / `hash` / `same_bits`, pickle, exact conversion of str /
  Fraction / Decimal / huge and tiny ints, errstate (raise, warn, threads,
  decorator), batch buffers (numpy, array.array, memoryview, aliasing,
  broadcasting, errors, policy, 1e5 elements with the GIL released).

Regenerate the golden file after a deliberate change to Lean's semantics:

```sh
lake build Interval64
lake env lean $(lake exe realfp-lean-args python/tests/data/GoldenIv64.lean | tail -1) \
  --run python/tests/data/GoldenIv64.lean | gzip -9 -n > python/tests/data/iv64_lean_golden.txt.gz
```

### Cross-platform summary (2026-12-17)

| Platform | Host / toolchain | C backend | `test_interval64.py` |
|---|---|---|---|
| Linux x86_64 | Debian, gcc 14.2; Python 3.9.25, 3.12.16, 3.13.18 | `rn+err` | 149 passed on each Python |
| Linux x86_64 | same, extension built with `REALFP_AVX512=1` | `avx512` | 149 passed (Python 3.12) |
| Windows x86_64 | `cyber1`, Python 3.13.5, MSVC `cl.exe` `/O2 /fp:precise /W3` | `rn+err` | 102 passed, 47 skipped (ctypes backend not built on Windows) |
| Linux ARM64 | `gx10`, Ubuntu 24.04.5, Python 3.12.3, gcc 13.3.0 | `rn+err` | 149 passed |
| Linux ARM64 | `proart` WSL, Ubuntu 26.04.1, Python 3.14.4, gcc 15.2.0 | `rn+err` | 149 passed |
| Windows ARM64 | not yet verified (see above) | | |

Every 149-passed run covered the C, ctypes and pure-Python backends, including all
22,934 Lean golden cases.  The C self-test and `tests/test_soft_oracle.c` gave 0
mismatches on Linux x86_64 (both `rn+err` and AVX-512) and on Linux ARM64.
macOS is still unverified.

## Self-test oracle fix (`soft_add` / `soft_sub`)

The software oracle `iv64_soft_add_*` / `iv64_soft_sub_*` in `c/interval64.c` is
used only by the C self-test.  For opposite-sign operands with an exponent gap
above 64, the smaller operand's lost bits (the sticky bit) make the exact
magnitude slightly smaller than the truncated difference, but the rounding step
treated the sticky bit as extra magnitude.  The upward result could then be
below the exact sum, which gave 35,952 mismatches in the self-test.  The fix
writes the exact value as `(sig - 1) + (1 - eps)`; `tests/selftest_main.c` now
also fails on soft-oracle mismatches, and `tests/test_soft_oracle.c` (run by
`scripts/run_native_tests.sh`) compares the soft oracles and the directed
kernels with the `fesetround` reference.  After the fix: 0 mismatches in the
self-test and in 2,000,000 structured random pairs per backend (`rn+err` and
AVX-512), and an exact `Fraction` check of 1,428,575 dumped results per backend
found 0 errors.  The Lean-facing kernels `iv64_dir_*` were not affected.
