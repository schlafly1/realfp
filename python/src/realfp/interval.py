"""Binary64 interval arithmetic with outward directed rounding (realfp.Interval64).

The Python counterpart of Lean's ``Interval64`` (Interval64/Interval.lean,
Interval64/Ops.lean): each endpoint is a binary64 double, every operation rounds
its lower endpoint toward -inf and its upper endpoint toward +inf, so the result
encloses the exact real result.  The directed kernels are the same C code Lean's
``native_decide`` uses (portable RN + exact error term, or AVX-512 embedded rounding),
bit for bit.

Quick tour::

    >>> from realfp import Interval64 as I
    >>> I("0.1")                      # tightest enclosure of 1/10 (Lean ofRat)
    Interval64(0.09999999999999999, 0.1)
    >>> I(1.0, 2.0) / I(0.0, 4.0)     # divisor touches 0: tight half-line
    Interval64(0.25, inf)
    >>> I(1.0) + I(-1.0)              # IEEE directed signed zeros
    Interval64(-0.0, 0.0)
    >>> I(-0.0, 0.0) == I(0.0, 0.0)   # == compares values; same_bits compares bits
    True

Policies (differences from Lean are marked *):

* NaN endpoint anywhere -> the invalid interval ``[nan, nan]`` (silently, by default;
  see :func:`errstate`).
* ``x / y`` *: tight when the divisor touches 0 at one endpoint (IEEE 1788 style:
  ``[1,2]/[0,4] = [0.25, inf]``, ``[1,2]/[-4,0] = [-inf, -0.25]``), whole when it
  strictly contains 0 or when the numerator straddles 0, invalid for a ``[0, 0]``
  divisor, ``[0,0]/y = [0,0]``.  Lean's ``Interval64.div`` uses the
  same tight rule.  :meth:`Interval64.div_whole` keeps the former Lean rule (whole
  whenever 0 is in the divisor).
* ``sqrt``: invalid if hi < 0; a negative lo is clipped to +0.
* ``*``: four corners, ``0 * inf`` corners skipped; all skipped -> whole.
* ``==`` * compares endpoint values (``-0.0 == +0.0``, invalid == invalid) and agrees
  with ``hash``; :meth:`Interval64.same_bits` is Lean's bit-exact ``BEq``.

Invalid-operation policy (thread- and asyncio-task-local, via contextvars)::

    with realfp.errstate(invalid="raise"):   # or "warn" / "ignore" (default)
        I(-2.0, -1.0).sqrt()                 # FloatingPointError

As in numpy's ``errstate``, only operations that *create* an invalid result from
valid operands count (inf - inf, sqrt of a negative interval, division by [0, 0]);
propagating an already-invalid operand does not.  Batch operations raise after
the whole output has been written.

Batch (structure of arrays) functions take any C-contiguous float64 buffer
(numpy float64 arrays, ``array.array('d')``, ``memoryview(...).cast('d')``); numpy is
never imported by the C code.  See :func:`batch_add`.
"""
from __future__ import annotations

import array
import contextvars
import math
import os
import sys
import warnings
from contextlib import ContextDecorator
from decimal import Decimal
from fractions import Fraction
from numbers import Rational

from . import _iv64_exact as _ex

__all__ = [
    "Interval64", "backend", "check_rounding", "errstate", "get_invalid_policy",
    "set_invalid_policy", "batch_add", "batch_sub", "batch_mul", "batch_div",
    "batch_div_whole", "batch_sqrt", "batch_sqr", "batch_neg", "batch_abs",
    "batch_hull", "batch_intersect", "batch_dot3", "batch_cross3", "batch_plane",
    "batch_plane_classify", "batch_triangle_volume", "batch_triangle_area",
    "PLANE_IN", "PLANE_OUT", "PLANE_UNCERTAIN",
    "DISJOINT", "INDETERMINATE", "INTERSECTS",
    "sin", "cos", "acos", "atan2", "hypot",
    "batch_sin", "batch_cos", "batch_acos", "batch_atan2", "batch_hypot",
    "batch_norm2", "batch_hypot3", "batch_det3x3", "batch_triple_product", "batch_sum",
    "point_segment_dist2", "batch_point_segment_dist2",
    "point_triangle_dist2", "batch_point_triangle_dist2",
    "segment_triangle_intersect", "batch_segment_triangle_intersect",
    "ray_triangle_intersect", "batch_ray_triangle_intersect",
    "centered_form", "mean_value_form", "batch_centered_form", "batch_mean_value_form",
    "triangle_triangle_intersect", "batch_triangle_triangle_intersect", "segment_segment_intersect_2d", "batch_segment_segment_intersect_2d", "segment_segment_dist2", "batch_segment_segment_dist2", "solve2x2", "solve3x3", "batch_solve2x2", "batch_solve3x3",
    "batch", "IntervalArray", "certify",
    "available_backends", "load_backend",
]

# ------------------------------------------------------------------ invalid policy

_POLICIES = ("ignore", "warn", "raise")
_invalid_policy: contextvars.ContextVar = contextvars.ContextVar("realfp_invalid_policy", default="ignore")


def _check_policy(p):
    if p not in _POLICIES:
        raise ValueError(f"invalid policy must be one of {_POLICIES}, got {p!r}")
    return p


def get_invalid_policy() -> str:
    """The current invalid-operation policy: "ignore" (default), "warn" or "raise"."""
    return _invalid_policy.get()


def set_invalid_policy(policy: str) -> str:
    """Set the invalid-operation policy for this thread / context; returns the old one.

    "ignore": return the invalid interval silently (Lean's behaviour).
    "warn":   also issue a RuntimeWarning.
    "raise":  raise FloatingPointError (like numpy.errstate(invalid="raise"))."""
    old = _invalid_policy.get()
    _invalid_policy.set(_check_policy(policy))
    return old


class errstate(ContextDecorator):
    """Context manager (or decorator) for the invalid-operation policy::

        with realfp.errstate(invalid="raise"):
            ...
    """

    def __init__(self, *, invalid: str = "ignore"):
        self.invalid = _check_policy(invalid)
        self._tokens = []

    def __enter__(self):
        self._tokens.append(_invalid_policy.set(self.invalid))
        return self

    def __exit__(self, *exc):
        _invalid_policy.reset(self._tokens.pop())
        return False


def _on_invalid(op, count):
    p = _invalid_policy.get()
    if p == "ignore":
        return None
    msg = (f"invalid value encountered in Interval64 {op}" +
           (f" ({count} results)" if count != 1 else ""))
    if p == "raise":
        raise FloatingPointError(msg)
    warnings.warn(msg, RuntimeWarning, stacklevel=3)
    return None


# ------------------------------------------------------------------ exact conversion

_TWO53 = 1 << 53


def _exact_bounds(x, coerce=0):
    """(round_down(x), round_up(x)) for an exact number x; None if x is not a number
    (in arithmetic, coerce=1: strings are not converted implicitly)."""
    if isinstance(x, float):
        return (x, x)
    if isinstance(x, int):  # includes bool
        if -_TWO53 <= x <= _TWO53:
            f = float(x)
            return (f, f)
        return (_ex.round_down(x), _ex.round_up(x))
    if isinstance(x, Fraction) or isinstance(x, Rational):
        q = Fraction(x)
        return (_ex.round_down(q), _ex.round_up(q))
    if isinstance(x, Decimal):
        if x.is_nan():
            return (math.nan, math.nan)
        if x.is_infinite():
            f = math.inf if x > 0 else -math.inf
            return (f, f)
        q = Fraction(x)
        return (_ex.round_down(q), _ex.round_up(q))
    if isinstance(x, str):
        if coerce:
            return None
        s = x.strip().lower()
        if s in ("nan", "+nan", "-nan"):
            return (math.nan, math.nan)
        if s in ("inf", "+inf", "infinity", "+infinity", "-inf", "-infinity"):
            f = -math.inf if s.startswith("-") else math.inf
            return (f, f)
        q = _ex.to_fraction(x)
        return (_ex.round_down(q), _ex.round_up(q))
    ratio = getattr(x, "as_integer_ratio", None)   # numpy float32/float16, etc.: exact
    if ratio is not None and not isinstance(x, (complex,)):
        try:
            n, d = ratio()
        except (ValueError, OverflowError):        # nan / inf
            try:
                f = float(x)
            except (TypeError, ValueError):
                return None
            return (f, f)
        q = Fraction(n, d)
        return (_ex.round_down(q), _ex.round_up(q))
    if coerce:
        return None
    raise TypeError(f"cannot convert {type(x).__name__} to Interval64 exactly "
                    "(use float, int, Fraction, Decimal or a decimal string)")


# ------------------------------------------------------------------ backends

_loaded = {}


def load_backend(name: str):
    """Load an implementation by name: "c" (the realfp._iv64 extension), "ctypes"
    (a shared library from c/interval64.c, see realfp._iv64_ctypes) or "python"
    (exact pure Python).  Raises ImportError if it is not available."""
    if name in _loaded:
        return _loaded[name]
    if name == "c":
        try:
            from . import _iv64 as impl
        except ImportError as e:
            raise ImportError(
                "realfp._iv64 (the C extension) is not built. Reinstall with a C compiler "
                "(pip install --force-reinstall --no-binary realfp realfp, or pip install -e python/ "
                "from a checkout), use a prebuilt wheel, or set REALFP_IV64_BACKEND=python "
                f"for the slow exact fallback. ({e})") from e
    elif name == "ctypes":
        from . import _iv64_ctypes
        impl = _iv64_ctypes.load()
    elif name == "python":
        from . import _iv64_py
        impl = _iv64_py.make_python()
    else:
        raise ValueError(f"unknown Interval64 backend {name!r} (c, ctypes, python)")
    impl._set_helpers(_exact_bounds, _on_invalid)
    _loaded[name] = impl
    return impl


def available_backends():
    """Names of the backends that load on this machine (for testing)."""
    out = []
    for n in ("c", "ctypes", "python"):
        try:
            load_backend(n)
            out.append(n)
        except ImportError:
            pass
    return out


def _select():
    want = os.environ.get("REALFP_IV64_BACKEND", "auto").strip().lower()
    if want and want != "auto":
        return load_backend(want)
    for n in ("c", "ctypes"):
        try:
            return load_backend(n)
        except ImportError:
            continue
    return load_backend("python")


_impl = _select()
Interval64 = _impl.Interval64


def backend() -> str:
    """The active Interval64 backend: "avx512" or "rn+err" (C extension; the same
    names as Lean's backendId), "ctypes:avx512" / "ctypes:rn+err", or "python"."""
    return _impl.backend()


def check_rounding() -> None:
    """Raise RuntimeError unless this thread's FPU rounding mode is round-to-nearest
    (the RN + exact-error kernels assume it; something else in the process must have
    called fesetround)."""
    if not _impl.rounding_is_nearest():
        raise RuntimeError("realfp: the FPU rounding mode is not round-to-nearest "
                           "(fegetround() != FE_TONEAREST); interval results would be wrong")


if not _impl.rounding_is_nearest():  # pragma: no cover - only if a C library changed it
    warnings.warn("realfp: the FPU rounding mode is not round-to-nearest at import; "
                  "Interval64 results may be wrong (see realfp.check_rounding)", RuntimeWarning)


# ------------------------------------------------------------------ batch API

def _nelem(buf):
    try:
        m = memoryview(buf)
    except TypeError:
        raise TypeError(f"expected a float64 buffer (numpy array, array.array('d'), memoryview), "
                        f"got {type(buf).__name__}") from None
    return m.nbytes // 8


def _alloc(n, like):
    for x in like:
        if type(x).__module__ == "numpy" and hasattr(x, "dtype"):
            np = sys.modules.get("numpy")
            if np is not None:
                if getattr(x, "size", None) == n:
                    return np.empty(x.shape, dtype=np.float64), np.empty(x.shape, dtype=np.float64)
                return np.empty(n, dtype=np.float64), np.empty(n, dtype=np.float64)
    return array.array("d", bytes(8 * n)), array.array("d", bytes(8 * n))


def _run(op, ins, out_lo, out_hi):
    impl = _impl
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in ins)
        out_lo, out_hi = _alloc(n, ins)
    bad = impl._batch(getattr(impl, op), *ins, out_lo, out_hi)
    if bad:
        _on_invalid(op, bad)
    return out_lo, out_hi


def _doc2(op, extra=""):
    return (f"Elementwise interval {op} over structure-of-arrays float64 buffers.\n\n"
            f"batch_{op}(a_lo, a_hi, b_lo, b_hi, out_lo=None, out_hi=None) -> (out_lo, out_hi)\n\n"
            "Inputs: C-contiguous float64 buffers of equal length n (length 1 broadcasts).\n"
            "Outputs: new numpy arrays if any input is a numpy array, otherwise array.array('d');\n"
            "or caller-supplied writable buffers (may alias the inputs).  Bit-identical to the\n"
            "scalar Interval64 operation.  The GIL is released for n >= 256." + extra)


def batch_add(a_lo, a_hi, b_lo, b_hi, out_lo=None, out_hi=None):
    return _run("add", (a_lo, a_hi, b_lo, b_hi), out_lo, out_hi)


def batch_sub(a_lo, a_hi, b_lo, b_hi, out_lo=None, out_hi=None):
    return _run("sub", (a_lo, a_hi, b_lo, b_hi), out_lo, out_hi)


def batch_mul(a_lo, a_hi, b_lo, b_hi, out_lo=None, out_hi=None):
    return _run("mul", (a_lo, a_hi, b_lo, b_hi), out_lo, out_hi)


def batch_div(a_lo, a_hi, b_lo, b_hi, out_lo=None, out_hi=None):
    return _run("div", (a_lo, a_hi, b_lo, b_hi), out_lo, out_hi)


def batch_div_whole(a_lo, a_hi, b_lo, b_hi, out_lo=None, out_hi=None):
    return _run("div_whole", (a_lo, a_hi, b_lo, b_hi), out_lo, out_hi)


def batch_hull(a_lo, a_hi, b_lo, b_hi, out_lo=None, out_hi=None):
    return _run("hull", (a_lo, a_hi, b_lo, b_hi), out_lo, out_hi)


def batch_intersect(a_lo, a_hi, b_lo, b_hi, out_lo=None, out_hi=None):
    return _run("intersect", (a_lo, a_hi, b_lo, b_hi), out_lo, out_hi)


def batch_sqrt(a_lo, a_hi, out_lo=None, out_hi=None):
    return _run("sqrt", (a_lo, a_hi), out_lo, out_hi)


def batch_sqr(a_lo, a_hi, out_lo=None, out_hi=None):
    return _run("sqr", (a_lo, a_hi), out_lo, out_hi)


def batch_neg(a_lo, a_hi, out_lo=None, out_hi=None):
    return _run("neg", (a_lo, a_hi), out_lo, out_hi)


def batch_abs(a_lo, a_hi, out_lo=None, out_hi=None):
    return _run("abs", (a_lo, a_hi), out_lo, out_hi)

# ------------------------------------------------------------------ trig & arc primitives

def _as_iv(x):
    return x if isinstance(x, Interval64) else Interval64(x)


def sin(x) -> Interval64:
    """Outward-rounded interval sine."""
    return _as_iv(x).sin()


def cos(x) -> Interval64:
    """Outward-rounded interval cosine."""
    return _as_iv(x).cos()


def acos(x) -> Interval64:
    """Outward-rounded interval arccosine.

    Matches realfp's sqrt / IEEE-1788 bare-decoration convention:
    intersects x with [-1, 1] when x overlaps [-1, 1] (no invalid signal),
    and returns invalid ([nan, nan]) + errstate(invalid=...) only when x is
    completely outside [-1, 1]."""
    return _as_iv(x).acos()


def atan2(y, x) -> Interval64:
    """Outward-rounded interval atan2(y, x) on (-pi, pi].

    Strictly sound across the negative-x branch cut: whenever the box x * y
    meets {y = 0, x <= 0} (including the origin), returns [-pi_up, pi_up]."""
    return _impl._atan2(_as_iv(y), _as_iv(x))


def hypot(x, y) -> Interval64:
    """Overflow/underflow-safe outward-rounded interval hypot(x, y) = sqrt(x^2 + y^2) >= 0."""
    return _impl._hypot(_as_iv(x), _as_iv(y))


def batch_sin(a_lo, a_hi, out_lo=None, out_hi=None):
    """Elementwise interval sin over structure-of-arrays float64 buffers."""
    return _run("sin", (a_lo, a_hi), out_lo, out_hi)


def batch_cos(a_lo, a_hi, out_lo=None, out_hi=None):
    """Elementwise interval cos over structure-of-arrays float64 buffers."""
    return _run("cos", (a_lo, a_hi), out_lo, out_hi)


def batch_acos(a_lo, a_hi, out_lo=None, out_hi=None):
    """Elementwise interval acos over structure-of-arrays float64 buffers."""
    return _run("acos", (a_lo, a_hi), out_lo, out_hi)


def batch_atan2(y_lo, y_hi, x_lo, x_hi, out_lo=None, out_hi=None):
    """Elementwise interval atan2(y, x) over structure-of-arrays float64 buffers."""
    return _run("atan2", (y_lo, y_hi, x_lo, x_hi), out_lo, out_hi)


def batch_hypot(x_lo, x_hi, y_lo, y_hi, out_lo=None, out_hi=None):
    """Elementwise interval hypot(x, y) over structure-of-arrays float64 buffers."""
    return _run("hypot", (x_lo, x_hi, y_lo, y_hi), out_lo, out_hi)



for _op in ("add", "sub", "mul", "div", "div_whole", "hull", "intersect"):
    globals()["batch_" + _op].__doc__ = _doc2(_op, " (div: tight rule; div_whole: former Lean rule, whole if 0 in divisor.)"
                                              if _op.startswith("div") else "")
for _op in ("sqrt", "sqr", "neg", "abs"):
    globals()["batch_" + _op].__doc__ = (
        f"Elementwise interval {_op}: batch_{_op}(a_lo, a_hi, out_lo=None, out_hi=None) -> (out_lo, out_hi).\n"
        "Same buffer rules as batch_add.")
del _op

# ------------------------------------------------------------------ geometry batch kernels (Sec 6)

PLANE_IN: int = 1
PLANE_OUT: int = -1
PLANE_UNCERTAIN: int = 0


def _alloc_one(n, like):
    for x in like:
        if type(x).__module__ == "numpy" and hasattr(x, "dtype"):
            np = sys.modules.get("numpy")
            if np is not None:
                if getattr(x, "size", None) == n:
                    return np.empty(x.shape, dtype=np.float64)
                return np.empty(n, dtype=np.float64)
    return array.array("d", bytes(8 * n))


def _alloc_i8(n, like):
    for x in like:
        if type(x).__module__ == "numpy" and hasattr(x, "dtype"):
            np = sys.modules.get("numpy")
            if np is not None:
                if getattr(x, "size", None) == n:
                    return np.empty(x.shape, dtype=np.int8)
                return np.empty(n, dtype=np.int8)
    return array.array("b", bytes(n))


def batch_dot3(ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
               bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
               out_lo=None, out_hi=None):
    """Elementwise 3D interval dot product: ((ax*bx) + (ay*by)) + (az*bz).

    Fixed left-to-right evaluation order, bit-identical across C, Python, and WASM.
    Length-1 buffers broadcast.  GIL released for n >= 256."""
    ins = (ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
           bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi)
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in ins)
        out_lo, out_hi = _alloc(n, ins)
    bad = _impl._batch_dot3(*ins, out_lo, out_hi)
    if bad:
        _on_invalid("dot3", bad)
    return out_lo, out_hi


def batch_cross3(ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
                 bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
                 out=None):
    """Elementwise 3D interval cross product -> (rx_lo, rx_hi, ry_lo, ry_hi, rz_lo, rz_hi).

    Fixed evaluation order: rx = (ay*bz) - (az*by), ry = (az*bx) - (ax*bz),
    rz = (ax*by) - (ay*bx).  Pass out=(rx_lo, rx_hi, ry_lo, ry_hi, rz_lo, rz_hi)
    for caller-supplied writable buffers."""
    ins = (ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
           bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi)
    if out is None:
        n = max(_nelem(b) for b in ins)
        out = tuple(_alloc_one(n, ins) for _ in range(6))
    elif len(out) != 6:
        raise ValueError(f"out must be a 6-tuple of writable float64 buffers, got length {len(out)}")
    bad = _impl._batch_cross3(*ins, *out)
    if bad:
        _on_invalid("cross3", bad)
    return tuple(out)


def batch_plane(a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi,
                x_lo, x_hi, y_lo, y_hi, z_lo, z_hi,
                out_lo=None, out_hi=None):
    """Elementwise interval plane evaluation: (((a*x) + (b*y)) + (c*z)) + d.

    Plane coefficients (a, b, c, d) may be length-1 buffers (one plane against n points)
    or length-n buffers.  Fixed left-to-right evaluation order."""
    ins = (a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi,
           x_lo, x_hi, y_lo, y_hi, z_lo, z_hi)
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in ins)
        out_lo, out_hi = _alloc(n, ins)
    bad = _impl._batch_plane(*ins, out_lo, out_hi)
    if bad:
        _on_invalid("plane", bad)
    return out_lo, out_hi


def batch_plane_classify(a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi,
                         x_lo, x_hi, y_lo, y_hi, z_lo, z_hi,
                         out_label=None, out_frac=None, *, return_fraction: bool = False):
    """Classify points against plane(s) using (((a*x) + (b*y)) + (c*z)) + d.

    Labels (int8): +1 (PLANE_IN) if lo >= 0, -1 (PLANE_OUT) if hi < 0,
    0 (PLANE_UNCERTAIN) otherwise (including NaN / invalid).
    When return_fraction=True or out_frac is provided, returns (labels, frac) where frac
    is 1.0 (IN), 0.0 (OUT), hi / (hi - lo) (UNCERTAIN, finite), or NaN (invalid / non-finite).
    Otherwise returns labels."""
    ins = (a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi,
           x_lo, x_hi, y_lo, y_hi, z_lo, z_hi)
    n = max(_nelem(b) for b in ins) if out_label is None else len(memoryview(out_label))
    if out_label is None:
        out_label = _alloc_i8(n, ins)
    want_frac = return_fraction or (out_frac is not None)
    if want_frac and out_frac is None:
        out_frac = _alloc_one(n, ins)
    bad = _impl._batch_plane_classify(*ins, out_label, out_frac if want_frac else None)
    if bad:
        _on_invalid("plane_classify", bad)
    return (out_label, out_frac) if want_frac else out_label


def batch_triangle_volume(ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
                          bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
                          cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi,
                          out_lo=None, out_hi=None):
    """Elementwise signed tetrahedron volume fan term: dot(a, cross(b, c)) / 6.

    Fixed evaluation order: bc = cross3(b, c), det = ((ax*bcx) + (ay*bcy)) + (az*bcz),
    vol = det / [6.0, 6.0]."""
    ins = (ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
           bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
           cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi)
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in ins)
        out_lo, out_hi = _alloc(n, ins)
    bad = _impl._batch_triangle_volume(*ins, out_lo, out_hi)
    if bad:
        _on_invalid("triangle_volume", bad)
    return out_lo, out_hi


def batch_triangle_area(ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
                        bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
                        cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi,
                        out_lo=None, out_hi=None):
    """Elementwise triangle area: 0.5 * ||(b - a) x (c - a)||.

    Fixed evaluation order: u = b - a, v = c - a, n = cross3(u, v),
    n2 = (sqr(nx) + sqr(ny)) + sqr(nz), area = sqrt(n2) * [0.5, 0.5]."""
    ins = (ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
           bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
           cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi)
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in ins)
        out_lo, out_hi = _alloc(n, ins)
    bad = _impl._batch_triangle_area(*ins, out_lo, out_hi)
    if bad:
        _on_invalid("triangle_area", bad)
    return out_lo, out_hi



DISJOINT: int = -1
INDETERMINATE: int = 0
INTERSECTS: int = 1


def _check_iv_pt3(p, name: str):
    if len(p) != 3:
        raise ValueError(f"{name} must have length 3, got {len(p)}")
    out = []
    for v in p:
        if isinstance(v, Interval64):
            out.append(v)
        elif isinstance(v, tuple) and len(v) == 2:
            out.append(Interval64(v[0], v[1]))
        else:
            out.append(Interval64(v))
    return tuple(out)


def batch_norm2(vx_lo, vx_hi, vy_lo, vy_hi, vz_lo, vz_hi, out_lo=None, out_hi=None):
    """Elementwise 3D squared norm: (sqr(vx) + sqr(vy)) + sqr(vz) (lo >= 0.0)."""
    ins = (vx_lo, vx_hi, vy_lo, vy_hi, vz_lo, vz_hi)
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in ins)
        out_lo, out_hi = _alloc(n, ins)
    bad = _impl._batch_norm2(*ins, out_lo, out_hi)
    if bad:
        _on_invalid("norm2", bad)
    return out_lo, out_hi


def batch_hypot3(vx_lo, vx_hi, vy_lo, vy_hi, vz_lo, vz_hi, out_lo=None, out_hi=None):
    """Elementwise overflow/underflow-safe 3D Euclidean norm sqrt(vx^2 + vy^2 + vz^2) >= 0."""
    ins = (vx_lo, vx_hi, vy_lo, vy_hi, vz_lo, vz_hi)
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in ins)
        out_lo, out_hi = _alloc(n, ins)
    bad = _impl._batch_hypot3(*ins, out_lo, out_hi)
    if bad:
        _on_invalid("hypot3", bad)
    return out_lo, out_hi


def batch_det3x3(ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
                 bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
                 cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi,
                 out_lo=None, out_hi=None):
    """Elementwise 3x3 determinant / scalar triple product: a . (b x c)."""
    ins = (ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
           bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
           cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi)
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in ins)
        out_lo, out_hi = _alloc(n, ins)
    bad = _impl._batch_det3x3(*ins, out_lo, out_hi)
    if bad:
        _on_invalid("det3x3", bad)
    return out_lo, out_hi


batch_triple_product = batch_det3x3


def batch_sum(a_lo, a_hi) -> Interval64:
    """Outward-rounded 1D interval reduction over C-contiguous float64 buffers (empty -> [0, 0])."""
    res, bad = _impl._batch_sum(a_lo, a_hi)
    if bad:
        _on_invalid("sum", bad)
    return res


def point_segment_dist2(p, a, b) -> Interval64:
    """Sound non-negative Interval64 enclosure of min_{q in seg(a, b)} ||p - q||^2.

    Handles degenerate / zero-length segments without NaN or division by zero."""
    px, py, pz = _check_iv_pt3(p, "p")
    ax, ay, az = _check_iv_pt3(a, "a")
    bx, by, bz = _check_iv_pt3(b, "b")
    return _impl._point_segment_dist2(px, py, pz, ax, ay, az, bx, by, bz)


def batch_point_segment_dist2(px_lo, px_hi, py_lo, py_hi, pz_lo, pz_hi,
                              ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
                              bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
                              out_lo=None, out_hi=None):
    """Elementwise sound squared distance from point p to segment ab (lo >= 0.0)."""
    ins = (px_lo, px_hi, py_lo, py_hi, pz_lo, pz_hi,
           ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
           bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi)
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in ins)
        out_lo, out_hi = _alloc(n, ins)
    bad = _impl._batch_point_segment_dist2(*ins, out_lo, out_hi)
    if bad:
        _on_invalid("point_segment_dist2", bad)
    return out_lo, out_hi


def point_triangle_dist2(p, a, b, c) -> Interval64:
    """Sound non-negative Interval64 enclosure of min_{q in tri(a, b, c)} ||p - q||^2.

    Handles degenerate / collinear / zero-area triangles without NaN or division by zero."""
    px, py, pz = _check_iv_pt3(p, "p")
    ax, ay, az = _check_iv_pt3(a, "a")
    bx, by, bz = _check_iv_pt3(b, "b")
    cx, cy, cz = _check_iv_pt3(c, "c")
    return _impl._point_triangle_dist2(px, py, pz, ax, ay, az, bx, by, bz, cx, cy, cz)


def batch_point_triangle_dist2(px_lo, px_hi, py_lo, py_hi, pz_lo, pz_hi,
                               ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
                               bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
                               cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi,
                               out_lo=None, out_hi=None):
    """Elementwise sound squared distance from point p to triangle abc (lo >= 0.0)."""
    ins = (px_lo, px_hi, py_lo, py_hi, pz_lo, pz_hi,
           ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
           bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
           cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi)
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in ins)
        out_lo, out_hi = _alloc(n, ins)
    bad = _impl._batch_point_triangle_dist2(*ins, out_lo, out_hi)
    if bad:
        _on_invalid("point_triangle_dist2", bad)
    return out_lo, out_hi


def segment_triangle_intersect(p0, p1, a, b, c, *, return_t: bool = False):
    """3-state interval classification of segment p0..p1 vs triangle abc.

    Returns DISJOINT (-1), INDETERMINATE (0), or INTERSECTS (+1).
    Coplanar, grazing, or zero-determinant hits are conservatively classified as
    INDETERMINATE.  When return_t=True, returns (label, t) where t is None for
    DISJOINT and an enclosing Interval64 parameter in [0, 1] otherwise."""
    p0x, p0y, p0z = _check_iv_pt3(p0, "p0")
    p1x, p1y, p1z = _check_iv_pt3(p1, "p1")
    ax, ay, az = _check_iv_pt3(a, "a")
    bx, by, bz = _check_iv_pt3(b, "b")
    cx, cy, cz = _check_iv_pt3(c, "c")
    cls, t_iv = _impl._segment_triangle_intersect(
        p0x, p0y, p0z, p1x, p1y, p1z, ax, ay, az, bx, by, bz, cx, cy, cz
    )
    return (cls, t_iv) if return_t else cls


def ray_triangle_intersect(origin, direction, a, b, c, *, return_t: bool = False):
    """3-state interval classification of ray origin + t * direction (t >= 0) vs triangle abc.

    Returns DISJOINT (-1), INDETERMINATE (0), or INTERSECTS (+1).
    Coplanar, grazing, or zero-determinant hits are conservatively classified as
    INDETERMINATE.  When return_t=True, returns (label, t) where t is None for
    DISJOINT and an enclosing Interval64 parameter in [0, +inf) otherwise."""
    ox, oy, oz = _check_iv_pt3(origin, "origin")
    dx, dy, dz = _check_iv_pt3(direction, "direction")
    ax, ay, az = _check_iv_pt3(a, "a")
    bx, by, bz = _check_iv_pt3(b, "b")
    cx, cy, cz = _check_iv_pt3(c, "c")
    cls, t_iv = _impl._ray_triangle_intersect(
        ox, oy, oz, dx, dy, dz, ax, ay, az, bx, by, bz, cx, cy, cz
    )
    return (cls, t_iv) if return_t else cls


def _batch_tri_intersect(fn, ins, out_label, out_t_lo, out_t_hi, return_t):
    if (out_t_lo is None) != (out_t_hi is None):
        raise ValueError("give both out_t_lo and out_t_hi, or neither")
    n = max(_nelem(b) for b in ins) if out_label is None else len(memoryview(out_label))
    if out_label is None:
        out_label = _alloc_i8(n, ins)
    want_t = return_t or (out_t_lo is not None)
    if want_t and out_t_lo is None:
        out_t_lo, out_t_hi = _alloc(n, ins)
    fn(*ins, out_label, out_t_lo if want_t else None, out_t_hi if want_t else None)
    return (out_label, out_t_lo, out_t_hi) if want_t else out_label


def batch_segment_triangle_intersect(p0x_lo, p0x_hi, p0y_lo, p0y_hi, p0z_lo, p0z_hi,
                                     p1x_lo, p1x_hi, p1y_lo, p1y_hi, p1z_lo, p1z_hi,
                                     ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
                                     bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
                                     cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi,
                                     out_label=None, out_t_lo=None, out_t_hi=None,
                                     *, return_t: bool = False):
    """Elementwise 3-state interval segment-triangle intersection.

    Labels (int8): DISJOINT (-1), INDETERMINATE (0), INTERSECTS (+1).
    When return_t=True or out_t_lo/out_t_hi are provided, returns
    (labels, t_lo, t_hi) with NaN for DISJOINT entries."""
    ins = (p0x_lo, p0x_hi, p0y_lo, p0y_hi, p0z_lo, p0z_hi,
           p1x_lo, p1x_hi, p1y_lo, p1y_hi, p1z_lo, p1z_hi,
           ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
           bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
           cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi)
    return _batch_tri_intersect(_impl._batch_segment_triangle_intersect, ins,
                                out_label, out_t_lo, out_t_hi, return_t)


def batch_ray_triangle_intersect(ox_lo, ox_hi, oy_lo, oy_hi, oz_lo, oz_hi,
                                 dx_lo, dx_hi, dy_lo, dy_hi, dz_lo, dz_hi,
                                 ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
                                 bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
                                 cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi,
                                 out_label=None, out_t_lo=None, out_t_hi=None,
                                 *, return_t: bool = False):
    """Elementwise 3-state interval ray-triangle intersection (t >= 0).

    Labels (int8): DISJOINT (-1), INDETERMINATE (0), INTERSECTS (+1).
    When return_t=True or out_t_lo/out_t_hi are provided, returns
    (labels, t_lo, t_hi) with NaN for DISJOINT entries."""
    ins = (ox_lo, ox_hi, oy_lo, oy_hi, oz_lo, oz_hi,
           dx_lo, dx_hi, dy_lo, dy_hi, dz_lo, dz_hi,
           ax_lo, ax_hi, ay_lo, ay_hi, az_lo, az_hi,
           bx_lo, bx_hi, by_lo, by_hi, bz_lo, bz_hi,
           cx_lo, cx_hi, cy_lo, cy_hi, cz_lo, cz_hi)
    return _batch_tri_intersect(_impl._batch_ray_triangle_intersect, ins,
                                out_label, out_t_lo, out_t_hi, return_t)


# ------------------------------------------------------------------ centered (mean-value) form

def _cf_is_array(x):
    return isinstance(x, IntervalArray)


def _cf_pairs(seq, name):
    if _cf_is_array(seq):
        return seq.lo, seq.hi
    los, his = array.array("d"), array.array("d")
    for v in seq:
        iv = v if isinstance(v, Interval64) else Interval64(v)
        los.append(iv.lo)
        his.append(iv.hi)
    return los, his


def _cf_mid_float(v, k):
    if isinstance(v, Interval64):
        if not (v.lo == v.hi):
            raise TypeError(f"mid[{k}] must be a point (a number or a point Interval64), got {v!r}")
        return float(v.lo)
    if isinstance(v, float):
        return v
    b = _exact_bounds(v)
    if b is None:
        raise TypeError(f"mid[{k}] must be a number, got {type(v).__name__}")
    if not (b[0] == b[1]):
        raise ValueError(f"mid[{k}] = {v!r} is not exactly representable as a binary64 point; "
                         "pass a float (for example float(m)) instead")
    return float(b[0])


def centered_form(f_mid, grad, x, *, mid=None, direct=None) -> Interval64:
    """Centered (mean-value) form  f(m) + sum_k G_k * (X_k - m_k), optionally intersected with direct.

    f_mid: Interval64 (or number) enclosing f(m) at the center m.
    grad: sequence / IntervalArray of Interval64 enclosures G_k of df/dx_k over the box X.
    x: sequence / IntervalArray of the box components X_k (same length as grad).
    mid: optional sequence of center points m_k (float, int, Fraction, Decimal, decimal string
         or point Interval64), each exactly representable in binary64 and inside X_k.
         Default: m_k = X_k.mid().
    direct: optional Interval64 direct evaluation over X; the result is intersected with it.
    X_k - m_k is computed with outward rounding.  Empty grad/x returns f_mid (intersected
    with direct if given).  Raises ValueError if len(grad) != len(x), if mid has the wrong
    length, or if a center is not finite or not in X_k."""
    gl, gh = _cf_pairs(grad, "grad")
    xl, xh = _cf_pairs(x, "x")
    mb = None
    if mid is not None:
        if _cf_is_array(mid):
            mb = _as_f64_buf(mid.lo)
            if not all(a == b for a, b in zip(mid.lo, mid.hi)):
                raise TypeError("mid IntervalArray must contain point intervals")
        else:
            mb = array.array("d", (_cf_mid_float(v, k) for k, v in enumerate(mid)))
        if _nelem(mb) != _nelem(xl):
            raise ValueError(f"mid must have the same length as x ({_nelem(mb)} != {_nelem(xl)})")
    dv = None if direct is None else _as_iv(direct)
    res, bad, st, k = _impl._centered_form(_as_iv(f_mid), gl, gh, xl, xh, mb, dv)
    if st == 1:
        raise ValueError(f"centered_form: mid[{k}] is not finite")
    if st == 3:
        raise ValueError(f"centered_form: mid[{k}] is not in x[{k}]")
    if bad:
        _on_invalid("centered_form", bad)
    return res


def batch_centered_form(f_mid, g_lo, g_hi=None, x_lo=None, x_hi=None, mid=None, direct=None) -> Interval64:
    """Fused buffer-protocol centered form f_mid + sum_k [g_lo_k, g_hi_k] * ([x_lo_k, x_hi_k] - m_k).

    g_*, x_* (and mid, if given) are C-contiguous float64 buffers of equal length N, or
    IntervalArray objects (g / x: their .lo/.hi; mid: a point IntervalArray or a float64 buffer).
    Shorthand with two IntervalArray arguments: batch_centered_form(f_mid, grad, x, mid=..., direct=...).
    mid=None uses m_k = mid(X_k).  Same semantics as centered_form.  One C loop, no per-element
    Python objects; the GIL is released for N >= 256."""
    if x_lo is None and _cf_is_array(g_lo) and _cf_is_array(g_hi):
        g_lo, g_hi, x_lo, x_hi = g_lo.lo, g_lo.hi, g_hi.lo, g_hi.hi   # batch_centered_form(f_mid, grad, x)
    if _cf_is_array(g_lo):
        g_lo, g_hi = g_lo.lo, g_lo.hi
    if _cf_is_array(x_lo):
        x_lo, x_hi = x_lo.lo, x_lo.hi
    if g_hi is None or x_lo is None or x_hi is None:
        raise TypeError("batch_centered_form(f_mid, g_lo, g_hi, x_lo, x_hi) or batch_centered_form(f_mid, grad, x)")
    if mid is not None and _cf_is_array(mid):
        if not all(a == b for a, b in zip(mid.lo, mid.hi)):
            raise TypeError("mid IntervalArray must contain point intervals")
        mid = _as_f64_buf(mid.lo)
    dv = None if direct is None else _as_iv(direct)
    res, bad, st, k = _impl._centered_form(_as_iv(f_mid), g_lo, g_hi, x_lo, x_hi, mid, dv)
    if st == 1:
        raise ValueError(f"batch_centered_form: mid[{k}] is not finite")
    if st == 3:
        raise ValueError(f"batch_centered_form: mid[{k}] is not in x[{k}]")
    if bad:
        _on_invalid("centered_form", bad)
    return res


mean_value_form = centered_form
batch_mean_value_form = batch_centered_form


# ------------------------------------------------------------------ Phase 3: triangle-triangle, segment-segment, small solves

def _check_iv_pt2(p, name: str):
    if len(p) != 2:
        raise ValueError(f"{name} must have length 2, got {len(p)}")
    out = []
    for v in p:
        if isinstance(v, Interval64):
            out.append(v)
        elif isinstance(v, tuple) and len(v) == 2:
            out.append(Interval64(v[0], v[1]))
        else:
            out.append(Interval64(v))
    return tuple(out)


def _flat_pts(pts, dim, names):
    out = []
    for p, nm in zip(pts, names):
        out.extend(_check_iv_pt3(p, nm) if dim == 3 else _check_iv_pt2(p, nm))
    return out


def triangle_triangle_intersect(a0, a1, a2, b0, b1, b2) -> int:
    """3-state classification of two 3D triangles: DISJOINT (-1), INDETERMINATE (0), INTERSECTS (+1).

    Points are length-3 sequences of Interval64 / numbers / (lo, hi) pairs.
    DISJOINT: AABB separation, separating planes, all six edge-triangle tests DISJOINT, or
    (provably non-coplanar) separated Moller intervals along the plane-intersection line.
    INTERSECTS: some edge-triangle test is INTERSECTS, or the Moller intervals strictly overlap.
    Coplanar, touching, grazing and degenerate cases are INDETERMINATE."""
    v = _flat_pts((a0, a1, a2, b0, b1, b2), 3, ("a0", "a1", "a2", "b0", "b1", "b2"))
    return int(_impl._triangle_triangle_intersect(*v))


def batch_triangle_triangle_intersect(*bufs, out_label=None):
    """Elementwise triangle_triangle_intersect over 36 (lo, hi) buffers (a0x_lo, a0x_hi, ... b2z_hi).

    Returns int8 labels DISJOINT (-1), INDETERMINATE (0), INTERSECTS (+1)."""
    if len(bufs) != 36:
        raise TypeError(f"batch_triangle_triangle_intersect expects 36 input buffers, got {len(bufs)}")
    n = max(_nelem(b) for b in bufs) if out_label is None else len(memoryview(out_label))
    if out_label is None:
        out_label = _alloc_i8(n, bufs)
    _impl._batch_triangle_triangle_intersect(*bufs, out_label)
    return out_label


def segment_segment_intersect_2d(a0, a1, b0, b1, *, return_params: bool = False):
    """3-state classification of two 2D segments a0-a1 and b0-b1.

    Returns DISJOINT (-1), INDETERMINATE (0) or INTERSECTS (+1); with return_params=True returns
    (status, t, u) where t, u are None for DISJOINT and Interval64 enclosures (clamped to [0, 1])
    of the parameters a0 + t (a1 - a0) = b0 + u (b1 - b0) otherwise.  Endpoint touching, collinear
    overlap and degenerate segments are INDETERMINATE."""
    v = _flat_pts((a0, a1, b0, b1), 2, ("a0", "a1", "b0", "b1"))
    c, t, u = _impl._segment_segment_intersect_2d(*v)
    return (int(c), t, u) if return_params else int(c)


def batch_segment_segment_intersect_2d(*bufs, out_label=None, return_params: bool = False):
    """Elementwise segment_segment_intersect_2d over 16 (lo, hi) buffers (a0x_lo, a0x_hi, a0y_lo, a0y_hi, ... b1y_hi),
    followed by optional out_t_lo, out_t_hi, out_u_lo, out_u_hi.

    Returns int8 labels, or (labels, t_lo, t_hi, u_lo, u_hi) when return_params=True or parameter
    outputs are supplied (NaN for DISJOINT entries)."""
    if len(bufs) not in (16, 20):
        raise TypeError(f"batch_segment_segment_intersect_2d expects 16 input buffers (+ 4 optional outputs), got {len(bufs)}")
    ins, extra = bufs[:16], list(bufs[16:]) + [None] * (4 - len(bufs[16:]))
    if any(e is None for e in extra) and any(e is not None for e in extra):
        raise ValueError("give all four parameter outputs or none")
    n = max(_nelem(b) for b in ins) if out_label is None else len(memoryview(out_label))
    if out_label is None:
        out_label = _alloc_i8(n, ins)
    want = return_params or extra[0] is not None
    if want and extra[0] is None:
        o1 = _alloc(n, ins)
        o2 = _alloc(n, ins)
        extra = [o1[0], o1[1], o2[0], o2[1]]
    _impl._batch_segment_segment_intersect_2d(*ins, out_label, *(extra if want else [None] * 4))
    return (out_label, *extra) if want else out_label


def segment_segment_dist2(a0, a1, b0, b1) -> Interval64:
    """Sound non-negative Interval64 enclosure of min distance squared between 3D segments a0-a1 and b0-b1."""
    v = _flat_pts((a0, a1, b0, b1), 3, ("a0", "a1", "b0", "b1"))
    return _impl._segment_segment_dist2(*v)


def batch_segment_segment_dist2(*bufs, out_lo=None, out_hi=None):
    """Elementwise segment_segment_dist2 over 24 (lo, hi) buffers (a0x_lo, a0x_hi, ... b1z_hi)."""
    if len(bufs) != 24:
        raise TypeError(f"batch_segment_segment_dist2 expects 24 input buffers, got {len(bufs)}")
    if (out_lo is None) != (out_hi is None):
        raise ValueError("give both out_lo and out_hi, or neither")
    if out_lo is None:
        n = max(_nelem(b) for b in bufs)
        out_lo, out_hi = _alloc(n, bufs)
    bad = _impl._batch_segment_segment_dist2(*bufs, out_lo, out_hi)
    if bad:
        _on_invalid("segment_segment_dist2", bad)
    return out_lo, out_hi


def _to_iv_entry(v):
    if isinstance(v, Interval64):
        return v
    if isinstance(v, tuple) and len(v) == 2:
        return Interval64(v[0], v[1])
    return Interval64(v)


def _mat_flat(A, n, name):
    rows = list(A)
    if len(rows) != n:
        raise ValueError(f"{name} must be a {n}x{n} nested sequence, got {len(rows)} rows")
    out = []
    for r in rows:
        r = list(r)
        if len(r) != n:
            raise ValueError(f"{name} rows must have length {n}")
        out.extend(_to_iv_entry(v) for v in r)
    return out


def _vec_flat(b, n, name):
    b = list(b)
    if len(b) != n:
        raise ValueError(f"{name} must have length {n}, got {len(b)}")
    return [_to_iv_entry(v) for v in b]


def solve2x2(A, b):
    """Enclosure of the solution x of A x = b for a 2x2 interval matrix A (nested ((a00, a01), (a10, a11)))
    and right-hand side b (b0, b1).  Returns (x0, x1) of Interval64, or None if 0 is in det(A) or an
    input is invalid / non-finite.  Cramer's rule intersected with a residual-centered refinement."""
    Af, bf = _mat_flat(A, 2, "A"), _vec_flat(b, 2, "b")
    return _impl._solve2x2(*(Af + bf))


def solve3x3(A, b):
    """Enclosure of the solution x of A x = b for a 3x3 interval matrix A (nested rows) and b (b0, b1, b2).
    Returns (x0, x1, x2) of Interval64, or None if 0 is in det(A) or an input is invalid / non-finite."""
    Af, bf = _mat_flat(A, 3, "A"), _vec_flat(b, 3, "b")
    return _impl._solve3x3(*(Af + bf))


def _batch_solve(fn, bufs, dim, name, outs):
    nin = 2 * (dim * dim + dim)
    if len(bufs) != nin:
        raise TypeError(f"{name} expects {nin} input buffers, got {len(bufs)}")
    if any(o is None for o in outs) and not all(o is None for o in outs):
        raise ValueError("give all output buffers, or none")
    if outs[0] is None:
        n = max(_nelem(b) for b in bufs)
        outs = []
        for _ in range(dim):
            outs.extend(_alloc(n, bufs))
    bad = fn(*bufs, *outs)
    if bad:
        _on_invalid(name, bad)
    return tuple(outs)


def batch_solve2x2(*bufs, out=None):
    """Elementwise solve2x2.  Inputs: 12 (lo, hi) buffers a00_lo, a00_hi, a01_lo, a01_hi, a10_lo, a10_hi,
    a11_lo, a11_hi, b0_lo, b0_hi, b1_lo, b1_hi (row-major A, then b).
    Returns (x0_lo, x0_hi, x1_lo, x1_hi).  Singular / invalid systems give invalid [nan, nan] outputs
    and count toward errstate(invalid=...).  out=(...) may supply the 4 writable outputs."""
    outs = (None,) * 4 if out is None else tuple(out)
    if len(outs) != 4:
        raise ValueError("out must be a 4-tuple of writable buffers")
    return _batch_solve(_impl._batch_solve2x2, bufs, 2, "solve2x2", outs)


def batch_solve3x3(*bufs, out=None):
    """Elementwise solve3x3.  Inputs: 24 (lo, hi) buffers, row-major A (9 entries) then b (3 entries).
    Returns (x0_lo, x0_hi, x1_lo, x1_hi, x2_lo, x2_hi).  Singular / invalid systems give invalid outputs
    and count toward errstate(invalid=...).  out=(...) may supply the 6 writable outputs."""
    outs = (None,) * 6 if out is None else tuple(out)
    if len(outs) != 6:
        raise ValueError("out must be a 6-tuple of writable buffers")
    return _batch_solve(_impl._batch_solve3x3, bufs, 3, "solve3x3", outs)


class _BatchNamespace:
    """Namespace realfp.interval.batch exposing all batch interval & geometry kernels."""
    add = staticmethod(batch_add)
    sub = staticmethod(batch_sub)
    mul = staticmethod(batch_mul)
    div = staticmethod(batch_div)
    div_whole = staticmethod(batch_div_whole)
    sqrt = staticmethod(batch_sqrt)
    sqr = staticmethod(batch_sqr)
    neg = staticmethod(batch_neg)
    abs = staticmethod(batch_abs)
    hull = staticmethod(batch_hull)
    intersect = staticmethod(batch_intersect)
    dot3 = staticmethod(batch_dot3)
    cross3 = staticmethod(batch_cross3)
    plane = staticmethod(batch_plane)
    plane_classify = staticmethod(batch_plane_classify)
    triangle_volume = staticmethod(batch_triangle_volume)
    triangle_area = staticmethod(batch_triangle_area)
    sin = staticmethod(batch_sin)
    cos = staticmethod(batch_cos)
    acos = staticmethod(batch_acos)
    atan2 = staticmethod(batch_atan2)
    hypot = staticmethod(batch_hypot)
    norm2 = staticmethod(batch_norm2)
    hypot3 = staticmethod(batch_hypot3)
    det3x3 = staticmethod(batch_det3x3)
    triple_product = staticmethod(batch_triple_product)
    sum = staticmethod(batch_sum)
    centered_form = staticmethod(batch_centered_form)
    mean_value_form = staticmethod(batch_centered_form)
    triangle_triangle_intersect = staticmethod(batch_triangle_triangle_intersect)
    segment_segment_intersect_2d = staticmethod(batch_segment_segment_intersect_2d)
    segment_segment_dist2 = staticmethod(batch_segment_segment_dist2)
    solve2x2 = staticmethod(batch_solve2x2)
    solve3x3 = staticmethod(batch_solve3x3)
    point_segment_dist2 = staticmethod(batch_point_segment_dist2)
    point_triangle_dist2 = staticmethod(batch_point_triangle_dist2)
    segment_triangle_intersect = staticmethod(batch_segment_triangle_intersect)
    ray_triangle_intersect = staticmethod(batch_ray_triangle_intersect)


batch = _BatchNamespace()


# ------------------------------------------------------------------ IntervalArray (Sec 5)

def _as_f64_buf(x):
    if isinstance(x, array.array) and x.typecode == "d":
        return x
    if type(x).__module__ == "numpy" and hasattr(x, "dtype"):
        np = sys.modules.get("numpy")
        if np is not None:
            return np.ascontiguousarray(x, dtype=np.float64)
    try:
        m = memoryview(x)
        if m.c_contiguous and m.itemsize == 8 and m.format.lstrip("@=<>!") == "d":
            return x
    except TypeError:
        pass
    return array.array("d", (float(v) for v in x))


def _scalar_bufs(other):
    if isinstance(other, IntervalArray):
        return other.lo, other.hi
    iv = other if isinstance(other, Interval64) else Interval64(other)
    return array.array("d", [iv.lo]), array.array("d", [iv.hi])


class IntervalArray:
    """Structure-of-arrays container holding (lo, hi) C-contiguous float64 buffers
    with operator overloads built on top of batch_*.

    Works with numpy float64 arrays when numpy is installed and with array.array('d')
    otherwise; numpy is never required.
    """
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = _as_f64_buf(lo)
        if hi is None:
            if isinstance(self.lo, array.array):
                self.hi = array.array("d", self.lo)
            elif hasattr(self.lo, "copy"):
                self.hi = self.lo.copy()
            else:
                self.hi = array.array("d", memoryview(self.lo).cast("B").cast("d"))
        else:
            self.hi = _as_f64_buf(hi)
        if _nelem(self.lo) != _nelem(self.hi):
            raise ValueError(f"lo and hi must have the same length ({_nelem(self.lo)} != {_nelem(self.hi)})")

    @classmethod
    def from_intervals(cls, items):
        los = array.array("d")
        his = array.array("d")
        for it in items:
            iv = it if isinstance(it, Interval64) else Interval64(it)
            los.append(iv.lo)
            his.append(iv.hi)
        return cls(los, his)

    @classmethod
    def zeros(cls, n: int):
        return cls(array.array("d", bytes(8 * n)), array.array("d", bytes(8 * n)))

    def __len__(self) -> int:
        return len(self.lo)

    @property
    def shape(self):
        return getattr(self.lo, "shape", (len(self.lo),))

    def __getitem__(self, idx):
        if isinstance(idx, int):
            return Interval64(float(self.lo[idx]), float(self.hi[idx]))
        return IntervalArray(self.lo[idx], self.hi[idx])

    def __iter__(self):
        lo_m = memoryview(self.lo).cast("B").cast("d")
        hi_m = memoryview(self.hi).cast("B").cast("d")
        for a, b in zip(lo_m, hi_m):
            yield Interval64(a, b)

    def __repr__(self) -> str:
        return f"IntervalArray(len={len(self)}, lo={self.lo!r}, hi={self.hi!r})"

    def _binop(self, fn, other, reverse=False):
        try:
            olo, ohi = _scalar_bufs(other)
        except TypeError:
            return NotImplemented
        if reverse:
            lo, hi = fn(olo, ohi, self.lo, self.hi)
        else:
            lo, hi = fn(self.lo, self.hi, olo, ohi)
        return IntervalArray(lo, hi)

    def __add__(self, other): return self._binop(batch_add, other)
    def __radd__(self, other): return self._binop(batch_add, other, reverse=True)
    def __sub__(self, other): return self._binop(batch_sub, other)
    def __rsub__(self, other): return self._binop(batch_sub, other, reverse=True)
    def __mul__(self, other): return self._binop(batch_mul, other)
    def __rmul__(self, other): return self._binop(batch_mul, other, reverse=True)
    def __truediv__(self, other): return self._binop(batch_div, other)
    def __rtruediv__(self, other): return self._binop(batch_div, other, reverse=True)
    def __neg__(self): return IntervalArray(*batch_neg(self.lo, self.hi))
    def __pos__(self): return IntervalArray(self.lo, self.hi)
    def __abs__(self): return IntervalArray(*batch_abs(self.lo, self.hi))

    def sqrt(self): return IntervalArray(*batch_sqrt(self.lo, self.hi))
    def sqr(self): return IntervalArray(*batch_sqr(self.lo, self.hi))
    def sin(self): return IntervalArray(*batch_sin(self.lo, self.hi))
    def cos(self): return IntervalArray(*batch_cos(self.lo, self.hi))
    def acos(self): return IntervalArray(*batch_acos(self.lo, self.hi))
    def atan2(self, other): return self._binop(batch_atan2, other)
    def hypot(self, other): return self._binop(batch_hypot, other)
    def sum(self) -> Interval64: return batch_sum(self.lo, self.hi)
    def div_whole(self, other): return self._binop(batch_div_whole, other)
    def hull(self, other): return self._binop(batch_hull, other)
    def intersect(self, other): return self._binop(batch_intersect, other)

    def same_bits(self, other: "IntervalArray") -> bool:
        if not isinstance(other, IntervalArray) or len(self) != len(other):
            return False
        return all(a.same_bits(b) for a, b in zip(self, other))

    def __eq__(self, other):
        if not isinstance(other, IntervalArray):
            return NotImplemented
        if len(self) != len(other):
            return False
        return all(a == b for a, b in zip(self, other))


def __getattr__(name: str):
    if name == "certify":
        from . import certify
        return certify
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
