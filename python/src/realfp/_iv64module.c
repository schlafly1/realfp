/* realfp._iv64: CPython extension for realfp.Interval64 (binary64 intervals with
   outward directed rounding) and buffer-protocol batch kernels.

   Semantics follow Lean's Interval64 (Interval64/Interval.lean, Interval64/Ops.lean)
   bit for bit, including division (tight IEEE 1788 style when the divisor contains
   0, e.g. [1,2]/[0,4] = [0.25, +inf]; a [0,0] divisor is invalid).  The former Lean
   rule ("whole if 0 is in the divisor") is available as div_whole.
     * any invalid result is the canonical [qNaN, qNaN].
   The directed scalar kernels are the portable RN + exact-error kernels
   (c/iv64_rnerr.h, vendored as _csrc/iv64_rnerr.h), or AVX-512 embedded rounding
   when this file is compiled with AVX-512F enabled (-mavx512f).  Both are
   bit-identical to IEEE 754 directed rounding (fesetround), as is Lean's backend.

   Portable C11: no __int128, no GCC-only builtins required.  Must be compiled
   without -ffast-math and without FP contraction:
     GCC/Clang: -ffp-contract=off -frounding-math -fno-math-errno
     MSVC:      /fp:precise (no /fp:fast, no /fp:contract)
   Copyright Roger Schlafly.  Apache-2.0. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>

#if defined(_MSC_VER) && !defined(__clang__)
#pragma fenv_access(on)
#pragma fp_contract(off)
#elif defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif

#if defined(__FAST_MATH__)
#error "realfp._iv64 must not be compiled with -ffast-math"
#endif

#include <float.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
#include <fenv.h>

#if defined(FLT_EVAL_METHOD) && FLT_EVAL_METHOD != 0 && FLT_EVAL_METHOD != -1
#error "realfp._iv64 needs FLT_EVAL_METHOD == 0 (SSE2 / AArch64 double arithmetic, not x87)"
#endif

#include "_csrc/iv64_rnerr.h"
#include "_csrc/iv64_predicates.h"

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX512F__) && !defined(REALFP_FORCE_RNERR)
#include <immintrin.h>
#define RF_AVX512 1
#define RF_RD (_MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC)
#define RF_RU (_MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC)
#define RF_BIN(op, a, b, r) _mm_cvtsd_f64(op(_mm_set_sd(a), _mm_set_sd(b), (r)))
static inline double d_add(double a, double b, int up) {
  return up ? RF_BIN(_mm_add_round_sd, a, b, RF_RU) : RF_BIN(_mm_add_round_sd, a, b, RF_RD); }
static inline double d_sub(double a, double b, int up) {
  return up ? RF_BIN(_mm_sub_round_sd, a, b, RF_RU) : RF_BIN(_mm_sub_round_sd, a, b, RF_RD); }
static inline double d_mul(double a, double b, int up) {
  return up ? RF_BIN(_mm_mul_round_sd, a, b, RF_RU) : RF_BIN(_mm_mul_round_sd, a, b, RF_RD); }
static inline double d_div(double a, double b, int up) {
  return up ? RF_BIN(_mm_div_round_sd, a, b, RF_RU) : RF_BIN(_mm_div_round_sd, a, b, RF_RD); }
static inline double d_sqrt(double a, int up) {
  __m128d x = _mm_set_sd(a);
  return up ? _mm_cvtsd_f64(_mm_sqrt_round_sd(x, x, RF_RU))
            : _mm_cvtsd_f64(_mm_sqrt_round_sd(x, x, RF_RD)); }
#define RF_BACKEND "avx512"
#else
#define RF_AVX512 0
static inline double d_add(double a, double b, int up) { return iv64r_add(a, b, up); }
static inline double d_sub(double a, double b, int up) { return iv64r_sub(a, b, up); }
static inline double d_mul(double a, double b, int up) { return iv64r_mul(a, b, up); }
static inline double d_div(double a, double b, int up) { return iv64r_div(a, b, up); }
static inline double d_sqrt(double a, int up) { return iv64r_sqrt(a, up); }
#define RF_BACKEND "rn+err"
#endif

/* ---------------------------------------------------------------------------------
   Interval kernels (plain C; mirror Lean's definitions line by line)
   --------------------------------------------------------------------------------- */

typedef struct { double lo, hi; } iv;

static inline double qnan(void) { return iv64r_from(0x7ff8000000000000ull); }
static inline iv iv_invalid(void) { iv r; r.lo = qnan(); r.hi = qnan(); return r; }
static inline iv iv_whole(void) { iv r; r.lo = -HUGE_VAL; r.hi = HUGE_VAL; return r; }
static inline iv iv_mk(double lo, double hi) { iv r; r.lo = lo; r.hi = hi; return r; }
static inline int is_nan(double x) { return x != x; }
static inline int iv_bad(iv a) { return is_nan(a.lo) || is_nan(a.hi); }
static inline iv canon(iv r) { return iv_bad(r) ? iv_invalid() : r; }
/* Lean fmin / fmax: fmin x y = if x < y then x else y. */
static inline double lfmin(double x, double y) { return x < y ? x : y; }
static inline double lfmax(double x, double y) { return x > y ? x : y; }
static inline double lfminN(double x, double y) { return is_nan(x) ? y : is_nan(y) ? x : lfmin(x, y); }
static inline double lfmaxN(double x, double y) { return is_nan(x) ? y : is_nan(y) ? x : lfmax(x, y); }
static inline int contains_zero(iv a) { return !iv_bad(a) && a.lo <= 0.0 && 0.0 <= a.hi; }

static iv k_add(iv a, iv b) {
  if (iv_bad(a) || iv_bad(b)) return iv_invalid();
  return canon(iv_mk(d_add(a.lo, b.lo, 0), d_add(a.hi, b.hi, 1)));
}
static iv k_sub(iv a, iv b) {
  if (iv_bad(a) || iv_bad(b)) return iv_invalid();
  return canon(iv_mk(d_sub(a.lo, b.hi, 0), d_sub(a.hi, b.lo, 1)));
}
static inline void acc_corner(double x, double y, double *lo, double *hi, int *got) {
  if ((x == 0.0 && isinf(y)) || (y == 0.0 && isinf(x))) return;
  double d = d_mul(x, y, 0), u = d_mul(x, y, 1);
  if (is_nan(d) || is_nan(u)) return;
  if (!*got) { *lo = d; *hi = u; *got = 1; }
  else { if (d < *lo) *lo = d; if (u > *hi) *hi = u; }
}
static iv k_mul(iv a, iv b) {
  if (iv_bad(a) || iv_bad(b)) return iv_invalid();
  double lo = 0.0, hi = 0.0; int got = 0;
  acc_corner(a.lo, b.lo, &lo, &hi, &got);
  acc_corner(a.lo, b.hi, &lo, &hi, &got);
  acc_corner(a.hi, b.lo, &lo, &hi, &got);
  acc_corner(a.hi, b.hi, &lo, &hi, &got);
  return got ? iv_mk(lo, hi) : iv_whole();
}
/* Lean div when 0 is not in b (eight directed quotients, NaN-corner slow path). */
static iv div_core(iv a, iv b) {
  double d0 = d_div(a.lo, b.lo, 0), d1 = d_div(a.lo, b.hi, 0);
  double d2 = d_div(a.hi, b.lo, 0), d3 = d_div(a.hi, b.hi, 0);
  double u0 = d_div(a.lo, b.lo, 1), u1 = d_div(a.lo, b.hi, 1);
  double u2 = d_div(a.hi, b.lo, 1), u3 = d_div(a.hi, b.hi, 1);
  double lo = lfmin(d0, lfmin(d1, lfmin(d2, d3)));
  double hi = lfmax(u0, lfmax(u1, lfmax(u2, u3)));
  if (is_nan(lo) || is_nan(hi)) {
    lo = lfminN(d0, lfminN(d1, lfminN(d2, d3)));
    hi = lfmaxN(u0, lfmaxN(u1, lfmaxN(u2, u3)));
    if (is_nan(lo) || is_nan(hi)) return iv_whole();
  }
  return iv_mk(lo, hi);
}
/* Former Lean Interval64.div: whole whenever 0 is in the divisor. */
static iv k_div_whole(iv a, iv b) {
  if (iv_bad(a) || iv_bad(b)) return iv_invalid();
  if (contains_zero(b)) return iv_whole();
  return div_core(a, b);
}
/* Tight division (IEEE 1788 style when the divisor touches 0 at one endpoint):
     b = [0, 0]                 -> invalid (no real quotient)
     blo < 0 < bhi              -> whole
     a = [0, 0], b touches 0    -> [+0, +0]
     a >= 0, b = [0, bhi]       -> [alo / bhi (down), +inf]
     a >= 0, b = [blo, 0]       -> [-inf, alo / blo (up)]
     a <= 0, b = [0, bhi]       -> [-inf, ahi / bhi (up)]
     a <= 0, b = [blo, 0]       -> [ahi / blo (down), +inf]
     alo < 0 < ahi, b touches 0 -> whole
   Each is an enclosure of {x / y : x in a, y in b, y != 0}.  (A NaN endpoint from
   an inf/inf corner gives whole.)  0 not in b: identical to Lean's div. */
static iv k_div(iv a, iv b) {
  if (iv_bad(a) || iv_bad(b)) return iv_invalid();
  if (!contains_zero(b)) return div_core(a, b);
  if (b.lo == 0.0 && b.hi == 0.0) return iv_invalid();
  if (b.lo < 0.0 && b.hi > 0.0) return iv_whole();
  int bpos = (b.lo == 0.0);          /* b = [0, bhi], bhi > 0; else b = [blo, 0], blo < 0 */
  double lo, hi;
  if (a.lo == 0.0 && a.hi == 0.0) return iv_mk(0.0, 0.0);
  if (a.lo >= 0.0) {
    if (bpos) { lo = d_div(a.lo, b.hi, 0); hi = HUGE_VAL; }
    else      { lo = -HUGE_VAL; hi = d_div(a.lo, b.lo, 1); }
  } else if (a.hi <= 0.0) {
    if (bpos) { lo = -HUGE_VAL; hi = d_div(a.hi, b.hi, 1); }
    else      { lo = d_div(a.hi, b.lo, 0); hi = HUGE_VAL; }
  } else {
    return iv_whole();
  }
  if (is_nan(lo) || is_nan(hi)) return iv_whole();
  return iv_mk(lo, hi);
}
static iv k_sqrt(iv a) {
  if (iv_bad(a)) return iv_invalid();
  if (a.hi < 0.0) return iv_invalid();
  double l = (a.lo < 0.0) ? 0.0 : a.lo;
  return iv_mk(d_sqrt(l, 0), d_sqrt(a.hi, 1));
}
/* Lean square (dependency aware). */
static iv k_sqr(iv a) {
  if (iv_bad(a)) return iv_invalid();
  if (0.0 <= a.lo) return iv_mk(d_mul(a.lo, a.lo, 0), d_mul(a.hi, a.hi, 1));
  if (a.hi <= 0.0) return iv_mk(d_mul(a.hi, a.hi, 0), d_mul(a.lo, a.lo, 1));
  return iv_mk(0.0, lfmax(d_mul(a.lo, a.lo, 1), d_mul(a.hi, a.hi, 1)));
}
static iv k_neg(iv a) { if (iv_bad(a)) return iv_invalid(); return iv_mk(-a.hi, -a.lo); }
static iv k_abs(iv a) {
  if (iv_bad(a)) return iv_invalid();
  if (0.0 <= a.lo) return a;
  if (a.hi <= 0.0) return iv_mk(-a.hi, -a.lo);
  return iv_mk(0.0, lfmax(-a.lo, a.hi));
}
static iv k_hull(iv a, iv b) {
  if (iv_bad(a)) return canon(b);
  if (iv_bad(b)) return a;
  return iv_mk(lfmin(a.lo, b.lo), lfmax(a.hi, b.hi));
}
static iv k_intersect(iv a, iv b) {
  if (iv_bad(a) || iv_bad(b)) return iv_invalid();
  double lo = lfmax(a.lo, b.lo), hi = lfmin(a.hi, b.hi);
  return (lo <= hi) ? iv_mk(lo, hi) : iv_invalid();
}
/* Lean ipow / pown (Interval64/Ops.lean). */
static iv k_ipow(iv b, unsigned long long e) {
  iv acc = iv_mk(1.0, 1.0);
  int fuel = 64;
  for (;;) {
    if (e == 0) return acc;
    if (fuel == 0) return iv_whole();
    fuel--;
    if (e % 2 == 1) acc = k_mul(acc, b);
    b = k_sqr(b);
    e /= 2;
  }
}
static double pow_lo(double f, unsigned long long n) { return isinf(f) ? f : k_ipow(iv_mk(f, f), n).lo; }
static double pow_hi(double f, unsigned long long n) { return isinf(f) ? f : k_ipow(iv_mk(f, f), n).hi; }
static iv k_pown(iv a, unsigned long long n) {
  if (iv_bad(a)) return iv_invalid();
  if (n == 0) return iv_mk(1.0, 1.0);
  if (n % 2 == 1) return canon(iv_mk(pow_lo(a.lo, n), pow_hi(a.hi, n)));
  iv b = k_abs(a);
  return canon(iv_mk(pow_lo(b.lo, n), pow_hi(b.hi, n)));
}
#define MAXF DBL_MAX
static double k_mid(iv a) {
  if (iv_bad(a)) return qnan();
  volatile double l = lfmax(a.lo, -MAXF), h = lfmin(a.hi, MAXF);
  double m = 0.5 * l + 0.5 * h;
  return lfmin(lfmax(m, a.lo), a.hi);
}
static double k_width(iv a) { return d_sub(a.hi, a.lo, 1); }
static double k_mag(iv a) { return lfmax(-a.lo, a.hi); }
static double k_mig(iv a) {
  if (iv_bad(a)) return qnan();
  if (0.0 <= a.lo) return a.lo;
  if (a.hi <= 0.0) return -a.hi;
  return 0.0;
}

/* ---------------------------------------------------------------------------------
   Python type
   --------------------------------------------------------------------------------- */

typedef struct { PyObject_HEAD double lo, hi; } IvObject;

static PyTypeObject *IvType = NULL;
static PyObject *g_bounds = NULL;      /* realfp.interval._exact_bounds(x) -> (down, up) or None */
static PyObject *g_invalid_hook = NULL; /* realfp.interval._on_invalid(opname, count) */

#define IV_CHECK(o) PyObject_TypeCheck((o), IvType)

static PyObject *iv_box_type(PyTypeObject *t, iv r) {
  IvObject *o = (IvObject *)t->tp_alloc(t, 0);
  if (!o) return NULL;
  r = canon(r);
  o->lo = r.lo; o->hi = r.hi;
  return (PyObject *)o;
}
static PyObject *iv_box(iv r) { return iv_box_type(IvType, r); }
static inline iv iv_of(PyObject *o) { return iv_mk(((IvObject *)o)->lo, ((IvObject *)o)->hi); }

/* Report newly created invalid results to the Python policy hook.  Returns -1 if the
   hook raised (the error is set), 0 otherwise. */
static int report_invalid(const char *op, Py_ssize_t count) {
  if (count <= 0 || g_invalid_hook == NULL || g_invalid_hook == Py_None) return 0;
  PyObject *r = PyObject_CallFunction(g_invalid_hook, "sn", op, count);
  if (!r) return -1;
  Py_DECREF(r);
  return 0;
}

/* Exact conversion of a non-float through the Python helper.  mode 1: arithmetic
   coercion (returns 0 = not convertible -> NotImplemented). mode 0: constructor (raise). */
static int bounds_of(PyObject *x, double *lo, double *hi, int coerce) {
  if (!g_bounds) { PyErr_SetString(PyExc_RuntimeError, "realfp._iv64 helpers not initialized"); return -1; }
  PyObject *r = PyObject_CallFunction(g_bounds, "Oi", x, coerce);
  if (!r) return -1;
  if (r == Py_None) { Py_DECREF(r); return 0; }
  if (!PyTuple_Check(r) || PyTuple_GET_SIZE(r) != 2) {
    Py_DECREF(r); PyErr_SetString(PyExc_TypeError, "_exact_bounds must return a 2-tuple"); return -1;
  }
  *lo = PyFloat_AsDouble(PyTuple_GET_ITEM(r, 0));
  *hi = PyFloat_AsDouble(PyTuple_GET_ITEM(r, 1));
  Py_DECREF(r);
  if (PyErr_Occurred()) return -1;
  return 1;
}

/* Convert an operand to an interval: Interval64, float (exact point), or an exact
   number (int, Fraction, Decimal, numbers.Rational) rounded outward.  1 ok, 0 not
   convertible, -1 error. */
static int as_iv(PyObject *x, iv *out) {
  if (IV_CHECK(x)) { *out = iv_of(x); return 1; }
  if (PyFloat_Check(x)) { double v = PyFloat_AS_DOUBLE(x); *out = canon(iv_mk(v, v)); return 1; }
  double lo, hi;
  int k = bounds_of(x, &lo, &hi, 1);
  if (k == 1) *out = canon(iv_mk(lo, hi));
  return k;
}

static PyObject *Iv_new(PyTypeObject *type, PyObject *args, PyObject *kwds) {
  if (kwds && PyDict_GET_SIZE(kwds)) {
    PyErr_SetString(PyExc_TypeError, "Interval64() takes no keyword arguments");
    return NULL;
  }
  Py_ssize_t n = PyTuple_GET_SIZE(args);
  if (n == 1) {
    PyObject *x = PyTuple_GET_ITEM(args, 0);
    if (IV_CHECK(x)) return iv_box_type(type, iv_of(x));
    if (PyFloat_Check(x)) { double v = PyFloat_AS_DOUBLE(x); return iv_box_type(type, iv_mk(v, v)); }
    double lo, hi;
    int k = bounds_of(x, &lo, &hi, 0);
    if (k < 0) return NULL;
    if (k == 0) { PyErr_Format(PyExc_TypeError, "cannot convert %.100s to Interval64", Py_TYPE(x)->tp_name); return NULL; }
    return iv_box_type(type, iv_mk(lo, hi));
  }
  if (n == 2) {
    double e[2];
    for (int i = 0; i < 2; i++) {
      PyObject *x = PyTuple_GET_ITEM(args, i);
      if (PyFloat_Check(x)) { e[i] = PyFloat_AS_DOUBLE(x); continue; }
      double lo, hi;
      int k = bounds_of(x, &lo, &hi, 0);
      if (k < 0) return NULL;
      if (k == 0) { PyErr_Format(PyExc_TypeError, "cannot convert %.100s to an endpoint", Py_TYPE(x)->tp_name); return NULL; }
      e[i] = (i == 0) ? lo : hi;
    }
    if (!is_nan(e[0]) && !is_nan(e[1]) && e[0] > e[1]) {
      PyErr_Format(PyExc_ValueError, "Interval64: lo > hi (%R > %R)", PyTuple_GET_ITEM(args, 0), PyTuple_GET_ITEM(args, 1));
      return NULL;
    }
    return iv_box_type(type, iv_mk(e[0], e[1]));
  }
  if (n == 0) return iv_box_type(type, iv_mk(0.0, 0.0));
  PyErr_SetString(PyExc_TypeError, "Interval64(x) or Interval64(lo, hi)");
  return NULL;
}

/* --- binary number protocol --- */
#define BINOP(name, kern, opname, can_invalid)                                        \
  static PyObject *Iv_##name(PyObject *x, PyObject *y) {                              \
    iv a, b; int k;                                                                   \
    if ((k = as_iv(x, &a)) <= 0 || (k = as_iv(y, &b)) <= 0) {                         \
      if (k < 0) return NULL;                                                         \
      Py_RETURN_NOTIMPLEMENTED;                                                       \
    }                                                                                 \
    iv r = kern(a, b);                                                                \
    if (can_invalid && iv_bad(r) && !iv_bad(a) && !iv_bad(b) &&                       \
        report_invalid(opname, 1) < 0) return NULL;                                   \
    return iv_box(r);                                                                 \
  }
BINOP(add, k_add, "add", 1)
BINOP(sub, k_sub, "sub", 1)
BINOP(mul, k_mul, "mul", 0)
BINOP(truediv, k_div, "div", 1)

static PyObject *Iv_neg(PyObject *x) { return iv_box(k_neg(iv_of(x))); }
static PyObject *Iv_pos(PyObject *x) { Py_INCREF(x); return x; }
static PyObject *Iv_absolute(PyObject *x) { return iv_box(k_abs(iv_of(x))); }

static PyObject *do_pown(PyObject *self, PyObject *nobj) {
  if (!PyLong_Check(nobj)) { PyErr_SetString(PyExc_TypeError, "Interval64 power: exponent must be an int >= 0"); return NULL; }
  int overflow = 0;
  long long n = PyLong_AsLongLongAndOverflow(nobj, &overflow);
  if (n == -1 && PyErr_Occurred()) return NULL;
  if (overflow < 0 || (!overflow && n < 0)) {
    PyErr_SetString(PyExc_ValueError, "Interval64 power: negative exponents are not supported (use 1 / x**n)");
    return NULL;
  }
  unsigned long long un = overflow ? ~0ull : (unsigned long long)n;
  return iv_box(k_pown(iv_of(self), un));
}
static PyObject *Iv_power(PyObject *x, PyObject *y, PyObject *z) {
  if (z != Py_None) { PyErr_SetString(PyExc_TypeError, "pow() with a modulus is not supported for Interval64"); return NULL; }
  if (!IV_CHECK(x)) Py_RETURN_NOTIMPLEMENTED;
  return do_pown(x, y);
}
static int Iv_bool(PyObject *x) { (void)x; return 1; }

/* --- comparison / hash --- */
static PyObject *Iv_richcompare(PyObject *x, PyObject *y, int op) {
  if (!IV_CHECK(x) || !IV_CHECK(y) || (op != Py_EQ && op != Py_NE)) Py_RETURN_NOTIMPLEMENTED;
  iv a = iv_of(x), b = iv_of(y);
  int eq;
  if (iv_bad(a) || iv_bad(b)) eq = iv_bad(a) && iv_bad(b);
  else eq = (a.lo == b.lo) && (a.hi == b.hi);   /* IEEE ==: -0 == +0 */
  if (op == Py_NE) eq = !eq;
  if (eq) Py_RETURN_TRUE;
  Py_RETURN_FALSE;
}
static Py_hash_t Iv_hash(PyObject *x) {
  iv a = iv_of(x);
  if (iv_bad(a)) return 0x1a2b3c4d;
  double lo = (a.lo == 0.0) ? 0.0 : a.lo, hi = (a.hi == 0.0) ? 0.0 : a.hi;
  PyObject *t = Py_BuildValue("(dd)", lo, hi);
  if (!t) return -1;
  Py_hash_t h = PyObject_Hash(t);
  Py_DECREF(t);
  return h;
}

static PyObject *Iv_repr(PyObject *x) {
  iv a = iv_of(x);
  if (iv_bad(a)) return PyUnicode_FromString("Interval64.invalid()");
  PyObject *l = PyFloat_FromDouble(a.lo), *h = PyFloat_FromDouble(a.hi);
  PyObject *r = (l && h) ? PyUnicode_FromFormat("Interval64(%R, %R)", l, h) : NULL;
  Py_XDECREF(l); Py_XDECREF(h);
  return r;
}
static PyObject *Iv_str(PyObject *x) {
  iv a = iv_of(x);
  PyObject *l = PyFloat_FromDouble(a.lo), *h = PyFloat_FromDouble(a.hi);
  PyObject *r = (l && h) ? PyUnicode_FromFormat("[%R, %R]", l, h) : NULL;
  Py_XDECREF(l); Py_XDECREF(h);
  return r;
}

/* --- getters --- */
static uint64_t ubits(double x) { return iv64r_bits(x); }
static PyObject *g_lo(PyObject *s, void *c) { (void)c; return PyFloat_FromDouble(((IvObject *)s)->lo); }
static PyObject *g_hi(PyObject *s, void *c) { (void)c; return PyFloat_FromDouble(((IvObject *)s)->hi); }
static PyObject *g_lo_bits(PyObject *s, void *c) { (void)c; return PyLong_FromUnsignedLongLong(ubits(((IvObject *)s)->lo)); }
static PyObject *g_hi_bits(PyObject *s, void *c) { (void)c; return PyLong_FromUnsignedLongLong(ubits(((IvObject *)s)->hi)); }
static PyObject *m_to_bits(PyObject *s, PyObject *u) {
  (void)u; iv a = iv_of(s);
  return Py_BuildValue("(KK)", (unsigned long long)ubits(a.lo), (unsigned long long)ubits(a.hi));
}
static PyObject *g_bits(PyObject *s, void *c) { (void)c; return m_to_bits(s, NULL); }
static PyObject *pybool(int v) { if (v) Py_RETURN_TRUE; Py_RETURN_FALSE; }
static PyObject *g_is_invalid(PyObject *s, void *c) { (void)c; return pybool(iv_bad(iv_of(s))); }
static PyObject *g_is_valid(PyObject *s, void *c) { (void)c; return pybool(!iv_bad(iv_of(s))); }
static PyObject *g_is_empty(PyObject *s, void *c) {
  (void)c; iv a = iv_of(s);
  return pybool(iv_bad(a) || a.lo > a.hi || a.lo == HUGE_VAL || a.hi == -HUGE_VAL);
}
static PyObject *g_is_finite(PyObject *s, void *c) {
  (void)c; iv a = iv_of(s); return pybool(!iv_bad(a) && isfinite(a.lo) && isfinite(a.hi));
}
static PyObject *g_is_whole(PyObject *s, void *c) {
  (void)c; iv a = iv_of(s); return pybool(a.lo == -HUGE_VAL && a.hi == HUGE_VAL);
}
static PyObject *g_contains_zero(PyObject *s, void *c) { (void)c; return pybool(contains_zero(iv_of(s))); }

static PyGetSetDef Iv_getset[] = {
  {"lo", g_lo, NULL, "Lower endpoint (float).", NULL},
  {"hi", g_hi, NULL, "Upper endpoint (float).", NULL},
  {"lo_bits", g_lo_bits, NULL, "IEEE bit pattern of lo (int).", NULL},
  {"hi_bits", g_hi_bits, NULL, "IEEE bit pattern of hi (int).", NULL},
  {"bits", g_bits, NULL, "(lo_bits, hi_bits).", NULL},
  {"is_invalid", g_is_invalid, NULL, "True if an endpoint is NaN (the invalid interval).", NULL},
  {"is_valid", g_is_valid, NULL, "not is_invalid.", NULL},
  {"is_empty", g_is_empty, NULL, "True if the interval contains no real number (invalid, lo > hi, [+inf,+inf], [-inf,-inf]).", NULL},
  {"is_finite", g_is_finite, NULL, "True if both endpoints are finite.", NULL},
  {"is_whole", g_is_whole, NULL, "True if the interval is [-inf, +inf].", NULL},
  {"contains_zero", g_contains_zero, NULL, "True if lo <= 0 <= hi (Lean containsZero).", NULL},
  {NULL, NULL, NULL, NULL, NULL}
};

/* --- methods --- */
static PyObject *need_iv(PyObject *o, iv *out) {
  int k = as_iv(o, out);
  if (k < 0) return NULL;
  if (k == 0) { PyErr_Format(PyExc_TypeError, "expected an Interval64 or a number, got %.100s", Py_TYPE(o)->tp_name); return NULL; }
  return Py_None;
}
static PyObject *m_same_bits(PyObject *s, PyObject *o) {
  if (!IV_CHECK(o)) { PyErr_SetString(PyExc_TypeError, "same_bits expects an Interval64"); return NULL; }
  iv a = iv_of(s), b = iv_of(o);
  /* Lean BEq: sameBitsOrNaN on each endpoint. */
  int lo = (is_nan(a.lo) && is_nan(b.lo)) || ubits(a.lo) == ubits(b.lo);
  int hi = (is_nan(a.hi) && is_nan(b.hi)) || ubits(a.hi) == ubits(b.hi);
  return pybool(lo && hi);
}
static PyObject *m_sqrt(PyObject *s, PyObject *u) {
  (void)u; iv a = iv_of(s); iv r = k_sqrt(a);
  if (iv_bad(r) && !iv_bad(a) && report_invalid("sqrt", 1) < 0) return NULL;
  return iv_box(r);
}
static PyObject *m_sqr(PyObject *s, PyObject *u) { (void)u; return iv_box(k_sqr(iv_of(s))); }
static PyObject *m_abs(PyObject *s, PyObject *u) { (void)u; return iv_box(k_abs(iv_of(s))); }
static PyObject *m_width(PyObject *s, PyObject *u) { (void)u; iv a = iv_of(s); return PyFloat_FromDouble(iv_bad(a) ? qnan() : k_width(a)); }
static PyObject *m_mid(PyObject *s, PyObject *u) { (void)u; return PyFloat_FromDouble(k_mid(iv_of(s))); }
static PyObject *m_mag(PyObject *s, PyObject *u) { (void)u; return PyFloat_FromDouble(k_mag(iv_of(s))); }  /* Lean mag: no NaN guard */
static PyObject *m_mig(PyObject *s, PyObject *u) { (void)u; return PyFloat_FromDouble(k_mig(iv_of(s))); }
static PyObject *m_rad(PyObject *s, PyObject *u) {
  (void)u; iv a = iv_of(s);
  if (iv_bad(a)) return PyFloat_FromDouble(qnan());
  if (!isfinite(a.lo) || !isfinite(a.hi)) return PyFloat_FromDouble(HUGE_VAL);
  double m = k_mid(a);
  double r1 = d_sub(m, a.lo, 1), r2 = d_sub(a.hi, m, 1);
  return PyFloat_FromDouble(r1 >= r2 ? r1 : r2);
}
static PyObject *m_sign(PyObject *s, PyObject *u) {
  (void)u; iv a = iv_of(s);
  if (iv_bad(a)) Py_RETURN_NONE;
  if (a.lo > 0.0) return PyLong_FromLong(1);
  if (a.hi < 0.0) return PyLong_FromLong(-1);
  if (a.lo == 0.0 && a.hi == 0.0) return PyLong_FromLong(0);
  Py_RETURN_NONE;
}
static PyObject *m_pown(PyObject *s, PyObject *n) { return do_pown(s, n); }
#define METH2(name, body)                                               \
  static PyObject *m_##name(PyObject *s, PyObject *o) {                 \
    iv a = iv_of(s), b;                                                 \
    if (!need_iv(o, &b)) return NULL;                                   \
    body                                                                \
  }
METH2(hull, return iv_box(k_hull(a, b));)
METH2(intersect, return iv_box(k_intersect(a, b));)
METH2(min, return iv_box((iv_bad(a) || iv_bad(b)) ? iv_invalid() : iv_mk(lfmin(a.lo, b.lo), lfmin(a.hi, b.hi)));)
METH2(max, return iv_box((iv_bad(a) || iv_bad(b)) ? iv_invalid() : iv_mk(lfmax(a.lo, b.lo), lfmax(a.hi, b.hi)));)
METH2(div_whole, return iv_box(k_div_whole(a, b));)
METH2(div, { iv r = k_div(a, b);
  if (iv_bad(r) && !iv_bad(a) && !iv_bad(b) && report_invalid("div", 1) < 0) return NULL;
  return iv_box(r); })
METH2(subset, return pybool(!iv_bad(a) && !iv_bad(b) && b.lo <= a.lo && a.hi <= b.hi);)
METH2(overlaps, return pybool(!iv_bad(a) && !iv_bad(b) && lfmax(a.lo, b.lo) <= lfmin(a.hi, b.hi));)

static PyObject *m_contains(PyObject *s, PyObject *x) {
  iv a = iv_of(s);
  if (iv_bad(a)) Py_RETURN_FALSE;
  if (IV_CHECK(x)) { iv b = iv_of(x); return pybool(!iv_bad(b) && a.lo <= b.lo && b.hi <= a.hi); }
  if (PyFloat_Check(x)) { double v = PyFloat_AS_DOUBLE(x); return pybool(a.lo <= v && v <= a.hi); }
  /* Exact numbers: Python compares float with int / Fraction / Decimal exactly. */
  PyObject *lo = PyFloat_FromDouble(a.lo), *hi = PyFloat_FromDouble(a.hi);
  if (!lo || !hi) { Py_XDECREF(lo); Py_XDECREF(hi); return NULL; }
  PyObject *val = x;
  Py_INCREF(val);
  if (PyUnicode_Check(x)) {           /* decimal / fraction string: exact value via the helper */
    PyObject *mod = PyImport_ImportModule("fractions");
    PyObject *F = mod ? PyObject_GetAttrString(mod, "Fraction") : NULL;
    Py_XDECREF(mod);
    Py_DECREF(val);
    val = F ? PyObject_CallFunctionObjArgs(F, x, NULL) : NULL;
    Py_XDECREF(F);
    if (!val) { Py_DECREF(lo); Py_DECREF(hi); return NULL; }
  }
  int c1 = PyObject_RichCompareBool(lo, val, Py_LE);
  int c2 = (c1 == 1) ? PyObject_RichCompareBool(val, hi, Py_LE) : 0;
  Py_DECREF(lo); Py_DECREF(hi); Py_DECREF(val);
  if (c1 < 0 || c2 < 0) return NULL;
  return pybool(c1 && c2);
}
static int Iv_sq_contains(PyObject *s, PyObject *x) {
  PyObject *r = m_contains(s, x);
  if (!r) return -1;
  int v = (r == Py_True);
  Py_DECREF(r);
  return v;
}

/* classmethods */
static PyObject *c_from_bits(PyObject *cls, PyObject *args) {
  unsigned long long l, h;
  PyObject *lo, *hi;
  if (!PyArg_ParseTuple(args, "OO:from_bits", &lo, &hi)) return NULL;
  l = PyLong_AsUnsignedLongLong(lo); if (PyErr_Occurred()) return NULL;
  h = PyLong_AsUnsignedLongLong(hi); if (PyErr_Occurred()) return NULL;
  IvObject *o = (IvObject *)((PyTypeObject *)cls)->tp_alloc((PyTypeObject *)cls, 0);
  if (!o) return NULL;
  o->lo = iv64r_from((uint64_t)l); o->hi = iv64r_from((uint64_t)h);   /* kept exactly (no canonicalization) */
  return (PyObject *)o;
}
static PyObject *c_whole(PyObject *cls, PyObject *u) { (void)u; return iv_box_type((PyTypeObject *)cls, iv_whole()); }
static PyObject *c_invalid(PyObject *cls, PyObject *u) { (void)u; return iv_box_type((PyTypeObject *)cls, iv_invalid()); }
static PyObject *c_zero(PyObject *cls, PyObject *u) { (void)u; return iv_box_type((PyTypeObject *)cls, iv_mk(0.0, 0.0)); }
static PyObject *c_point(PyObject *cls, PyObject *x) {
  double v = PyFloat_AsDouble(x);
  if (v == -1.0 && PyErr_Occurred()) return NULL;
  if (!PyFloat_Check(x)) {
    /* ints etc. must be exactly representable for a point */
    double lo, hi; int k = bounds_of(x, &lo, &hi, 0);
    if (k <= 0) return k < 0 ? NULL : (PyErr_SetString(PyExc_TypeError, "point() expects a float"), (PyObject *)NULL);
    if (ubits(lo) != ubits(hi)) { PyErr_Format(PyExc_ValueError, "%R is not exactly representable as binary64", x); return NULL; }
    v = lo;
  }
  return iv_box_type((PyTypeObject *)cls, iv_mk(v, v));
}
static PyObject *c_exact(PyObject *cls, PyObject *x) {
  double lo, hi;
  if (PyFloat_Check(x)) { lo = hi = PyFloat_AS_DOUBLE(x); }
  else {
    int k = bounds_of(x, &lo, &hi, 0);
    if (k < 0) return NULL;
    if (k == 0) { PyErr_Format(PyExc_TypeError, "cannot convert %.100s exactly", Py_TYPE(x)->tp_name); return NULL; }
  }
  return iv_box_type((PyTypeObject *)cls, iv_mk(lo, hi));
}
static PyObject *c_from_rat(PyObject *cls, PyObject *args) {
  PyObject *num, *den = NULL;
  if (!PyArg_ParseTuple(args, "O|O:from_rat", &num, &den)) return NULL;
  PyObject *mod = PyImport_ImportModule("fractions");
  if (!mod) return NULL;
  PyObject *F = PyObject_GetAttrString(mod, "Fraction");
  Py_DECREF(mod);
  if (!F) return NULL;
  PyObject *q = den ? PyObject_CallFunctionObjArgs(F, num, den, NULL) : PyObject_CallFunctionObjArgs(F, num, NULL);
  Py_DECREF(F);
  if (!q) return NULL;
  PyObject *r = c_exact(cls, q);
  Py_DECREF(q);
  return r;
}

static PyObject *m_reduce(PyObject *s, PyObject *u) {
  (void)u;
  PyObject *fb = PyObject_GetAttrString((PyObject *)Py_TYPE(s), "from_bits");
  if (!fb) return NULL;
  iv a = iv_of(s);
  PyObject *r = Py_BuildValue("(N(KK))", fb, (unsigned long long)ubits(a.lo), (unsigned long long)ubits(a.hi));
  return r;
}

static PyMethodDef Iv_methods[] = {
  {"to_bits", m_to_bits, METH_NOARGS, "(lo_bits, hi_bits) as ints."},
  {"same_bits", m_same_bits, METH_O, "Bit-exact comparison (Lean BEq: same bits, or both NaN)."},
  {"sqrt", m_sqrt, METH_NOARGS, "Outward square root (Lean sqrt: invalid if hi < 0; lo < 0 clipped to +0)."},
  {"sqr", m_sqr, METH_NOARGS, "Dependency-aware square (Lean square)."},
  {"abs", m_abs, METH_NOARGS, "|X| (Lean abs)."},
  {"width", m_width, METH_NOARGS, "hi - lo rounded up (Lean width)."},
  {"mid", m_mid, METH_NOARGS, "A point of X (Lean mid; 0 for whole)."},
  {"mag", m_mag, METH_NOARGS, "max |x| (Lean mag)."},
  {"mig", m_mig, METH_NOARGS, "min |x| (Lean mig)."},
  {"rad", m_rad, METH_NOARGS, "Radius max(mid - lo, hi - mid) rounded up."},
  {"sign", m_sign, METH_NOARGS, "Certain sign: +1 (lo > 0), -1 (hi < 0), 0 (exact [0,0]), or None."},
  {"pown", m_pown, METH_O, "X ** n for an int n >= 0 (Lean pown)."},
  {"hull", m_hull, METH_O, "Interval hull (Lean hull; an invalid argument is ignored)."},
  {"intersect", m_intersect, METH_O, "Intersection (Lean intersect; empty -> invalid, silently)."},
  {"min", m_min, METH_O, "Interval minimum [min(a.lo, b.lo), min(a.hi, b.hi)] (invalid if either is invalid)."},
  {"max", m_max, METH_O, "Interval maximum [max(a.lo, b.lo), max(a.hi, b.hi)] (invalid if either is invalid)."},
  {"div", m_div, METH_O, "Tight division, same as X / Y."},
  {"div_whole", m_div_whole, METH_O, "Lean's Interval64.div: whole whenever 0 is in the divisor."},
  {"subset", m_subset, METH_O, "X subset of Y (false if either is invalid)."},
  {"overlaps", m_overlaps, METH_O, "X and Y have a common point."},
  {"contains", m_contains, METH_O, "x in X, for a float, exact number (int/Fraction/Decimal/str) or Interval64."},
  {"from_bits", c_from_bits, METH_VARARGS | METH_CLASS, "Interval64.from_bits(lo_u64, hi_u64): endpoints from IEEE bit patterns."},
  {"whole", c_whole, METH_NOARGS | METH_CLASS, "[-inf, +inf]."},
  {"invalid", c_invalid, METH_NOARGS | METH_CLASS, "[NaN, NaN]."},
  {"zero", c_zero, METH_NOARGS | METH_CLASS, "[+0, +0]."},
  {"point", c_point, METH_O | METH_CLASS, "[x, x] for a float x (or an exactly representable number)."},
  {"exact", c_exact, METH_O | METH_CLASS, "Tightest enclosure of an exact value (float, int, Fraction, Decimal, str); Lean ofRat."},
  {"from_rat", c_from_rat, METH_VARARGS | METH_CLASS, "from_rat(num, den=1): tightest enclosure of num/den (Lean ofRat)."},
  {"of_rational", c_from_rat, METH_VARARGS | METH_CLASS, "Alias for from_rat(num, den=1)."},
  {"__reduce__", m_reduce, METH_NOARGS, NULL},
  {NULL, NULL, 0, NULL}
};

static PyNumberMethods Iv_as_number;
static PySequenceMethods Iv_as_sequence;

/* ---------------------------------------------------------------------------------
   Batch kernels over float64 buffers (structure of arrays)
   --------------------------------------------------------------------------------- */

enum { OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_DIV_WHOLE, OP_SQRT, OP_SQR, OP_NEG, OP_ABS, OP_HULL, OP_INTERSECT, OP_N };
static const char *op_names[OP_N] = {"add", "sub", "mul", "div", "div_whole", "sqrt", "sqr", "neg", "abs", "hull", "intersect"};

static int is_f64_format(const char *f) {
  if (f == NULL) return 0;
  if (f[0] == '@' || f[0] == '=') f++;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
  else if (f[0] == '>' || f[0] == '!') f++;
#else
  else if (f[0] == '<') f++;
#endif
  return f[0] == 'd' && f[1] == 0;
}

typedef struct { Py_buffer v[6]; int got[6]; } bufs;
static void release_all(bufs *b) { for (int i = 0; i < 6; i++) if (b->got[i]) PyBuffer_Release(&b->v[i]); }

static int get_buf(PyObject *o, Py_buffer *v, int writable, const char *what) {
  int flags = PyBUF_C_CONTIGUOUS | PyBUF_FORMAT | (writable ? PyBUF_WRITABLE : 0);
  if (PyObject_GetBuffer(o, v, flags) < 0) {
    PyErr_Clear();
    PyErr_Format(PyExc_TypeError, "%s must be a %sC-contiguous float64 buffer (numpy float64 array, "
                 "array.array('d'), memoryview cast to 'd'), got %.100s", what, writable ? "writable " : "",
                 Py_TYPE(o)->tp_name);
    return -1;
  }
  if (v->itemsize != 8 || !is_f64_format(v->format)) {
    PyErr_Format(PyExc_TypeError, "%s must have float64 items (format 'd'), got format '%s'", what,
                 v->format ? v->format : "B");
    PyBuffer_Release(v);
    return -1;
  }
  return 0;
}

static Py_ssize_t g_gil_threshold = 256;

/* _batch(op, n_inputs..., out_lo, out_hi) -> number of NEW invalid results
   (invalid outputs from valid inputs).  Inputs may have length 1 (broadcast). */
static PyObject *py_batch(PyObject *mod, PyObject *args) {
  (void)mod;
  int op;
  PyObject *o[6] = {0};
  Py_ssize_t na = PyTuple_GET_SIZE(args);
  if (na < 1) { PyErr_SetString(PyExc_TypeError, "_batch(op, ...)"); return NULL; }
  op = (int)PyLong_AsLong(PyTuple_GET_ITEM(args, 0));
  if (PyErr_Occurred()) return NULL;
  if (op < 0 || op >= OP_N) { PyErr_SetString(PyExc_ValueError, "bad batch op"); return NULL; }
  int unary = (op == OP_SQRT || op == OP_SQR || op == OP_NEG || op == OP_ABS);
  int nin = unary ? 2 : 4;
  if (na != 1 + nin + 2) { PyErr_Format(PyExc_TypeError, "_batch(%s) expects %d buffers", op_names[op], nin + 2); return NULL; }
  for (int i = 0; i < nin + 2; i++) o[i] = PyTuple_GET_ITEM(args, 1 + i);
  static const char *nm[6] = {"a_lo", "a_hi", "b_lo", "b_hi", "out_lo", "out_hi"};
  bufs B; memset(&B, 0, sizeof B);
  for (int i = 0; i < nin + 2; i++) {
    int w = (i >= nin);
    const char *what = w ? nm[4 + (i - nin)] : nm[i];
    if (get_buf(o[i], &B.v[i], w, what) < 0) { release_all(&B); return NULL; }
    B.got[i] = 1;
  }
  Py_ssize_t n = B.v[nin].len / 8;
  if (B.v[nin + 1].len / 8 != n) { release_all(&B); PyErr_SetString(PyExc_ValueError, "out_lo and out_hi must have the same length"); return NULL; }
  const double *in[4]; Py_ssize_t st[4];
  for (int i = 0; i < nin; i++) {
    Py_ssize_t m = B.v[i].len / 8;
    if (m != n && m != 1) {
      release_all(&B);
      PyErr_Format(PyExc_ValueError, "%s has length %zd; expected %zd (or 1 to broadcast)", nm[i], m, n);
      return NULL;
    }
    in[i] = (const double *)B.v[i].buf; st[i] = (m == 1) ? 0 : 1;
  }
  double *rlo = (double *)B.v[nin].buf, *rhi = (double *)B.v[nin + 1].buf;
#if !RF_AVX512
  if (n > 0 && fegetround() != FE_TONEAREST) {
    release_all(&B);
    PyErr_SetString(PyExc_RuntimeError, "realfp: the FPU rounding mode is not round-to-nearest; "
                    "the RN + error-term kernels would be wrong (some library changed fesetround)");
    return NULL;
  }
#endif
  Py_ssize_t bad = 0;
  int release = n >= g_gil_threshold;
  PyThreadState *ts = NULL;
  if (release) ts = PyEval_SaveThread();
  for (Py_ssize_t i = 0; i < n; i++) {
    iv a = iv_mk(in[0][i * st[0]], in[1][i * st[1]]), r, b = iv_mk(0.0, 0.0);
    if (!unary) b = iv_mk(in[2][i * st[2]], in[3][i * st[3]]);
    switch (op) {
    case OP_ADD: r = k_add(a, b); break;
    case OP_SUB: r = k_sub(a, b); break;
    case OP_MUL: r = k_mul(a, b); break;
    case OP_DIV: r = k_div(a, b); break;
    case OP_DIV_WHOLE: r = k_div_whole(a, b); break;
    case OP_SQRT: r = k_sqrt(a); break;
    case OP_SQR: r = k_sqr(a); break;
    case OP_NEG: r = k_neg(a); break;
    case OP_ABS: r = k_abs(a); break;
    case OP_HULL: r = k_hull(a, b); break;
    default: r = k_intersect(a, b); break;
    }
    r = canon(r);
    if (iv_bad(r) && !iv_bad(a) && !iv_bad(b) && op != OP_INTERSECT) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (release) PyEval_RestoreThread(ts);
  release_all(&B);
  return PyLong_FromSsize_t(bad);
}


/* ---------------------------------------------------------------------------------
   Geometry batch kernels (Sec 6) and geometric predicates (Sec 14)
   --------------------------------------------------------------------------------- */

static int is_i8_format(const char *f) {
  if (f == NULL) return 0;
  if (f[0] == '@' || f[0] == '=' || f[0] == '<' || f[0] == '>' || f[0] == '!') f++;
  return f[0] == 'b' && f[1] == 0;
}

static int get_i8_buf(PyObject *o, Py_buffer *v, int writable, const char *what) {
  int flags = PyBUF_C_CONTIGUOUS | PyBUF_FORMAT | (writable ? PyBUF_WRITABLE : 0);
  if (PyObject_GetBuffer(o, v, flags) < 0) {
    PyErr_Clear();
    PyErr_Format(PyExc_TypeError, "%s must be a %sC-contiguous int8 buffer (numpy int8 array, "
                 "array.array('b'), memoryview), got %.100s", what, writable ? "writable " : "",
                 Py_TYPE(o)->tp_name);
    return -1;
  }
  if (v->itemsize != 1 || !is_i8_format(v->format)) {
    PyErr_Format(PyExc_TypeError, "%s must have int8 items (format 'b'), got format '%s'", what,
                 v->format ? v->format : "B");
    PyBuffer_Release(v);
    return -1;
  }
  return 0;
}

#if !RF_AVX512
static int check_rn_or_err(Py_ssize_t n) {
  if (n > 0 && fegetround() != FE_TONEAREST) {
    PyErr_SetString(PyExc_RuntimeError, "realfp: the FPU rounding mode is not round-to-nearest; "
                    "the RN + error-term kernels would be wrong (some library changed fesetround)");
    return -1;
  }
  return 0;
}
#else
static int check_rn_or_err(Py_ssize_t n) { (void)n; return 0; }
#endif

typedef struct { Py_buffer v[24]; int got[24]; int count; } mbufs;
static void release_m(mbufs *b) { for (int i = 0; i < b->count; i++) if (b->got[i]) PyBuffer_Release(&b->v[i]); }

static int acquire_f64_inputs(PyObject *args, int nin, Py_ssize_t n, mbufs *B,
                              const double **ptrs, Py_ssize_t *strides) {
  for (int i = 0; i < nin; i++) {
    char nm[16];
    snprintf(nm, sizeof nm, "in[%d]", i);
    if (get_buf(PyTuple_GET_ITEM(args, i), &B->v[i], 0, nm) < 0) return -1;
    B->got[i] = 1;
    Py_ssize_t m = B->v[i].len / 8;
    if (m != n && m != 1) {
      PyErr_Format(PyExc_ValueError, "input %d has length %zd; expected %zd (or 1 to broadcast)", i, m, n);
      return -1;
    }
    ptrs[i] = (const double *)B->v[i].buf;
    strides[i] = (m == 1) ? 0 : 1;
  }
  return 0;
}

/* _batch_dot3(axl, axh, ayl, ayh, azl, azh, bxl, bxh, byl, byh, bzl, bzh, rlo, rhi)
 * Fixed order: ((ax * bx) + (ay * by)) + (az * bz) */
static PyObject *py_batch_dot3(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 14) { PyErr_SetString(PyExc_TypeError, "_batch_dot3 expects 14 buffers"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 14;
  if (get_buf(PyTuple_GET_ITEM(args, 12), &B.v[12], 1, "out_lo") < 0) { release_m(&B); return NULL; }
  B.got[12] = 1;
  if (get_buf(PyTuple_GET_ITEM(args, 13), &B.v[13], 1, "out_hi") < 0) { release_m(&B); return NULL; }
  B.got[13] = 1;
  Py_ssize_t n = B.v[12].len / 8;
  if (B.v[13].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "out_lo and out_hi must have the same length"); return NULL; }
  const double *in[12]; Py_ssize_t st[12];
  if (acquire_f64_inputs(args, 12, n, &B, in, st) < 0) { release_m(&B); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  double *rlo = (double *)B.v[12].buf, *rhi = (double *)B.v[13].buf;
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv ax = iv_mk(in[0][i*st[0]], in[1][i*st[1]]);
    iv ay = iv_mk(in[2][i*st[2]], in[3][i*st[3]]);
    iv az = iv_mk(in[4][i*st[4]], in[5][i*st[5]]);
    iv bx = iv_mk(in[6][i*st[6]], in[7][i*st[7]]);
    iv by = iv_mk(in[8][i*st[8]], in[9][i*st[9]]);
    iv bz = iv_mk(in[10][i*st[10]], in[11][i*st[11]]);
    int in_bad = iv_bad(ax) || iv_bad(ay) || iv_bad(az) || iv_bad(bx) || iv_bad(by) || iv_bad(bz);
    iv r = canon(k_add(k_add(k_mul(ax, bx), k_mul(ay, by)), k_mul(az, bz)));
    if (iv_bad(r) && !in_bad) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

/* _batch_cross3(axl..bzh, rxl, rxh, ryl, ryh, rzl, rzh)
 * Fixed order: rx = ay*bz - az*by, ry = az*bx - ax*bz, rz = ax*by - ay*bx */
static PyObject *py_batch_cross3(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 18) { PyErr_SetString(PyExc_TypeError, "_batch_cross3 expects 18 buffers"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 18;
  for (int i = 12; i < 18; i++) {
    char nm[16]; snprintf(nm, sizeof nm, "out[%d]", i - 12);
    if (get_buf(PyTuple_GET_ITEM(args, i), &B.v[i], 1, nm) < 0) { release_m(&B); return NULL; }
    B.got[i] = 1;
  }
  Py_ssize_t n = B.v[12].len / 8;
  for (int i = 13; i < 18; i++) {
    if (B.v[i].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "all output buffers must have the same length"); return NULL; }
  }
  const double *in[12]; Py_ssize_t st[12];
  if (acquire_f64_inputs(args, 12, n, &B, in, st) < 0) { release_m(&B); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  double *rxl = (double *)B.v[12].buf, *rxh = (double *)B.v[13].buf;
  double *ryl = (double *)B.v[14].buf, *ryh = (double *)B.v[15].buf;
  double *rzl = (double *)B.v[16].buf, *rzh = (double *)B.v[17].buf;
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv ax = iv_mk(in[0][i*st[0]], in[1][i*st[1]]);
    iv ay = iv_mk(in[2][i*st[2]], in[3][i*st[3]]);
    iv az = iv_mk(in[4][i*st[4]], in[5][i*st[5]]);
    iv bx = iv_mk(in[6][i*st[6]], in[7][i*st[7]]);
    iv by = iv_mk(in[8][i*st[8]], in[9][i*st[9]]);
    iv bz = iv_mk(in[10][i*st[10]], in[11][i*st[11]]);
    int in_bad = iv_bad(ax) || iv_bad(ay) || iv_bad(az) || iv_bad(bx) || iv_bad(by) || iv_bad(bz);
    iv rx = canon(k_sub(k_mul(ay, bz), k_mul(az, by)));
    iv ry = canon(k_sub(k_mul(az, bx), k_mul(ax, bz)));
    iv rz = canon(k_sub(k_mul(ax, by), k_mul(ay, bx)));
    if (!in_bad) {
      if (iv_bad(rx)) bad++;
      if (iv_bad(ry)) bad++;
      if (iv_bad(rz)) bad++;
    }
    rxl[i] = rx.lo; rxh[i] = rx.hi;
    ryl[i] = ry.lo; ryh[i] = ry.hi;
    rzl[i] = rz.lo; rzh[i] = rz.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

/* _batch_plane(al, ah, bl, bh, cl, ch, dl, dh, xl, xh, yl, yh, zl, zh, rlo, rhi)
 * Fixed order: (((a*x) + (b*y)) + (c*z)) + d */
static PyObject *py_batch_plane(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 16) { PyErr_SetString(PyExc_TypeError, "_batch_plane expects 16 buffers"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 16;
  if (get_buf(PyTuple_GET_ITEM(args, 14), &B.v[14], 1, "out_lo") < 0) { release_m(&B); return NULL; }
  B.got[14] = 1;
  if (get_buf(PyTuple_GET_ITEM(args, 15), &B.v[15], 1, "out_hi") < 0) { release_m(&B); return NULL; }
  B.got[15] = 1;
  Py_ssize_t n = B.v[14].len / 8;
  if (B.v[15].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "out_lo and out_hi must have the same length"); return NULL; }
  const double *in[14]; Py_ssize_t st[14];
  if (acquire_f64_inputs(args, 14, n, &B, in, st) < 0) { release_m(&B); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  double *rlo = (double *)B.v[14].buf, *rhi = (double *)B.v[15].buf;
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv a = iv_mk(in[0][i*st[0]], in[1][i*st[1]]);
    iv b = iv_mk(in[2][i*st[2]], in[3][i*st[3]]);
    iv c = iv_mk(in[4][i*st[4]], in[5][i*st[5]]);
    iv d = iv_mk(in[6][i*st[6]], in[7][i*st[7]]);
    iv x = iv_mk(in[8][i*st[8]], in[9][i*st[9]]);
    iv y = iv_mk(in[10][i*st[10]], in[11][i*st[11]]);
    iv z = iv_mk(in[12][i*st[12]], in[13][i*st[13]]);
    int in_bad = iv_bad(a) || iv_bad(b) || iv_bad(c) || iv_bad(d) || iv_bad(x) || iv_bad(y) || iv_bad(z);
    iv r = canon(k_add(k_add(k_add(k_mul(a, x), k_mul(b, y)), k_mul(c, z)), d));
    if (iv_bad(r) && !in_bad) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

/* _batch_plane_classify(al..zh, out_lab_i8, out_frac_f64_or_None)
 * Labels: +1 (IN, lo >= 0), -1 (OUT, hi < 0), 0 (UNCERTAIN or invalid). */
static PyObject *py_batch_plane_classify(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 16) { PyErr_SetString(PyExc_TypeError, "_batch_plane_classify expects 16 arguments"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 16;
  if (get_i8_buf(PyTuple_GET_ITEM(args, 14), &B.v[14], 1, "out_label") < 0) { release_m(&B); return NULL; }
  B.got[14] = 1;
  Py_ssize_t n = B.v[14].len;
  double *frac = NULL;
  PyObject *of = PyTuple_GET_ITEM(args, 15);
  if (of != Py_None) {
    if (get_buf(of, &B.v[15], 1, "out_frac") < 0) { release_m(&B); return NULL; }
    B.got[15] = 1;
    if (B.v[15].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "out_frac must match out_label length"); return NULL; }
    frac = (double *)B.v[15].buf;
  }
  const double *in[14]; Py_ssize_t st[14];
  if (acquire_f64_inputs(args, 14, n, &B, in, st) < 0) { release_m(&B); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  int8_t *lab = (int8_t *)B.v[14].buf;
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv a = iv_mk(in[0][i*st[0]], in[1][i*st[1]]);
    iv b = iv_mk(in[2][i*st[2]], in[3][i*st[3]]);
    iv c = iv_mk(in[4][i*st[4]], in[5][i*st[5]]);
    iv d = iv_mk(in[6][i*st[6]], in[7][i*st[7]]);
    iv x = iv_mk(in[8][i*st[8]], in[9][i*st[9]]);
    iv y = iv_mk(in[10][i*st[10]], in[11][i*st[11]]);
    iv z = iv_mk(in[12][i*st[12]], in[13][i*st[13]]);
    int in_bad = iv_bad(a) || iv_bad(b) || iv_bad(c) || iv_bad(d) || iv_bad(x) || iv_bad(y) || iv_bad(z);
    iv r = canon(k_add(k_add(k_add(k_mul(a, x), k_mul(b, y)), k_mul(c, z)), d));
    int8_t lv = 0;
    double fv = qnan();
    if (iv_bad(r)) {
      if (!in_bad) bad++;
    } else if (r.lo >= 0.0) {
      lv = 1; fv = 1.0;
    } else if (r.hi < 0.0) {
      lv = -1; fv = 0.0;
    } else {
      lv = 0;
      double span = r.hi - r.lo;
      fv = (isfinite(r.hi) && isfinite(span) && span > 0.0) ? (r.hi / span) : qnan();
    }
    lab[i] = lv;
    if (frac) frac[i] = fv;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

/* _batch_triangle_volume(axl..czh, rlo, rhi)
 * Fixed order: dot(a, cross(b, c)) / [6, 6] */
static PyObject *py_batch_tri_vol(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 20) { PyErr_SetString(PyExc_TypeError, "_batch_triangle_volume expects 20 buffers"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 20;
  if (get_buf(PyTuple_GET_ITEM(args, 18), &B.v[18], 1, "out_lo") < 0) { release_m(&B); return NULL; }
  B.got[18] = 1;
  if (get_buf(PyTuple_GET_ITEM(args, 19), &B.v[19], 1, "out_hi") < 0) { release_m(&B); return NULL; }
  B.got[19] = 1;
  Py_ssize_t n = B.v[18].len / 8;
  if (B.v[19].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "out_lo and out_hi must have the same length"); return NULL; }
  const double *in[18]; Py_ssize_t st[18];
  if (acquire_f64_inputs(args, 18, n, &B, in, st) < 0) { release_m(&B); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  double *rlo = (double *)B.v[18].buf, *rhi = (double *)B.v[19].buf;
  iv six = iv_mk(6.0, 6.0);
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv ax = iv_mk(in[0][i*st[0]], in[1][i*st[1]]);
    iv ay = iv_mk(in[2][i*st[2]], in[3][i*st[3]]);
    iv az = iv_mk(in[4][i*st[4]], in[5][i*st[5]]);
    iv bx = iv_mk(in[6][i*st[6]], in[7][i*st[7]]);
    iv by = iv_mk(in[8][i*st[8]], in[9][i*st[9]]);
    iv bz = iv_mk(in[10][i*st[10]], in[11][i*st[11]]);
    iv cx = iv_mk(in[12][i*st[12]], in[13][i*st[13]]);
    iv cy = iv_mk(in[14][i*st[14]], in[15][i*st[15]]);
    iv cz = iv_mk(in[16][i*st[16]], in[17][i*st[17]]);
    int in_bad = iv_bad(ax) || iv_bad(ay) || iv_bad(az) || iv_bad(bx) || iv_bad(by) || iv_bad(bz)
              || iv_bad(cx) || iv_bad(cy) || iv_bad(cz);
    iv bcx = k_sub(k_mul(by, cz), k_mul(bz, cy));
    iv bcy = k_sub(k_mul(bz, cx), k_mul(bx, cz));
    iv bcz = k_sub(k_mul(bx, cy), k_mul(by, cx));
    iv det = k_add(k_add(k_mul(ax, bcx), k_mul(ay, bcy)), k_mul(az, bcz));
    iv r = canon(k_div(det, six));
    if (iv_bad(r) && !in_bad) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

/* _batch_triangle_area(axl..czh, rlo, rhi)
 * Fixed order: sqrt((sqr(nx) + sqr(ny)) + sqr(nz)) * [0.5, 0.5] where n = (b-a) x (c-a) */
static PyObject *py_batch_tri_area(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 20) { PyErr_SetString(PyExc_TypeError, "_batch_triangle_area expects 20 buffers"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 20;
  if (get_buf(PyTuple_GET_ITEM(args, 18), &B.v[18], 1, "out_lo") < 0) { release_m(&B); return NULL; }
  B.got[18] = 1;
  if (get_buf(PyTuple_GET_ITEM(args, 19), &B.v[19], 1, "out_hi") < 0) { release_m(&B); return NULL; }
  B.got[19] = 1;
  Py_ssize_t n = B.v[18].len / 8;
  if (B.v[19].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "out_lo and out_hi must have the same length"); return NULL; }
  const double *in[18]; Py_ssize_t st[18];
  if (acquire_f64_inputs(args, 18, n, &B, in, st) < 0) { release_m(&B); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  double *rlo = (double *)B.v[18].buf, *rhi = (double *)B.v[19].buf;
  iv half = iv_mk(0.5, 0.5);
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv ax = iv_mk(in[0][i*st[0]], in[1][i*st[1]]);
    iv ay = iv_mk(in[2][i*st[2]], in[3][i*st[3]]);
    iv az = iv_mk(in[4][i*st[4]], in[5][i*st[5]]);
    iv bx = iv_mk(in[6][i*st[6]], in[7][i*st[7]]);
    iv by = iv_mk(in[8][i*st[8]], in[9][i*st[9]]);
    iv bz = iv_mk(in[10][i*st[10]], in[11][i*st[11]]);
    iv cx = iv_mk(in[12][i*st[12]], in[13][i*st[13]]);
    iv cy = iv_mk(in[14][i*st[14]], in[15][i*st[15]]);
    iv cz = iv_mk(in[16][i*st[16]], in[17][i*st[17]]);
    int in_bad = iv_bad(ax) || iv_bad(ay) || iv_bad(az) || iv_bad(bx) || iv_bad(by) || iv_bad(bz)
              || iv_bad(cx) || iv_bad(cy) || iv_bad(cz);
    iv ux = k_sub(bx, ax), uy = k_sub(by, ay), uz = k_sub(bz, az);
    iv vx = k_sub(cx, ax), vy = k_sub(cy, ay), vz = k_sub(cz, az);
    iv nx = k_sub(k_mul(uy, vz), k_mul(uz, vy));
    iv ny = k_sub(k_mul(uz, vx), k_mul(ux, vz));
    iv nz = k_sub(k_mul(ux, vy), k_mul(uy, vx));
    iv n2 = k_add(k_add(k_sqr(nx), k_sqr(ny)), k_sqr(nz));
    iv r = canon(k_mul(k_sqrt(n2), half));
    if (iv_bad(r) && !in_bad) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

/* ---- Scalar & batch geometric predicates ---- */

static PyObject *py_pred_orient2d(PyObject *mod, PyObject *args) {
  (void)mod;
  double a[2], b[2], c[2];
  if (!PyArg_ParseTuple(args, "dddddd", &a[0], &a[1], &b[0], &b[1], &c[0], &c[1])) return NULL;
  if (check_rn_or_err(1) < 0) return NULL;
  return PyLong_FromLong(rf_orient2d(a, b, c));
}

static PyObject *py_pred_orient3d(PyObject *mod, PyObject *args) {
  (void)mod;
  double a[3], b[3], c[3], d[3];
  if (!PyArg_ParseTuple(args, "dddddddddddd",
                        &a[0], &a[1], &a[2], &b[0], &b[1], &b[2],
                        &c[0], &c[1], &c[2], &d[0], &d[1], &d[2])) return NULL;
  if (check_rn_or_err(1) < 0) return NULL;
  return PyLong_FromLong(rf_orient3d(a, b, c, d));
}

static PyObject *py_pred_incircle(PyObject *mod, PyObject *args) {
  (void)mod;
  double a[2], b[2], c[2], d[2];
  if (!PyArg_ParseTuple(args, "dddddddd", &a[0], &a[1], &b[0], &b[1], &c[0], &c[1], &d[0], &d[1])) return NULL;
  if (check_rn_or_err(1) < 0) return NULL;
  return PyLong_FromLong(rf_incircle(a, b, c, d));
}

static PyObject *py_pred_insphere(PyObject *mod, PyObject *args) {
  (void)mod;
  double a[3], b[3], c[3], d[3], e[3];
  if (!PyArg_ParseTuple(args, "ddddddddddddddd",
                        &a[0], &a[1], &a[2], &b[0], &b[1], &b[2],
                        &c[0], &c[1], &c[2], &d[0], &d[1], &d[2],
                        &e[0], &e[1], &e[2])) return NULL;
  if (check_rn_or_err(1) < 0) return NULL;
  return PyLong_FromLong(rf_insphere(a, b, c, d, e));
}

static PyObject *py_pred_plane_side(PyObject *mod, PyObject *args) {
  (void)mod;
  double p[4], x[3];
  if (!PyArg_ParseTuple(args, "ddddddd", &p[0], &p[1], &p[2], &p[3], &x[0], &x[1], &x[2])) return NULL;
  if (check_rn_or_err(1) < 0) return NULL;
  return PyLong_FromLong(rf_plane_side(p, x));
}

/* _pred_batch(kind, buffers..., out_i8) -> invalid_count
 * kind:
 *   0 = orient2d(a, b, c, out)         (3 f64 bufs of len n*2 or 2)
 *   1 = orient3d(a, b, c, d, out)      (4 f64 bufs of len n*3 or 3)
 *   2 = incircle(a, b, c, d, out)      (4 f64 bufs of len n*2 or 2)
 *   3 = insphere(a, b, c, d, e, out)   (5 f64 bufs of len n*3 or 3)
 *   4 = orient2d_iv(alo,ahi,blo,bhi,clo,chi, out)
 *   5 = orient3d_iv(alo,ahi,blo,bhi,clo,chi,dlo,dhi, out)
 *   6 = incircle_iv(alo,ahi,blo,bhi,clo,chi,dlo,dhi, out)
 *   7 = insphere_iv(alo,ahi,blo,bhi,clo,chi,dlo,dhi,elo,ehi, out)
 */
static PyObject *py_pred_batch(PyObject *mod, PyObject *args) {
  (void)mod;
  Py_ssize_t na = PyTuple_GET_SIZE(args);
  if (na < 3) { PyErr_SetString(PyExc_TypeError, "_pred_batch(kind, ..., out)"); return NULL; }
  int kind = (int)PyLong_AsLong(PyTuple_GET_ITEM(args, 0));
  if (PyErr_Occurred()) return NULL;
  static const int npts_tbl[8] = {3, 4, 4, 5, 6, 8, 8, 10};
  static const int dim_tbl[8]  = {2, 3, 2, 3, 2, 3, 2, 3};
  if (kind < 0 || kind >= 8) { PyErr_SetString(PyExc_ValueError, "bad predicate kind"); return NULL; }
  int nin = npts_tbl[kind], dim = dim_tbl[kind];
  if (na != 1 + nin + 1) {
    PyErr_Format(PyExc_TypeError, "_pred_batch(kind=%d) expects %d input buffers and 1 output buffer", kind, nin);
    return NULL;
  }
  mbufs B; memset(&B, 0, sizeof B); B.count = nin + 1;
  if (get_i8_buf(PyTuple_GET_ITEM(args, 1 + nin), &B.v[nin], 1, "out") < 0) { release_m(&B); return NULL; }
  B.got[nin] = 1;
  Py_ssize_t n = B.v[nin].len;
  const double *in[10]; Py_ssize_t st[10];
  for (int i = 0; i < nin; i++) {
    char nm[16]; snprintf(nm, sizeof nm, "in[%d]", i);
    if (get_buf(PyTuple_GET_ITEM(args, 1 + i), &B.v[i], 0, nm) < 0) { release_m(&B); return NULL; }
    B.got[i] = 1;
    Py_ssize_t ne = B.v[i].len / 8;
    if (ne != n * dim && ne != dim) {
      release_m(&B);
      PyErr_Format(PyExc_ValueError, "input %d has %zd doubles; expected %zd (n*%d) or %d", i, ne, n * dim, dim, dim);
      return NULL;
    }
    in[i] = (const double *)B.v[i].buf;
    st[i] = (ne == dim) ? 0 : dim;
  }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  int8_t *out = (int8_t *)B.v[nin].buf;
  Py_ssize_t invalid = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    int r = 0, st_u = 0;
    switch (kind) {
    case 0: r = rf_orient2d(in[0]+i*st[0], in[1]+i*st[1], in[2]+i*st[2]); break;
    case 1: r = rf_orient3d(in[0]+i*st[0], in[1]+i*st[1], in[2]+i*st[2], in[3]+i*st[3]); break;
    case 2: r = rf_incircle(in[0]+i*st[0], in[1]+i*st[1], in[2]+i*st[2], in[3]+i*st[3]); break;
    case 3: r = rf_insphere(in[0]+i*st[0], in[1]+i*st[1], in[2]+i*st[2], in[3]+i*st[3], in[4]+i*st[4]); break;
    case 4:
      r = rf_orient2d_iv(in[0]+i*st[0], in[1]+i*st[1], in[2]+i*st[2], in[3]+i*st[3], in[4]+i*st[4], in[5]+i*st[5], &st_u);
      if (st_u) r = RF_PRED_UNCERTAIN;
      break;
    case 5:
      r = rf_orient3d_iv(in[0]+i*st[0], in[1]+i*st[1], in[2]+i*st[2], in[3]+i*st[3],
                         in[4]+i*st[4], in[5]+i*st[5], in[6]+i*st[6], in[7]+i*st[7], &st_u);
      if (st_u) r = RF_PRED_UNCERTAIN;
      break;
    case 6:
      r = rf_incircle_iv(in[0]+i*st[0], in[1]+i*st[1], in[2]+i*st[2], in[3]+i*st[3],
                         in[4]+i*st[4], in[5]+i*st[5], in[6]+i*st[6], in[7]+i*st[7], &st_u);
      if (st_u) r = RF_PRED_UNCERTAIN;
      break;
    default:
      r = rf_insphere_iv(in[0]+i*st[0], in[1]+i*st[1], in[2]+i*st[2], in[3]+i*st[3],
                         in[4]+i*st[4], in[5]+i*st[5], in[6]+i*st[6], in[7]+i*st[7],
                         in[8]+i*st[8], in[9]+i*st[9], &st_u);
      if (st_u) r = RF_PRED_UNCERTAIN;
      break;
    }
    if (r == RF_PRED_INVALID) invalid++;
    out[i] = (int8_t)r;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(invalid);
}

static PyObject *py_set_helpers(PyObject *mod, PyObject *args) {
  (void)mod;
  PyObject *b, *h;
  if (!PyArg_ParseTuple(args, "OO", &b, &h)) return NULL;
  Py_XINCREF(b); Py_XSETREF(g_bounds, b);
  Py_XINCREF(h); Py_XSETREF(g_invalid_hook, h);
  Py_RETURN_NONE;
}
static PyObject *py_backend(PyObject *m, PyObject *u) { (void)m; (void)u; return PyUnicode_FromString(RF_BACKEND); }
static PyObject *py_rounding_ok(PyObject *m, PyObject *u) { (void)m; (void)u; return pybool(fegetround() == FE_TONEAREST); }
static PyObject *py_scalar(PyObject *m, PyObject *args) {
  /* _dir(op, a, b, up) -> directed scalar kernel (testing / certificates). */
  (void)m;
  const char *op; double a, b; int up;
  if (!PyArg_ParseTuple(args, "sddp", &op, &a, &b, &up)) return NULL;
  double r;
  if (!strcmp(op, "add")) r = d_add(a, b, up);
  else if (!strcmp(op, "sub")) r = d_sub(a, b, up);
  else if (!strcmp(op, "mul")) r = d_mul(a, b, up);
  else if (!strcmp(op, "div")) r = d_div(a, b, up);
  else if (!strcmp(op, "sqrt")) r = d_sqrt(a, up);
  else { PyErr_SetString(PyExc_ValueError, "op must be add, sub, mul, div or sqrt"); return NULL; }
  return PyFloat_FromDouble(r);
}
static PyObject *py_set_gil_threshold(PyObject *m, PyObject *x) {
  (void)m; Py_ssize_t v = PyLong_AsSsize_t(x);
  if (v == -1 && PyErr_Occurred()) return NULL;
  Py_ssize_t old = g_gil_threshold; g_gil_threshold = v < 0 ? 0 : v;
  return PyLong_FromSsize_t(old);
}

static PyMethodDef mod_methods[] = {
  {"_batch", py_batch, METH_VARARGS, "_batch(op, inputs..., out_lo, out_hi) -> new-invalid count"},
  {"_batch_dot3", py_batch_dot3, METH_VARARGS, NULL},
  {"_batch_cross3", py_batch_cross3, METH_VARARGS, NULL},
  {"_batch_plane", py_batch_plane, METH_VARARGS, NULL},
  {"_batch_plane_classify", py_batch_plane_classify, METH_VARARGS, NULL},
  {"_batch_triangle_volume", py_batch_tri_vol, METH_VARARGS, NULL},
  {"_batch_triangle_area", py_batch_tri_area, METH_VARARGS, NULL},
  {"_pred_orient2d", py_pred_orient2d, METH_VARARGS, NULL},
  {"_pred_orient3d", py_pred_orient3d, METH_VARARGS, NULL},
  {"_pred_incircle", py_pred_incircle, METH_VARARGS, NULL},
  {"_pred_insphere", py_pred_insphere, METH_VARARGS, NULL},
  {"_pred_plane_side", py_pred_plane_side, METH_VARARGS, NULL},
  {"_pred_batch", py_pred_batch, METH_VARARGS, NULL},
  {"_set_helpers", py_set_helpers, METH_VARARGS, NULL},
  {"backend", py_backend, METH_NOARGS, "Directed-rounding backend compiled into this extension: 'avx512' or 'rn+err'."},
  {"rounding_is_nearest", py_rounding_ok, METH_NOARGS, "True if fegetround() == FE_TONEAREST in this thread."},
  {"_dir", py_scalar, METH_VARARGS, NULL},
  {"_set_gil_threshold", py_set_gil_threshold, METH_O, NULL},
  {NULL, NULL, 0, NULL}
};

static struct PyModuleDef moddef = {
  PyModuleDef_HEAD_INIT, "realfp._iv64",
  "C kernels for realfp.Interval64 (see realfp.interval).", -1, mod_methods,
  NULL, NULL, NULL, NULL
};

static PyTypeObject IvTypeObj = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "realfp.Interval64" };

PyMODINIT_FUNC PyInit__iv64(void) {
  memset(&Iv_as_number, 0, sizeof Iv_as_number);
  Iv_as_number.nb_add = Iv_add;
  Iv_as_number.nb_subtract = Iv_sub;
  Iv_as_number.nb_multiply = Iv_mul;
  Iv_as_number.nb_true_divide = Iv_truediv;
  Iv_as_number.nb_negative = Iv_neg;
  Iv_as_number.nb_positive = Iv_pos;
  Iv_as_number.nb_absolute = Iv_absolute;
  Iv_as_number.nb_power = Iv_power;
  Iv_as_number.nb_bool = Iv_bool;
  memset(&Iv_as_sequence, 0, sizeof Iv_as_sequence);
  Iv_as_sequence.sq_contains = Iv_sq_contains;

  PyTypeObject *Tp = &IvTypeObj;
#define T (*Tp)
  T.tp_name = "realfp.Interval64";
  T.tp_basicsize = sizeof(IvObject);
  T.tp_flags = Py_TPFLAGS_DEFAULT;
  T.tp_doc = "Interval64(x) or Interval64(lo, hi): binary64 interval with outward directed rounding.\n\n"
             "A float is taken exactly; an int, Fraction, Decimal or decimal string is rounded\n"
             "outward to the tightest enclosure (Lean ofRat).  Immutable.  == compares endpoint\n"
             "values (-0.0 == +0.0, invalid == invalid); use same_bits() for Lean's bit equality.";
  T.tp_new = Iv_new;
  T.tp_repr = Iv_repr;
  T.tp_str = Iv_str;
  T.tp_hash = Iv_hash;
  T.tp_richcompare = Iv_richcompare;
  T.tp_as_number = &Iv_as_number;
  T.tp_as_sequence = &Iv_as_sequence;
  T.tp_methods = Iv_methods;
  T.tp_getset = Iv_getset;
  if (PyType_Ready(&T) < 0) return NULL;
  IvType = &T;

  PyObject *m = PyModule_Create(&moddef);
  if (!m) return NULL;
  Py_INCREF(&T);
  if (PyModule_AddObject(m, "Interval64", (PyObject *)&T) < 0) { Py_DECREF(&T); Py_DECREF(m); return NULL; }
  for (int i = 0; i < OP_N; i++)
    if (PyModule_AddIntConstant(m, op_names[i], i) < 0) { Py_DECREF(m); return NULL; }
  PyModule_AddIntConstant(m, "GIL_THRESHOLD", 256);
  return m;
#undef T
}
