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
   Outward-rounded trig, arc, hypot, and 3D geometry kernels
   --------------------------------------------------------------------------------- */

static inline double f64_from_u64(uint64_t u) {
  double d;
  memcpy(&d, &u, sizeof d);
  return d;
}

/* Exact binary64 enclosures of pi, pi/2, and residual pi/2 - HALF_PI_DN. */
static inline double c_pi_dn(void)         { return f64_from_u64(UINT64_C(0x400921fb54442d18)); }
static inline double c_pi_up(void)         { return f64_from_u64(UINT64_C(0x400921fb54442d19)); }
static inline double c_half_pi_dn(void)    { return f64_from_u64(UINT64_C(0x3ff921fb54442d18)); }
static inline double c_half_pi_up(void)    { return f64_from_u64(UINT64_C(0x3ff921fb54442d19)); }
static inline double c_half_pi_lo_dn(void) { return f64_from_u64(UINT64_C(0x3c91a62633145c06)); }
static inline double c_half_pi_lo_up(void) { return f64_from_u64(UINT64_C(0x3c91a62633145c07)); }

static inline double nudge_dn2(double y) { return nextafter(nextafter(y, -HUGE_VAL), -HUGE_VAL); }
static inline double nudge_up2(double y) { return nextafter(nextafter(y,  HUGE_VAL),  HUGE_VAL); }

static double sin_dir(double x, int up) {
  if (x == 0.0) return 0.0;
  double ax = fabs(x);
  if (ax < 1.4901161193847656e-8) { /* 2^-26: |sin(x) - x| < |x|^3 / 6 < 0.5 ulp */
    if (x > 0.0) return up ? x : nextafter(x, 0.0);
    return up ? nextafter(x, 0.0) : x;
  }
  double y = sin(x);
  if (up) { double u = nudge_up2(y); return u > 1.0 ? 1.0 : u; }
  double d = nudge_dn2(y); return d < -1.0 ? -1.0 : d;
}

static double cos_dir(double x, int up) {
  if (x == 0.0) return 1.0;
  if (fabs(x) < 7.450580596923828e-9) { /* 2^-27 */
    return up ? 1.0 : nextafter(1.0, 0.0);
  }
  double y = cos(x);
  if (up) { double u = nudge_up2(y); return u > 1.0 ? 1.0 : u; }
  double d = nudge_dn2(y); return d < -1.0 ? -1.0 : d;
}

static double acos_dir(double x, int up) {
  if (x >= 1.0) return 0.0;
  if (x <= -1.0) return up ? c_pi_up() : c_pi_dn();
  double y = acos(x);
  if (up) { double u = nudge_up2(y); double pu = c_pi_up(); return u > pu ? pu : u; }
  double d = nudge_dn2(y); return d < 0.0 ? 0.0 : d;
}

static double atan2_dir(double y, double x, int up) {
  if (y == 0.0 && x > 0.0) return 0.0;
  double v = atan2(y, x);
  double pu = c_pi_up();
  if (up) { double u = nudge_up2(v); return u > pu ? pu : u; }
  double d = nudge_dn2(v); return d < -pu ? -pu : d;
}

/* Returns 1 if [lo, hi] provably contains no point (4n + c) * pi/2. */
static int trig_avoids(double lo, double hi, int c) {
  if (!isfinite(lo) || !isfinite(hi)) return 0;
  double two_pi_dn = 2.0 * c_pi_dn();
  if (d_sub(hi, lo, 1) >= two_pi_dn) return 0;
  if (fabs(lo) > 1.0e15 || fabs(hi) > 1.0e15) return 0;
  double hp = c_half_pi_dn();
  int64_t k0 = (int64_t)floor(lo / hp);
  int64_t m0 = k0 - 4;
  int rem = (int)((m0 % 4 + 4) % 4);
  m0 += (c - rem + 4) % 4;
  iv hp_hi = iv_mk(hp, hp);
  iv hp_lo = iv_mk(c_half_pi_lo_dn(), c_half_pi_lo_up());
  for (int j = 0; j < 4; j++) {
    int64_t m = m0 + 4 * (int64_t)j;
    iv mi = iv_mk((double)m, (double)m);
    iv p = k_add(k_mul(mi, hp_hi), k_mul(mi, hp_lo));
    if (lo <= p.hi && hi >= p.lo) return 0;
  }
  return 1;
}

static iv k_sin(iv a) {
  if (iv_bad(a)) return iv_invalid();
  if (!isfinite(a.lo) || !isfinite(a.hi)) return iv_mk(-1.0, 1.0);
  double lo = trig_avoids(a.lo, a.hi, 3) ? lfmin(sin_dir(a.lo, 0), sin_dir(a.hi, 0)) : -1.0;
  double hi = trig_avoids(a.lo, a.hi, 1) ? lfmax(sin_dir(a.lo, 1), sin_dir(a.hi, 1)) : 1.0;
  return iv_mk(lo, hi);
}

static iv k_cos(iv a) {
  if (iv_bad(a)) return iv_invalid();
  if (!isfinite(a.lo) || !isfinite(a.hi)) return iv_mk(-1.0, 1.0);
  double lo = trig_avoids(a.lo, a.hi, 2) ? lfmin(cos_dir(a.lo, 0), cos_dir(a.hi, 0)) : -1.0;
  double hi = trig_avoids(a.lo, a.hi, 0) ? lfmax(cos_dir(a.lo, 1), cos_dir(a.hi, 1)) : 1.0;
  return iv_mk(lo, hi);
}

/* IEEE-1788 bare decoration: intersects with [-1, 1]; invalid only if disjoint from [-1, 1]. */
static iv k_acos(iv a) {
  if (iv_bad(a)) return iv_invalid();
  if (a.hi < -1.0 || a.lo > 1.0) return iv_invalid();
  double l = (a.lo < -1.0) ? -1.0 : a.lo;
  double h = (a.hi >  1.0) ?  1.0 : a.hi;
  return iv_mk(acos_dir(h, 0), acos_dir(l, 1));
}

static iv k_atan2(iv y, iv x) {
  if (iv_bad(y) || iv_bad(x)) return iv_invalid();
  if (x.lo > 0.0) {
    double lo = (y.lo < 0.0) ? atan2_dir(y.lo, x.lo, 0)
              : (y.lo > 0.0) ? atan2_dir(y.lo, x.hi, 0) : 0.0;
    double hi = (y.hi > 0.0) ? atan2_dir(y.hi, x.lo, 1)
              : (y.hi < 0.0) ? atan2_dir(y.hi, x.hi, 1) : 0.0;
    return iv_mk(lo, hi);
  }
  if (y.lo > 0.0) {
    double lo = (x.hi > 0.0) ? atan2_dir(y.lo, x.hi, 0)
              : (x.hi < 0.0) ? atan2_dir(y.hi, x.hi, 0) : c_half_pi_dn();
    double hi = (x.lo < 0.0) ? atan2_dir(y.lo, x.lo, 1)
              : (x.lo > 0.0) ? atan2_dir(y.hi, x.lo, 1) : c_half_pi_up();
    return iv_mk(lo, hi);
  }
  if (y.hi < 0.0) {
    double lo = (x.lo < 0.0) ? atan2_dir(y.hi, x.lo, 0)
              : (x.lo > 0.0) ? atan2_dir(y.lo, x.lo, 0) : -c_half_pi_up();
    double hi = (x.hi > 0.0) ? atan2_dir(y.hi, x.hi, 1)
              : (x.hi < 0.0) ? atan2_dir(y.lo, x.hi, 1) : -c_half_pi_dn();
    return iv_mk(lo, hi);
  }
  return iv_mk(-c_pi_up(), c_pi_up());
}

static double hypot2_dir(double u, double v, int up) {
  if (is_nan(u) || is_nan(v)) return qnan();
  double M = (u >= v) ? u : v;
  double m = (u >= v) ? v : u;
  if (M == 0.0) return 0.0;
  if (isinf(M)) return HUGE_VAL;
  if (M > 1.0e120) {
    double s_dn = ldexp(1.0, -600), s_up = ldexp(1.0, 600);
    double Ms = M * s_dn, ms = m * s_dn;
    if (up && m > 0.0 && ms == 0.0) ms = DBL_MIN;
    double r = d_sqrt(d_add(d_mul(Ms, Ms, up), d_mul(ms, ms, up), up), up);
    double out = d_mul(r, s_up, up);
    if (!up && isinf(out)) out = DBL_MAX;
    return out;
  }
  if (M < 1.0e-120) {
    double s_dn = ldexp(1.0, -600), s_up = ldexp(1.0, 600);
    double Ms = M * s_up, ms = m * s_up;
    double r = d_sqrt(d_add(d_mul(Ms, Ms, up), d_mul(ms, ms, up), up), up);
    return d_mul(r, s_dn, up);
  }
  return d_sqrt(d_add(d_mul(M, M, up), d_mul(m, m, up), up), up);
}

static iv k_hypot(iv x, iv y) {
  if (iv_bad(x) || iv_bad(y)) return iv_invalid();
  iv ax = k_abs(x), ay = k_abs(y);
  return iv_mk(hypot2_dir(ax.lo, ay.lo, 0), hypot2_dir(ax.hi, ay.hi, 1));
}

static double hypot3_dir(double u, double v, double w, int up) {
  if (is_nan(u) || is_nan(v) || is_nan(w)) return qnan();
  double M = lfmax(lfmax(u, v), w);
  if (M == 0.0) return 0.0;
  if (isinf(M)) return HUGE_VAL;
  if (M > 1.0e120) {
    double s_dn = ldexp(1.0, -600), s_up = ldexp(1.0, 600);
    double us = u * s_dn, vs = v * s_dn, ws = w * s_dn;
    if (up) {
      if (u > 0.0 && us == 0.0) us = DBL_MIN;
      if (v > 0.0 && vs == 0.0) vs = DBL_MIN;
      if (w > 0.0 && ws == 0.0) ws = DBL_MIN;
    }
    double r = d_sqrt(d_add(d_add(d_mul(us, us, up), d_mul(vs, vs, up), up), d_mul(ws, ws, up), up), up);
    double out = d_mul(r, s_up, up);
    if (!up && isinf(out)) out = DBL_MAX;
    return out;
  }
  if (M < 1.0e-120) {
    double s_dn = ldexp(1.0, -600), s_up = ldexp(1.0, 600);
    double us = u * s_up, vs = v * s_up, ws = w * s_up;
    double r = d_sqrt(d_add(d_add(d_mul(us, us, up), d_mul(vs, vs, up), up), d_mul(ws, ws, up), up), up);
    return d_mul(r, s_dn, up);
  }
  return d_sqrt(d_add(d_add(d_mul(u, u, up), d_mul(v, v, up), up), d_mul(w, w, up), up), up);
}

static iv k_hypot3(iv x, iv y, iv z) {
  if (iv_bad(x) || iv_bad(y) || iv_bad(z)) return iv_invalid();
  iv ax = k_abs(x), ay = k_abs(y), az = k_abs(z);
  return iv_mk(hypot3_dir(ax.lo, ay.lo, az.lo, 0), hypot3_dir(ax.hi, ay.hi, az.hi, 1));
}

static inline iv k_norm2_3(iv x, iv y, iv z) {
  return k_add(k_add(k_sqr(x), k_sqr(y)), k_sqr(z));
}

static inline iv k_dot_3(iv ax, iv ay, iv az, iv bx, iv by, iv bz) {
  return k_add(k_add(k_mul(ax, bx), k_mul(ay, by)), k_mul(az, bz));
}

static iv k_point_segment_dist2(iv px, iv py, iv pz, iv ax, iv ay, iv az, iv bx, iv by, iv bz) {
  if (iv_bad(px) || iv_bad(py) || iv_bad(pz) ||
      iv_bad(ax) || iv_bad(ay) || iv_bad(az) ||
      iv_bad(bx) || iv_bad(by) || iv_bad(bz)) return iv_invalid();
  iv abx = k_sub(bx, ax), aby = k_sub(by, ay), abz = k_sub(bz, az);
  iv apx = k_sub(px, ax), apy = k_sub(py, ay), apz = k_sub(pz, az);
  iv bpx = k_sub(px, bx), bpy = k_sub(py, by), bpz = k_sub(pz, bz);
  iv len2 = k_norm2_3(abx, aby, abz);
  iv proj = k_dot_3(apx, apy, apz, abx, aby, abz);
  iv proj_b = k_dot_3(bpx, bpy, bpz, abx, aby, abz);
  iv d2_a = k_norm2_3(apx, apy, apz);
  iv d2_b = k_norm2_3(bpx, bpy, bpz);
  if (iv_bad(d2_a) || iv_bad(d2_b)) return iv_invalid();
  double hi = lfmin(d2_a.hi, d2_b.hi);
  if (isfinite(len2.lo) && isfinite(len2.hi) && isfinite(proj.lo) && isfinite(proj.hi)) {
    double lmid = k_mid(len2);
    if (lmid > 0.0) {
      double tm = k_mid(proj) / lmid;
      if (tm > 0.0 && tm < 1.0) {
        iv tiv = iv_mk(tm, tm);
        iv omt = k_sub(iv_mk(1.0, 1.0), tiv);
        iv qx = k_add(k_mul(omt, ax), k_mul(tiv, bx));
        iv qy = k_add(k_mul(omt, ay), k_mul(tiv, by));
        iv qz = k_add(k_mul(omt, az), k_mul(tiv, bz));
        iv d2_m = k_norm2_3(k_sub(px, qx), k_sub(py, qy), k_sub(pz, qz));
        if (!iv_bad(d2_m) && d2_m.hi < hi) hi = d2_m.hi;
      }
    }
  }
  double lo = 0.0;
  if (!iv_bad(proj) && proj.hi <= 0.0) {
    lo = d2_a.lo;
  } else if (!iv_bad(proj_b) && proj_b.lo >= 0.0) {
    lo = d2_b.lo;
  } else if (!iv_bad(len2) && len2.lo > 0.0) {
    iv t_iv = k_div(proj, len2);
    double tlo = iv_bad(t_iv) ? 0.0 : lfmax(0.0, lfmin(1.0, t_iv.lo));
    double thi = iv_bad(t_iv) ? 1.0 : lfmax(0.0, lfmin(1.0, t_iv.hi));
    iv t_cl = iv_mk(tlo, thi);
    iv d2_cl = k_norm2_3(k_sub(apx, k_mul(t_cl, abx)),
                         k_sub(apy, k_mul(t_cl, aby)),
                         k_sub(apz, k_mul(t_cl, abz)));
    lo = iv_bad(d2_cl) ? 0.0 : d2_cl.lo;
    iv cx = k_sub(k_mul(apy, abz), k_mul(apz, aby));
    iv cy = k_sub(k_mul(apz, abx), k_mul(apx, abz));
    iv cz = k_sub(k_mul(apx, aby), k_mul(apy, abx));
    iv line_d2 = k_div(k_norm2_3(cx, cy, cz), len2);
    if (!iv_bad(line_d2) && line_d2.lo > lo) lo = line_d2.lo;
  } else {
    iv hx = k_hull(ax, bx), hy = k_hull(ay, by), hz = k_hull(az, bz);
    iv d2_box = k_norm2_3(k_sub(px, hx), k_sub(py, hy), k_sub(pz, hz));
    lo = iv_bad(d2_box) ? 0.0 : d2_box.lo;
  }
  if (lo < 0.0) lo = 0.0;
  if (is_nan(lo) || is_nan(hi)) return iv_invalid();
  if (lo > hi) lo = hi;
  return iv_mk(lo, hi);
}

static iv k_point_triangle_dist2(iv px, iv py, iv pz,
                                 iv ax, iv ay, iv az,
                                 iv bx, iv by, iv bz,
                                 iv cx, iv cy, iv cz) {
  if (iv_bad(px) || iv_bad(py) || iv_bad(pz) ||
      iv_bad(ax) || iv_bad(ay) || iv_bad(az) ||
      iv_bad(bx) || iv_bad(by) || iv_bad(bz) ||
      iv_bad(cx) || iv_bad(cy) || iv_bad(cz)) return iv_invalid();
  iv e_ab = k_point_segment_dist2(px, py, pz, ax, ay, az, bx, by, bz);
  iv e_bc = k_point_segment_dist2(px, py, pz, bx, by, bz, cx, cy, cz);
  iv e_ca = k_point_segment_dist2(px, py, pz, cx, cy, cz, ax, ay, az);
  if (iv_bad(e_ab) || iv_bad(e_bc) || iv_bad(e_ca)) return iv_invalid();
  double bdry_lo = lfmin(lfmin(e_ab.lo, e_bc.lo), e_ca.lo);
  double bdry_hi = lfmin(lfmin(e_ab.hi, e_bc.hi), e_ca.hi);

  iv abx = k_sub(bx, ax), aby = k_sub(by, ay), abz = k_sub(bz, az);
  iv acx = k_sub(cx, ax), acy = k_sub(cy, ay), acz = k_sub(cz, az);
  iv apx = k_sub(px, ax), apy = k_sub(py, ay), apz = k_sub(pz, az);
  iv nx = k_sub(k_mul(aby, acz), k_mul(abz, acy));
  iv ny = k_sub(k_mul(abz, acx), k_mul(abx, acz));
  iv nz = k_sub(k_mul(abx, acy), k_mul(aby, acx));
  iv n2 = k_norm2_3(nx, ny, nz);

  double lo = 0.0, hi = bdry_hi;
  if (!iv_bad(n2) && n2.lo > 0.0) {
    iv h = k_dot_3(apx, apy, apz, nx, ny, nz);
    iv plane_d2 = k_div(k_sqr(h), n2);
    /* Barycentric numerators: v_num = (ap x ac).n, w_num = (ab x ap).n, u_num = ((b-p) x (c-p)).n */
    iv vx = k_sub(k_mul(apy, acz), k_mul(apz, acy));
    iv vy = k_sub(k_mul(apz, acx), k_mul(apx, acz));
    iv vz = k_sub(k_mul(apx, acy), k_mul(apy, acx));
    iv v_num = k_dot_3(vx, vy, vz, nx, ny, nz);

    iv wx = k_sub(k_mul(aby, apz), k_mul(abz, apy));
    iv wy = k_sub(k_mul(abz, apx), k_mul(abx, apz));
    iv wz = k_sub(k_mul(abx, apy), k_mul(aby, apx));
    iv w_num = k_dot_3(wx, wy, wz, nx, ny, nz);

    iv bpx = k_sub(bx, px), bpy = k_sub(by, py), bpz = k_sub(bz, pz);
    iv cpx = k_sub(cx, px), cpy = k_sub(cy, py), cpz = k_sub(cz, pz);
    iv ux = k_sub(k_mul(bpy, cpz), k_mul(bpz, cpy));
    iv uy = k_sub(k_mul(bpz, cpx), k_mul(bpx, cpz));
    iv uz = k_sub(k_mul(bpx, cpy), k_mul(bpy, cpx));
    iv u_num = k_dot_3(ux, uy, uz, nx, ny, nz);

    int outside = (!iv_bad(u_num) && u_num.hi < 0.0) ||
                  (!iv_bad(v_num) && v_num.hi < 0.0) ||
                  (!iv_bad(w_num) && w_num.hi < 0.0);
    int inside = (!iv_bad(u_num) && u_num.lo >= 0.0) &&
                 (!iv_bad(v_num) && v_num.lo >= 0.0) &&
                 (!iv_bad(w_num) && w_num.lo >= 0.0);
    if (outside) {
      lo = bdry_lo;
    } else if (inside && !iv_bad(plane_d2)) {
      lo = plane_d2.lo;
      if (plane_d2.hi < hi) hi = plane_d2.hi;
    } else {
      lo = (!iv_bad(plane_d2)) ? plane_d2.lo : 0.0;
      /* Tighten upper bound with a feasible interior point if midpoint barycentrics are inside. */
      if (isfinite(n2.lo) && isfinite(n2.hi) && !iv_bad(v_num) && !iv_bad(w_num)) {
        double nm = k_mid(n2);
        if (nm > 0.0) {
          double vm = k_mid(v_num) / nm;
          double wm = k_mid(w_num) / nm;
          if (vm > 0.0 && wm > 0.0 && vm + wm < 1.0) {
            iv viv = iv_mk(vm, vm), wiv = iv_mk(wm, wm);
            iv uiv = k_sub(k_sub(iv_mk(1.0, 1.0), viv), wiv);
            if (uiv.lo >= 0.0) {
              iv qx = k_add(k_add(k_mul(uiv, ax), k_mul(viv, bx)), k_mul(wiv, cx));
              iv qy = k_add(k_add(k_mul(uiv, ay), k_mul(viv, by)), k_mul(wiv, cy));
              iv qz = k_add(k_add(k_mul(uiv, az), k_mul(viv, bz)), k_mul(wiv, cz));
              iv d2_m = k_norm2_3(k_sub(px, qx), k_sub(py, qy), k_sub(pz, qz));
              if (!iv_bad(d2_m) && d2_m.hi < hi) hi = d2_m.hi;
            }
          }
        }
      }
    }
  } else {
    iv hx = k_hull(k_hull(ax, bx), cx);
    iv hy = k_hull(k_hull(ay, by), cy);
    iv hz = k_hull(k_hull(az, bz), cz);
    iv d2_box = k_norm2_3(k_sub(px, hx), k_sub(py, hy), k_sub(pz, hz));
    lo = iv_bad(d2_box) ? 0.0 : d2_box.lo;
  }
  if (lo < 0.0) lo = 0.0;
  if (is_nan(lo) || is_nan(hi)) return iv_invalid();
  if (lo > hi) lo = hi;
  return iv_mk(lo, hi);
}

#define RF_DISJOINT       ((int8_t)-1)
#define RF_INDETERMINATE  ((int8_t)0)
#define RF_INTERSECTS     ((int8_t)1)

static int8_t k_ray_or_seg_tri_intersect(int is_ray,
                                         iv ox, iv oy, iv oz,
                                         iv dx, iv dy, iv dz,
                                         iv ax, iv ay, iv az,
                                         iv bx, iv by, iv bz,
                                         iv cx, iv cy, iv cz,
                                         iv *out_t) {
  if (iv_bad(ox) || iv_bad(oy) || iv_bad(oz) ||
      iv_bad(dx) || iv_bad(dy) || iv_bad(dz) ||
      iv_bad(ax) || iv_bad(ay) || iv_bad(az) ||
      iv_bad(bx) || iv_bad(by) || iv_bad(bz) ||
      iv_bad(cx) || iv_bad(cy) || iv_bad(cz)) {
    *out_t = iv_invalid();
    return RF_INDETERMINATE;
  }
  iv e1x = k_sub(bx, ax), e1y = k_sub(by, ay), e1z = k_sub(bz, az);
  iv e2x = k_sub(cx, ax), e2y = k_sub(cy, ay), e2z = k_sub(cz, az);
  iv pvx = k_sub(k_mul(dy, e2z), k_mul(dz, e2y));
  iv pvy = k_sub(k_mul(dz, e2x), k_mul(dx, e2z));
  iv pvz = k_sub(k_mul(dx, e2y), k_mul(dy, e2x));
  iv det = k_dot_3(e1x, e1y, e1z, pvx, pvy, pvz);

  if (!iv_bad(det) && (det.lo > 0.0 || det.hi < 0.0)) {
    iv tvx = k_sub(ox, ax), tvy = k_sub(oy, ay), tvz = k_sub(oz, az);
    iv u_num = k_dot_3(tvx, tvy, tvz, pvx, pvy, pvz);
    iv qvx = k_sub(k_mul(tvy, e1z), k_mul(tvz, e1y));
    iv qvy = k_sub(k_mul(tvz, e1x), k_mul(tvx, e1z));
    iv qvz = k_sub(k_mul(tvx, e1y), k_mul(tvy, e1x));
    iv v_num = k_dot_3(dx, dy, dz, qvx, qvy, qvz);
    iv t_num = k_dot_3(e2x, e2y, e2z, qvx, qvy, qvz);

    iv u = k_div(u_num, det);
    iv v = k_div(v_num, det);
    iv uv = k_div(k_add(u_num, v_num), det);
    iv t = k_div(t_num, det);

    if (!iv_bad(u) && (u.hi < 0.0 || u.lo > 1.0)) { *out_t = iv_invalid(); return RF_DISJOINT; }
    if (!iv_bad(v) && (v.hi < 0.0 || v.lo > 1.0)) { *out_t = iv_invalid(); return RF_DISJOINT; }
    if (!iv_bad(uv) && uv.lo > 1.0)               { *out_t = iv_invalid(); return RF_DISJOINT; }
    if (!iv_bad(t) && t.hi < 0.0)                 { *out_t = iv_invalid(); return RF_DISJOINT; }
    if (!is_ray && !iv_bad(t) && t.lo > 1.0)      { *out_t = iv_invalid(); return RF_DISJOINT; }

    if (!iv_bad(u) && !iv_bad(v) && !iv_bad(uv) && !iv_bad(t) &&
        u.lo > 0.0 && v.lo > 0.0 && uv.hi < 1.0 &&
        t.lo > 0.0 && (is_ray || t.hi < 1.0)) {
      *out_t = t;
      return RF_INTERSECTS;
    }
    iv dom = is_ray ? iv_mk(0.0, HUGE_VAL) : iv_mk(0.0, 1.0);
    *out_t = iv_bad(t) ? dom : k_intersect(t, dom);
    if (iv_bad(*out_t)) *out_t = dom;
    return RF_INDETERMINATE;
  }

  /* Zero-determinant / coplanar / parallel / degenerate triangle:
     check AABB separation and plane-side separation before falling back to INDETERMINATE. */
  iv tri_x = k_hull(k_hull(ax, bx), cx);
  iv tri_y = k_hull(k_hull(ay, by), cy);
  iv tri_z = k_hull(k_hull(az, bz), cz);
  iv tdom = is_ray ? iv_mk(0.0, HUGE_VAL) : iv_mk(0.0, 1.0);
  iv rx = is_ray ? k_add(ox, k_mul(tdom, dx)) : k_hull(ox, k_add(ox, dx));
  iv ry = is_ray ? k_add(oy, k_mul(tdom, dy)) : k_hull(oy, k_add(oy, dy));
  iv rz = is_ray ? k_add(oz, k_mul(tdom, dz)) : k_hull(oz, k_add(oz, dz));
  if ((!iv_bad(rx) && (rx.hi < tri_x.lo || rx.lo > tri_x.hi)) ||
      (!iv_bad(ry) && (ry.hi < tri_y.lo || ry.lo > tri_y.hi)) ||
      (!iv_bad(rz) && (rz.hi < tri_z.lo || rz.lo > tri_z.hi))) {
    *out_t = iv_invalid();
    return RF_DISJOINT;
  }
  iv nx = k_sub(k_mul(e1y, e2z), k_mul(e1z, e2y));
  iv ny = k_sub(k_mul(e1z, e2x), k_mul(e1x, e2z));
  iv nz = k_sub(k_mul(e1x, e2y), k_mul(e1y, e2x));
  iv s0 = k_dot_3(k_sub(ox, ax), k_sub(oy, ay), k_sub(oz, az), nx, ny, nz);
  if (is_ray) {
    iv sd = k_dot_3(dx, dy, dz, nx, ny, nz);
    if (!iv_bad(s0) && !iv_bad(sd)) {
      if ((s0.lo > 0.0 && sd.lo >= 0.0) || (s0.hi < 0.0 && sd.hi <= 0.0)) {
        *out_t = iv_invalid();
        return RF_DISJOINT;
      }
    }
  } else {
    iv p1x = k_add(ox, dx), p1y = k_add(oy, dy), p1z = k_add(oz, dz);
    iv s1 = k_dot_3(k_sub(p1x, ax), k_sub(p1y, ay), k_sub(p1z, az), nx, ny, nz);
    if (!iv_bad(s0) && !iv_bad(s1)) {
      if ((s0.lo > 0.0 && s1.lo > 0.0) || (s0.hi < 0.0 && s1.hi < 0.0)) {
        *out_t = iv_invalid();
        return RF_DISJOINT;
      }
    }
  }
  *out_t = tdom;
  return RF_INDETERMINATE;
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

static PyObject *m_sin(PyObject *s, PyObject *u) { (void)u; return iv_box(k_sin(iv_of(s))); }
static PyObject *m_cos(PyObject *s, PyObject *u) { (void)u; return iv_box(k_cos(iv_of(s))); }
static PyObject *m_acos(PyObject *s, PyObject *u) {
  (void)u; iv a = iv_of(s); iv r = k_acos(a);
  if (iv_bad(r) && !iv_bad(a) && report_invalid("acos", 1) < 0) return NULL;
  return iv_box(r);
}
static PyObject *m_to_rat_bounds(PyObject *s, PyObject *u) {
  (void)u; iv a = iv_of(s);
  if (!isfinite(a.lo) || !isfinite(a.hi)) {
    PyErr_SetString(PyExc_ValueError, "Interval64.to_rat_bounds() requires finite bounds");
    return NULL;
  }
  PyObject *flo = PyFloat_FromDouble(a.lo), *fhi = PyFloat_FromDouble(a.hi);
  if (!flo || !fhi) { Py_XDECREF(flo); Py_XDECREF(fhi); return NULL; }
  PyObject *rlo = PyObject_CallMethod(flo, "as_integer_ratio", NULL);
  PyObject *rhi = PyObject_CallMethod(fhi, "as_integer_ratio", NULL);
  Py_DECREF(flo); Py_DECREF(fhi);
  if (!rlo || !rhi) { Py_XDECREF(rlo); Py_XDECREF(rhi); return NULL; }
  PyObject *out = PyTuple_Pack(2, rlo, rhi);
  Py_DECREF(rlo); Py_DECREF(rhi);
  return out;
}
static PyObject *m_to_scaled_int(PyObject *s, PyObject *scale) {
  if (PyBool_Check(scale) || !PyLong_Check(scale)) {
    PyErr_SetString(PyExc_TypeError, "Interval64.to_scaled_int(scale): scale must be a positive int");
    return NULL;
  }
  PyObject *zero = PyLong_FromLong(0);
  if (!zero) return NULL;
  int pos = PyObject_RichCompareBool(scale, zero, Py_GT);
  Py_DECREF(zero);
  if (pos < 0) return NULL;
  if (!pos) {
    PyErr_SetString(PyExc_ValueError, "Interval64.to_scaled_int(scale): scale must be positive");
    return NULL;
  }
  iv a = iv_of(s);
  if (!isfinite(a.lo) || !isfinite(a.hi)) {
    PyErr_SetString(PyExc_ValueError, "Interval64.to_scaled_int() requires finite bounds");
    return NULL;
  }
  PyObject *flo = PyFloat_FromDouble(a.lo), *fhi = PyFloat_FromDouble(a.hi);
  if (!flo || !fhi) { Py_XDECREF(flo); Py_XDECREF(fhi); return NULL; }
  PyObject *rlo = PyObject_CallMethod(flo, "as_integer_ratio", NULL);
  PyObject *rhi = PyObject_CallMethod(fhi, "as_integer_ratio", NULL);
  Py_DECREF(flo); Py_DECREF(fhi);
  if (!rlo || !rhi) { Py_XDECREF(rlo); Py_XDECREF(rhi); return NULL; }
  /* lo_i = (n_lo * scale) // d_lo */
  PyObject *n_lo = PyTuple_GET_ITEM(rlo, 0), *d_lo = PyTuple_GET_ITEM(rlo, 1);
  PyObject *n_hi = PyTuple_GET_ITEM(rhi, 0), *d_hi = PyTuple_GET_ITEM(rhi, 1);
  PyObject *p_lo = PyNumber_Multiply(n_lo, scale);
  PyObject *lo_i = p_lo ? PyNumber_FloorDivide(p_lo, d_lo) : NULL;
  Py_XDECREF(p_lo);
  /* hi_i = -((-n_hi * scale) // d_hi) */
  PyObject *neg_nhi = PyNumber_Negative(n_hi);
  PyObject *p_hi = neg_nhi ? PyNumber_Multiply(neg_nhi, scale) : NULL;
  Py_XDECREF(neg_nhi);
  PyObject *q_hi = p_hi ? PyNumber_FloorDivide(p_hi, d_hi) : NULL;
  Py_XDECREF(p_hi);
  PyObject *hi_i = q_hi ? PyNumber_Negative(q_hi) : NULL;
  Py_XDECREF(q_hi);
  Py_DECREF(rlo); Py_DECREF(rhi);
  if (!lo_i || !hi_i) { Py_XDECREF(lo_i); Py_XDECREF(hi_i); return NULL; }
  PyObject *out = PyTuple_Pack(2, lo_i, hi_i);
  Py_DECREF(lo_i); Py_DECREF(hi_i);
  return out;
}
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
  {"sin", m_sin, METH_NOARGS, "Outward-rounded interval sine."},
  {"cos", m_cos, METH_NOARGS, "Outward-rounded interval cosine."},
  {"acos", m_acos, METH_NOARGS, "Outward-rounded interval arccosine (intersects with [-1, 1]; invalid if disjoint)."},
  {"to_rat_bounds", m_to_rat_bounds, METH_NOARGS, "Exact reduced rational bounds ((lo_num, lo_den), (hi_num, hi_den)) for finite Interval64."},
  {"to_scaled_int", m_to_scaled_int, METH_O, "Exact outward-rounded (floor(lo*scale), ceil(hi*scale)) for positive int scale."},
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

enum { OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_DIV_WHOLE, OP_SQRT, OP_SQR, OP_NEG, OP_ABS, OP_HULL, OP_INTERSECT, OP_SIN, OP_COS, OP_ACOS, OP_ATAN2, OP_HYPOT, OP_N };
static const char *op_names[OP_N] = {"add", "sub", "mul", "div", "div_whole", "sqrt", "sqr", "neg", "abs", "hull", "intersect", "sin", "cos", "acos", "atan2", "hypot"};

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
  int unary = (op == OP_SQRT || op == OP_SQR || op == OP_NEG || op == OP_ABS || op == OP_SIN || op == OP_COS || op == OP_ACOS);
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
    case OP_INTERSECT: r = k_intersect(a, b); break;
    case OP_SIN: r = k_sin(a); break;
    case OP_COS: r = k_cos(a); break;
    case OP_ACOS: r = k_acos(a); break;
    case OP_ATAN2: r = k_atan2(a, b); break;
    default: r = k_hypot(a, b); break;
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

typedef struct { Py_buffer v[48]; int got[48]; int count; } mbufs;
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


/* Scalar helpers for trig/hypot/geometry */
static PyObject *py_k_atan2(PyObject *mod, PyObject *args) {
  (void)mod; PyObject *oy, *ox;
  if (!PyArg_ParseTuple(args, "OO:_atan2", &oy, &ox)) return NULL;
  iv y, x;
  if (!need_iv(oy, &y) || !need_iv(ox, &x)) return NULL;
  return iv_box(k_atan2(y, x));
}

static PyObject *py_k_hypot(PyObject *mod, PyObject *args) {
  (void)mod; PyObject *ox, *oy;
  if (!PyArg_ParseTuple(args, "OO:_hypot", &ox, &oy)) return NULL;
  iv x, y;
  if (!need_iv(ox, &x) || !need_iv(oy, &y)) return NULL;
  return iv_box(k_hypot(x, y));
}

static PyObject *py_k_point_segment_dist2(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 9) { PyErr_SetString(PyExc_TypeError, "_point_segment_dist2 expects 9 intervals"); return NULL; }
  iv v[9];
  for (int i = 0; i < 9; i++) if (!need_iv(PyTuple_GET_ITEM(args, i), &v[i])) return NULL;
  return iv_box(k_point_segment_dist2(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]));
}

static PyObject *py_k_point_triangle_dist2(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 12) { PyErr_SetString(PyExc_TypeError, "_point_triangle_dist2 expects 12 intervals"); return NULL; }
  iv v[12];
  for (int i = 0; i < 12; i++) if (!need_iv(PyTuple_GET_ITEM(args, i), &v[i])) return NULL;
  return iv_box(k_point_triangle_dist2(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11]));
}

static PyObject *py_k_seg_tri_intersect(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 15) { PyErr_SetString(PyExc_TypeError, "_segment_triangle_intersect expects 15 intervals"); return NULL; }
  iv v[15];
  for (int i = 0; i < 15; i++) if (!need_iv(PyTuple_GET_ITEM(args, i), &v[i])) return NULL;
  iv dx = k_sub(v[3], v[0]), dy = k_sub(v[4], v[1]), dz = k_sub(v[5], v[2]);
  iv t_iv;
  int8_t cls = k_ray_or_seg_tri_intersect(0, v[0], v[1], v[2], dx, dy, dz,
                                          v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[13], v[14], &t_iv);
  PyObject *t_obj = (cls == RF_DISJOINT) ? (Py_INCREF(Py_None), Py_None) : iv_box(t_iv);
  if (!t_obj) return NULL;
  PyObject *out = Py_BuildValue("(iN)", (int)cls, t_obj);
  return out;
}

static PyObject *py_k_ray_tri_intersect(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 15) { PyErr_SetString(PyExc_TypeError, "_ray_triangle_intersect expects 15 intervals"); return NULL; }
  iv v[15];
  for (int i = 0; i < 15; i++) if (!need_iv(PyTuple_GET_ITEM(args, i), &v[i])) return NULL;
  iv t_iv;
  int8_t cls = k_ray_or_seg_tri_intersect(1, v[0], v[1], v[2], v[3], v[4], v[5],
                                          v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[13], v[14], &t_iv);
  PyObject *t_obj = (cls == RF_DISJOINT) ? (Py_INCREF(Py_None), Py_None) : iv_box(t_iv);
  if (!t_obj) return NULL;
  PyObject *out = Py_BuildValue("(iN)", (int)cls, t_obj);
  return out;
}

/* _batch_norm2(vxl, vxh, vyl, vyh, vzl, vzh, out_lo, out_hi) */
static PyObject *py_batch_norm2(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 8) { PyErr_SetString(PyExc_TypeError, "_batch_norm2 expects 8 buffers"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 8;
  if (get_buf(PyTuple_GET_ITEM(args, 6), &B.v[6], 1, "out_lo") < 0) { release_m(&B); return NULL; }
  B.got[6] = 1;
  if (get_buf(PyTuple_GET_ITEM(args, 7), &B.v[7], 1, "out_hi") < 0) { release_m(&B); return NULL; }
  B.got[7] = 1;
  Py_ssize_t n = B.v[6].len / 8;
  if (B.v[7].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "out_lo and out_hi must have the same length"); return NULL; }
  const double *in[6]; Py_ssize_t st[6];
  if (acquire_f64_inputs(args, 6, n, &B, in, st) < 0) { release_m(&B); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  double *rlo = (double *)B.v[6].buf, *rhi = (double *)B.v[7].buf;
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv vx = iv_mk(in[0][i*st[0]], in[1][i*st[1]]);
    iv vy = iv_mk(in[2][i*st[2]], in[3][i*st[3]]);
    iv vz = iv_mk(in[4][i*st[4]], in[5][i*st[5]]);
    int in_bad = iv_bad(vx) || iv_bad(vy) || iv_bad(vz);
    iv r = canon(k_norm2_3(vx, vy, vz));
    if (iv_bad(r) && !in_bad) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

/* _batch_hypot3(vxl, vxh, vyl, vyh, vzl, vzh, out_lo, out_hi) */
static PyObject *py_batch_hypot3(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 8) { PyErr_SetString(PyExc_TypeError, "_batch_hypot3 expects 8 buffers"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 8;
  if (get_buf(PyTuple_GET_ITEM(args, 6), &B.v[6], 1, "out_lo") < 0) { release_m(&B); return NULL; }
  B.got[6] = 1;
  if (get_buf(PyTuple_GET_ITEM(args, 7), &B.v[7], 1, "out_hi") < 0) { release_m(&B); return NULL; }
  B.got[7] = 1;
  Py_ssize_t n = B.v[6].len / 8;
  if (B.v[7].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "out_lo and out_hi must have the same length"); return NULL; }
  const double *in[6]; Py_ssize_t st[6];
  if (acquire_f64_inputs(args, 6, n, &B, in, st) < 0) { release_m(&B); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  double *rlo = (double *)B.v[6].buf, *rhi = (double *)B.v[7].buf;
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv vx = iv_mk(in[0][i*st[0]], in[1][i*st[1]]);
    iv vy = iv_mk(in[2][i*st[2]], in[3][i*st[3]]);
    iv vz = iv_mk(in[4][i*st[4]], in[5][i*st[5]]);
    int in_bad = iv_bad(vx) || iv_bad(vy) || iv_bad(vz);
    iv r = canon(k_hypot3(vx, vy, vz));
    if (iv_bad(r) && !in_bad) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

/* _batch_det3x3(axl..czh, out_lo, out_hi): a . (b x c) */
static PyObject *py_batch_det3x3(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 20) { PyErr_SetString(PyExc_TypeError, "_batch_det3x3 expects 20 buffers"); return NULL; }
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
    int in_bad = iv_bad(ax) || iv_bad(ay) || iv_bad(az) ||
                 iv_bad(bx) || iv_bad(by) || iv_bad(bz) ||
                 iv_bad(cx) || iv_bad(cy) || iv_bad(cz);
    iv bcx = k_sub(k_mul(by, cz), k_mul(bz, cy));
    iv bcy = k_sub(k_mul(bz, cx), k_mul(bx, cz));
    iv bcz = k_sub(k_mul(bx, cy), k_mul(by, cx));
    iv r = canon(k_dot_3(ax, ay, az, bcx, bcy, bcz));
    if (iv_bad(r) && !in_bad) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

/* _batch_sum(a_lo, a_hi) -> (Interval64, bad_count) */
static PyObject *py_batch_sum(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 2) { PyErr_SetString(PyExc_TypeError, "_batch_sum expects 2 buffers"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 2;
  if (get_buf(PyTuple_GET_ITEM(args, 0), &B.v[0], 0, "a_lo") < 0) { release_m(&B); return NULL; }
  B.got[0] = 1;
  if (get_buf(PyTuple_GET_ITEM(args, 1), &B.v[1], 0, "a_hi") < 0) { release_m(&B); return NULL; }
  B.got[1] = 1;
  Py_ssize_t n = B.v[0].len / 8;
  if (B.v[1].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "a_lo and a_hi must have the same length"); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  const double *lo = (const double *)B.v[0].buf, *hi = (const double *)B.v[1].buf;
  iv acc = iv_mk(0.0, 0.0);
  int any_in_bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  if (n > 0) {
    acc = iv_mk(lo[0], hi[0]);
    if (iv_bad(acc)) any_in_bad = 1;
    for (Py_ssize_t i = 1; i < n; i++) {
      iv cur = iv_mk(lo[i], hi[i]);
      if (iv_bad(cur)) any_in_bad = 1;
      acc = k_add(acc, cur);
    }
  }
  acc = canon(acc);
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  Py_ssize_t bad = (iv_bad(acc) && !any_in_bad) ? 1 : 0;
  PyObject *iv_obj = iv_box(acc);
  if (!iv_obj) return NULL;
  return Py_BuildValue("(Nn)", iv_obj, bad);
}

/* _batch_point_segment_dist2(pxl..bzh, out_lo, out_hi) */
static PyObject *py_batch_point_segment_dist2(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 20) { PyErr_SetString(PyExc_TypeError, "_batch_point_segment_dist2 expects 20 buffers"); return NULL; }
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
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv v[9]; int in_bad = 0;
    for (int k = 0; k < 9; k++) {
      v[k] = iv_mk(in[2*k][i*st[2*k]], in[2*k+1][i*st[2*k+1]]);
      if (iv_bad(v[k])) in_bad = 1;
    }
    iv r = canon(k_point_segment_dist2(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]));
    if (iv_bad(r) && !in_bad) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

/* _batch_point_triangle_dist2(pxl..czh, out_lo, out_hi) */
static PyObject *py_batch_point_triangle_dist2(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 26) { PyErr_SetString(PyExc_TypeError, "_batch_point_triangle_dist2 expects 26 buffers"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 26;
  if (get_buf(PyTuple_GET_ITEM(args, 24), &B.v[24], 1, "out_lo") < 0) { release_m(&B); return NULL; }
  B.got[24] = 1;
  if (get_buf(PyTuple_GET_ITEM(args, 25), &B.v[25], 1, "out_hi") < 0) { release_m(&B); return NULL; }
  B.got[25] = 1;
  Py_ssize_t n = B.v[24].len / 8;
  if (B.v[25].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "out_lo and out_hi must have the same length"); return NULL; }
  const double *in[24]; Py_ssize_t st[24];
  if (acquire_f64_inputs(args, 24, n, &B, in, st) < 0) { release_m(&B); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  double *rlo = (double *)B.v[24].buf, *rhi = (double *)B.v[25].buf;
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv v[12]; int in_bad = 0;
    for (int k = 0; k < 12; k++) {
      v[k] = iv_mk(in[2*k][i*st[2*k]], in[2*k+1][i*st[2*k+1]]);
      if (iv_bad(v[k])) in_bad = 1;
    }
    iv r = canon(k_point_triangle_dist2(v[0], v[1], v[2], v[3], v[4], v[5],
                                        v[6], v[7], v[8], v[9], v[10], v[11]));
    if (iv_bad(r) && !in_bad) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

static PyObject *do_batch_tri_intersect(PyObject *args, int is_ray) {
  if (PyTuple_GET_SIZE(args) != 33) {
    PyErr_SetString(PyExc_TypeError, "batch triangle intersect expects 33 arguments");
    return NULL;
  }
  mbufs B; memset(&B, 0, sizeof B); B.count = 33;
  if (get_i8_buf(PyTuple_GET_ITEM(args, 30), &B.v[30], 1, "out_label") < 0) { release_m(&B); return NULL; }
  B.got[30] = 1;
  Py_ssize_t n = B.v[30].len;
  double *tlo = NULL, *thi = NULL;
  PyObject *otlo = PyTuple_GET_ITEM(args, 31), *othi = PyTuple_GET_ITEM(args, 32);
  if (otlo != Py_None) {
    if (get_buf(otlo, &B.v[31], 1, "out_t_lo") < 0) { release_m(&B); return NULL; }
    B.got[31] = 1;
    if (get_buf(othi, &B.v[32], 1, "out_t_hi") < 0) { release_m(&B); return NULL; }
    B.got[32] = 1;
    if (B.v[31].len / 8 != n || B.v[32].len / 8 != n) {
      release_m(&B); PyErr_SetString(PyExc_ValueError, "out_t_lo and out_t_hi must match out_label length"); return NULL;
    }
    tlo = (double *)B.v[31].buf; thi = (double *)B.v[32].buf;
  }
  const double *in[30]; Py_ssize_t st[30];
  if (acquire_f64_inputs(args, 30, n, &B, in, st) < 0) { release_m(&B); return NULL; }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  int8_t *lab = (int8_t *)B.v[30].buf;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv v[15];
    for (int k = 0; k < 15; k++) v[k] = iv_mk(in[2*k][i*st[2*k]], in[2*k+1][i*st[2*k+1]]);
    iv dx = is_ray ? v[3] : k_sub(v[3], v[0]);
    iv dy = is_ray ? v[4] : k_sub(v[4], v[1]);
    iv dz = is_ray ? v[5] : k_sub(v[5], v[2]);
    iv t_iv;
    int8_t cls = k_ray_or_seg_tri_intersect(is_ray, v[0], v[1], v[2], dx, dy, dz,
                                            v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[13], v[14], &t_iv);
    lab[i] = cls;
    if (tlo) {
      t_iv = canon(t_iv);
      tlo[i] = t_iv.lo; thi[i] = t_iv.hi;
    }
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(0);
}

static PyObject *py_batch_segment_triangle_intersect(PyObject *mod, PyObject *args) {
  (void)mod; return do_batch_tri_intersect(args, 0);
}
static PyObject *py_batch_ray_triangle_intersect(PyObject *mod, PyObject *args) {
  (void)mod; return do_batch_tri_intersect(args, 1);
}


/* ---------------------------------------------------------------------------------
   Centered (mean-value) form:  f(m) + sum_k G_k * (X_k - m_k)
   Status: 0 ok; 1 center not finite; 3 center not in X_k.  *culprit = offending index.
   m == NULL: m_k = mid(X_k) (invalid X_k propagates to an invalid result).
   --------------------------------------------------------------------------------- */
static int k_centered_form(iv fm, const double *gl, const double *gh,
                           const double *xl, const double *xh, const double *m,
                           Py_ssize_t n, iv direct, int have_direct,
                           iv *out, int *newbad, Py_ssize_t *culprit) {
  iv acc = fm;
  int in_bad = iv_bad(fm);
  *newbad = 0;
  for (Py_ssize_t k = 0; k < n; k++) {
    iv x = iv_mk(xl[k], xh[k]);
    double mk;
    if (m) {
      mk = m[k];
      if (!isfinite(mk)) { *culprit = k; return 1; }
      if (!iv_bad(x) && !(x.lo <= mk && mk <= x.hi)) { *culprit = k; return 3; }
    } else {
      mk = k_mid(x);
    }
    iv g = iv_mk(gl[k], gh[k]);
    if (iv_bad(g) || iv_bad(x)) in_bad = 1;
    iv d = k_sub(x, iv_mk(mk, mk));
    acc = k_add(acc, k_mul(g, d));
  }
  if (have_direct) {
    if (iv_bad(direct)) in_bad = 1;
    acc = k_intersect(acc, direct);
  }
  acc = canon(acc);
  if (iv_bad(acc) && !in_bad) *newbad = 1;
  *out = acc;
  return 0;
}

/* _centered_form(f_mid, g_lo, g_hi, x_lo, x_hi, m_or_None, direct_or_None)
 * -> (result or None, new-invalid count, status, culprit index) */
static PyObject *py_centered_form(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 7) { PyErr_SetString(PyExc_TypeError, "_centered_form expects 7 arguments"); return NULL; }
  iv fm, direct = iv_mk(0.0, 0.0);
  if (!need_iv(PyTuple_GET_ITEM(args, 0), &fm)) return NULL;
  int have_direct = PyTuple_GET_ITEM(args, 6) != Py_None;
  if (have_direct && !need_iv(PyTuple_GET_ITEM(args, 6), &direct)) return NULL;
  mbufs B; memset(&B, 0, sizeof B); B.count = 7;
  for (int i = 1; i <= 4; i++) {
    static const char *nm[5] = {"", "g_lo", "g_hi", "x_lo", "x_hi"};
    if (get_buf(PyTuple_GET_ITEM(args, i), &B.v[i], 0, nm[i]) < 0) { release_m(&B); return NULL; }
    B.got[i] = 1;
  }
  Py_ssize_t n = B.v[3].len / 8;
  for (int i = 1; i <= 4; i++) {
    if (B.v[i].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "g_lo, g_hi, x_lo and x_hi must have the same length"); return NULL; }
  }
  const double *m = NULL;
  PyObject *mo = PyTuple_GET_ITEM(args, 5);
  if (mo != Py_None) {
    if (get_buf(mo, &B.v[5], 0, "mid") < 0) { release_m(&B); return NULL; }
    B.got[5] = 1;
    if (B.v[5].len / 8 != n) { release_m(&B); PyErr_SetString(PyExc_ValueError, "mid must have the same length as x_lo"); return NULL; }
    m = (const double *)B.v[5].buf;
  }
  if (check_rn_or_err(n) < 0) { release_m(&B); return NULL; }
  iv out; int newbad = 0; Py_ssize_t culprit = -1;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  int st = k_centered_form(fm, (const double *)B.v[1].buf, (const double *)B.v[2].buf,
                           (const double *)B.v[3].buf, (const double *)B.v[4].buf, m, n,
                           direct, have_direct, &out, &newbad, &culprit);
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  if (st) return Py_BuildValue("(Oinn)", Py_None, 0, st, culprit);
  return Py_BuildValue("(Ninn)", iv_box(out), newbad, 0, (Py_ssize_t)-1);
}


/* ---------------------------------------------------------------------------------
   Phase 3: triangle-triangle, 2D segment-segment, segment-segment distance, small solves
   --------------------------------------------------------------------------------- */

static inline int iv_def_pos(iv a) { return !iv_bad(a) && a.lo > 0.0; }
static inline int iv_def_neg(iv a) { return !iv_bad(a) && a.hi < 0.0; }
static inline int iv_no_zero(iv a) { return iv_def_pos(a) || iv_def_neg(a); }
static inline int iv_has_zero(iv a) { return iv_bad(a) || (a.lo <= 0.0 && 0.0 <= a.hi); }
static inline int iv_nonfinite(iv a) { return !isfinite(a.lo) || !isfinite(a.hi); }
static inline iv iv_point(double x) { return iv_mk(x, x); }

static inline iv v3_dot(const iv *a, const iv *b) { return k_dot_3(a[0], a[1], a[2], b[0], b[1], b[2]); }
static void v3_sub(const iv *a, const iv *b, iv *r) { for (int i = 0; i < 3; i++) r[i] = k_sub(a[i], b[i]); }
static void v3_cross(const iv *a, const iv *b, iv *r) {
  r[0] = k_sub(k_mul(a[1], b[2]), k_mul(a[2], b[1]));
  r[1] = k_sub(k_mul(a[2], b[0]), k_mul(a[0], b[2]));
  r[2] = k_sub(k_mul(a[0], b[1]), k_mul(a[1], b[0]));
}
static inline iv v3_norm2(const iv *a) { return k_norm2_3(a[0], a[1], a[2]); }
static inline int v3_def_nonzero(const iv *a) { return iv_def_pos(v3_norm2(a)); }

static inline iv iv_min4(iv a, iv b, iv c, iv d) {
  return iv_mk(lfmin(lfmin(a.lo, b.lo), lfmin(c.lo, d.lo)), lfmin(lfmin(a.hi, b.hi), lfmin(c.hi, d.hi)));
}

/* ---------------- segment-segment squared distance (3D) ---------------- */

static iv k_segment_segment_dist2(const iv *a0, const iv *a1, const iv *b0, const iv *b1) {
  iv ea = k_point_segment_dist2(a0[0], a0[1], a0[2], b0[0], b0[1], b0[2], b1[0], b1[1], b1[2]);
  iv eb = k_point_segment_dist2(a1[0], a1[1], a1[2], b0[0], b0[1], b0[2], b1[0], b1[1], b1[2]);
  iv ec = k_point_segment_dist2(b0[0], b0[1], b0[2], a0[0], a0[1], a0[2], a1[0], a1[1], a1[2]);
  iv ed = k_point_segment_dist2(b1[0], b1[1], b1[2], a0[0], a0[1], a0[2], a1[0], a1[1], a1[2]);
  if (iv_bad(ea) || iv_bad(eb) || iv_bad(ec) || iv_bad(ed)) return iv_invalid();
  iv bnd = iv_min4(ea, eb, ec, ed);
  double lo = bnd.lo, hi = bnd.hi;

  iv u[3], v[3], w[3];
  v3_sub(a1, a0, u); v3_sub(b1, b0, v); v3_sub(a0, b0, w);
  iv A = v3_dot(u, u), B = v3_dot(u, v), C = v3_dot(v, v);
  iv E = v3_dot(u, w), F = v3_dot(v, w);
  iv det = k_sub(k_mul(A, C), k_sqr(B));
  int finite = 1;
  const iv *all[4] = {a0, a1, b0, b1};
  for (int k = 0; k < 4; k++) for (int i = 0; i < 3; i++) if (iv_nonfinite(all[k][i])) finite = 0;

  if (iv_def_pos(det) && finite) {
    /* unconstrained minimizer s = (B F - C E)/det, t = (A F - B E)/det */
    iv sn = k_sub(k_mul(B, F), k_mul(C, E));
    iv tn = k_sub(k_mul(A, F), k_mul(B, E));
    iv ss = k_div(sn, det), tt = k_div(tn, det);
    int inside = !iv_bad(ss) && !iv_bad(tt) && ss.lo >= 0.0 && ss.hi <= 1.0 && tt.lo >= 0.0 && tt.hi <= 1.0;
    int outside = (!iv_bad(ss) && (ss.hi < 0.0 || ss.lo > 1.0)) || (!iv_bad(tt) && (tt.hi < 0.0 || tt.lo > 1.0));
    if (!outside) {
      /* line-line squared distance (w . (u x v))^2 / ||u x v||^2 ; 0 if u x v may vanish */
      iv n[3]; v3_cross(u, v, n);
      iv n2 = v3_norm2(n);
      double ilo;
      if (iv_def_pos(n2)) {
        iv h = v3_dot(w, n);
        iv ld = k_div(k_sqr(h), n2);
        ilo = iv_bad(ld) ? 0.0 : ld.lo;
      } else {
        ilo = 0.0;
      }
      if (inside) lo = ilo;
      else if (ilo < lo) lo = ilo;
      /* upper bound from a feasible interior point (midpoint of the clipped minimizer) */
      double sm = 0.5 * (lfmax(0.0, lfmin(1.0, ss.lo)) + lfmax(0.0, lfmin(1.0, ss.hi)));
      double tm = 0.5 * (lfmax(0.0, lfmin(1.0, tt.lo)) + lfmax(0.0, lfmin(1.0, tt.hi)));
      if (isfinite(sm) && isfinite(tm)) {
        iv S = iv_point(sm), T = iv_point(tm), d2 = iv_point(0.0);
        for (int i = 0; i < 3; i++) {
          iv p = k_add(a0[i], k_mul(S, u[i]));
          iv q = k_add(b0[i], k_mul(T, v[i]));
          d2 = k_add(d2, k_sqr(k_sub(p, q)));
        }
        if (!iv_bad(d2) && d2.hi < hi) hi = d2.hi;
      }
    }
  } else {
    /* det may be zero (parallel / degenerate / wide): guaranteed global lower bound from AABB separation */
    double blo = 0.0;
    for (int i = 0; i < 3; i++) {
      iv ha = k_hull(a0[i], a1[i]), hb = k_hull(b0[i], b1[i]);
      iv gap;
      if (ha.lo > hb.hi) gap = k_sub(ha, hb);
      else if (hb.lo > ha.hi) gap = k_sub(hb, ha);
      else continue;
      if (iv_bad(gap)) continue;
      iv g2 = k_sqr(gap);
      if (!iv_bad(g2) && g2.lo > blo) blo = g2.lo;
    }
    lo = blo;
  }
  if (lo < 0.0) lo = 0.0;
  if (is_nan(lo) || is_nan(hi)) return iv_invalid();
  if (lo > hi) lo = hi;
  return iv_mk(lo, hi);
}

/* ---------------- 2D segment-segment intersection ---------------- */

static inline iv cross2(iv ax, iv ay, iv bx, iv by) { return k_sub(k_mul(ax, by), k_mul(ay, bx)); }

static iv clamp01(iv t) {
  if (iv_bad(t)) return iv_mk(0.0, 1.0);
  double lo = lfmax(0.0, t.lo), hi = lfmin(1.0, t.hi);
  if (lo > hi) return iv_mk(0.0, 1.0);
  return iv_mk(lo, hi);
}

static int8_t k_segment_segment_intersect_2d(iv a0x, iv a0y, iv a1x, iv a1y,
                                            iv b0x, iv b0y, iv b1x, iv b1y,
                                            iv *ot, iv *ou) {
  *ot = iv_invalid(); *ou = iv_invalid();
  if (iv_bad(a0x) || iv_bad(a0y) || iv_bad(a1x) || iv_bad(a1y) ||
      iv_bad(b0x) || iv_bad(b0y) || iv_bad(b1x) || iv_bad(b1y)) return RF_INDETERMINATE;
  iv hax = k_hull(a0x, a1x), hay = k_hull(a0y, a1y), hbx = k_hull(b0x, b1x), hby = k_hull(b0y, b1y);
  if (hax.hi < hbx.lo || hbx.hi < hax.lo || hay.hi < hby.lo || hby.hi < hay.lo) return RF_DISJOINT;
  iv rx = k_sub(a1x, a0x), ry = k_sub(a1y, a0y);
  iv sx = k_sub(b1x, b0x), sy = k_sub(b1y, b0y);
  iv qx = k_sub(b0x, a0x), qy = k_sub(b0y, a0y);
  iv d = cross2(rx, ry, sx, sy);
  if (iv_no_zero(d)) {
    iv t = k_div(cross2(qx, qy, sx, sy), d);
    iv u = k_div(cross2(qx, qy, rx, ry), d);
    if (!iv_bad(t) && (t.hi < 0.0 || t.lo > 1.0)) return RF_DISJOINT;
    if (!iv_bad(u) && (u.hi < 0.0 || u.lo > 1.0)) return RF_DISJOINT;
    *ot = clamp01(t); *ou = clamp01(u);
    if (!iv_bad(t) && !iv_bad(u) && t.lo > 0.0 && t.hi < 1.0 && u.lo > 0.0 && u.hi < 1.0) return RF_INTERSECTS;
    return RF_INDETERMINATE;
  }
  /* parallel / collinear / degenerate: strict offset on one side of either supporting line */
  iv o1 = cross2(qx, qy, rx, ry);
  iv o2 = cross2(k_sub(b1x, a0x), k_sub(b1y, a0y), rx, ry);
  if ((iv_def_pos(o1) && iv_def_pos(o2)) || (iv_def_neg(o1) && iv_def_neg(o2))) return RF_DISJOINT;
  iv p1 = cross2(k_sub(a0x, b0x), k_sub(a0y, b0y), sx, sy);
  iv p2 = cross2(k_sub(a1x, b0x), k_sub(a1y, b0y), sx, sy);
  if ((iv_def_pos(p1) && iv_def_pos(p2)) || (iv_def_neg(p1) && iv_def_neg(p2))) return RF_DISJOINT;
  *ot = iv_mk(0.0, 1.0); *ou = iv_mk(0.0, 1.0);
  return RF_INDETERMINATE;
}

/* ---------------- triangle-triangle intersection (3D) ---------------- */

static int tri_plane_separated(const iv *p0, const iv *n, const iv *q0, const iv *q1, const iv *q2) {
  iv r0[3], r1[3], r2[3];
  v3_sub(q0, p0, r0); v3_sub(q1, p0, r1); v3_sub(q2, p0, r2);
  iv s0 = v3_dot(n, r0), s1 = v3_dot(n, r1), s2 = v3_dot(n, r2);
  return (iv_def_pos(s0) && iv_def_pos(s1) && iv_def_pos(s2)) ||
         (iv_def_neg(s0) && iv_def_neg(s1) && iv_def_neg(s2));
}

static int aabb_separated(const iv *a0, const iv *a1, const iv *a2, const iv *b0, const iv *b1, const iv *b2) {
  for (int i = 0; i < 3; i++) {
    iv ha = k_hull(k_hull(a0[i], a1[i]), a2[i]);
    iv hb = k_hull(k_hull(b0[i], b1[i]), b2[i]);
    if (!iv_bad(ha) && !iv_bad(hb) && (ha.hi < hb.lo || hb.hi < ha.lo)) return 1;
  }
  return 0;
}

/* Moller 1D interval of triangle (t0,t1,t2) along D.  mode 0: outer enclosure, mode 1: inner.
   Returns 1 if computed, 0 if not usable. */
static int tri_line_interval(const iv *t0, const iv *t1, const iv *t2, const iv *o, const iv *n,
                             const iv *D, int mode, double *lo, double *hi) {
  const iv *T[3] = {t0, t1, t2};
  iv d[3], p[3];
  for (int i = 0; i < 3; i++) {
    iv r[3]; v3_sub(T[i], o, r);
    d[i] = v3_dot(n, r);
    p[i] = v3_dot(D, T[i]);
    if (iv_bad(d[i]) || iv_bad(p[i]) || iv_nonfinite(d[i]) || iv_nonfinite(p[i])) return 0;
  }
  double mn = HUGE_VAL, mx = -HUGE_VAL;
  int cnt = 0;
  double imn = HUGE_VAL, imx = -HUGE_VAL;
  for (int i = 0; i < 3; i++) {
    int j = (i + 1) % 3;
    iv di = d[i], dj = d[j];
    if (mode == 0) {
      if (iv_has_zero(di)) { mn = lfmin(mn, p[i].lo); mx = lfmax(mx, p[i].hi); cnt++; }
      int may_cross = !((di.lo > 0.0 && dj.lo > 0.0) || (di.hi < 0.0 && dj.hi < 0.0));
      if (may_cross) {
        iv den = k_sub(di, dj);
        if (iv_no_zero(den)) {
          iv tt = k_div(di, den);
          if (!iv_bad(tt) && tt.hi >= 0.0 && tt.lo <= 1.0) {
            iv tc = clamp01(tt);
            iv q = k_add(p[i], k_mul(tc, k_sub(p[j], p[i])));
            if (!iv_bad(q)) { mn = lfmin(mn, q.lo); mx = lfmax(mx, q.hi); cnt++; }
          }
        } else {
          mn = lfmin(mn, lfmin(p[i].lo, p[j].lo)); mx = lfmax(mx, lfmax(p[i].hi, p[j].hi)); cnt++;
        }
      }
    } else {
      /* inner: edge definitely crosses (strict opposite signs) */
      if ((di.hi < 0.0 && dj.lo > 0.0) || (di.lo > 0.0 && dj.hi < 0.0)) {
        iv den = k_sub(di, dj);
        iv tt = k_div(di, den);
        if (iv_bad(tt)) return 0;
        iv q = k_add(p[i], k_mul(tt, k_sub(p[j], p[i])));
        if (iv_bad(q) || iv_nonfinite(q)) return 0;
        /* candidate lower endpoint <= q.lo? For inner, lower bound of segment must be >= true min:
           take q.hi as a value >= true point; upper endpoint candidate >= ... */
        imn = lfmin(imn, q.hi);   /* >= min of true points if this is the min point? see below */
        imx = lfmax(imx, q.lo);
        cnt++;
      } else if (iv_has_zero(di)) {
        return 0; /* vertex possibly on plane: skip inner test */
      }
    }
  }
  if (cnt < 1) return 0;
  if (mode == 0) {
    if (cnt < 1 || mn > mx) return 0;
    *lo = mn; *hi = mx;
  } else {
    *lo = imn; *hi = imx;
  }
  return 1;
}

static int8_t k_triangle_triangle_intersect(const iv *a0, const iv *a1, const iv *a2,
                                            const iv *b0, const iv *b1, const iv *b2) {
  const iv *all[6] = {a0, a1, a2, b0, b1, b2};
  for (int k = 0; k < 6; k++) for (int i = 0; i < 3; i++) if (iv_bad(all[k][i])) return RF_INDETERMINATE;
  if (aabb_separated(a0, a1, a2, b0, b1, b2)) return RF_DISJOINT;
  iv ea1[3], ea2[3], eb1[3], eb2[3], nA[3], nB[3];
  v3_sub(a1, a0, ea1); v3_sub(a2, a0, ea2); v3_cross(ea1, ea2, nA);
  v3_sub(b1, b0, eb1); v3_sub(b2, b0, eb2); v3_cross(eb1, eb2, nB);
  if (tri_plane_separated(a0, nA, b0, b1, b2)) return RF_DISJOINT;
  if (tri_plane_separated(b0, nB, a0, a1, a2)) return RF_DISJOINT;

  /* six edge-triangle tests */
  const iv *EA[3][2] = {{a0, a1}, {a1, a2}, {a2, a0}};
  const iv *EB[3][2] = {{b0, b1}, {b1, b2}, {b2, b0}};
  int all_disjoint = 1;
  for (int e = 0; e < 3; e++) {
    iv t;
    const iv *p0 = EA[e][0], *p1 = EA[e][1];
    iv dx = k_sub(p1[0], p0[0]), dy = k_sub(p1[1], p0[1]), dz = k_sub(p1[2], p0[2]);
    int8_t c = k_ray_or_seg_tri_intersect(0, p0[0], p0[1], p0[2], dx, dy, dz,
                                         b0[0], b0[1], b0[2], b1[0], b1[1], b1[2], b2[0], b2[1], b2[2], &t);
    if (c == RF_INTERSECTS) return RF_INTERSECTS;
    if (c != RF_DISJOINT) all_disjoint = 0;
    p0 = EB[e][0]; p1 = EB[e][1];
    dx = k_sub(p1[0], p0[0]); dy = k_sub(p1[1], p0[1]); dz = k_sub(p1[2], p0[2]);
    c = k_ray_or_seg_tri_intersect(0, p0[0], p0[1], p0[2], dx, dy, dz,
                                   a0[0], a0[1], a0[2], a1[0], a1[1], a1[2], a2[0], a2[1], a2[2], &t);
    if (c == RF_INTERSECTS) return RF_INTERSECTS;
    if (c != RF_DISJOINT) all_disjoint = 0;
  }
  if (all_disjoint) return RF_DISJOINT;

  iv D[3]; v3_cross(nA, nB, D);
  if (v3_def_nonzero(nA) && v3_def_nonzero(nB) && v3_def_nonzero(D)) {
    double alo, ahi, blo, bhi;
    if (tri_line_interval(a0, a1, a2, b0, nB, D, 0, &alo, &ahi) &&
        tri_line_interval(b0, b1, b2, a0, nA, D, 0, &blo, &bhi)) {
      if (ahi < blo || bhi < alo) return RF_DISJOINT;
    }
    double ail, aih, bil, bih;
    if (tri_line_interval(a0, a1, a2, b0, nB, D, 1, &ail, &aih) &&
        tri_line_interval(b0, b1, b2, a0, nA, D, 1, &bil, &bih)) {
      if (ail < bih && bil < aih) return RF_INTERSECTS;
    }
  }
  return RF_INDETERMINATE;
}

/* ---------------- small interval linear solves ---------------- */

/* Returns 1 ok, 0 if singular / invalid / non-finite (-> None / invalid). */
static int k_solve2x2(const iv *A, const iv *b, iv *x) {
  for (int i = 0; i < 4; i++) if (iv_bad(A[i]) || iv_nonfinite(A[i])) return 0;
  for (int i = 0; i < 2; i++) if (iv_bad(b[i]) || iv_nonfinite(b[i])) return 0;
  iv det = k_sub(k_mul(A[0], A[3]), k_mul(A[1], A[2]));
  if (!iv_no_zero(det) || iv_nonfinite(det)) return 0;
  iv xc0 = k_div(k_sub(k_mul(A[3], b[0]), k_mul(A[1], b[1])), det);
  iv xc1 = k_div(k_sub(k_mul(A[0], b[1]), k_mul(A[2], b[0])), det);
  if (iv_bad(xc0) || iv_bad(xc1)) return 0;
  x[0] = xc0; x[1] = xc1;
  if (iv_nonfinite(xc0) || iv_nonfinite(xc1)) return 1;
  double m0 = k_mid(xc0), m1 = k_mid(xc1);
  if (!isfinite(m0) || !isfinite(m1)) return 1;
  iv X0 = iv_point(m0), X1 = iv_point(m1);
  iv r0 = k_sub(b[0], k_add(k_mul(A[0], X0), k_mul(A[1], X1)));
  iv r1 = k_sub(b[1], k_add(k_mul(A[2], X0), k_mul(A[3], X1)));
  iv y0 = k_div(k_sub(k_mul(A[3], r0), k_mul(A[1], r1)), det);
  iv y1 = k_div(k_sub(k_mul(A[0], r1), k_mul(A[2], r0)), det);
  iv z0 = k_add(X0, y0), z1 = k_add(X1, y1);
  if (!iv_bad(z0)) x[0] = k_intersect(xc0, z0);
  if (!iv_bad(z1)) x[1] = k_intersect(xc1, z1);
  return 1;
}

static void m3_adj(const iv *A, iv *J) {
  /* A row-major; J = adjugate (row-major) */
  J[0] = k_sub(k_mul(A[4], A[8]), k_mul(A[5], A[7]));
  J[1] = k_sub(k_mul(A[2], A[7]), k_mul(A[1], A[8]));
  J[2] = k_sub(k_mul(A[1], A[5]), k_mul(A[2], A[4]));
  J[3] = k_sub(k_mul(A[5], A[6]), k_mul(A[3], A[8]));
  J[4] = k_sub(k_mul(A[0], A[8]), k_mul(A[2], A[6]));
  J[5] = k_sub(k_mul(A[2], A[3]), k_mul(A[0], A[5]));
  J[6] = k_sub(k_mul(A[3], A[7]), k_mul(A[4], A[6]));
  J[7] = k_sub(k_mul(A[1], A[6]), k_mul(A[0], A[7]));
  J[8] = k_sub(k_mul(A[0], A[4]), k_mul(A[1], A[3]));
}

static void m3_apply(const iv *J, const iv *v, iv det, iv *out) {
  for (int i = 0; i < 3; i++)
    out[i] = k_div(k_add(k_add(k_mul(J[3*i], v[0]), k_mul(J[3*i+1], v[1])), k_mul(J[3*i+2], v[2])), det);
}

static int k_solve3x3(const iv *A, const iv *b, iv *x) {
  for (int i = 0; i < 9; i++) if (iv_bad(A[i]) || iv_nonfinite(A[i])) return 0;
  for (int i = 0; i < 3; i++) if (iv_bad(b[i]) || iv_nonfinite(b[i])) return 0;
  iv J[9];
  m3_adj(A, J);
  iv det = k_add(k_add(k_mul(A[0], J[0]), k_mul(A[1], J[3])), k_mul(A[2], J[6]));
  if (!iv_no_zero(det) || iv_nonfinite(det)) return 0;
  iv xc[3];
  m3_apply(J, b, det, xc);
  for (int i = 0; i < 3; i++) { if (iv_bad(xc[i])) return 0; x[i] = xc[i]; }
  for (int i = 0; i < 3; i++) if (iv_nonfinite(xc[i])) return 1;
  iv X[3];
  for (int i = 0; i < 3; i++) { double m = k_mid(xc[i]); if (!isfinite(m)) return 1; X[i] = iv_point(m); }
  iv r[3];
  for (int i = 0; i < 3; i++)
    r[i] = k_sub(b[i], k_add(k_add(k_mul(A[3*i], X[0]), k_mul(A[3*i+1], X[1])), k_mul(A[3*i+2], X[2])));
  iv y[3];
  m3_apply(J, r, det, y);
  for (int i = 0; i < 3; i++) {
    iv z = k_add(X[i], y[i]);
    if (!iv_bad(z)) { iv it = k_intersect(xc[i], z); if (!iv_bad(it)) x[i] = it; }
  }
  return 1;
}

/* ---- Phase 3 Python entry points ---- */

static int p3_get_ivs(PyObject *args, int n, iv *v) {
  if (PyTuple_GET_SIZE(args) != n) { PyErr_Format(PyExc_TypeError, "expected %d interval arguments", n); return -1; }
  for (int i = 0; i < n; i++) if (!need_iv(PyTuple_GET_ITEM(args, i), &v[i])) return -1;
  return 0;
}

static PyObject *py_k_tri_tri(PyObject *mod, PyObject *args) {
  (void)mod; iv v[18];
  if (p3_get_ivs(args, 18, v) < 0) return NULL;
  const iv *p[6]; iv pts[6][3];
  for (int k = 0; k < 6; k++) { for (int i = 0; i < 3; i++) pts[k][i] = v[3*k+i]; p[k] = pts[k]; }
  return PyLong_FromLong(k_triangle_triangle_intersect(p[0], p[1], p[2], p[3], p[4], p[5]));
}

static PyObject *py_k_ss2d(PyObject *mod, PyObject *args) {
  (void)mod; iv v[8];
  if (p3_get_ivs(args, 8, v) < 0) return NULL;
  iv t, u;
  int8_t c = k_segment_segment_intersect_2d(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], &t, &u);
  if (c == RF_DISJOINT) return Py_BuildValue("(iOO)", (int)c, Py_None, Py_None);
  return Py_BuildValue("(iNN)", (int)c, iv_box(t), iv_box(u));
}

static PyObject *py_k_ss_dist2(PyObject *mod, PyObject *args) {
  (void)mod; iv v[12];
  if (p3_get_ivs(args, 12, v) < 0) return NULL;
  return iv_box(k_segment_segment_dist2(v, v + 3, v + 6, v + 9));
}

static PyObject *solve_result(int n, int ok, const iv *x) {
  if (!ok) Py_RETURN_NONE;
  PyObject *t = PyTuple_New(n);
  if (!t) return NULL;
  for (int i = 0; i < n; i++) {
    PyObject *o = iv_box(x[i]);
    if (!o) { Py_DECREF(t); return NULL; }
    PyTuple_SET_ITEM(t, i, o);
  }
  return t;
}

static PyObject *py_k_solve2x2(PyObject *mod, PyObject *args) {
  (void)mod; iv v[6], x[2];
  if (p3_get_ivs(args, 6, v) < 0) return NULL;
  int ok = k_solve2x2(v, v + 4, x);
  return solve_result(2, ok, x);
}

static PyObject *py_k_solve3x3(PyObject *mod, PyObject *args) {
  (void)mod; iv v[12], x[3];
  if (p3_get_ivs(args, 12, v) < 0) return NULL;
  int ok = k_solve3x3(v, v + 9, x);
  return solve_result(3, ok, x);
}

/* Generic batch acquisition: nin float64 inputs, outputs described by kinds.
   out_kind: 'd' float64 writable, 'b' int8 writable, 'n' None allowed (optional).
   Returns n, or -1 with error. */
static int p3_batch_acquire(PyObject *args, int nin, const char *out_kinds, int nout, mbufs *B,
                            const double **in, Py_ssize_t *st, Py_ssize_t *nout_len) {
  Py_ssize_t n = -1;
  for (int j = 0; j < nout; j++) {
    PyObject *o = PyTuple_GET_ITEM(args, nin + j);
    if (o == Py_None) {
      if (out_kinds[j] == 'n') continue;
      PyErr_SetString(PyExc_TypeError, "missing output buffer"); return -1;
    }
    char kind = out_kinds[j] == 'n' ? 'd' : out_kinds[j];
    if (kind == 'b') {
      if (get_i8_buf(o, &B->v[nin + j], 1, "out_label") < 0) return -1;
      B->got[nin + j] = 1;
      if (n < 0) n = B->v[nin + j].len;
      else if (B->v[nin + j].len != n) { PyErr_SetString(PyExc_ValueError, "output buffers must have the same length"); return -1; }
    } else {
      if (get_buf(o, &B->v[nin + j], 1, "output") < 0) return -1;
      B->got[nin + j] = 1;
      if (n < 0) n = B->v[nin + j].len / 8;
      else if (B->v[nin + j].len / 8 != n) { PyErr_SetString(PyExc_ValueError, "output buffers must have the same length"); return -1; }
    }
  }
  if (n < 0) {
    /* no fixed output: infer from inputs (max length) */
    n = 0;
    for (int i = 0; i < nin; i++) {
      Py_buffer v;
      if (get_buf(PyTuple_GET_ITEM(args, i), &v, 0, "input") < 0) return -1;
      Py_ssize_t m = v.len / 8;
      PyBuffer_Release(&v);
      if (m > n) n = m;
    }
  }
  *nout_len = n;
  if (acquire_f64_inputs(args, nin, n, B, in, st) < 0) return -1;
  if (check_rn_or_err(n) < 0) return -1;
  return 0;
}

static void p3_load(const double **in, const Py_ssize_t *st, Py_ssize_t i, int cnt, iv *v) {
  for (int k = 0; k < cnt; k++) v[k] = iv_mk(in[2*k][i*st[2*k]], in[2*k+1][i*st[2*k+1]]);
}

/* _batch_triangle_triangle_intersect(36 inputs, out_label) */
static PyObject *py_batch_tri_tri(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 37) { PyErr_SetString(PyExc_TypeError, "_batch_triangle_triangle_intersect expects 37 arguments"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 37;
  const double *in[36]; Py_ssize_t st[36], n;
  if (p3_batch_acquire(args, 36, "b", 1, &B, in, st, &n) < 0) { release_m(&B); return NULL; }
  int8_t *lab = (int8_t *)B.v[36].buf;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv v[18]; p3_load(in, st, i, 18, v);
    iv pts[6][3];
    for (int k = 0; k < 6; k++) for (int c = 0; c < 3; c++) pts[k][c] = v[3*k+c];
    lab[i] = k_triangle_triangle_intersect(pts[0], pts[1], pts[2], pts[3], pts[4], pts[5]);
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(0);
}

/* _batch_segment_segment_intersect_2d(16 inputs, out_label, out_t_lo|None, out_t_hi, out_u_lo, out_u_hi) */
static PyObject *py_batch_ss2d(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 21) { PyErr_SetString(PyExc_TypeError, "_batch_segment_segment_intersect_2d expects 21 arguments"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 21;
  const double *in[16]; Py_ssize_t st[16], n;
  if (p3_batch_acquire(args, 16, "bnnnn", 5, &B, in, st, &n) < 0) { release_m(&B); return NULL; }
  int8_t *lab = (int8_t *)B.v[16].buf;
  double *tl = NULL, *th = NULL, *ul = NULL, *uh = NULL;
  if (B.got[17]) { tl = B.v[17].buf; th = B.v[18].buf; ul = B.v[19].buf; uh = B.v[20].buf; }
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv v[8]; p3_load(in, st, i, 8, v);
    iv t, u;
    int8_t c = k_segment_segment_intersect_2d(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], &t, &u);
    lab[i] = c;
    if (tl) { t = canon(t); u = canon(u); tl[i] = t.lo; th[i] = t.hi; ul[i] = u.lo; uh[i] = u.hi; }
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(0);
}

/* _batch_segment_segment_dist2(24 inputs, out_lo, out_hi) */
static PyObject *py_batch_ss_dist2(PyObject *mod, PyObject *args) {
  (void)mod;
  if (PyTuple_GET_SIZE(args) != 26) { PyErr_SetString(PyExc_TypeError, "_batch_segment_segment_dist2 expects 26 arguments"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = 26;
  const double *in[24]; Py_ssize_t st[24], n;
  if (p3_batch_acquire(args, 24, "dd", 2, &B, in, st, &n) < 0) { release_m(&B); return NULL; }
  double *rlo = B.v[24].buf, *rhi = B.v[25].buf;
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv v[12]; int in_bad = 0; p3_load(in, st, i, 12, v);
    for (int k = 0; k < 12; k++) if (iv_bad(v[k])) in_bad = 1;
    iv r = canon(k_segment_segment_dist2(v, v + 3, v + 6, v + 9));
    if (iv_bad(r) && !in_bad) bad++;
    rlo[i] = r.lo; rhi[i] = r.hi;
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

static PyObject *p3_batch_solve(PyObject *args, int dim) {
  int nin = dim == 2 ? 12 : 24;
  int nout = 2 * dim;
  if (PyTuple_GET_SIZE(args) != nin + nout) { PyErr_SetString(PyExc_TypeError, "bad argument count for batch solve"); return NULL; }
  mbufs B; memset(&B, 0, sizeof B); B.count = nin + nout;
  const double *in[24]; Py_ssize_t st[24], n;
  if (p3_batch_acquire(args, nin, "dddddd", nout, &B, in, st, &n) < 0) { release_m(&B); return NULL; }
  double *o[6];
  for (int j = 0; j < nout; j++) o[j] = B.v[nin + j].buf;
  Py_ssize_t bad = 0;
  PyThreadState *ts = (n >= g_gil_threshold) ? PyEval_SaveThread() : NULL;
  for (Py_ssize_t i = 0; i < n; i++) {
    iv v[12], x[3];
    p3_load(in, st, i, nin / 2, v);
    int ok = dim == 2 ? k_solve2x2(v, v + 4, x) : k_solve3x3(v, v + 9, x);
    if (!ok) {
      bad++;
      for (int j = 0; j < dim; j++) { x[j] = iv_invalid(); }
    }
    for (int j = 0; j < dim; j++) { iv r = canon(x[j]); o[2*j][i] = r.lo; o[2*j+1][i] = r.hi; }
  }
  if (ts) PyEval_RestoreThread(ts);
  release_m(&B);
  return PyLong_FromSsize_t(bad);
}

static PyObject *py_batch_solve2x2(PyObject *mod, PyObject *args) { (void)mod; return p3_batch_solve(args, 2); }
static PyObject *py_batch_solve3x3(PyObject *mod, PyObject *args) { (void)mod; return p3_batch_solve(args, 3); }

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
  {"_atan2", py_k_atan2, METH_VARARGS, NULL},
  {"_hypot", py_k_hypot, METH_VARARGS, NULL},
  {"_point_segment_dist2", py_k_point_segment_dist2, METH_VARARGS, NULL},
  {"_point_triangle_dist2", py_k_point_triangle_dist2, METH_VARARGS, NULL},
  {"_segment_triangle_intersect", py_k_seg_tri_intersect, METH_VARARGS, NULL},
  {"_ray_triangle_intersect", py_k_ray_tri_intersect, METH_VARARGS, NULL},
  {"_batch_norm2", py_batch_norm2, METH_VARARGS, NULL},
  {"_batch_hypot3", py_batch_hypot3, METH_VARARGS, NULL},
  {"_batch_det3x3", py_batch_det3x3, METH_VARARGS, NULL},
  {"_batch_sum", py_batch_sum, METH_VARARGS, NULL},
  {"_centered_form", py_centered_form, METH_VARARGS, NULL},
  {"_triangle_triangle_intersect", py_k_tri_tri, METH_VARARGS, NULL},
  {"_segment_segment_intersect_2d", py_k_ss2d, METH_VARARGS, NULL},
  {"_segment_segment_dist2", py_k_ss_dist2, METH_VARARGS, NULL},
  {"_solve2x2", py_k_solve2x2, METH_VARARGS, NULL},
  {"_solve3x3", py_k_solve3x3, METH_VARARGS, NULL},
  {"_batch_triangle_triangle_intersect", py_batch_tri_tri, METH_VARARGS, NULL},
  {"_batch_segment_segment_intersect_2d", py_batch_ss2d, METH_VARARGS, NULL},
  {"_batch_segment_segment_dist2", py_batch_ss_dist2, METH_VARARGS, NULL},
  {"_batch_solve2x2", py_batch_solve2x2, METH_VARARGS, NULL},
  {"_batch_solve3x3", py_batch_solve3x3, METH_VARARGS, NULL},
  {"_batch_point_segment_dist2", py_batch_point_segment_dist2, METH_VARARGS, NULL},
  {"_batch_point_triangle_dist2", py_batch_point_triangle_dist2, METH_VARARGS, NULL},
  {"_batch_segment_triangle_intersect", py_batch_segment_triangle_intersect, METH_VARARGS, NULL},
  {"_batch_ray_triangle_intersect", py_batch_ray_triangle_intersect, METH_VARARGS, NULL},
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
