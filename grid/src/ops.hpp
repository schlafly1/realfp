/* realfp-grid: interval operations, templated over a directed-rounding policy P.
   They mirror realfp's checker (RealFPMathlib/c/grid_tape.c, i.e. Interval64.add / mul / pown /
   inv / sqrtI ...) operation by operation. With an exact policy (CUDA __dadd_rd..., or realfp's
   iv64r_* RN+error kernels on the CPU) the results are bit-identical to the checker's, so a
   certificate found in fp64 is accepted by the checker. With fp32 the enclosures are sound but
   wider; a box accepted in fp32 is (except in degenerate cases such as sqrt of an interval that
   is negative in fp64 but not in fp32) accepted in fp64 too. Nothing here is trusted: every
   certificate is re-checked by Lean (native_decide + the C checker). */
#pragma once
#ifdef __CUDACC_RTC__
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef unsigned char uint8_t;
#else
#include <stdint.h>
#endif
#ifdef __CUDACC__
#define HD __host__ __device__ __forceinline__
#else
#define HD inline
#endif

template <class T> struct IVT { T lo, hi; };
/* the JIT source (gpu.cu, jit_source) defines it as the problem's d */
#ifndef RFG_MAXD_OPS
#define RFG_MAXD_OPS 32
#endif

template <class T> HD bool isn_(T x) { return x != x; }
template <class T> HD bool isinf_(T x) { return x - x != x - x && x == x; }

template <class P> HD IVT<typename P::T> iv_invalid() {
  typename P::T n = P::nan(); IVT<typename P::T> r = {n, n}; return r;
}
template <class P> HD IVT<typename P::T> iv_whole() {
  IVT<typename P::T> r = {-P::inf(), P::inf()}; return r;
}
template <class T> HD bool anynan(IVT<T> a, IVT<T> b) {
  return isn_(a.lo) || isn_(a.hi) || isn_(b.lo) || isn_(b.hi);
}
template <class P> HD IVT<typename P::T> iv_add(IVT<typename P::T> a, IVT<typename P::T> b) {
  if (anynan(a, b)) return iv_invalid<P>();
  IVT<typename P::T> r = {P::add_d(a.lo, b.lo), P::add_u(a.hi, b.hi)}; return r;
}
template <class P> HD IVT<typename P::T> iv_sub(IVT<typename P::T> a, IVT<typename P::T> b) {
  if (anynan(a, b)) return iv_invalid<P>();
  IVT<typename P::T> r = {P::sub_d(a.lo, b.hi), P::sub_u(a.hi, b.lo)}; return r;
}
template <class P> HD void acc_corner(typename P::T x, typename P::T y, typename P::T &lo,
                                      typename P::T &hi, int &got) {
  if ((x == 0 && isinf_(y)) || (y == 0 && isinf_(x))) return;
  typename P::T d = P::mul_d(x, y), u = P::mul_u(x, y);
  if (isn_(d) || isn_(u)) return;
  if (!got) { lo = d; hi = u; got = 1; return; }
  lo = (d < lo) ? d : lo;
  hi = (u > hi) ? u : hi;
}
template <class P> HD IVT<typename P::T> iv_mul(IVT<typename P::T> a, IVT<typename P::T> b) {
  if (anynan(a, b)) return iv_invalid<P>();
  typename P::T lo = 0, hi = 0; int got = 0;
  acc_corner<P>(a.lo, b.lo, lo, hi, got);
  acc_corner<P>(a.lo, b.hi, lo, hi, got);
  acc_corner<P>(a.hi, b.lo, lo, hi, got);
  acc_corner<P>(a.hi, b.hi, lo, hi, got);
  if (!got) return iv_whole<P>();
  IVT<typename P::T> r = {lo, hi}; return r;
}
template <class T> HD IVT<T> iv_neg(IVT<T> a) { IVT<T> r = {-a.hi, -a.lo}; return r; }
template <class T> HD T fmax_l(T x, T y) { return (x > y) ? x : y; }
template <class T> HD T fmin_l(T x, T y) { return (x < y) ? x : y; }
template <class P> HD IVT<typename P::T> iv_abs(IVT<typename P::T> a) {
  typedef typename P::T T;
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  if (0 <= a.lo) return a;
  if (a.hi <= 0) { IVT<T> r = {-a.hi, -a.lo}; return r; }
  IVT<T> r = {(T)0, fmax_l(-a.lo, a.hi)}; return r;
}
template <class P> HD IVT<typename P::T> iv_square(IVT<typename P::T> a) {
  typedef typename P::T T;
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  if (0 <= a.lo) { IVT<T> r = {P::mul_d(a.lo, a.lo), P::mul_u(a.hi, a.hi)}; return r; }
  if (a.hi <= 0) { IVT<T> r = {P::mul_d(a.hi, a.hi), P::mul_u(a.lo, a.lo)}; return r; }
  IVT<T> r = {(T)0, fmax_l(P::mul_u(a.lo, a.lo), P::mul_u(a.hi, a.hi))}; return r;
}
template <class P> HD IVT<typename P::T> iv_ipow(IVT<typename P::T> b, uint32_t e) {
  typedef typename P::T T;
  IVT<T> acc = {(T)1, (T)1};
  for (int fuel = 64; fuel > 0; fuel--) {
    if (e == 0) return acc;
    IVT<T> nb = iv_square<P>(b);
    if (e % 2 == 1) acc = iv_mul<P>(acc, b);
    b = nb; e /= 2;
  }
  if (e == 0) return acc;
  return iv_whole<P>();
}
template <class P> HD typename P::T pow_lo(typename P::T f, uint32_t n) {
  if (isinf_(f)) return f; IVT<typename P::T> p = {f, f}; return iv_ipow<P>(p, n).lo;
}
template <class P> HD typename P::T pow_hi(typename P::T f, uint32_t n) {
  if (isinf_(f)) return f; IVT<typename P::T> p = {f, f}; return iv_ipow<P>(p, n).hi;
}
template <class P> HD IVT<typename P::T> iv_pown(IVT<typename P::T> a, uint32_t n) {
  typedef typename P::T T;
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  if (n == 0) { IVT<T> r = {(T)1, (T)1}; return r; }
  if (n % 2 == 1) { IVT<T> r = {pow_lo<P>(a.lo, n), pow_hi<P>(a.hi, n)}; return r; }
  IVT<T> b = iv_abs<P>(a);
  IVT<T> r = {pow_lo<P>(b.lo, n), pow_hi<P>(b.hi, n)}; return r;
}
template <class T> HD bool contains_zero(IVT<T> a) {
  return !(isn_(a.lo) || isn_(a.hi)) && a.lo <= 0 && 0 <= a.hi;
}
template <class P> HD IVT<typename P::T> iv_inv(IVT<typename P::T> a) {
  typedef typename P::T T;
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  if (contains_zero(a)) return iv_whole<P>();
  IVT<T> r = {P::div_d((T)1, a.hi), P::div_u((T)1, a.lo)}; return r;
}
template <class P> HD IVT<typename P::T> iv_sqrt(IVT<typename P::T> a) {
  typedef typename P::T T;
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  if (a.hi < 0) return iv_invalid<P>();
  T l = (a.lo < 0) ? (T)0 : a.lo;
  IVT<T> r = {P::sqrt_d(l), P::sqrt_u(a.hi)}; return r;
}
template <class T> HD IVT<T> iv_hull(IVT<T> a, IVT<T> b) {
  if (isn_(a.lo) || isn_(a.hi)) return b;
  if (isn_(b.lo) || isn_(b.hi)) return a;
  IVT<T> r = {fmin_l(a.lo, b.lo), fmax_l(a.hi, b.hi)}; return r;
}
template <class P> HD IVT<typename P::T> iv_sqrtI(IVT<typename P::T> a) {
  typedef typename P::T T;
  if (a.lo < 0) { IVT<T> z = {(T)0, (T)0}; return iv_hull(z, iv_sqrt<P>(a)); }
  return iv_sqrt<P>(a);
}

/* ---- elementary functions (tape op 9 fn k, 10 abs, 11 inv, 12 atan2) ----

   Not mirrored bit for bit: the checker calls CORE-MATH with directed rounding (correctly
   rounded) and realfp's interval logic; here P::f(k, x) is the hardware/libm function rounded to
   nearest, whose documented error is at most 2 ulp in binary64 (CUDA Math API, glibc) and 4 ulp in
   binary32 (CUDA), and P::dn / P::up step the result outward by P::PAD ulps (4 / 6). The interval
   logic below is at least as wide as the checker's (critical points and poles of sin, cos, tan
   are included with a margin), so a box accepted here is normally accepted by the checker. That
   is only a matter of efficiency: the checker decides. */
enum { FN_EXP, FN_LOG, FN_SIN, FN_COS, FN_ATAN, FN_SINH, FN_COSH, FN_TANH, FN_LOG2, FN_LOG10,
       FN_TAN, FN_ASIN, FN_ACOS, FN_MATAN };

/* f(x) enclosed: [dn(f x), up(f x)] */
template <class P> HD typename P::T fd(int k, typename P::T x) { return P::dn(P::f(k, x)); }
template <class P> HD typename P::T fu(int k, typename P::T x) { return P::up(P::f(k, x)); }

/* increasing function on the whole line */
template <class P> HD IVT<typename P::T> iv_incr(int k, IVT<typename P::T> a) {
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  IVT<typename P::T> r = {fd<P>(k, a.lo), fu<P>(k, a.hi)}; return r;
}
/* log, log2, log10 (KF.logI / logBI: whole unless lo > 0) */
template <class P> HD IVT<typename P::T> iv_logk(int k, IVT<typename P::T> a) {
  typedef typename P::T T;
  if (!(0 < a.lo)) return iv_whole<P>();
  if (isn_(a.hi)) return iv_invalid<P>();
  T hi;
  if (isinf_(a.hi)) { if (a.hi > 0) hi = P::inf(); else return iv_invalid<P>(); }
  else if (a.hi > 0) hi = fu<P>(k, a.hi);
  else if (a.hi == 0) hi = -P::inf();
  else return iv_invalid<P>();
  T lo = isinf_(a.lo) ? P::dn(P::inf()) : fd<P>(k, a.lo);
  IVT<T> r = {lo, hi}; return r;
}
/* Is [lo, hi] free of points ≡ c·π/2 (mod 2π), with a margin? Conservative: false if unsure. */
template <class P> HD bool avoids_m(typename P::T lo, typename P::T hi, int c) {
  typedef typename P::T T;
  if (!(P::abs_(lo) <= P::TRIG_MAX && P::abs_(hi) <= P::TRIG_MAX)) return false;
  T u1 = (lo * P::TWO_OVER_PI - (T)c) * (T)0.25 - P::TRIG_M;
  T u2 = (hi * P::TWO_OVER_PI - (T)c) * (T)0.25 + P::TRIG_M;
  return P::floor_(u1) == P::floor_(u2);
}
template <class P> HD IVT<typename P::T> iv_sincos(bool cosine, IVT<typename P::T> a) {
  typedef typename P::T T;
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  IVT<T> r = {P::dn((T)-1), P::up((T)1)};
  if (isinf_(a.lo) || isinf_(a.hi)) return r;
  int k = cosine ? FN_COS : FN_SIN;
  if (avoids_m<P>(a.lo, a.hi, cosine ? 2 : 3)) r.lo = fmin_l(fd<P>(k, a.lo), fd<P>(k, a.hi));
  if (avoids_m<P>(a.lo, a.hi, cosine ? 0 : 1)) r.hi = fmax_l(fu<P>(k, a.lo), fu<P>(k, a.hi));
  return r;
}
/* tan: increasing between poles at π/2 + kπ */
template <class P> HD IVT<typename P::T> iv_tan(IVT<typename P::T> a) {
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  if (isinf_(a.lo) || isinf_(a.hi) || !(avoids_m<P>(a.lo, a.hi, 1) && avoids_m<P>(a.lo, a.hi, 3)))
    return iv_whole<P>();
  IVT<typename P::T> r = {fd<P>(FN_TAN, a.lo), fu<P>(FN_TAN, a.hi)}; return r;
}
/* cosh: decreasing then increasing, minimum 1 at 0 */
template <class P> HD IVT<typename P::T> iv_cosh(IVT<typename P::T> a) {
  typedef typename P::T T;
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  if (0 <= a.lo) { IVT<T> r = {fd<P>(FN_COSH, a.lo), fu<P>(FN_COSH, a.hi)}; return r; }
  if (a.hi <= 0) { IVT<T> r = {fd<P>(FN_COSH, a.hi), fu<P>(FN_COSH, a.lo)}; return r; }
  IVT<T> r = {P::dn((T)1), fmax_l(fu<P>(FN_COSH, a.lo), fu<P>(FN_COSH, a.hi))}; return r;
}
/* asin (increasing), acos (decreasing), clamped to [-1, 1] as Mathlib's arcsin / arccos */
template <class P> HD typename P::T clamp1(typename P::T x) { return x < -1 ? -1 : (x > 1 ? 1 : x); }
template <class P> HD IVT<typename P::T> iv_asin(IVT<typename P::T> a) {
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  IVT<typename P::T> r = {fd<P>(FN_ASIN, clamp1<P>(a.lo)), fu<P>(FN_ASIN, clamp1<P>(a.hi))}; return r;
}
template <class P> HD IVT<typename P::T> iv_acos(IVT<typename P::T> a) {
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  IVT<typename P::T> r = {fd<P>(FN_ACOS, clamp1<P>(a.hi)), fu<P>(FN_ACOS, clamp1<P>(a.lo))}; return r;
}
/* matan (Flyspeck): arctan(√x)/√x (x > 0), 1 (x = 0), artanh(√-x)/√-x (-1 < x < 0); decreasing on
   (-1, ∞), so [matan hi, matan lo] (lower bound 0 at hi = +∞), the whole line unless lo > -1, as
   the checker's KF.matanK. The point values are computed in P::T (series for |x| <= 1/8, else
   libm atan / log) and widened relatively by MATAN_K eps (more near -1, where the checker's
   enclosure of log((1+s)/(1-s)) widens like eps/(1+x)), so that they contain the checker's. */
template <class P> HD typename P::T matan_pt(typename P::T x) {
  typedef typename P::T T;
  if (x <= (T)0.125 && x >= (T)-0.125) {
    T y = 0;
    for (int k = 17; k >= 0; k--) y = ((k % 2) ? (T)-1 : (T)1) / (T)(2 * k + 1) + x * y;
    return y;
  }
  if (x > 0) { T s = P::sqrt_d(x); return P::f(FN_ATAN, s) / s; }
  T s = P::sqrt_d(-x);
  return P::f(FN_LOG, (1 + s) / (1 - s)) / (2 * s);
}
template <class P> HD typename P::T matan_rel(typename P::T x) {
  typedef typename P::T T;
  T eps = sizeof(T) == 4 ? (T)1.1920929e-7 : (T)2.220446049250313e-16;
  T k = (T)64;
  if (x < (T)-0.5) k += (T)16 / (1 + x);
  return k * eps;
}
template <class P> HD IVT<typename P::T> iv_matan(IVT<typename P::T> a) {
  typedef typename P::T T;
  if (isn_(a.lo) || isn_(a.hi)) return iv_invalid<P>();
  if (!(a.lo > (T)-1) || isinf_(a.lo)) return iv_whole<P>();
  T u = matan_pt<P>(a.lo);
  IVT<T> r;
  r.hi = P::mul_u(u, 1 + matan_rel<P>(a.lo));
  if (isinf_(a.hi)) r.lo = 0;
  else {
    T l = matan_pt<P>(a.hi);
    r.lo = P::mul_d(l, 1 - matan_rel<P>(a.hi));
    if (r.lo < 0) r.lo = 0;
  }
  if (isn_(r.lo) || isn_(r.hi)) return iv_whole<P>();
  return r;
}
template <class P> HD IVT<typename P::T> iv_fn(uint32_t k, IVT<typename P::T> a) {
  switch (k) {
    case FN_EXP: case FN_ATAN: case FN_SINH: case FN_TANH: return iv_incr<P>((int)k, a);
    case FN_LOG: case FN_LOG2: case FN_LOG10: return iv_logk<P>((int)k, a);
    case FN_SIN: return iv_sincos<P>(false, a);
    case FN_COS: return iv_sincos<P>(true, a);
    case FN_COSH: return iv_cosh<P>(a);
    case FN_TAN: return iv_tan<P>(a);
    case FN_ASIN: return iv_asin<P>(a);
    case FN_ACOS: return iv_acos<P>(a);
    case FN_MATAN: return iv_matan<P>(a);
    default: return iv_whole<P>();
  }
}
/* atan2 y x as KF.atan2I: x > 0: atan (y/x); y > 0: π/2 - atan (x/y); y < 0: -π/2 - atan (x/y);
   otherwise [-π, π] */
template <class P> HD IVT<typename P::T> iv_atan2(IVT<typename P::T> y, IVT<typename P::T> x) {
  typedef typename P::T T;
  if (anynan(y, x)) return iv_invalid<P>();
  IVT<T> hp = {P::dn(P::HALF_PI), P::up(P::HALF_PI)};
  if (0 < x.lo) return iv_incr<P>(FN_ATAN, iv_mul<P>(y, iv_inv<P>(x)));
  if (0 < y.lo) return iv_sub<P>(hp, iv_incr<P>(FN_ATAN, iv_mul<P>(x, iv_inv<P>(y))));
  if (y.hi < 0) return iv_sub<P>(iv_neg(hp), iv_incr<P>(FN_ATAN, iv_mul<P>(x, iv_inv<P>(y))));
  IVT<T> r = {P::dn(-2 * P::HALF_PI), P::up(2 * P::HALF_PI)}; return r;
}

/* evalFE on the tape: X = variables (d of them), K = constants, R = registers (n). */
template <class P>
HD IVT<typename P::T> tape_eval(const uint32_t *code, uint32_t n, const IVT<typename P::T> *K,
                                 const IVT<typename P::T> *X, uint32_t d, IVT<typename P::T> *R) {
  typedef typename P::T T;
  for (uint32_t k = 0; k < n; k++) {
    uint32_t op = code[3 * k], a = code[3 * k + 1], b = code[3 * k + 2];
    switch (op) {
      case 0: { IVT<T> z = {(T)0, (T)0}; R[k] = a < d ? X[a] : z; break; }
      case 1: R[k] = K[a]; break;
      case 2: R[k] = iv_add<P>(R[a], R[b]); break;
      case 3: R[k] = iv_sub<P>(R[a], R[b]); break;
      case 4: R[k] = iv_mul<P>(R[a], R[b]); break;
      case 5: R[k] = iv_neg(R[a]); break;
      case 6: R[k] = iv_pown<P>(R[a], b); break;
      case 7: R[k] = iv_mul<P>(R[a], iv_inv<P>(R[b])); break;
      case 8: R[k] = iv_sqrtI<P>(R[a]); break;
      case 9: R[k] = iv_fn<P>(b, R[a]); break;
      case 10: R[k] = iv_abs<P>(R[a]); break;
      case 11: R[k] = iv_inv<P>(R[a]); break;
      case 12: R[k] = iv_atan2<P>(R[a], R[b]); break;
      default: R[k] = iv_invalid<P>(); break;
    }
  }
  return R[n - 1];
}

/* midF lo hi = lo * 0.5 + hi * 0.5 in binary64 round-to-nearest (RealFPGridNative/Basic.lean). */
#ifdef __CUDACC__
__host__ __device__ __forceinline__ double midF(double lo, double hi) {
#ifdef __CUDA_ARCH__
  return __dadd_rn(__dmul_rn(lo, 0.5), __dmul_rn(hi, 0.5));
#else
  volatile double a = lo * 0.5, b = hi * 0.5; return a + b;
#endif
}
#else
inline double midF(double lo, double hi) { volatile double a = lo * 0.5, b = hi * 0.5; return a + b; }
#endif

/* ---- format 2: nested centred form (RealFPGridNative/TM.lean, encF e (cenOf env) env) ----
   EV: ev(X, O) evaluates the tape on the box X and fills O[0] = f, O[1 + j] = d/dx_j f
   (j < d), O[1 + d + k] = the k-th side condition's subexpression. */
template <class P> HD bool cond_ok(uint32_t kind, IVT<typename P::T> X) {
  if (isn_(X.lo) || isn_(X.hi)) return false;
  if (kind == 0) return 0 < X.lo;
  if (kind == 1) return 0 < X.lo || X.hi < 0;
  return false;
}
template <class P, class EV>
HD IVT<typename P::T> cen_enc(EV &ev, IVT<typename P::T> *X, const double *blo, const double *bhi,
                              uint32_t d, const uint32_t *kinds, uint32_t ncond, IVT<typename P::T> *O) {
  typedef typename P::T T;
  IVT<T> Ds[RFG_MAXD_OPS], Xs[RFG_MAXD_OPS], Ms[RFG_MAXD_OPS], save[RFG_MAXD_OPS];
  for (uint32_t j = 0; j < d; j++) save[j] = X[j];
  int nlev = 0;
  IVT<T> base;
  for (uint32_t i = 0;; i++) {
    while (i < d && !(blo[i] < bhi[i])) i++;
    ev(X, O);
    if (i == d) { base = O[0]; break; }
    double m = midF(blo[i], bhi[i]);
    bool c = !isn_(m) && !isinf_(m) && blo[i] <= m && m <= bhi[i];
    for (uint32_t k = 0; k < ncond && c; k++) c = cond_ok<P>(kinds[k], O[1 + d + k]);
    if (!c) { base = O[0]; break; }
    Ds[nlev] = O[1 + i]; Xs[nlev] = X[i];
    Ms[nlev].lo = P::lo_of(m); Ms[nlev].hi = P::hi_of(m);
    X[i] = Ms[nlev];
    nlev++;
  }
  for (uint32_t j = 0; j < d; j++) X[j] = save[j];
  for (int k = nlev - 1; k >= 0; k--) base = iv_add<P>(base, iv_mul<P>(Ds[k], iv_sub<P>(Xs[k], Ms[k])));
  return base;
}


/* ---- format 3: second-order leaf (RealFPGridNative/TM2.lean, q2F) ----
   EV: ev(X, O) evaluates the tape on the box X and fills O[0] = f, O[1 + j] = d/dx_j f,
   O[1 + d + k d + j] = the Hessian entry (k, j), O[1 + d + d d + c] = the c-th side condition's
   subexpression (all `ncond` conditions: those of f, then those of every d/dx_j f).
   Returns the enclosure f(p) + s Σ t_k (invalid if a side condition fails); same operations in the
   same order as the checker, so in fp64 it is exactly the checker's value. */
template <class P, class EV>
HD IVT<typename P::T> q2_enc(EV &ev, IVT<typename P::T> *X, const double *blo, const double *bhi,
                             uint32_t d, const uint32_t *kinds, uint32_t ncond, bool upper,
                             IVT<typename P::T> *O) {
  typedef typename P::T T;
  ev(X, O);
  for (uint32_t c = 0; c < ncond; c++)
    if (!cond_ok<P>(kinds[c], O[1 + d + d * d + c])) return iv_invalid<P>();
  IVT<T> Pc[RFG_MAXD_OPS], save[RFG_MAXD_OPS], Rk[RFG_MAXD_OPS];
  bool fl[RFG_MAXD_OPS];
  for (uint32_t k = 0; k < d; k++) {
    double m = (blo[k] < bhi[k]) ? midF(blo[k], bhi[k]) : blo[k];
    if (!(!isn_(m) && !isinf_(m) && blo[k] <= m && m <= bhi[k])) return iv_invalid<P>();
    Pc[k].lo = P::lo_of(m); Pc[k].hi = P::hi_of(m);
    save[k] = X[k];
  }
  IVT<T> q0 = {P::lo_of(0.0), P::hi_of(0.0)}, q2 = {P::lo_of(2.0), P::hi_of(2.0)},
         qh = {P::lo_of(0.5), P::hi_of(0.5)};
  for (uint32_t k = 0; k < d; k++) {
    IVT<T> sum = q0;
    for (uint32_t jj = d; jj-- > 0;) {
      IVT<T> a = (jj == k) ? q0 : iv_abs<P>(O[1 + d + k * d + jj]);
      sum = iv_add<P>(a, sum);
    }
    IVT<T> hkk = O[1 + d + k * d + k];
    Rk[k] = iv_sub<P>(upper ? iv_neg(hkk) : hkk, sum);
    fl[k] = !isn_(Rk[k].lo) && !isn_(Rk[k].hi) && 0 < Rk[k].lo;
  }
  ev(Pc, O);
  IVT<T> F0 = O[0], T_ = q0;
  for (uint32_t k = d; k-- > 0;) {
    IVT<T> G = O[1 + k], t;
    if (fl[k]) {
      t = iv_neg(iv_mul<P>(iv_pown<P>(G, 2), iv_inv<P>(iv_mul<P>(q2, Rk[k]))));
    } else {
      IVT<T> U = iv_sub<P>(save[k], Pc[k]);
      t = iv_add<P>(iv_mul<P>(upper ? iv_neg(G) : G, U), iv_mul<P>(iv_mul<P>(qh, Rk[k]), iv_pown<P>(U, 2)));
    }
    T_ = iv_add<P>(t, T_);
  }
  return upper ? iv_sub<P>(F0, T_) : iv_add<P>(F0, T_);
}
