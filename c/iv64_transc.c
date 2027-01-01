/* Directed-rounding transcendental kernels for Interval64.
 *
 * Each kernel runs a CORE-MATH correctly rounded function (c/coremath/, MIT
 * license) with the hardware rounding mode temporarily set to toward -inf or
 * toward +inf. CORE-MATH functions do not call fegetround(); they are
 * correctly rounded in whatever rounding mode the FPU is in (they only rely on
 * IEEE arithmetic in the current mode), so the result is the correctly rounded
 * RD / RU value.
 *
 * Mode switching: x86_64 writes MXCSR directly (_mm_setcsr; CORE-MATH uses
 * SSE2/FMA only, no x87); aarch64 writes FPCR.RMode; others use fesetround.
 * The CORE-MATH objects are compiled with -frounding-math -ffp-contract=off and
 * live in separate translation units, so no FP operation is moved across the
 * mode switch.
 */
#include <stdint.h>
#include <fenv.h>

double cr_exp(double);
double cr_log(double);
double cr_sin(double);
double cr_cos(double);
double cr_atan(double);
double cr_atan2(double, double);
double cr_tan(double);
double cr_asin(double);
double cr_acos(double);
double cr_sinh(double);
double cr_cosh(double);
double cr_tanh(double);
double cr_log2(double);
double cr_log10(double);
double cr_pow(double, double);

#if defined(__x86_64__)
#include <immintrin.h>
typedef unsigned iv64_mode_t;
static inline iv64_mode_t iv64_set_mode(int up) {
  unsigned old = _mm_getcsr();
  _mm_setcsr((old & ~0x6000u) | (up ? 0x4000u : 0x2000u));
  return old;
}
static inline void iv64_restore_mode(iv64_mode_t old) { _mm_setcsr(old); }
#elif defined(__aarch64__)
typedef uint64_t iv64_mode_t;
static inline iv64_mode_t iv64_set_mode(int up) {
  uint64_t old;
  __asm__ __volatile__("mrs %0, fpcr" : "=r"(old) :: "memory");
  /* RMode bits 23:22: 00 RN, 01 RP (+inf), 10 RM (-inf), 11 RZ */
  uint64_t m = (old & ~(UINT64_C(3) << 22)) | ((up ? UINT64_C(1) : UINT64_C(2)) << 22);
  __asm__ __volatile__("msr fpcr, %0" :: "r"(m) : "memory");
  return old;
}
static inline void iv64_restore_mode(iv64_mode_t old) {
  __asm__ __volatile__("msr fpcr, %0" :: "r"(old) : "memory");
}
#else
typedef int iv64_mode_t;
static inline iv64_mode_t iv64_set_mode(int up) {
  int old = fegetround();
  fesetround(up ? FE_UPWARD : FE_DOWNWARD);
  return old;
}
static inline void iv64_restore_mode(iv64_mode_t old) { fesetround(old); }
#endif

#if defined(__x86_64__)
#define IV64_BARRIER_REG "x"
#else
#define IV64_BARRIER_REG "w"
#endif
#define IV64_DIR(name, fn, up)                                   \
  double name(double x) {                                        \
    iv64_mode_t m = iv64_set_mode(up);                           \
    double r = fn(x);                                            \
    __asm__ __volatile__("" : "+" IV64_BARRIER_REG(r) :: "memory"); \
    iv64_restore_mode(m);                                        \
    return r;                                                    \
  }

IV64_DIR(iv64_dir_exp_down, cr_exp, 0)
IV64_DIR(iv64_dir_exp_up,   cr_exp, 1)
IV64_DIR(iv64_dir_log_down, cr_log, 0)
IV64_DIR(iv64_dir_log_up,   cr_log, 1)
IV64_DIR(iv64_dir_sin_down, cr_sin, 0)
IV64_DIR(iv64_dir_sin_up,   cr_sin, 1)
IV64_DIR(iv64_dir_cos_down, cr_cos, 0)
IV64_DIR(iv64_dir_cos_up,   cr_cos, 1)

IV64_DIR(iv64_dir_atan_down, cr_atan, 0)
IV64_DIR(iv64_dir_atan_up,   cr_atan, 1)

#define IV64_DIR2(name, fn, up)                                  \
  double name(double y, double x) {                              \
    iv64_mode_t m = iv64_set_mode(up);                           \
    double r = fn(y, x);                                         \
    __asm__ __volatile__("" : "+" IV64_BARRIER_REG(r) :: "memory"); \
    iv64_restore_mode(m);                                        \
    return r;                                                    \
  }

IV64_DIR2(iv64_dir_atan2_down, cr_atan2, 0)
IV64_DIR2(iv64_dir_atan2_up,   cr_atan2, 1)

/* tan and pow read the rounding mode with fegetround() in their rare slow paths; on x86_64
   glibc that reads the x87 control word, so these use fesetround (MXCSR and x87). */
#define IV64_DIR_FE(name, fn, up)                                \
  double name(double x) {                                        \
    int m = fegetround();                                        \
    fesetround(up ? FE_UPWARD : FE_DOWNWARD);                    \
    double r = fn(x);                                            \
    __asm__ __volatile__("" : "+" IV64_BARRIER_REG(r) :: "memory"); \
    fesetround(m);                                               \
    return r;                                                    \
  }
#define IV64_DIR2_FE(name, fn, up)                               \
  double name(double y, double x) {                              \
    int m = fegetround();                                        \
    fesetround(up ? FE_UPWARD : FE_DOWNWARD);                    \
    double r = fn(y, x);                                         \
    __asm__ __volatile__("" : "+" IV64_BARRIER_REG(r) :: "memory"); \
    fesetround(m);                                               \
    return r;                                                    \
  }

IV64_DIR_FE(iv64_dir_tan_down, cr_tan, 0)
IV64_DIR_FE(iv64_dir_tan_up,   cr_tan, 1)
IV64_DIR2_FE(iv64_dir_pow_down, cr_pow, 0)
IV64_DIR2_FE(iv64_dir_pow_up,   cr_pow, 1)
IV64_DIR(iv64_dir_asin_down, cr_asin, 0)
IV64_DIR(iv64_dir_asin_up,   cr_asin, 1)
IV64_DIR(iv64_dir_acos_down, cr_acos, 0)
IV64_DIR(iv64_dir_acos_up,   cr_acos, 1)
IV64_DIR(iv64_dir_sinh_down, cr_sinh, 0)
IV64_DIR(iv64_dir_sinh_up,   cr_sinh, 1)
IV64_DIR(iv64_dir_cosh_down, cr_cosh, 0)
IV64_DIR(iv64_dir_cosh_up,   cr_cosh, 1)
IV64_DIR(iv64_dir_tanh_down, cr_tanh, 0)
IV64_DIR(iv64_dir_tanh_up,   cr_tanh, 1)
IV64_DIR(iv64_dir_log2_down, cr_log2, 0)
IV64_DIR(iv64_dir_log2_up,   cr_log2, 1)
IV64_DIR(iv64_dir_log10_down, cr_log10, 0)
IV64_DIR(iv64_dir_log10_up,   cr_log10, 1)

/* Round-to-nearest CORE-MATH (for benchmarks / comparison). */
double iv64_cr_exp(double x) { return cr_exp(x); }
double iv64_cr_log(double x) { return cr_log(x); }
double iv64_cr_sin(double x) { return cr_sin(x); }
double iv64_cr_cos(double x) { return cr_cos(x); }
double iv64_cr_atan(double x) { return cr_atan(x); }
double iv64_cr_atan2(double y, double x) { return cr_atan2(y, x); }
double iv64_cr_tan(double x) { return cr_tan(x); }
double iv64_cr_asin(double x) { return cr_asin(x); }
double iv64_cr_acos(double x) { return cr_acos(x); }
double iv64_cr_sinh(double x) { return cr_sinh(x); }
double iv64_cr_cosh(double x) { return cr_cosh(x); }
double iv64_cr_tanh(double x) { return cr_tanh(x); }
double iv64_cr_log2(double x) { return cr_log2(x); }
double iv64_cr_log10(double x) { return cr_log10(x); }
double iv64_cr_pow(double x, double y) { return cr_pow(x, y); }

/* ------------------------------------------------------------------ */
/* Directed-rounding lgamma and tgamma via Stirling S_6 / S_7         */
/* ------------------------------------------------------------------ */
#include <math.h>
#include <float.h>
#include <string.h>

static inline double iv64_bits_to_dbl(uint64_t b) {
  double d; memcpy(&d, &b, sizeof(d)); return d;
}
static inline uint64_t iv64_dbl_to_bits(double d) {
  uint64_t b; memcpy(&b, &d, sizeof(b)); return b;
}

static inline double iv64_op_add(double a, double b, int up) {
  iv64_mode_t m = iv64_set_mode(up);
  __asm__ __volatile__("" : "+" IV64_BARRIER_REG(a), "+" IV64_BARRIER_REG(b) :: "memory");
  double r = a + b;
  __asm__ __volatile__("" : "+" IV64_BARRIER_REG(r) :: "memory");
  iv64_restore_mode(m);
  return r;
}
static inline double iv64_op_sub(double a, double b, int up) {
  iv64_mode_t m = iv64_set_mode(up);
  __asm__ __volatile__("" : "+" IV64_BARRIER_REG(a), "+" IV64_BARRIER_REG(b) :: "memory");
  double r = a - b;
  __asm__ __volatile__("" : "+" IV64_BARRIER_REG(r) :: "memory");
  iv64_restore_mode(m);
  return r;
}
static inline double iv64_op_mul(double a, double b, int up) {
  iv64_mode_t m = iv64_set_mode(up);
  __asm__ __volatile__("" : "+" IV64_BARRIER_REG(a), "+" IV64_BARRIER_REG(b) :: "memory");
  double r = a * b;
  __asm__ __volatile__("" : "+" IV64_BARRIER_REG(r) :: "memory");
  iv64_restore_mode(m);
  return r;
}
static inline double iv64_op_div(double a, double b, int up) {
  iv64_mode_t m = iv64_set_mode(up);
  __asm__ __volatile__("" : "+" IV64_BARRIER_REG(a), "+" IV64_BARRIER_REG(b) :: "memory");
  double r = a / b;
  __asm__ __volatile__("" : "+" IV64_BARRIER_REG(r) :: "memory");
  iv64_restore_mode(m);
  return r;
}

/* Compute [lo, hi] enclosing log(Gamma(y)) for y in [y_lo, y_hi] with y_lo >= 16.0. */
static void iv64_stirling_lgamma_ge16(double y_lo, double y_hi, double *out_lo, double *out_hi) {
  /* u = 1/y in [u_lo, u_hi] with 0 < u_lo <= u_hi <= 1/16 */
  double u_lo = iv64_op_div(1.0, y_hi, 0);
  double u_hi = iv64_op_div(1.0, y_lo, 1);

  /* Powers u^k for k = 1, 3, 5, 7, 9, 11, 13 */
  double u2_lo = iv64_op_mul(u_lo, u_lo, 0), u2_hi = iv64_op_mul(u_hi, u_hi, 1);
  double u3_lo = iv64_op_mul(u2_lo, u_lo, 0), u3_hi = iv64_op_mul(u2_hi, u_hi, 1);
  double u5_lo = iv64_op_mul(u3_lo, u2_lo, 0), u5_hi = iv64_op_mul(u3_hi, u2_hi, 1);
  double u7_lo = iv64_op_mul(u5_lo, u2_lo, 0), u7_hi = iv64_op_mul(u5_hi, u2_hi, 1);
  double u9_lo = iv64_op_mul(u7_lo, u2_lo, 0), u9_hi = iv64_op_mul(u7_hi, u2_hi, 1);
  double u11_lo = iv64_op_mul(u9_lo, u2_lo, 0), u11_hi = iv64_op_mul(u9_hi, u2_hi, 1);
  double u13_hi = iv64_op_mul(u11_hi, u2_hi, 1);

  /* S_6 lower bound: +(u_lo/12) - (u3_hi/360) + (u5_lo/1260) - (u7_hi/1680) + (u9_lo/1188) - (691*u11_hi/360360) */
  double s_lo = iv64_op_div(u_lo, 12.0, 0);
  s_lo = iv64_op_sub(s_lo, iv64_op_div(u3_hi, 360.0, 1), 0);
  s_lo = iv64_op_add(s_lo, iv64_op_div(u5_lo, 1260.0, 0), 0);
  s_lo = iv64_op_sub(s_lo, iv64_op_div(u7_hi, 1680.0, 1), 0);
  s_lo = iv64_op_add(s_lo, iv64_op_div(u9_lo, 1188.0, 0), 0);
  s_lo = iv64_op_sub(s_lo, iv64_op_div(iv64_op_mul(691.0, u11_hi, 1), 360360.0, 1), 0);

  /* S_7 upper bound: +(u_hi/12) - (u3_lo/360) + (u5_hi/1260) - (u7_lo/1680) + (u9_hi/1188) - (691*u11_lo/360360) + (u13_hi/156) */
  double s_hi = iv64_op_div(u_hi, 12.0, 1);
  s_hi = iv64_op_sub(s_hi, iv64_op_div(u3_lo, 360.0, 0), 1);
  s_hi = iv64_op_add(s_hi, iv64_op_div(u5_hi, 1260.0, 1), 1);
  s_hi = iv64_op_sub(s_hi, iv64_op_div(u7_lo, 1680.0, 0), 1);
  s_hi = iv64_op_add(s_hi, iv64_op_div(u9_hi, 1188.0, 1), 1);
  s_hi = iv64_op_sub(s_hi, iv64_op_div(iv64_op_mul(691.0, u11_lo, 0), 360360.0, 0), 1);
  s_hi = iv64_op_add(s_hi, iv64_op_div(u13_hi, 156.0, 1), 1);

  /* (y - 0.5) * log(y) - y + 0.5*log(2*pi) + S */
  /* Since y >= 16: y - 0.5 > 0 and log(y) > 0. */
  const double half_log_2pi_dn = iv64_bits_to_dbl(UINT64_C(0x3fed67f1c864beb4));
  const double half_log_2pi_up = iv64_bits_to_dbl(UINT64_C(0x3fed67f1c864beb5));

  double ly_lo = iv64_dir_log_down(y_lo);
  double ly_hi = iv64_dir_log_up(y_hi);

  double ym_lo = iv64_op_sub(y_lo, 0.5, 0);
  double ym_hi = iv64_op_sub(y_hi, 0.5, 1);

  double main_lo = iv64_op_sub(iv64_op_mul(ym_lo, ly_lo, 0), y_hi, 0);
  double main_hi = iv64_op_sub(iv64_op_mul(ym_hi, ly_hi, 1), y_lo, 1);

  *out_lo = iv64_op_add(iv64_op_add(main_lo, half_log_2pi_dn, 0), s_lo, 0);
  *out_hi = iv64_op_add(iv64_op_add(main_hi, half_log_2pi_up, 1), s_hi, 1);
}

static void iv64_lgamma_pos_pair(double x, double *out_lo, double *out_hi) {
  if (isinf(x)) { *out_lo = INFINITY; *out_hi = INFINITY; return; }
  int k = (x < 16.0) ? (int)(16.0 - floor(x)) : 0;
  double y_lo = (k == 0) ? x : iv64_op_add(x, (double)k, 0);
  double y_hi = (k == 0) ? x : iv64_op_add(x, (double)k, 1);
  double lgy_lo, lgy_hi;
  iv64_stirling_lgamma_ge16(y_lo, y_hi, &lgy_lo, &lgy_hi);
  if (k == 0) {
    if (isinf(lgy_lo) && lgy_lo > 0.0) lgy_lo = DBL_MAX;
    *out_lo = lgy_lo;
    *out_hi = lgy_hi;
    return;
  }
  double prod_lo = 1.0, prod_hi = 1.0;
  for (int j = 0; j < k; j++) {
    double fj_lo = iv64_op_add(x, (double)j, 0);
    double fj_hi = iv64_op_add(x, (double)j, 1);
    prod_lo = iv64_op_mul(prod_lo, fj_lo, 0);
    prod_hi = iv64_op_mul(prod_hi, fj_hi, 1);
  }
  double lp_lo = (prod_lo > 0.0) ? iv64_dir_log_down(prod_lo) : -INFINITY;
  double lp_hi = iv64_dir_log_up(prod_hi);
  double lo = iv64_op_sub(lgy_lo, lp_hi, 0);
  double hi = iv64_op_sub(lgy_hi, lp_lo, 1);
  if (isinf(lo) && lo > 0.0) lo = DBL_MAX;
  *out_lo = lo;
  *out_hi = hi;
}

double iv64_dir_lgamma_down(double x) {
  if (isnan(x) || x <= 0.0) return NAN;
  double lo, hi;
  iv64_lgamma_pos_pair(x, &lo, &hi);
  return lo;
}

double iv64_dir_lgamma_up(double x) {
  if (isnan(x) || x <= 0.0) return NAN;
  double lo, hi;
  iv64_lgamma_pos_pair(x, &lo, &hi);
  return hi;
}

static void iv64_tgamma_pos_pair(double x, double *out_lo, double *out_hi) {
  if (isinf(x)) { *out_lo = INFINITY; *out_hi = INFINITY; return; }
  if (x >= 172.0) { *out_lo = DBL_MAX; *out_hi = INFINITY; return; }
  int k = (x < 16.0) ? (int)(16.0 - floor(x)) : 0;
  double y_lo = (k == 0) ? x : iv64_op_add(x, (double)k, 0);
  double y_hi = (k == 0) ? x : iv64_op_add(x, (double)k, 1);
  double lgy_lo, lgy_hi;
  iv64_stirling_lgamma_ge16(y_lo, y_hi, &lgy_lo, &lgy_hi);
  double gy_lo = iv64_dir_exp_down(lgy_lo);
  double gy_hi = iv64_dir_exp_up(lgy_hi);
  if (k == 0) {
    if (isinf(gy_lo) && gy_lo > 0.0) gy_lo = DBL_MAX;
    *out_lo = gy_lo;
    *out_hi = gy_hi;
    return;
  }
  double prod_lo = 1.0, prod_hi = 1.0;
  for (int j = 0; j < k; j++) {
    double fj_lo = iv64_op_add(x, (double)j, 0);
    double fj_hi = iv64_op_add(x, (double)j, 1);
    prod_lo = iv64_op_mul(prod_lo, fj_lo, 0);
    prod_hi = iv64_op_mul(prod_hi, fj_hi, 1);
  }
  double lo = (prod_hi > 0.0) ? iv64_op_div(gy_lo, prod_hi, 0) : DBL_MAX;
  double hi = (prod_lo > 0.0) ? iv64_op_div(gy_hi, prod_lo, 1) : INFINITY;
  if (isinf(lo) && lo > 0.0) lo = DBL_MAX;
  *out_lo = lo;
  *out_hi = hi;
}

static void iv64_tgamma_pair(double x, double *out_lo, double *out_hi) {
  if (isnan(x)) { *out_lo = NAN; *out_hi = NAN; return; }
  if (x > 0.0) { iv64_tgamma_pos_pair(x, out_lo, out_hi); return; }
  if (isinf(x) || x == floor(x)) { *out_lo = NAN; *out_hi = NAN; return; }
  if (x < -172.0) { *out_lo = -INFINITY; *out_hi = INFINITY; return; }
  int m = (int)ceil(-x);
  double z_lo = iv64_op_add(x, (double)m, 0);
  double z_hi = iv64_op_add(x, (double)m, 1);
  if (z_lo <= 0.0 || z_hi >= 1.0) { *out_lo = -INFINITY; *out_hi = INFINITY; return; }
  double abs_prod_lo = 1.0, abs_prod_hi = 1.0;
  for (int j = 0; j < m; j++) {
    double fj_lo = -iv64_op_add(x, (double)j, 1);
    double fj_hi = -iv64_op_add(x, (double)j, 0);
    if (fj_lo <= 0.0) { *out_lo = -INFINITY; *out_hi = INFINITY; return; }
    abs_prod_lo = iv64_op_mul(abs_prod_lo, fj_lo, 0);
    abs_prod_hi = iv64_op_mul(abs_prod_hi, fj_hi, 1);
  }
  if (abs_prod_lo <= 0.0 || isinf(abs_prod_hi)) { *out_lo = -INFINITY; *out_hi = INFINITY; return; }
  /* Gamma is strictly decreasing on (0, 1] */
  double g_at_zhi_lo, g_at_zhi_hi, g_at_zlo_lo, g_at_zlo_hi;
  iv64_tgamma_pos_pair(z_hi, &g_at_zhi_lo, &g_at_zhi_hi);
  iv64_tgamma_pos_pair(z_lo, &g_at_zlo_lo, &g_at_zlo_hi);
  double gz_lo = g_at_zhi_lo;
  double gz_hi = g_at_zlo_hi;
  if ((m & 1) == 0) {
    *out_lo = iv64_op_div(gz_lo, abs_prod_hi, 0);
    *out_hi = iv64_op_div(gz_hi, abs_prod_lo, 1);
  } else {
    *out_lo = -iv64_op_div(gz_hi, abs_prod_lo, 1);
    *out_hi = -iv64_op_div(gz_lo, abs_prod_hi, 0);
  }
}

double iv64_dir_tgamma_down(double x) {
  double lo, hi;
  iv64_tgamma_pair(x, &lo, &hi);
  return lo;
}

double iv64_dir_tgamma_up(double x) {
  double lo, hi;
  iv64_tgamma_pair(x, &lo, &hi);
  return hi;
}

uint64_t iv64_dir_lgamma_down_bits(uint64_t b) { return iv64_dbl_to_bits(iv64_dir_lgamma_down(iv64_bits_to_dbl(b))); }
uint64_t iv64_dir_lgamma_up_bits(uint64_t b)   { return iv64_dbl_to_bits(iv64_dir_lgamma_up(iv64_bits_to_dbl(b))); }
uint64_t iv64_dir_tgamma_down_bits(uint64_t b) { return iv64_dbl_to_bits(iv64_dir_tgamma_down(iv64_bits_to_dbl(b))); }
uint64_t iv64_dir_tgamma_up_bits(uint64_t b)   { return iv64_dbl_to_bits(iv64_dir_tgamma_up(iv64_bits_to_dbl(b))); }

/* ------------------------------------------------------------------ */
/* Directed-rounding Riemann zeta(s) for s > 1 via Euler-Maclaurin    */
/* ------------------------------------------------------------------ */

static void iv64_rpow_neg_pair(int n, double s, double *out_lo, double *out_hi) {
  if (n <= 1) { *out_lo = 1.0; *out_hi = 1.0; return; }
  double l_lo = iv64_dir_log_down((double)n);
  double l_hi = iv64_dir_log_up((double)n);
  double e_lo = iv64_dir_exp_down(iv64_op_mul(-s, l_hi, 0));
  double e_hi = iv64_dir_exp_up(iv64_op_mul(-s, l_lo, 1));
  if (e_lo < 0.0) e_lo = 0.0;
  if (e_hi < 0.0) e_hi = 0.0;
  *out_lo = e_lo;
  *out_hi = e_hi;
}

static void iv64_zeta_pair(double s, double *out_lo, double *out_hi) {
  if (isnan(s) || !isfinite(s) || s <= 1.0) {
    *out_lo = NAN; *out_hi = NAN; return;
  }
  if (s >= 64.0) {
    *out_lo = 1.0;
    *out_hi = iv64_bits_to_dbl(UINT64_C(0x3ff0000000000001)); /* 1 + 2^-52 > 1 + 2^-60 */
    return;
  }
  double sm1_lo = iv64_op_sub(s, 1.0, 0);
  double sm1_hi = iv64_op_sub(s, 1.0, 1);
  if (sm1_lo <= 0.0) {
    *out_lo = DBL_MAX; *out_hi = INFINITY; return;
  }
  if (s >= 25.0) {
    const int N = 8;
    double s_lo = 1.0, s_hi = 1.0;
    for (int n = 2; n < N; n++) {
      double t_lo, t_hi;
      iv64_rpow_neg_pair(n, s, &t_lo, &t_hi);
      s_lo = iv64_op_add(s_lo, t_lo, 0);
      s_hi = iv64_op_add(s_hi, t_hi, 1);
    }
    double v_lo, v_hi;
    iv64_rpow_neg_pair(N, s, &v_lo, &v_hi);
    double tail_lo = iv64_op_div(iv64_op_mul((double)N, v_lo, 0), sm1_hi, 0);
    double tail_hi = iv64_op_div(iv64_op_mul((double)N, v_hi, 1), sm1_lo, 1);
    *out_lo = iv64_op_add(s_lo, tail_lo, 0);
    *out_hi = iv64_op_add(iv64_op_add(s_hi, v_hi, 1), tail_hi, 1);
    return;
  }
  /* 1 < s < 25: Euler-Maclaurin EM_4 (lower) / EM_5 (upper) with N = 24 */
  const int N = 24;
  double s_lo = 1.0, s_hi = 1.0;
  for (int n = 2; n < N; n++) {
    double t_lo, t_hi;
    iv64_rpow_neg_pair(n, s, &t_lo, &t_hi);
    s_lo = iv64_op_add(s_lo, t_lo, 0);
    s_hi = iv64_op_add(s_hi, t_hi, 1);
  }
  double v_lo, v_hi;
  iv64_rpow_neg_pair(N, s, &v_lo, &v_hi);
  double tail_lo = iv64_op_div(iv64_op_mul((double)N, v_lo, 0), sm1_hi, 0);
  double tail_hi = iv64_op_div(iv64_op_mul((double)N, v_hi, 1), sm1_lo, 1);

  double invN_lo = iv64_op_div(1.0, (double)N, 0);
  double invN_hi = iv64_op_div(1.0, (double)N, 1);
  double invN2_lo = iv64_op_mul(invN_lo, invN_lo, 0);
  double invN2_hi = iv64_op_mul(invN_hi, invN_hi, 1);

  double p1_lo = iv64_op_mul(s, invN_lo, 0);
  double p1_hi = iv64_op_mul(s, invN_hi, 1);

  double s1_lo = iv64_op_add(s, 1.0, 0), s1_hi = iv64_op_add(s, 1.0, 1);
  double s2_lo = iv64_op_add(s, 2.0, 0), s2_hi = iv64_op_add(s, 2.0, 1);
  double p3_lo = iv64_op_mul(iv64_op_mul(iv64_op_mul(p1_lo, s1_lo, 0), s2_lo, 0), invN2_lo, 0);
  double p3_hi = iv64_op_mul(iv64_op_mul(iv64_op_mul(p1_hi, s1_hi, 1), s2_hi, 1), invN2_hi, 1);

  double s3_lo = iv64_op_add(s, 3.0, 0), s3_hi = iv64_op_add(s, 3.0, 1);
  double s4_lo = iv64_op_add(s, 4.0, 0), s4_hi = iv64_op_add(s, 4.0, 1);
  double p5_lo = iv64_op_mul(iv64_op_mul(iv64_op_mul(p3_lo, s3_lo, 0), s4_lo, 0), invN2_lo, 0);
  double p5_hi = iv64_op_mul(iv64_op_mul(iv64_op_mul(p3_hi, s3_hi, 1), s4_hi, 1), invN2_hi, 1);

  double s5_lo = iv64_op_add(s, 5.0, 0), s5_hi = iv64_op_add(s, 5.0, 1);
  double s6_lo = iv64_op_add(s, 6.0, 0), s6_hi = iv64_op_add(s, 6.0, 1);
  double p7_lo = iv64_op_mul(iv64_op_mul(iv64_op_mul(p5_lo, s5_lo, 0), s6_lo, 0), invN2_lo, 0);
  double p7_hi = iv64_op_mul(iv64_op_mul(iv64_op_mul(p5_hi, s5_hi, 1), s6_hi, 1), invN2_hi, 1);

  double s7_hi = iv64_op_add(s, 7.0, 1), s8_hi = iv64_op_add(s, 8.0, 1);
  double p9_hi = iv64_op_mul(iv64_op_mul(iv64_op_mul(p7_hi, s7_hi, 1), s8_hi, 1), invN2_hi, 1);

  double c4_lo = iv64_op_div(p1_lo, 12.0, 0);
  c4_lo = iv64_op_sub(c4_lo, iv64_op_div(p3_hi, 720.0, 1), 0);
  c4_lo = iv64_op_add(c4_lo, iv64_op_div(p5_lo, 30240.0, 0), 0);
  c4_lo = iv64_op_sub(c4_lo, iv64_op_div(p7_hi, 1209600.0, 1), 0);

  double c5_hi = iv64_op_div(p1_hi, 12.0, 1);
  c5_hi = iv64_op_sub(c5_hi, iv64_op_div(p3_lo, 720.0, 0), 1);
  c5_hi = iv64_op_add(c5_hi, iv64_op_div(p5_hi, 30240.0, 1), 1);
  c5_hi = iv64_op_sub(c5_hi, iv64_op_div(p7_lo, 1209600.0, 0), 1);
  c5_hi = iv64_op_add(c5_hi, iv64_op_div(p9_hi, 47900160.0, 1), 1);

  double em_lo = (c4_lo >= 0.0) ? iv64_op_mul(v_lo, c4_lo, 0) : iv64_op_mul(v_hi, c4_lo, 0);
  double em_hi = (c5_hi >= 0.0) ? iv64_op_mul(v_hi, c5_hi, 1) : iv64_op_mul(v_lo, c5_hi, 1);

  double lo = iv64_op_add(iv64_op_add(iv64_op_add(s_lo, tail_lo, 0), iv64_op_mul(v_lo, 0.5, 0), 0), em_lo, 0);
  double hi = iv64_op_add(iv64_op_add(iv64_op_add(s_hi, tail_hi, 1), iv64_op_mul(v_hi, 0.5, 1), 1), em_hi, 1);
  if (isinf(lo) && lo > 0.0) lo = DBL_MAX;
  *out_lo = lo;
  *out_hi = hi;
}

uint64_t iv64_dir_zeta_down_bits(uint64_t b) {
  double lo, hi;
  iv64_zeta_pair(iv64_bits_to_dbl(b), &lo, &hi);
  return iv64_dbl_to_bits(lo);
}

uint64_t iv64_dir_zeta_up_bits(uint64_t b) {
  double lo, hi;
  iv64_zeta_pair(iv64_bits_to_dbl(b), &lo, &hi);
  return iv64_dbl_to_bits(hi);
}

/* ------------------------------------------------------------------ */
/* Directed-rounding Bessel J_0(x), J_1(x) via 256-bit fixed-point    */
/* alternating series (128 integer + 128 fractional bits, |x| <= 32)  */
/* ------------------------------------------------------------------ */

typedef struct { uint32_t w[8]; } iv64_u256;

static inline void u256_zero(iv64_u256 *a) {
  for (int i = 0; i < 8; i++) a->w[i] = 0;
}

static inline void u256_add(iv64_u256 *dst, const iv64_u256 *b) {
  uint64_t carry = 0;
  for (int i = 0; i < 8; i++) {
    uint64_t s = (uint64_t)dst->w[i] + (uint64_t)b->w[i] + carry;
    dst->w[i] = (uint32_t)s;
    carry = s >> 32;
  }
}

static inline int u256_cmp(const iv64_u256 *a, const iv64_u256 *b) {
  for (int i = 7; i >= 0; i--) {
    if (a->w[i] < b->w[i]) return -1;
    if (a->w[i] > b->w[i]) return 1;
  }
  return 0;
}

/* dst = a - b assuming a >= b */
static inline void u256_sub(iv64_u256 *dst, const iv64_u256 *a, const iv64_u256 *b) {
  uint64_t borrow = 0;
  for (int i = 0; i < 8; i++) {
    uint64_t ai = a->w[i];
    uint64_t bi = (uint64_t)b->w[i] + borrow;
    if (ai >= bi) {
      dst->w[i] = (uint32_t)(ai - bi);
      borrow = 0;
    } else {
      dst->w[i] = (uint32_t)((UINT64_C(1) << 32) + ai - bi);
      borrow = 1;
    }
  }
}

static inline void u256_inc(iv64_u256 *a) {
  for (int i = 0; i < 8; i++) {
    if (++a->w[i] != 0) break;
  }
}

/* out = (a * b) / 2^128, rounded down (up=0) or up (up=1). Assumes b.w[5..7] == 0. */
static void u256_mul_fp128(iv64_u256 *out, const iv64_u256 *a, const iv64_u256 *b, int up) {
  uint64_t p[13];
  for (int i = 0; i < 13; i++) p[i] = 0;
  for (int i = 0; i < 8; i++) {
    if (a->w[i] == 0) continue;
    uint64_t ai = a->w[i];
    uint64_t carry = 0;
    for (int j = 0; j < 5; j++) {
      uint64_t cur = p[i + j] + ai * (uint64_t)b->w[j] + carry;
      p[i + j] = cur & 0xffffffffULL;
      carry = cur >> 32;
    }
    int k = i + 5;
    while (carry && k < 13) {
      uint64_t cur = p[k] + carry;
      p[k] = cur & 0xffffffffULL;
      carry = cur >> 32;
      k++;
    }
  }
  int rem_nz = (p[0] | p[1] | p[2] | p[3]) != 0;
  for (int i = 0; i < 8; i++) out->w[i] = (uint32_t)p[i + 4];
  if (up && rem_nz) u256_inc(out);
}

/* out = a / d, rounded down (up=0) or up (up=1). */
static void u256_div_u32(iv64_u256 *out, const iv64_u256 *a, uint32_t d, int up) {
  uint64_t rem = 0;
  for (int i = 7; i >= 0; i--) {
    uint64_t cur = (rem << 32) | (uint64_t)a->w[i];
    out->w[i] = (uint32_t)(cur / d);
    rem = cur % d;
  }
  if (up && rem != 0) u256_inc(out);
}

/* Convert non-negative u256 / 2^128 to double with directed rounding (up=0: RD, up=1: RU). */
static double u256_to_dbl(const iv64_u256 *a, int up) {
  /* Sum limbs from low to high in directed rounding mode. */
  double acc = 0.0;
  for (int i = 0; i < 8; i++) {
    if (a->w[i] == 0) continue;
    double term = ldexp((double)a->w[i], (i - 4) * 32);
    acc = iv64_op_add(acc, term, up);
  }
  return acc;
}

/* Encode exact u = x^2 / 4 (|x| <= 32, x != 0) into [u_lo, u_hi] scaled by 2^128. */
static void iv64_encode_x2_div4(double ax, iv64_u256 *u_lo, iv64_u256 *u_hi) {
  u256_zero(u_lo);
  u256_zero(u_hi);
  int exp = 0;
  double frac = frexp(ax, &exp); /* ax = frac * 2^exp, 0.5 <= frac < 1 */
  uint64_t m = (uint64_t)ldexp(frac, 53); /* ax = m * 2^(exp - 53), 2^52 <= m < 2^53 */
  /* Compute m * m as 4 x uint32_t limbs */
  uint64_t m0 = m & 0xffffffffULL, m1 = m >> 32;
  uint64_t p00 = m0 * m0;
  uint64_t p01 = m0 * m1;
  uint64_t p11 = m1 * m1;
  uint32_t sq[4];
  uint64_t c;
  sq[0] = (uint32_t)p00;
  c = (p00 >> 32) + ((p01 & 0xffffffffULL) << 1);
  sq[1] = (uint32_t)c;
  c = (c >> 32) + ((p01 >> 32) << 1) + (p11 & 0xffffffffULL);
  sq[2] = (uint32_t)c;
  c = (c >> 32) + (p11 >> 32);
  sq[3] = (uint32_t)c;

  /* u * 2^128 = m^2 * 2^(2*exp + 20) */
  int shift = 2 * exp + 20;
  if (shift >= 0) {
    int ws = shift / 32;
    int bs = shift % 32;
    for (int i = 0; i < 4; i++) {
      if (i + ws < 8) u_lo->w[i + ws] |= (sq[i] << bs);
      if (bs != 0 && i + ws + 1 < 8) u_lo->w[i + ws + 1] |= (sq[i] >> (32 - bs));
    }
    *u_hi = *u_lo;
  } else {
    int rshift = -shift;
    int ws = rshift / 32;
    int bs = rshift % 32;
    int lost = 0;
    for (int i = 0; i < 4; i++) {
      if (i < ws) {
        if (sq[i] != 0) lost = 1;
      } else if (i == ws) {
        if (bs != 0 && (sq[i] & ((1U << bs) - 1U)) != 0) lost = 1;
        u_lo->w[0] |= (sq[i] >> bs);
      } else {
        int dst = i - ws;
        u_lo->w[dst] |= (sq[i] >> bs);
        if (bs != 0) u_lo->w[dst - 1] |= (sq[i] << (32 - bs));
      }
    }
    *u_hi = *u_lo;
    if (lost) u256_inc(u_hi);
  }
}

static void iv64_bessel_jn_pair(int n, double x, double *out_lo, double *out_hi) {
  if (isnan(x) || !isfinite(x)) { *out_lo = NAN; *out_hi = NAN; return; }
  double ax = fabs(x);
  if (ax > 32.0) { *out_lo = -1.0; *out_hi = 1.0; return; }
  if (ax == 0.0) {
    if (n == 0) { *out_lo = 1.0; *out_hi = 1.0; }
    else { *out_lo = 0.0; *out_hi = 0.0; }
    return;
  }
  iv64_u256 u_lo, u_hi;
  iv64_encode_x2_div4(ax, &u_lo, &u_hi);

  iv64_u256 t_lo, t_hi, pos_lo, pos_hi, neg_lo, neg_hi, tmp;
  u256_zero(&t_lo); u256_zero(&t_hi);
  u256_zero(&pos_lo); u256_zero(&pos_hi);
  u256_zero(&neg_lo); u256_zero(&neg_hi);
  /* For n = 0 or 1, 1/n! = 1.0 = 2^128 */
  t_lo.w[4] = 1U;
  t_hi.w[4] = 1U;

  int m = (int)ceil(ax);
  int halfK = (m + 8 > 10) ? (m + 8) : 10;
  int steps = 2 * halfK + 1; /* odd, so last included index is K = 2*halfK (even) */

  for (int k = 0; k < steps; k++) {
    if ((k & 1) == 0) {
      u256_add(&pos_lo, &t_lo);
      u256_add(&pos_hi, &t_hi);
    } else {
      u256_add(&neg_lo, &t_lo);
      u256_add(&neg_hi, &t_hi);
    }
    uint32_t denom = (uint32_t)((k + 1) * (n + k + 1));
    u256_mul_fp128(&tmp, &t_lo, &u_lo, 0);
    u256_div_u32(&t_lo, &tmp, denom, 0);
    u256_mul_fp128(&tmp, &t_hi, &u_hi, 1);
    u256_div_u32(&t_hi, &tmp, denom, 1);
  }
  /* t_hi now bounds a_{K+1} * 2^128. Tail is in [-a_{K+1}, 0]. */
  /* raw_lo = pos_lo - (neg_hi + t_hi), raw_hi = pos_hi - neg_lo */
  u256_add(&neg_hi, &t_hi);

  double raw_lo, raw_hi;
  iv64_u256 diff;
  if (u256_cmp(&pos_lo, &neg_hi) >= 0) {
    u256_sub(&diff, &pos_lo, &neg_hi);
    raw_lo = u256_to_dbl(&diff, 0);
  } else {
    u256_sub(&diff, &neg_hi, &pos_lo);
    raw_lo = -u256_to_dbl(&diff, 1);
  }
  if (u256_cmp(&pos_hi, &neg_lo) >= 0) {
    u256_sub(&diff, &pos_hi, &neg_lo);
    raw_hi = u256_to_dbl(&diff, 1);
  } else {
    u256_sub(&diff, &neg_lo, &pos_hi);
    raw_hi = -u256_to_dbl(&diff, 0);
  }

  double lo = raw_lo, hi = raw_hi;
  if (n == 1) {
    if (ax >= 0x1p-1021) {
      double half_x = x * 0.5; /* exact for 2^-1021 <= |x| <= 32 */
      if (half_x >= 0.0) {
        lo = iv64_op_mul(half_x, raw_lo, 0);
        hi = iv64_op_mul(half_x, raw_hi, 1);
      } else {
        lo = iv64_op_mul(half_x, raw_hi, 0);
        hi = iv64_op_mul(half_x, raw_lo, 1);
      }
    } else {
      /* x / 2 may underflow: round both operations outwards. */
      double p_lo, p_hi;
      if (x >= 0.0) {
        p_lo = iv64_op_mul(x, raw_lo, 0);
        p_hi = iv64_op_mul(x, raw_hi, 1);
      } else {
        p_lo = iv64_op_mul(x, raw_hi, 0);
        p_hi = iv64_op_mul(x, raw_lo, 1);
      }
      lo = iv64_op_mul(p_lo, 0.5, 0);
      hi = iv64_op_mul(p_hi, 0.5, 1);
    }
  }
  if (lo < -1.0) lo = -1.0;
  if (hi >  1.0) hi =  1.0;
  if (lo > hi) { double t = lo; lo = hi; hi = t; }
  *out_lo = lo;
  *out_hi = hi;
}

uint64_t iv64_dir_bessel_j0_down_bits(uint64_t b) {
  double lo, hi;
  iv64_bessel_jn_pair(0, iv64_bits_to_dbl(b), &lo, &hi);
  return iv64_dbl_to_bits(lo);
}
uint64_t iv64_dir_bessel_j0_up_bits(uint64_t b) {
  double lo, hi;
  iv64_bessel_jn_pair(0, iv64_bits_to_dbl(b), &lo, &hi);
  return iv64_dbl_to_bits(hi);
}
uint64_t iv64_dir_bessel_j1_down_bits(uint64_t b) {
  double lo, hi;
  iv64_bessel_jn_pair(1, iv64_bits_to_dbl(b), &lo, &hi);
  return iv64_dbl_to_bits(lo);
}
uint64_t iv64_dir_bessel_j1_up_bits(uint64_t b) {
  double lo, hi;
  iv64_bessel_jn_pair(1, iv64_bits_to_dbl(b), &lo, &hi);
  return iv64_dbl_to_bits(hi);
}
