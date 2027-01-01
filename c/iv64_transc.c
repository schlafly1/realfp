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
