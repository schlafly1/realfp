/* realfp grid: C batch checker, the runtime of `RealFP.Grid.checkGrid`
   (RealFPMathlib/RealFPGrid/Native/Tape.lean). See docs/GPU.md.

   TRUSTED (under native_decide): `rfg_check` must compute exactly the Lean specification
     checkC3 fe (if upper then gLe c else gGe c) (decodeGrid d l0 hex env) env
   whenever `checkGridImpl` calls it (a straight-line tape for `fe`; d = length of env,
   1 <= d <= 16; c < 2^64; l0 < 2^20). Every Lean definition it mirrors is named in the comments. Directed rounding uses
   realfp's own runtime kernels `iv64_dir_*` (AVX-512 or RN+error backend, exactly what `addDown`
   etc. run natively), so the only new trusted code is the control flow below. Any doubt (unknown
   opcode, tape too long, bad operand) returns 0 (= false), which can only make a check fail.

   Tape (`RealFP.Grid.toTape`): instruction k = three little-endian u32 (op, a, b), result in
   register k; op 0 var a | 1 const a (consts[2a], consts[2a+1]) | 2 add a b | 3 sub a b |
   4 mul a b | 5 neg a | 6 pow a b (exponent b) | 7 div a b (= a * inv b, as evalFE) |
   8 sqrt a (sqrtI) | 9 fn a b: the elementary function b of `Interval64.KF.Tape.unaryFns`
   (0 exp, 1 logI, 2 sin, 3 cos, 4 atan, 5 sinh, 6 cosh, 7 tanh, 8 log2, 9 log10, 10 tan, 11 asin,
   12 acos) | 10 abs a | 11 inv a | 12 atan2 a b (atan2I). The last register is the value.
   Elementary functions: exp, logI, atan and the endpoint parts of sin / cos call the same
   `iv64_dir_*` CORE-MATH kernels as their Lean definitions do natively (`@[implemented_by]`);
   the rest (and sin / cos whenever the fast test below cannot decide) call the compiled Lean
   functions themselves, passed in as closures (`fns`, `atan2`), so they are exactly `evalI`.

   Certificate (`decodeGrid`): preorder bits (1 split, 0 leaf), hex, most significant bit of each
   digit first, missing bits = 0. At depth l the current box is split in variable l % d at
   midF lo hi = lo*0.5 + hi*0.5 (binary64, round to nearest; compiled with -ffp-contract=off).

   Threads: RFG_THREADS (default: online CPUs, at most 64). */
#include <lean/lean.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <pthread.h>
#include <stddef.h>
#include <unistd.h>
#include <stdio.h>
#include <time.h>
#include "grid_gpu.h"

double iv64_dir_add_down(double a, double b);
double iv64_dir_add_up(double a, double b);
double iv64_dir_sub_down(double a, double b);
double iv64_dir_sub_up(double a, double b);
double iv64_dir_mul_down(double a, double b);
double iv64_dir_mul_up(double a, double b);
double iv64_dir_div_down(double a, double b);
double iv64_dir_div_up(double a, double b);
double iv64_dir_sqrt_down(double a);
double iv64_dir_sqrt_up(double a);
double iv64_dir_exp_down(double a);
double iv64_dir_exp_up(double a);
double iv64_dir_log_down(double a);
double iv64_dir_log_up(double a);
double iv64_dir_sin_down(double a);
double iv64_dir_sin_up(double a);
double iv64_dir_cos_down(double a);
double iv64_dir_cos_up(double a);
double iv64_dir_atan_down(double a);
double iv64_dir_atan_up(double a);

#define RFG_MAXREG 65536   /* = RealFP.Grid.maxTapeLen; the register file is heap-allocated */
/* variables of a box (`RealFP.Grid.gridMaxD` on the Lean side must equal this; a larger box makes
   every C checker return 0 and the Lean gates use the compiled spec instead). The GPU check has its
   own limit RFG_GPU_MAXD (grid_gpu.h); gpu_setup falls back to the CPU above it. */
#ifndef RFG_MAXD
#define RFG_MAXD 32
#endif
/* atoms (disjuncts) of a format-4 problem (`RealFP.Grid.gridMaxAtoms`; was 64). The GPU check keeps
   64 (its leaf batch stores the atom in 7 bits; gpu_setup falls back to the CPU above it). */
#define RFG_MAXATOMS 256

typedef struct { double lo, hi; } iv;

static const iv IV_INVALID = {NAN, NAN};          /* Interval64.invalid */

static inline int anynan(iv a, iv b) { return isnan(a.lo) || isnan(a.hi) || isnan(b.lo) || isnan(b.hi); }

/* Interval64.add / sub */
static inline iv iv_add(iv a, iv b) {
  if (anynan(a, b)) return IV_INVALID;
  iv r = {iv64_dir_add_down(a.lo, b.lo), iv64_dir_add_up(a.hi, b.hi)}; return r;
}
static inline iv iv_sub(iv a, iv b) {
  if (anynan(a, b)) return IV_INVALID;
  iv r = {iv64_dir_sub_down(a.lo, b.hi), iv64_dir_sub_up(a.hi, b.lo)}; return r;
}
/* Interval64.accCorner */
static inline void acc_corner(double x, double y, double *lo, double *hi, int *got) {
  if ((x == 0 && isinf(y)) || (y == 0 && isinf(x))) return;
  double d = iv64_dir_mul_down(x, y), u = iv64_dir_mul_up(x, y);
  if (isnan(d) || isnan(u)) return;
  if (!*got) { *lo = d; *hi = u; *got = 1; return; }
  *lo = (d < *lo) ? d : *lo;            /* if decide (d < lo) then d else lo */
  *hi = (u > *hi) ? u : *hi;            /* if decide (u > hi) then u else hi */
}
/* Interval64.mul */
static inline iv iv_mul(iv a, iv b) {
  if (anynan(a, b)) return IV_INVALID;
  double lo = 0, hi = 0; int got = 0;
  acc_corner(a.lo, b.lo, &lo, &hi, &got);
  acc_corner(a.lo, b.hi, &lo, &hi, &got);
  acc_corner(a.hi, b.lo, &lo, &hi, &got);
  acc_corner(a.hi, b.hi, &lo, &hi, &got);
  if (!got) { iv w = {-INFINITY, INFINITY}; return w; }   /* Interval64.whole */
  iv r = {lo, hi}; return r;
}
/* Interval64.neg (no NaN test) */
static inline iv iv_neg(iv a) { iv r = {-a.hi, -a.lo}; return r; }
/* fmax x y := if decide (x > y) then x else y */
static inline double fmax_l(double x, double y) { return (x > y) ? x : y; }
/* Interval64.abs */
static inline iv iv_abs(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (0 <= a.lo) return a;
  if (a.hi <= 0) { iv r = {-a.hi, -a.lo}; return r; }
  iv r = {0.0, fmax_l(-a.lo, a.hi)}; return r;
}
/* Interval64.square */
static inline iv iv_square(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (0 <= a.lo) { iv r = {iv64_dir_mul_down(a.lo, a.lo), iv64_dir_mul_up(a.hi, a.hi)}; return r; }
  if (a.hi <= 0) { iv r = {iv64_dir_mul_down(a.hi, a.hi), iv64_dir_mul_up(a.lo, a.lo)}; return r; }
  iv r = {0.0, fmax_l(iv64_dir_mul_up(a.lo, a.lo), iv64_dir_mul_up(a.hi, a.hi))}; return r;
}
/* Interval64.ipow b e = ipowAux 64 b e [1,1]; e < 2^32 here, so the fuel never runs out */
static inline iv iv_ipow(iv b, uint32_t e) {
  iv acc = {1.0, 1.0};
  for (int fuel = 64; fuel > 0; fuel--) {
    if (e == 0) return acc;
    iv nb = iv_square(b);
    if (e % 2 == 1) acc = iv_mul(acc, b);
    b = nb; e /= 2;
  }
  if (e == 0) return acc;
  iv w = {-INFINITY, INFINITY}; return w;
}
/* Interval64.powLo / powHi */
static inline double pow_lo(double f, uint32_t n) { if (isinf(f)) return f; iv p = {f, f}; return iv_ipow(p, n).lo; }
static inline double pow_hi(double f, uint32_t n) { if (isinf(f)) return f; iv p = {f, f}; return iv_ipow(p, n).hi; }
/* Interval64.pown */
static inline iv iv_pown(iv a, uint32_t n) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (n == 0) { iv r = {1.0, 1.0}; return r; }
  if (n % 2 == 1) { iv r = {pow_lo(a.lo, n), pow_hi(a.hi, n)}; return r; }
  iv b = iv_abs(a);
  iv r = {pow_lo(b.lo, n), pow_hi(b.hi, n)}; return r;
}

/* Interval64.containsZero: !isInvalid i && decide (i.lo <= 0) && decide (0 <= i.hi) */
static inline int contains_zero(iv a) { return !(isnan(a.lo) || isnan(a.hi)) && a.lo <= 0 && 0 <= a.hi; }
/* Interval64.inv */
static inline iv iv_inv(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (contains_zero(a)) { iv w = {-INFINITY, INFINITY}; return w; }   /* whole */
  iv r = {iv64_dir_div_down(1.0, a.hi), iv64_dir_div_up(1.0, a.lo)}; return r;
}
/* fmin x y := if decide (x < y) then x else y */
static inline double fmin_l(double x, double y) { return (x < y) ? x : y; }
/* Interval64.sqrt (Interval.lean) */
static inline iv iv_sqrt(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (a.hi < 0) return IV_INVALID;
  double l = (a.lo < 0) ? 0.0 : a.lo;
  iv r = {iv64_dir_sqrt_down(l), iv64_dir_sqrt_up(a.hi)}; return r;
}
/* Interval64.hull */
static inline iv iv_hull(iv a, iv b) {
  if (isnan(a.lo) || isnan(a.hi)) return b;
  if (isnan(b.lo) || isnan(b.hi)) return a;
  iv r = {fmin_l(a.lo, b.lo), fmax_l(a.hi, b.hi)}; return r;
}
/* KF.sqrtI X := if decide (X.lo < 0) then hull zeroI (Interval64.sqrt X) else Interval64.sqrt X */
static inline iv iv_sqrtI(iv a) {
  if (a.lo < 0) { iv z = {0.0, 0.0}; return iv_hull(z, iv_sqrt(a)); }
  return iv_sqrt(a);
}

/* ---- elementary functions ---- */

/* Interval64 as a Lean object (structure of two Floats) */
static inline lean_object *iv_box(iv x) {
  lean_object *o = lean_alloc_ctor(0, 0, 16);
  lean_ctor_set_float(o, 0, x.lo);
  lean_ctor_set_float(o, 8, x.hi);
  return o;
}
static inline iv iv_unbox(b_lean_obj_arg o) { iv r = {lean_ctor_get_float(o, 0), lean_ctor_get_float(o, 8)}; return r; }
/* the compiled Lean function f applied to x (f borrowed) */
static iv call1(lean_object *f, iv x) {
  lean_inc(f);
  lean_object *res = lean_apply_1(f, iv_box(x));
  iv r = iv_unbox(res);
  lean_dec(res);
  return r;
}
static iv call2(lean_object *f, iv x, iv y) {
  lean_inc(f);
  lean_object *res = lean_apply_2(f, iv_box(x), iv_box(y));
  iv r = iv_unbox(res);
  lean_dec(res);
  return r;
}

/* Interval64.exp / Interval64.atan: invalid on a NaN endpoint, else [fDown lo, fUp hi] */
static inline iv iv_exp(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  iv r = {iv64_dir_exp_down(a.lo), iv64_dir_exp_up(a.hi)}; return r;
}
static inline iv iv_atan(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  iv r = {iv64_dir_atan_down(a.lo), iv64_dir_atan_up(a.hi)}; return r;
}
/* KF.logI X := if decide (0 < X.lo) then Interval64.log X else whole, with
   Interval64.log (Transc.lean): NaN endpoint -> invalid; by the class of hi:
   finite positive -> [logLo lo, logUp hi]; ±0 -> [logLo lo, -inf]; +inf -> [logLo lo, +inf];
   otherwise invalid. logLo x: finite positive -> logDown x, +inf -> +inf, NaN -> NaN,
   otherwise -inf. (Here lo > 0, so logLo lo is logDown lo or +inf.) */
static inline double log_lo(double x) {
  if (isnan(x)) return NAN;
  if (isinf(x)) return x > 0 ? INFINITY : -INFINITY;
  if (x > 0) return iv64_dir_log_down(x);
  return -INFINITY;
}
static inline iv iv_logI(iv a) {
  if (!(0 < a.lo)) { iv w = {-INFINITY, INFINITY}; return w; }
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  double hi;
  if (isinf(a.hi)) { if (a.hi > 0) hi = INFINITY; else return IV_INVALID; }
  else if (a.hi > 0) hi = iv64_dir_log_up(a.hi);
  else if (a.hi == 0) hi = -INFINITY;
  else return IV_INVALID;
  iv r = {log_lo(a.lo), hi}; return r;
}

/* Interval64.sin / cos (Trig.lean):
     NaN endpoint -> invalid; an infinite endpoint -> [-1, 1] (bitsToRat? = none); else
     sin: [if avoids x y 3 then fmin (sinDown lo) (sinDown hi) else -1,
           if avoids x y 1 then fmax (sinUp lo) (sinUp hi) else 1]
     cos: the same with cosDown / cosUp and avoids x y 2 / avoids x y 0,
   where `avoids a b c` (exact rationals, π enclosed to about 2^-238) picks
   n = floor((4a/(p1+p2) - c)/4) and tests (4n+c)π/2 <= a and b <= (4n+c+4)π/2 with the outer
   π bounds. In binary64 with |a|, |b| <= 2^20, U = (x·(2/π) - c)/4 is within 2^-31 of the
   exact (2x/π' - c)/4, π' = (p1+p2)/2 (|π' - π| < 2^-200), so whenever
     frac(U(a)) in [δ, 1 - δ]   (n = floor U(a), and the lower test holds), and
     U(b) <= n + 1 - δ  (upper test holds)  or  U(b) >= n + 1 + δ  (it fails),
   with δ = 2^-20, the fast test gives exactly `avoids`. Otherwise (and for |a| or |b| > 2^20)
   the compiled Lean function is called. */
#define RFG_TWO_OVER_PI 0x1.45f306dc9c883p-1
#define RFG_DELTA 0x1p-20
static inline int avoids_fast(double x, double y, int c, int *res) {
  volatile double u1 = (x * RFG_TWO_OVER_PI - (double)c) * 0.25;
  volatile double u2 = (y * RFG_TWO_OVER_PI - (double)c) * 0.25;
  double n = floor(u1), f = u1 - n;
  if (!(f >= RFG_DELTA && f <= 1.0 - RFG_DELTA)) return 0;
  if (u2 <= n + 1.0 - RFG_DELTA) { *res = 1; return 1; }
  if (u2 >= n + 1.0 + RFG_DELTA) { *res = 0; return 1; }
  return 0;
}
static iv iv_trig(int cosine, iv a, lean_object *f) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (isinf(a.lo) || isinf(a.hi)) { iv r = {-1.0, 1.0}; return r; }
  int okl, oku;
  if (!(fabs(a.lo) <= 0x1p20 && fabs(a.hi) <= 0x1p20) ||
      !avoids_fast(a.lo, a.hi, cosine ? 2 : 3, &okl) || !avoids_fast(a.lo, a.hi, cosine ? 0 : 1, &oku))
    return call1(f, a);
  iv r;
  if (cosine) {
    r.lo = okl ? fmin_l(iv64_dir_cos_down(a.lo), iv64_dir_cos_down(a.hi)) : -1.0;
    r.hi = oku ? fmax_l(iv64_dir_cos_up(a.lo), iv64_dir_cos_up(a.hi)) : 1.0;
  } else {
    r.lo = okl ? fmin_l(iv64_dir_sin_down(a.lo), iv64_dir_sin_down(a.hi)) : -1.0;
    r.hi = oku ? fmax_l(iv64_dir_sin_up(a.lo), iv64_dir_sin_up(a.hi)) : 1.0;
  }
  return r;
}

/* Interval64.KF.cmp / le on bit patterns (0 lt, 1 eq, 2 gt, 3 unordered) */
static inline uint64_t magB(uint64_t n) { return n & 0x7FFFFFFFFFFFFFFFull; }
static inline int kf_isnan(uint64_t n) { return magB(n) > 0x7FF0000000000000ull; }
static inline int kf_isinf(uint64_t n) { return magB(n) == 0x7FF0000000000000ull; }
static inline int kf_iszero(uint64_t n) { return magB(n) == 0; }
static inline uint64_t kf_sgn(uint64_t n) { return n >> 63; }
static inline uint64_t kf_ex(uint64_t n) { return magB(n) >> 52; }
static inline uint64_t kf_fr(uint64_t n) { return n & 0xFFFFFFFFFFFFFull; }
static inline uint64_t kf_mant(uint64_t n) { return kf_ex(n) == 0 ? kf_fr(n) : kf_fr(n) + 0x10000000000000ull; }
static inline uint64_t kf_qexp(uint64_t n) { return kf_ex(n) == 0 ? 1 : kf_ex(n); }
static inline int kf_cmpmag(uint64_t a, uint64_t b) {
  if (kf_qexp(a) < kf_qexp(b)) return 0;
  if (kf_qexp(b) < kf_qexp(a)) return 2;
  if (kf_mant(a) < kf_mant(b)) return 0;
  if (kf_mant(b) < kf_mant(a)) return 2;
  return 1;
}
static int kf_cmp(uint64_t a, uint64_t b) {
  if (kf_isnan(a) || kf_isnan(b)) return 3;
  if (kf_isinf(a)) {
    if (kf_isinf(b)) return kf_sgn(a) == kf_sgn(b) ? 1 : (kf_sgn(a) == 1 ? 0 : 2);
    return kf_sgn(a) == 0 ? 2 : 0;
  }
  if (kf_isinf(b)) return kf_sgn(b) == 0 ? 0 : 2;
  if (kf_iszero(a)) return kf_iszero(b) ? 1 : (kf_sgn(b) == 0 ? 0 : 2);
  if (kf_iszero(b)) return kf_sgn(a) == 0 ? 2 : 0;
  if (kf_sgn(a) == 1) return kf_sgn(b) == 1 ? 2 - kf_cmpmag(a, b) : 0;
  if (kf_sgn(b) == 1) return 2;
  return kf_cmpmag(a, b);
}
static inline int kf_le(uint64_t a, uint64_t b) { return kf_cmp(a, b) < 2; }
static inline uint64_t bits(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline double D_of(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }

/* format 4: one atom's tape (`tapeVOf`) and goal */
struct atom_s {
  const uint32_t *code; uint32_t n; const double *k; size_t nk;
  const uint32_t *outs; const uint32_t *conds; uint32_t ncond, ncondAll;
  int upper; uint64_t c; uint32_t ord;     /* second-order leaves iff ord >= 2 */
  /* centred leaves: for centring level i, the registers (ascending) that outs[0], outs[1+i] and
     the first ncond side conditions depend on (NULL: evaluate the whole prefix) */
  uint32_t *cenReg[RFG_MAXD]; uint32_t cenN[RFG_MAXD];
};

typedef struct {
  const uint32_t *code; uint32_t n;         /* tape */
  const double *k; size_t nk;               /* constants (lo, hi pairs) */
  int upper; uint64_t c;                    /* goal: gLe c (upper) or gGe c */
  uint32_t d;                               /* variables of the box (env.length) */
  uint32_t ds;                              /* split variables (the `d` of splitVar / decV):
                                               format 4 may have d > ds, the variables ds..d-1
                                               being parameters that are never split; else = d */
  uint32_t sr;                              /* format 4 split rule (`splitVarR`): 0 splitVar,
                                               1 splitVarW (format 4c, the widest variable) */
  const uint8_t *s; size_t slen;            /* hex string */
  size_t pos;                               /* next bit */
  lean_object *fns, *atan2fn;               /* Tape.unaryFns, Tape.atan2Fn (borrowed) */
  int fmt2;                                 /* format 2 (`checkGridT`): 2-bit leaves */
  const uint32_t *outs;                     /* fmt2: registers of f, d/dx_0 f, ..., d/dx_{d-1} f */
  const uint32_t *conds; uint32_t ncond;    /* fmt2: (kind, register) of `domConds e` */
  int fmt3;                                 /* format 3 (`checkGridQ`): 3-bit leaves */
  uint32_t ncondAll;                        /* fmt3: conds of e, then of every d/dx_k e */
  const double *qk;                         /* fmt3: ofRat 0, ofRat 2, ofRat (1/2) (lo, hi) */
  /* format 4 (`checkGridV`, disjunctions and monotonicity nodes): per-atom tapes, selected into
     the fields above by `sel_atom` before every leaf or mono test */
  const struct atom_s *atoms; uint32_t natoms;
  uint32_t *const *cenReg; const uint32_t *cenN; /* of the selected atom (format 4), or NULL */
  uint32_t ord, wk, wd;                     /* ord of the selected atom; index widths */
  struct gctx_s *gc;                        /* GPU check (`rfg_gpu_check_v`): shared state, or NULL */
  struct gbatch_s *gb;                      /* GPU check: this thread's leaf batch */
  iv env[RFG_MAXD];
  uint32_t nreg;                            /* registers needed: the longest tape */
  iv *reg;                                  /* register file (>= the longest tape), heap */
} st_t;

/* Allocation failure in a checker backing @[implemented_by] must not return 0 (false),
   which could contradict the Lean specification under native_decide. */
static void rfg_oom(const char *where) {
  fprintf(stderr, "realfp: out of memory in %s\n", where);
  abort();
}

/* this thread's register file for the serial part of a check (grown, never shrunk) */
static iv *reg_buf(size_t n) {
  static __thread iv *buf = NULL;
  static __thread size_t cap = 0;
  if (n > cap) {
    iv *nb = (iv *)realloc(buf, sizeof(iv) * n);
    if (!nb) rfg_oom("reg_buf");
    buf = nb; cap = n;
  }
  return buf;
}

/* register k of evalFE env fe (its operands already computed; 0 on an unknown opcode) */
static inline int eval_reg(st_t *S, uint32_t k) {
  iv *R = S->reg;
  {
    uint32_t op = S->code[3 * k], a = S->code[3 * k + 1], b = S->code[3 * k + 2];
    switch (op) {
      case 0: { iv z = {0.0, 0.0}; R[k] = a < S->d ? S->env[a] : z; break; }  /* env.getD a zeroI */
      case 1: R[k].lo = S->k[2 * a]; R[k].hi = S->k[2 * a + 1]; break;
      case 2: R[k] = iv_add(R[a], R[b]); break;
      case 3: R[k] = iv_sub(R[a], R[b]); break;
      case 4: R[k] = iv_mul(R[a], R[b]); break;
      case 5: R[k] = iv_neg(R[a]); break;
      case 6: R[k] = iv_pown(R[a], b); break;
      case 7: R[k] = iv_mul(R[a], iv_inv(R[b])); break;     /* evalFE (.div a b) = a * inv b */
      case 8: R[k] = iv_sqrtI(R[a]); break;
      case 9:
        switch (b) {
          case 0: R[k] = iv_exp(R[a]); break;
          case 1: R[k] = iv_logI(R[a]); break;
          case 2: R[k] = iv_trig(0, R[a], lean_array_get_core(S->fns, 2)); break;
          case 3: R[k] = iv_trig(1, R[a], lean_array_get_core(S->fns, 3)); break;
          case 4: R[k] = iv_atan(R[a]); break;
          default: R[k] = call1(lean_array_get_core(S->fns, b), R[a]); break;
        }
        break;
      case 10: R[k] = iv_abs(R[a]); break;
      case 11: R[k] = iv_inv(R[a]); break;
      case 12: R[k] = call2(S->atan2fn, R[a], R[b]); break;
      default: return 0;
    }
  }
  return 1;
}

/* evalFE env fe for every register 0..upto on the tape (0 on an unknown opcode) */
static int eval_tape(st_t *S, uint32_t upto) {
  for (uint32_t k = 0; k <= upto; k++) if (!eval_reg(S, k)) return 0;
  return 1;
}

/* the registers in list L (ascending, closed under operands): every value read is computed as
   by eval_tape, so these registers get exactly the values eval_tape gives them */
static int eval_list(st_t *S, const uint32_t *L, uint32_t n) {
  for (uint32_t t = 0; t < n; t++) if (!eval_reg(S, L[t])) return 0;
  return 1;
}

/* g (bitsOf F): gLe c F (upper) or gGe c F */
static inline int goal_ok(const st_t *S, iv F) {
  uint64_t lo = bits(F.lo), hi = bits(F.hi);
  if (kf_isnan(lo) || kf_isnan(hi) || kf_isnan(S->c)) return 0;
  return S->upper ? kf_le(hi, S->c) : kf_le(S->c, lo);
}

/* format 1 leaf: evalFE env fe (the last register); then g (bitsOf r) */
static int leaf_ok(st_t *S) {
  if (!eval_tape(S, S->n - 1)) return 0;
  return goal_ok(S, S->reg[S->n - 1]);
}

/* posK / nzK (Kernel/Deriv.lean) of bitsOf X; lt a b := cmp a b == 0 */
static inline int kf_lt(uint64_t a, uint64_t b) { return kf_cmp(a, b) == 0; }
static inline int posK_iv(iv X) {
  uint64_t lo = bits(X.lo), hi = bits(X.hi);
  return !kf_isnan(lo) && !kf_isnan(hi) && kf_lt(0, lo);
}
static inline int nzK_iv(iv X) {
  uint64_t lo = bits(X.lo), hi = bits(X.hi);
  return !kf_isnan(lo) && !kf_isnan(hi) && (kf_lt(0, lo) || kf_lt(hi, 0));
}

/* format 2 natural leaf (`encF e .nat` = evalFE env (compile e) = register outs[0]) */
static int leaf_nat_val(st_t *S, iv *F) {
  if (!eval_tape(S, S->outs[0])) return 0;
  *F = S->reg[S->outs[0]];
  return 1;
}
static int leaf_nat_ok(st_t *S) {
  iv F;
  if (!leaf_nat_val(S, &F)) return 0;
  return goal_ok(S, F);
}

/* midF (RealFPGrid/Native/Basic.lean): lo * 0.5 + hi * 0.5, two roundings to nearest. */
static inline double midF(double lo, double hi) {
  volatile double a = lo * 0.5, b = hi * 0.5;
  return a + b;
}

/* format 2 centred leaf: g (bitsOf (encF e (cenOf env) env)) (RealFPGridNative/TM.lean).
   cenOf env = cen i0 m0 (cen i1 m1 (... nat)) over i = 0..d-1 with lo < hi, m = midF lo hi.
   encF (cen i m k) env = if cenOKF env e i m then encF k (env[i := [m,m]]) + D * (X_i - [m,m])
   (D = evalFE env (compile (e.deriv i)) = register outs[1+i]) else evalFE env (compile e).
   Unrolled: walk down while cenOKF holds, then add the terms back from the innermost out. */
static int leaf_cen_val(st_t *S, iv *F) {
  iv save[RFG_MAXD];
  memcpy(save, S->env, sizeof(iv) * S->d);
  iv Ds[RFG_MAXD], Xs[RFG_MAXD], Ms[RFG_MAXD];
  int nlev = 0, ok = 1;
  iv base;
  uint32_t i = 0;
  for (;;) {
    /* next centred variable: i with env_i.lo < env_i.hi (cenOf looks at the box itself, before
       any centring; centring variable j only changes env_j, so this is the same test) */
    while (i < S->d && !(save[i].lo < save[i].hi)) i++;
    if (i == S->d) {                                           /* encF nat */
      if (!eval_tape(S, S->outs[0])) { ok = 0; break; }
      base = S->reg[S->outs[0]];
      break;
    }
    double m = midF(save[i].lo, save[i].hi);
    uint64_t mb = bits(m);
    uint32_t top = S->outs[0];
    for (uint32_t j = 0; j <= S->d; j++) if (S->outs[j] > top) top = S->outs[j];
    for (uint32_t j = 0; j < S->ncond; j++) if (S->conds[2 * j + 1] > top) top = S->conds[2 * j + 1];
    if (!(S->cenReg ? eval_list(S, S->cenReg[i], S->cenN[i]) : eval_tape(S, top))) { ok = 0; break; }
    /* cenOKF env e i m (i < env.length holds) */
    int c = 1;
    for (uint32_t j = 0; j < S->ncond && c; j++) {
      uint32_t kind = S->conds[2 * j];
      iv X = S->reg[S->conds[2 * j + 1]];
      c = kind == 0 ? posK_iv(X) : kind == 1 ? nzK_iv(X) : 0;
    }
    iv X = S->env[i];
    uint64_t xl = bits(X.lo), xh = bits(X.hi);
    c = c && !kf_isnan(mb) && !kf_isinf(mb) && !kf_isnan(xl) && !kf_isnan(xh) &&
        kf_le(xl, mb) && kf_le(mb, xh);
    if (!c) { base = S->reg[S->outs[0]]; break; }
    Ds[nlev] = S->reg[S->outs[1 + i]];
    Xs[nlev] = X;
    Ms[nlev].lo = m; Ms[nlev].hi = m;
    nlev++;
    S->env[i] = Ms[nlev - 1];
    i++;
  }
  memcpy(S->env, save, sizeof(iv) * S->d);
  if (!ok) return 0;
  for (int k = nlev - 1; k >= 0; k--) base = iv_add(base, iv_mul(Ds[k], iv_sub(Xs[k], Ms[k])));
  *F = base;
  return 1;
}
static int leaf_cen_ok(st_t *S) {
  iv F;
  if (!leaf_cen_val(S, &F)) return 0;
  return goal_ok(S, F);
}

/* format 3 second-order leaf: q2F e upper g env (RealFPGridNative/TM2.lean), same operations in
   the same order. outs = f, d_0 f, ..., d_{d-1} f, then the d*d Hessian entries hessQ e k j
   (row-major); conds = domConds e (ncond entries), then domConds (e.deriv k) for every k. */
static int leaf_q2_ok(st_t *S) {
  const uint32_t d = S->d;
  iv save[RFG_MAXD];
  memcpy(save, S->env, sizeof(iv) * d);
  /* everything on the box */
  if (!eval_tape(S, S->n - 1)) return 0;
  /* (domConds e).all (condF env) */
  for (uint32_t j = 0; j < S->ncondAll; j++) {
    uint32_t kind = S->conds[2 * j];
    iv X = S->reg[S->conds[2 * j + 1]];
    if (!(kind == 0 ? posK_iv(X) : kind == 1 ? nzK_iv(X) : 0)) return 0;
  }
  /* cenOKF env e k (centreBits env_k) for every k (the domConds e part is checked above) */
  iv P[RFG_MAXD];
  for (uint32_t k = 0; k < d; k++) {
    iv X = save[k];
    double m = (X.lo < X.hi) ? midF(X.lo, X.hi) : X.lo;
    uint64_t mb = bits(m), xl = bits(X.lo), xh = bits(X.hi);
    if (!(!kf_isnan(mb) && !kf_isinf(mb) && !kf_isnan(xl) && !kf_isnan(xh) &&
          kf_le(xl, mb) && kf_le(mb, xh))) return 0;
    P[k].lo = m; P[k].hi = m;
  }
  /* rowA n k upper on H, and the flags posK */
  iv Rk[RFG_MAXD]; int fl[RFG_MAXD];
  iv q0 = {S->qk[0], S->qk[1]}, q2 = {S->qk[2], S->qk[3]}, qh = {S->qk[4], S->qk[5]};
  for (uint32_t k = 0; k < d; k++) {
    iv sum = q0;                                   /* sumQ: a_0 + (a_1 + (... + (a_{n-1} + 0))) */
    for (uint32_t jj = d; jj-- > 0;) {
      iv a = (jj == k) ? q0 : iv_abs(S->reg[S->outs[1 + d + k * d + jj]]);
      sum = iv_add(a, sum);
    }
    iv hkk = S->reg[S->outs[1 + d + k * d + k]];
    Rk[k] = iv_sub(S->upper ? iv_neg(hkk) : hkk, sum);
    fl[k] = posK_iv(Rk[k]);
  }
  /* f(p) and the gradient at the centre */
  memcpy(S->env, P, sizeof(iv) * d);
  uint32_t top = S->outs[0];
  for (uint32_t j = 1; j <= d; j++) if (S->outs[j] > top) top = S->outs[j];
  int ok = eval_tape(S, top);
  memcpy(S->env, save, sizeof(iv) * d);
  if (!ok) return 0;
  iv F0 = S->reg[S->outs[0]];
  iv T = q0;
  for (uint32_t k = d; k-- > 0;) {
    iv G = S->reg[S->outs[1 + k]];
    iv t;
    if (fl[k]) {
      t = iv_neg(iv_mul(iv_pown(G, 2), iv_inv(iv_mul(q2, Rk[k]))));
    } else {
      iv U = iv_sub(save[k], P[k]);
      t = iv_add(iv_mul(S->upper ? iv_neg(G) : G, U), iv_mul(iv_mul(qh, Rk[k]), iv_pown(U, 2)));
    }
    T = iv_add(t, T);
  }
  return goal_ok(S, S->upper ? iv_sub(F0, T) : iv_add(F0, T));
}

/* bitAtC */
static inline int bit_at(const st_t *S, size_t i) {
  size_t j = i / 4;
  if (j >= S->slen) return 0;                              /* get! default */
  uint8_t ch = S->s[j]; unsigned v;
  if (ch >= 48 && ch <= 57) v = ch - 48; else if (ch >= 97 && ch <= 102) v = ch - 87; else v = 0;
  return (v >> (3 - i % 4)) & 1;
}


/* decG and checkC3 fused: returns checkC3 on the subtree starting at bit S->pos, and advances
   S->pos exactly as decG does whenever the result is 1. */
static inline int leaf_any(st_t *S) {
  if (S->fmt3) {                                           /* decQ: 000 nat, 001 cen, 010 q2 */
    int b1 = bit_at(S, S->pos + 1), b2 = bit_at(S, S->pos + 2);
    S->pos += 3;
    if (b1) return b2 ? 0 : leaf_q2_ok(S);                 /* 011: split at NaN, fails */
    return b2 ? leaf_cen_ok(S) : leaf_nat_ok(S);
  }
  if (!S->fmt2) { S->pos++; return leaf_ok(S); }
  int cen = bit_at(S, S->pos + 1);                         /* decT: 00 natural, 01 centred */
  S->pos += 2;
  return cen ? leaf_cen_ok(S) : leaf_nat_ok(S);
}

static int walk(st_t *S, uint32_t l) {
  if (!bit_at(S, S->pos)) return leaf_any(S);
  S->pos++;
  uint32_t i = l % S->d;
  iv save = S->env[i];
  double m = midF(save.lo, save.hi);
  if (isnan(m)) return 0;                                  /* !isNaN m (m < 2^64 always) */
  S->env[i].hi = m;
  int ok = walk(S, l + 1);
  if (ok) {
    S->env[i].lo = m; S->env[i].hi = save.hi;
    ok = walk(S, l + 1);
  }
  S->env[i] = save;
  return ok;
}

/* Skip the subtree starting at bit `pos` (the bit-only part of decG): returns the bit after it. */
static size_t skip_tree(const st_t *S, size_t pos) {
  size_t pending = 1;                       /* subtrees still to read */
  size_t leafw = S->fmt3 ? 3 : S->fmt2 ? 2 : 1;            /* bits per leaf */
  while (pending) {
    pending--;
    if (pos / 4 >= S->slen) { pos += leafw * (pending + 1); return pos; }  /* rest: 0 bits = leaves */
    if (bit_at(S, pos)) { pos++; pending += 2; } else pos += leafw;
  }
  return pos;
}

/* Parallel walk. The spec's value is the conjunction, over the decoded tree, of the midpoint
   tests at the splits and the goal at the leaves (`&&` is commutative on these pure values; the
   short-circuit only skips work). The top of the tree is walked serially down to depth `cut`;
   each subtree found there becomes a task, evaluated by `walk` on a private copy of the state. */
typedef struct { size_t pos; uint32_t l; int act; iv env[RFG_MAXD]; } task_t;
typedef struct { task_t *t; size_t n, cap; } tasks_t;

static int top(st_t *S, uint32_t l, uint32_t cut, tasks_t *T) {
  if (l == cut) {
    if (T->n == T->cap) {
      size_t nc = T->cap ? 2 * T->cap : 1024;
      task_t *p = (task_t *)realloc(T->t, nc * sizeof(task_t));
      if (!p) rfg_oom("top");
      T->t = p; T->cap = nc;
    }
    task_t *t = &T->t[T->n++];
    t->pos = S->pos; t->l = l; t->act = -1;
    memcpy(t->env, S->env, sizeof S->env);
    S->pos = skip_tree(S, S->pos);
    return 1;
  }
  if (!bit_at(S, S->pos)) return leaf_any(S);
  S->pos++;
  uint32_t i = l % S->d;
  iv save = S->env[i];
  double m = midF(save.lo, save.hi);
  if (isnan(m)) return 0;
  S->env[i].hi = m;
  int ok = top(S, l + 1, cut, T);
  if (ok) {
    S->env[i].lo = m; S->env[i].hi = save.hi;
    ok = top(S, l + 1, cut, T);
  }
  S->env[i] = save;
  return ok;
}

static int walkV(st_t *S, uint32_t l, int act);
struct gctx_s; struct gbatch_s;
static struct gbatch_s *gb_new(const struct gctx_s *G);
static void gb_free(struct gbatch_s *b);
static int gb_flush(st_t *S);

typedef struct {
  const st_t *proto; tasks_t *T;
  size_t *next; int *fail;
} worker_t;

static void *worker(void *arg) {
  worker_t *W = (worker_t *)arg;
  st_t *S = (st_t *)malloc(sizeof(st_t));
  if (!S) rfg_oom("worker");
  memcpy(S, W->proto, offsetof(st_t, reg));                /* everything but the registers */
  S->gb = NULL;
  S->reg = (iv *)malloc(sizeof(iv) * (S->nreg ? S->nreg : 1));
  if (!S->reg) rfg_oom("worker");
  if (S->gc && !(S->gb = gb_new(S->gc))) { __atomic_store_n(W->fail, 1, __ATOMIC_RELEASE); free(S->reg); free(S); return NULL; }
  for (;;) {
    if (__atomic_load_n(W->fail, __ATOMIC_ACQUIRE)) break;
    size_t k = __atomic_fetch_add(W->next, 1, __ATOMIC_ACQ_REL);
    if (k >= W->T->n) break;
    const task_t *t = &W->T->t[k];
    S->pos = t->pos;
    memcpy(S->env, t->env, sizeof S->env);
    if (!(S->atoms ? walkV(S, t->l, t->act) : walk(S, t->l))) { __atomic_store_n(W->fail, 1, __ATOMIC_RELEASE); break; }
  }
  if (S->gb) {
    if (!__atomic_load_n(W->fail, __ATOMIC_ACQUIRE) && !gb_flush(S)) __atomic_store_n(W->fail, 1, __ATOMIC_RELEASE);
    gb_free(S->gb);
  }
  free(S->reg);
  free(S);
  return NULL;
}

/* Number of threads: RFG_THREADS if set (1 = serial), else the online CPUs (at most 64). */
static int n_threads(void) {
  const char *e = getenv("RFG_THREADS");
  long n = e ? atol(e) : sysconf(_SC_NPROCESSORS_ONLN);
  if (n < 1) n = 1;
  if (n > 64) n = 64;
  return (int)n;
}

/* @[extern "rfg_check"] opaque checkTapeExt (code : @& ByteArray) (ks : @& FloatArray)
     (upper : UInt8) (c : UInt64) (d : UInt32) (l0 : UInt32) (hex : @& String)
     (box : @& FloatArray) (fns : @& Array (Interval64 → Interval64))
     (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool */
static uint8_t check_common(b_lean_obj_arg code, b_lean_obj_arg consts, uint8_t upper,
                            uint64_t c, uint32_t d, uint32_t l0, b_lean_obj_arg hex,
                            b_lean_obj_arg box, b_lean_obj_arg fns, b_lean_obj_arg atan2fn,
                            int fmt2, b_lean_obj_arg outs, b_lean_obj_arg conds,
                            uint32_t necond, b_lean_obj_arg qk) {
  static __thread st_t S;   /* large (register file); one check at a time per thread */
  const uint32_t one = 1;
  if (*(const uint8_t *)&one != 1) return 0;               /* tape is little-endian */
  size_t nb = lean_sarray_size(code);
  if (nb % 12 != 0 || nb == 0 || nb / 12 > RFG_MAXREG) return 0;
  if (d == 0 || d > RFG_MAXD || lean_sarray_size(box) != 2 * (size_t)d) return 0;
  if (l0 >= (1u << 20)) return 0;
  S.n = (uint32_t)(nb / 12);
  S.nreg = S.n;
  if (!(S.reg = reg_buf(S.nreg))) return 0;
  S.code = (const uint32_t *)lean_sarray_cptr(code);
  S.nk = lean_sarray_size(consts) / 2;
  S.k = lean_float_array_cptr(consts);
  /* validate the tape once: operands refer to earlier registers / existing constants */
  for (uint32_t k = 0; k < S.n; k++) {
    uint32_t op = S.code[3 * k], a = S.code[3 * k + 1], b = S.code[3 * k + 2];
    if (op > 12) return 0;
    if (op == 1 && a >= S.nk) return 0;
    if ((op >= 2 && op <= 12) && a >= k) return 0;
    if (((op >= 2 && op <= 4) || op == 7 || op == 12) && b >= k) return 0;
    if (op == 9 && b >= lean_array_size(fns)) return 0;
  }
  S.fmt2 = fmt2 != 0; S.fmt3 = fmt2 == 3; S.outs = NULL; S.conds = NULL; S.ncond = 0;
  S.ncondAll = 0; S.qk = NULL; S.atoms = NULL; S.natoms = 0;
  if (fmt2) {
    /* outs: d + 1 registers (f, then the d partial derivatives; fmt3: then the d*d Hessian
       entries); conds: (kind <= 2, register) */
    size_t no = S.fmt3 ? 1 + (size_t)d + (size_t)d * d : (size_t)d + 1;
    if (lean_sarray_size(outs) != 4 * no) return 0;
    S.outs = (const uint32_t *)lean_sarray_cptr(outs);
    for (size_t j = 0; j < no; j++) if (S.outs[j] >= S.n) return 0;
    size_t cb = lean_sarray_size(conds);
    if (cb % 8 != 0) return 0;
    S.ncondAll = (uint32_t)(cb / 8);
    S.ncond = S.fmt3 ? necond : S.ncondAll;
    if (S.ncond > S.ncondAll) return 0;
    S.conds = (const uint32_t *)lean_sarray_cptr(conds);
    for (uint32_t j = 0; j < S.ncondAll; j++) if (S.conds[2 * j] > 2 || S.conds[2 * j + 1] >= S.n) return 0;
    if (S.fmt3) {
      if (lean_sarray_size(qk) != 6) return 0;
      S.qk = lean_float_array_cptr(qk);
    }
  }
  S.fns = (lean_object *)fns; S.atan2fn = (lean_object *)atan2fn;
  S.upper = upper != 0; S.c = c; S.d = d; S.ds = d; S.sr = 0;
  S.s = (const uint8_t *)lean_string_cstr(hex);
  S.slen = lean_string_size(hex) - 1;                      /* UTF-8 bytes without the NUL */
  const double *bx = lean_float_array_cptr(box);
  for (uint32_t j = 0; j < d; j++) { S.env[j].lo = bx[2 * j]; S.env[j].hi = bx[2 * j + 1]; }
  S.pos = 0;
  int nt = n_threads();
  if (nt == 1 || S.slen < 4096) return (uint8_t)walk(&S, l0);
  /* cut depth (affects speed only): at least 64 subtrees per thread, and about 2^(L-6)
     subtrees for a certificate of 2^L bits (bisection trees are very unbalanced) */
  uint32_t cut = 0; while ((1u << cut) < 64u * (unsigned)nt && cut < 24) cut++;
  uint32_t L = 0; while (L < 62 && (4 * (uint64_t)S.slen >> (L + 1)) != 0) L++;
  if (L >= 6 && L - 6 > cut) cut = L - 6;
  if (cut > 24) cut = 24;
  const char *ce = getenv("RFG_CUT");                      /* tuning only */
  if (ce) { long v = atol(ce); if (v >= 0 && v <= 40) cut = (uint32_t)v; }
  tasks_t T = {NULL, 0, 0};
  int ok = top(&S, l0, l0 + cut, &T);
  if (ok && T.n > 0) {
    size_t next = 0; int fail = 0;
    /* the closures are shared by the worker threads (no-op if persistent) */
    lean_mark_mt((lean_object *)fns); lean_mark_mt((lean_object *)atan2fn);
    pthread_t th[64]; worker_t W[64]; int started = 0;
    for (int j = 0; j < nt; j++) {
      W[j].proto = &S; W[j].T = &T; W[j].next = &next; W[j].fail = &fail;
      if (pthread_create(&th[j], NULL, worker, &W[j]) != 0) { fail = 1; break; }
      started++;
    }
    for (int j = 0; j < started; j++) pthread_join(th[j], NULL);
    /* a task not run (failed thread start, early stop) leaves fail = 1 or next < n */
    ok = !fail && next >= T.n;
  }
  free(T.t);
  return (uint8_t)ok;
}

LEAN_EXPORT uint8_t rfg_check(b_lean_obj_arg code, b_lean_obj_arg consts, uint8_t upper,
                              uint64_t c, uint32_t d, uint32_t l0, b_lean_obj_arg hex,
                              b_lean_obj_arg box, b_lean_obj_arg fns, b_lean_obj_arg atan2fn) {
  return check_common(code, consts, upper, c, d, l0, hex, box, fns, atan2fn, 0, NULL, NULL, 0, NULL);
}

/* @[extern "rfg_check_tm"] opaque checkTapeTExt (code : @& ByteArray) (ks : @& FloatArray)
     (outs : @& ByteArray) (conds : @& ByteArray) (upper : UInt8) (c : UInt64) (d : UInt32)
     (l0 : UInt32) (hex : @& String) (box : @& FloatArray) (fns : @& Array (Interval64 → Interval64))
     (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool
   TRUSTED (under native_decide): computes checkGridTSpec e upper c d l0 hex env
   (RealFPGridNative/TM.lean) when checkGridTImpl calls it, with the combined tape `tapeTOf e d`:
   outs = registers of compile e, compile (e.deriv 0), ..., compile (e.deriv (d-1)); conds =
   (0 pos | 1 nz | 2 never, register of compile a) for `domConds e`. */
LEAN_EXPORT uint8_t rfg_check_tm(b_lean_obj_arg code, b_lean_obj_arg consts, b_lean_obj_arg outs,
                                 b_lean_obj_arg conds, uint8_t upper, uint64_t c, uint32_t d,
                                 uint32_t l0, b_lean_obj_arg hex, b_lean_obj_arg box,
                                 b_lean_obj_arg fns, b_lean_obj_arg atan2fn) {
  return check_common(code, consts, upper, c, d, l0, hex, box, fns, atan2fn, 1, outs, conds, 0, NULL);
}

/* @[extern "rfg_check_q2"] opaque checkTapeQExt (code : @& ByteArray) (ks : @& FloatArray)
     (outs : @& ByteArray) (conds : @& ByteArray) (necond : UInt32) (qk : @& FloatArray)
     (upper : UInt8) (c : UInt64) (d : UInt32) (l0 : UInt32) (hex : @& String)
     (box : @& FloatArray) (fns : @& Array (Interval64 → Interval64))
     (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool
   TRUSTED (under native_decide): computes checkGridQSpec e upper c d l0 hex env
   (RealFPGridNative/TM2.lean) when checkGridQImpl calls it, with the combined tape `tapeQOf e d`:
   outs = registers of compile e, compile (e.deriv k) (k < d), compile (hessQ e k j) (row-major);
   conds = domConds e (necond entries), then domConds (e.deriv k) for k < d; qk = ofRat 0,
   ofRat 2, ofRat (1/2). */
LEAN_EXPORT uint8_t rfg_check_q2(b_lean_obj_arg code, b_lean_obj_arg consts, b_lean_obj_arg outs,
                                 b_lean_obj_arg conds, uint32_t necond, b_lean_obj_arg qk,
                                 uint8_t upper, uint64_t c, uint32_t d,
                                 uint32_t l0, b_lean_obj_arg hex, b_lean_obj_arg box,
                                 b_lean_obj_arg fns, b_lean_obj_arg atan2fn) {
  return check_common(code, consts, upper, c, d, l0, hex, box, fns, atan2fn, 3, outs, conds,
                      necond, qk);
}

/* ===================== format 4: disjunctions and monotonicity nodes =====================
   TRUSTED (under native_decide): `rfg_check_v` computes
     checkV as ord act (decodeGridV as d l0 hex act env) env        (RealFPGridNative/Disj.lean)
   when checkGridVImpl calls it with the atoms' tapes `tapeVOf a.e a.ord d` (as format 3 if
   a.ord >= 2, else as format 2) and meta = per atom (upper, c low 32 bits, c high 32 bits,
   necond, ord).
   Every leaf and mono node names its atom (or inherits it below a mono node); the atom's tape is
   selected into the format-2/3 fields of the state and the format-2/3 leaf routines run
   unchanged. */

static inline void sel_atom(st_t *S, uint32_t j) {
  const struct atom_s *A = &S->atoms[j];
  S->code = A->code; S->n = A->n; S->k = A->k; S->nk = A->nk;
  S->outs = A->outs; S->conds = A->conds; S->ncond = A->ncond; S->ncondAll = A->ncondAll;
  S->upper = A->upper; S->c = A->c; S->ord = A->ord; S->fmt3 = A->ord >= 2;
  S->cenReg = A->cenReg[0] ? A->cenReg : NULL; S->cenN = A->cenN;
}

/* cenReg / cenN of an atom (after validation): dependency closure of outs[0], outs[1+i] and the
   first ncond conditions. 0 if out of memory (then the caller fails the check). */
static int cen_lists(struct atom_s *X, uint32_t d) {
  uint8_t *need = (uint8_t *)malloc(X->n);
  if (!need) rfg_oom("cen_lists");
  for (uint32_t i = 0; i < d; i++) {
    memset(need, 0, X->n);
    need[X->outs[0]] = 1; need[X->outs[1 + i]] = 1;
    for (uint32_t j = 0; j < X->ncond; j++) need[X->conds[2 * j + 1]] = 1;
    uint32_t cnt = 0;
    for (uint32_t k = X->n; k-- > 0;) {
      if (!need[k]) continue;
      cnt++;
      uint32_t op = X->code[3 * k], a = X->code[3 * k + 1], b = X->code[3 * k + 2];
      if (op >= 2 && op <= 12) need[a] = 1;                          /* operand a (k > a) */
      if ((op >= 2 && op <= 4) || op == 7 || op == 12) need[b] = 1;   /* operand b */
    }
    X->cenReg[i] = (uint32_t *)malloc(sizeof(uint32_t) * (cnt ? cnt : 1));
    if (!X->cenReg[i]) rfg_oom("cen_lists");
    X->cenN[i] = 0;
    for (uint32_t k = 0; k < X->n; k++) if (need[k]) X->cenReg[i][X->cenN[i]++] = k;
  }
  free(need);
  return 1;
}
static void cen_free(struct atom_s *A, size_t na, uint32_t d) {
  for (size_t a = 0; a < na; a++)
    for (uint32_t i = 0; i < d; i++) { free(A[a].cenReg[i]); A[a].cenReg[i] = NULL; }
}

static double now_s(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + 1e-9 * ts.tv_nsec; }

/* ---- GPU check (`rfg_gpu_check_v`) ----
   The walk is the CPU walk above; natural / centred leaves of atoms whose tapes the kernel
   implements (ops 0-8, 10, 11, atan, acos) are not evaluated in place but appended to the thread's
   batch (box and atom), and a full batch is evaluated by the GPU kernel (grid_gpu_kernel.cu, a
   port of eval_reg / leaf_nat_val / leaf_cen_val / goal_ok). The check holds iff every leaf
   holds, so deferring the leaves gives the same conjunction; an unsupported or failed GPU run
   is redone on the CPU. RFG_GPU_VERIFY=1 also evaluates every batch on the CPU and compares the
   enclosures bit for bit (mismatches on stderr; the result is then the CPU's). */
typedef struct gctx_s {
  rfg_gpu_job *job;
  uint8_t cap[64];                          /* atom j: leaves go to the GPU */
  uint32_t d; size_t bcap; int verify, prof;
  size_t leaves, batches, mism, cpuRedo;    /* statistics (under mu) */
  double gpuTime;
  pthread_mutex_t mu;
} gctx_t;
typedef struct gbatch_s { double *env; uint8_t *meta; size_t n; uint64_t *out; } gbatch_t;

static gbatch_t *gb_new(const gctx_t *G) {
  gbatch_t *b = (gbatch_t *)calloc(1, sizeof *b);
  if (!b) return NULL;
  b->env = (double *)malloc(sizeof(double) * 2 * G->d * G->bcap);
  b->meta = (uint8_t *)malloc(G->bcap);
  b->out = G->verify ? (uint64_t *)malloc(32 * G->bcap) : NULL;
  if (!b->env || !b->meta || (G->verify && !b->out)) { free(b->env); free(b->meta); free(b->out); free(b); return NULL; }
  return b;
}
static void gb_free(gbatch_t *b) { if (b) { free(b->env); free(b->meta); free(b->out); free(b); } }

static int same_bits(double x, double y) { return bits(x) == bits(y) || (isnan(x) && isnan(y)); }

/* evaluate leaf t of the batch on the CPU (S: scratch state; env restored afterwards) */
static int gb_cpu_leaf(st_t *S, const gbatch_t *b, size_t t, size_t stride, iv *F, int *eok) {
  iv save[RFG_MAXD];
  memcpy(save, S->env, sizeof(iv) * S->d);
  for (uint32_t j = 0; j < S->d; j++) { S->env[j].lo = b->env[(2 * j) * stride + t]; S->env[j].hi = b->env[(2 * j + 1) * stride + t]; }
  uint8_t m = b->meta[t];
  sel_atom(S, m >> 1);
  *eok = (m & 1) ? leaf_cen_val(S, F) : leaf_nat_val(S, F);
  int g = *eok && goal_ok(S, *F);
  memcpy(S->env, save, sizeof(iv) * S->d);
  return g;
}

/* reorder the batch's leaves by meta (stable counting sort; the batch is a set of leaves, so
   the order does not matter for the result) */
static void gb_sort(gbatch_t *b, size_t n, uint32_t d, size_t stride) {
  size_t cnt[129] = {0};
  for (size_t t = 0; t < n; t++) cnt[b->meta[t] + 1]++;
  int sorted = 1;
  for (size_t t = 1; t < n && sorted; t++) sorted = b->meta[t - 1] <= b->meta[t];
  if (sorted) return;
  for (int k = 0; k < 128; k++) cnt[k + 1] += cnt[k];
  size_t *perm = (size_t *)malloc(sizeof(size_t) * n);
  double *col = (double *)malloc(sizeof(double) * n);
  uint8_t *m2 = (uint8_t *)malloc(n);
  if (!perm || !col || !m2) { free(perm); free(col); free(m2); return; }
  for (size_t t = 0; t < n; t++) perm[cnt[b->meta[t]]++] = t;   /* perm[new] = old */
  for (uint32_t c = 0; c < 2 * d; c++) {
    double *e = b->env + c * stride;
    for (size_t t = 0; t < n; t++) col[t] = e[perm[t]];
    memcpy(e, col, sizeof(double) * n);
  }
  for (size_t t = 0; t < n; t++) m2[t] = b->meta[perm[t]];
  memcpy(b->meta, m2, n);
  free(perm); free(col); free(m2);
}

/* evaluate and empty the batch; 1 iff every leaf in it holds (S->atom selection is restored by
   the caller's next sel_atom: every leaf / mono test selects its atom first) */
static int gb_flush(st_t *S) {
  gbatch_t *b = S->gb; gctx_t *G = S->gc;
  size_t n = b->n;
  if (n == 0) return 1;
  b->n = 0;
  uint64_t fail = n;
  double t0 = G->prof ? now_s() : 0;
  gb_sort(b, n, G->d, G->bcap);           /* group leaves by (atom, kind): less warp divergence */
  int ran = rfg_gpu_job_run(G->job, b->env, b->meta, n, G->d, G->bcap, &fail, b->out);
  double t1 = G->prof ? now_s() : 0;
  int ok;
  size_t mism = 0, redo = 0;
  if (!ran) {                                                /* GPU error: the CPU decides */
    redo = n; ok = 1;
    for (size_t t = 0; t < n && ok; t++) { iv F; int e; ok = gb_cpu_leaf(S, b, t, G->bcap, &F, &e); }
  } else if (G->verify) {
    ok = 1;
    for (size_t t = 0; t < n; t++) {
      iv F; int e;
      int g = gb_cpu_leaf(S, b, t, G->bcap, &F, &e);
      const uint64_t *o = b->out + 4 * t;
      int same = (int)o[0] == e && (int)o[3] == g &&
                 (!e || (same_bits(F.lo, D_of(o[1])) && same_bits(F.hi, D_of(o[2]))));
      if (!same) {
        if (mism < 5) fprintf(stderr, "rfg gpu verify: leaf mismatch (atom %u kind %u): cpu ok %d [%a, %a] goal %d; gpu ok %d [%a, %a] goal %d\n",
                              b->meta[t] >> 1, b->meta[t] & 1, e, F.lo, F.hi, g, (int)o[0], D_of(o[1]), D_of(o[2]), (int)o[3]);
        mism++;
      }
      ok = ok && g;
    }
    if ((fail < n) == ok) { mism++; fprintf(stderr, "rfg gpu verify: batch verdict mismatch\n"); }
  } else ok = fail >= n;
  pthread_mutex_lock(&G->mu);
  G->leaves += n; G->batches++; G->mism += mism; G->cpuRedo += redo; G->gpuTime += t1 - t0;
  pthread_mutex_unlock(&G->mu);
  return ok;
}

/* a natural (cen = 0) or centred leaf of atom j, which the GPU handles: queue it */
static int gb_push(st_t *S, uint32_t j, int cen) {
  gbatch_t *b = S->gb; const gctx_t *G = S->gc;
  size_t t = b->n++;
  for (uint32_t i = 0; i < S->d; i++) { b->env[(2 * i) * G->bcap + t] = S->env[i].lo; b->env[(2 * i + 1) * G->bcap + t] = S->env[i].hi; }
  b->meta[t] = (uint8_t)(2 * j + (cen ? 1 : 0));
  if (b->n == G->bcap) return gb_flush(S);
  return 1;
}

/* the kernel implements this atom's tape */
static int gpu_capable(const struct atom_s *X) {
  if (X->n > RFG_MAXREG) return 0;
  for (uint32_t k = 0; k < X->n; k++) {
    uint32_t op = X->code[3 * k], b = X->code[3 * k + 2];
    if (op == 12 || (op == 9 && b != 4 && b != 12) || op > 12) return 0;   /* fn 4 atan, 12 acos */
  }
  return X->cenReg[0] != NULL || X->n == 0;
}

/* build the device copy of the atoms; 1 if the GPU is used for this check */
/* free the job, then end the GPU session (releases the CUDA context and the GPU slot) */
static void gpu_teardown(gctx_t *G) { rfg_gpu_job_free(G->job); G->job = NULL; pthread_mutex_destroy(&G->mu); rfg_gpu_release(); }
static int gpu_setup(gctx_t *G, const struct atom_s *A, size_t na, uint32_t d, int prof) {
  static int noted = 0;
  memset(G, 0, sizeof *G);
  G->d = d; G->prof = prof;
  if (d > RFG_GPU_MAXD || na > 64) {                       /* the kernel's arrays, cap[64], 7-bit atom in meta */
    if (!__atomic_exchange_n(&noted, 1, __ATOMIC_ACQ_REL))
      fprintf(stderr, "rfg_gpu_check_v: more than %d variables or 64 atoms; checking on the CPU\n", RFG_GPU_MAXD);
    return 0;
  }
  const char *v = getenv("RFG_GPU_VERIFY");
  G->verify = v && v[0] && strcmp(v, "0") != 0;
  const char *bc = getenv("RFG_GPU_BATCH");
  G->bcap = bc ? (size_t)atol(bc) : ((size_t)1 << 19);
  if (G->bcap < 1) G->bcap = 1;
  if (!rfg_gpu_available()) {
    if (!__atomic_exchange_n(&noted, 1, __ATOMIC_ACQ_REL))
      fprintf(stderr, "rfg_gpu_check_v: no usable GPU (%s); checking on the CPU\n", rfg_gpu_status());
    return 0;
  }
  size_t npool = 0, nk = 0; uint32_t maxn = 1; int any = 0;
  for (size_t a = 0; a < na; a++) {
    G->cap[a] = (uint8_t)gpu_capable(&A[a]);
    if (!G->cap[a]) continue;
    any = 1;
    const struct atom_s *X = &A[a];
    npool += 3 * (size_t)X->n + (d + 1) + 2 * (size_t)X->ncondAll;
    for (uint32_t i = 0; i < d; i++) npool += X->cenN[i];
    nk += 2 * X->nk;
    if (X->n > maxn) maxn = X->n;
  }
  if (!any) { rfg_gpu_release(); return 0; }
  rfg_atom_g *AG = (rfg_atom_g *)calloc(na, sizeof(rfg_atom_g));
  uint32_t *pool = (uint32_t *)malloc(sizeof(uint32_t) * (npool ? npool : 1));
  double *kp = (double *)malloc(sizeof(double) * (nk ? nk : 1));
  int ok = AG && pool && kp;
  if (ok) {
    size_t po = 0, ko = 0;
    for (size_t a = 0; a < na; a++) {
      if (!G->cap[a]) continue;
      const struct atom_s *X = &A[a];
      rfg_atom_g *g = &AG[a];
      g->n = X->n; g->ncond = X->ncond; g->upper = (uint32_t)X->upper; g->ord = X->ord; g->c = X->c;
      g->codeOff = (uint32_t)po; memcpy(pool + po, X->code, 12 * (size_t)X->n); po += 3 * (size_t)X->n;
      g->outsOff = (uint32_t)po; memcpy(pool + po, X->outs, 4 * (size_t)(d + 1)); po += d + 1;
      g->condsOff = (uint32_t)po; memcpy(pool + po, X->conds, 8 * (size_t)X->ncondAll); po += 2 * (size_t)X->ncondAll;
      for (uint32_t i = 0; i < d; i++) {
        g->lstOff[i] = (uint32_t)po; g->lstN[i] = X->cenN[i];
        memcpy(pool + po, X->cenReg[i], 4 * (size_t)X->cenN[i]); po += X->cenN[i];
      }
      g->kOff = (uint32_t)ko; memcpy(kp + ko, X->k, 16 * X->nk); ko += 2 * X->nk;
    }
    G->job = rfg_gpu_job_new(AG, (uint32_t)na, pool, npool, kp, nk, maxn);
    ok = G->job != NULL;
    if (!ok && !__atomic_exchange_n(&noted, 1, __ATOMIC_ACQ_REL))
      fprintf(stderr, "rfg_gpu_check_v: GPU setup failed (%s); checking on the CPU\n", rfg_gpu_status());
    if (!ok) rfg_gpu_release();   /* the CPU checks; no GPU session stays open */
  }
  free(AG); free(pool); free(kp);
  if (!ok && !(AG && pool && kp)) rfg_gpu_release();
  if (ok) pthread_mutex_init(&G->mu, NULL);
  return ok;
}

/* readBits: w bits from S->pos, most significant first */
static inline uint32_t read_bits(st_t *S, uint32_t w) {
  uint32_t v = 0;
  for (uint32_t t = 0; t < w; t++) v = 2 * v + (uint32_t)bit_at(S, S->pos + t);
  S->pos += w;
  return v;
}

/* splitVar d l env (d = S->ds, the split variables): first i in the cyclic order from l % d with
   lo < hi, else l % d */
static inline uint32_t split_var(const st_t *S, uint32_t l) {
  uint32_t i0 = l % S->ds;
  if (S->sr == 1) {
    /* splitVarW (format 4c): the largest binary64 width hi - lo among lo < hi, ties (and NaN
       widths, never greater) to the first in the cyclic order from l % ds */
    int have = 0; uint32_t best = i0; double bw = 0;
    for (uint32_t t = 0; t < S->ds; t++) {
      uint32_t i = (i0 + t) % S->ds;
      if (S->env[i].lo < S->env[i].hi) {
        double w = S->env[i].hi - S->env[i].lo;
        if (!have) { have = 1; best = i; bw = w; }
        else if (bw < w) { best = i; bw = w; }
      }
    }
    return best;
  }
  for (uint32_t t = 0; t < S->ds; t++) {
    uint32_t i = (i0 + t) % S->ds;
    if (S->env[i].lo < S->env[i].hi) return i;
  }
  return i0;
}

/* KF.finK (bits of x): not NaN, not infinite */
static inline int fin_ok(double x) { uint64_t b = bits(x); return !kf_isnan(b) && !kf_isinf(b); }

/* monoOK e upper inc i env (i < d already checked): (domConds e).all (condF env), the sign of
   bitsOf (evalFE env (compile (e.deriv i))) = register outs[1+i] (gGe zeroHi / gLe zeroLo, with
   zeroLo = zeroHi = bits of +0.0 = 0), and finK of the face point. */
static int mono_ok(st_t *S, uint32_t i, int inc, double pt) {
  uint32_t top = S->outs[1 + i];
  for (uint32_t j = 0; j < S->ncond; j++) if (S->conds[2 * j + 1] > top) top = S->conds[2 * j + 1];
  if (!eval_tape(S, top)) return 0;
  for (uint32_t j = 0; j < S->ncond; j++) {
    uint32_t kind = S->conds[2 * j];
    iv X = S->reg[S->conds[2 * j + 1]];
    if (!(kind == 0 ? posK_iv(X) : kind == 1 ? nzK_iv(X) : 0)) return 0;
  }
  iv D = S->reg[S->outs[1 + i]];
  uint64_t lo = bits(D.lo), hi = bits(D.hi);
  if (kf_isnan(lo) || kf_isnan(hi)) return 0;
  if (inc ? !kf_le(0, lo) : !kf_le(hi, 0)) return 0;
  return fin_ok(pt);
}

/* decV and checkV fused (act < 0: none) */
static int walkV(st_t *S, uint32_t l, int act) {
  if (bit_at(S, S->pos)) {
    S->pos++;
    uint32_t i = split_var(S, l);
    iv save = S->env[i];
    double m = midF(save.lo, save.hi);
    if (isnan(m)) return 0;
    S->env[i].hi = m;
    int ok = walkV(S, l + 1, act);
    if (ok) {
      S->env[i].lo = m; S->env[i].hi = save.hi;
      ok = walkV(S, l + 1, act);
    }
    S->env[i] = save;
    return ok;
  }
  int b1 = bit_at(S, S->pos + 1), b2 = bit_at(S, S->pos + 2);
  S->pos += 3;
  uint32_t j = act < 0 ? read_bits(S, S->wk) : (uint32_t)act;
  if (!b1 || !b2) {                                          /* leaves: as[j]? = none -> false */
    if (j >= S->natoms) return 0;
    if (!b1 && S->gb && S->gc->cap[j]) return gb_push(S, j, b2);
    sel_atom(S, j);
    if (!b1) return b2 ? leaf_cen_ok(S) : leaf_nat_ok(S);
    return S->ord >= 2 ? leaf_q2_ok(S) : 0;                  /* Nat.ble 2 a.ord */
  }
  uint32_t i = read_bits(S, S->wd);                           /* mono */
  int inc = bit_at(S, S->pos); S->pos++;
  if (j >= S->natoms || i >= S->ds) return 0;                /* decodes to `bad` (i < d of decV) */
  sel_atom(S, j);
  iv save = S->env[i];
  double pt = (inc == S->upper) ? save.hi : save.lo;          /* monoPt */
  if (!mono_ok(S, i, inc, pt)) return 0;
  S->env[i].lo = pt; S->env[i].hi = pt;
  int ok = walkV(S, l, (int)j);
  S->env[i] = save;
  return ok;
}

/* skip a format-4 subtree (bits only; past the end every bit is 0, i.e. a natural leaf) */
static size_t skipV(const st_t *S, size_t pos, int focused) {
  if (bit_at(S, pos)) return skipV(S, skipV(S, pos + 1, focused), focused);
  int b1 = bit_at(S, pos + 1), b2 = bit_at(S, pos + 2);
  pos += 3 + (focused ? 0 : S->wk);
  if (!(b1 && b2)) return pos;
  return skipV(S, pos + S->wd + 1, 1);
}

static int topV(st_t *S, uint32_t l, uint32_t cut, int act, tasks_t *T) {
  if (l >= cut && bit_at(S, S->pos)) {
    if (T->n == T->cap) {
      size_t nc = T->cap ? 2 * T->cap : 1024;
      task_t *p = (task_t *)realloc(T->t, nc * sizeof(task_t));
      if (!p) rfg_oom("topV");
      T->t = p; T->cap = nc;
    }
    task_t *t = &T->t[T->n++];
    t->pos = S->pos; t->l = l; t->act = act;
    memcpy(t->env, S->env, sizeof S->env);
    S->pos = skipV(S, S->pos, act >= 0);
    return 1;
  }
  if (!bit_at(S, S->pos)) {
    /* a leaf: run it here; a mono node: recurse (same level) */
    int b1 = bit_at(S, S->pos + 1), b2 = bit_at(S, S->pos + 2);
    if (!(b1 && b2)) return walkV(S, l, act);
    size_t p0 = S->pos;
    S->pos += 3;
    uint32_t j = act < 0 ? read_bits(S, S->wk) : (uint32_t)act;
    uint32_t i = read_bits(S, S->wd);
    int inc = bit_at(S, S->pos); S->pos++;
    (void)p0;
    if (j >= S->natoms || i >= S->ds) return 0;
    sel_atom(S, j);
    iv save = S->env[i];
    double pt = (inc == S->upper) ? save.hi : save.lo;
    if (!mono_ok(S, i, inc, pt)) return 0;
    S->env[i].lo = pt; S->env[i].hi = pt;
    int ok = topV(S, l, cut, (int)j, T);
    S->env[i] = save;
    return ok;
  }
  S->pos++;
  uint32_t i = split_var(S, l);
  iv save = S->env[i];
  double m = midF(save.lo, save.hi);
  if (isnan(m)) return 0;
  S->env[i].hi = m;
  int ok = topV(S, l + 1, cut, act, T);
  if (ok) {
    S->env[i].lo = m; S->env[i].hi = save.hi;
    ok = topV(S, l + 1, cut, act, T);
  }
  S->env[i] = save;
  return ok;
}

/* Profiling only (RFG_PROFILE set): count the leaves / mono nodes of a format-4 subtree (bits
   only, like skipV) and time the phases on stderr. Never changes a result. */
static size_t countV(const st_t *S, size_t pos, int focused, size_t *leaves, size_t *monos) {
  if (bit_at(S, pos)) return countV(S, countV(S, pos + 1, focused, leaves, monos), focused, leaves, monos);
  int b1 = bit_at(S, pos + 1), b2 = bit_at(S, pos + 2);
  pos += 3 + (focused ? 0 : S->wk);
  if (!(b1 && b2)) { (*leaves)++; return pos; }
  (*monos)++;
  return countV(S, pos + S->wd + 1, 1, leaves, monos);
}
/* Scheduling only: the number of split nodes at each depth (relative, < 64) of a format-4
   subtree, bits only (mono nodes keep the depth, as in walkV). */
static size_t levelsV(const st_t *S, size_t pos, int focused, uint32_t l, size_t *cnt) {
  if (bit_at(S, pos)) {
    if (l < 64) cnt[l]++;
    return levelsV(S, levelsV(S, pos + 1, focused, l + 1, cnt), focused, l + 1, cnt);
  }
  int b1 = bit_at(S, pos + 1), b2 = bit_at(S, pos + 2);
  pos += 3 + (focused ? 0 : S->wk);
  if (!(b1 && b2)) return pos;
  return levelsV(S, pos + S->wd + 1, 1, l, cnt);
}

static uint32_t wOf(uint32_t n) { uint32_t w = 0; if (n <= 1) return 0; n -= 1; while (n) { w++; n >>= 1; } return w; }

/* @[extern "rfg_check_v"] opaque checkTapeVExt (codes : @& Array ByteArray)
     (kss : @& Array FloatArray) (outss : @& Array ByteArray) (condss : @& Array ByteArray)
     (meta : @& ByteArray) (qk : @& FloatArray) (d l0 act : UInt32) (hex : @& String)
     (box : @& FloatArray) (fns : @& Array (Interval64 → Interval64))
     (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool */
static uint8_t check_v_common(b_lean_obj_arg codes, b_lean_obj_arg kss, b_lean_obj_arg outss,
                              b_lean_obj_arg condss, b_lean_obj_arg meta, b_lean_obj_arg qk,
                              uint32_t d, uint32_t l0, uint32_t act,
                              b_lean_obj_arg hex, b_lean_obj_arg box, b_lean_obj_arg fns,
                              b_lean_obj_arg atan2fn, int gpu) {
  static __thread st_t S;
  static __thread struct atom_s A[RFG_MAXATOMS];
  const uint32_t one = 1;
  if (*(const uint8_t *)&one != 1) return 0;
  size_t na = lean_array_size(codes);
  if (na == 0 || na > RFG_MAXATOMS || lean_array_size(kss) != na || lean_array_size(outss) != na ||
      lean_array_size(condss) != na || lean_sarray_size(meta) != 20 * na) return 0;
  /* d: the split variables (checkGridV's d); nv = env.length >= d: the box's variables, the last
     nv - d of them parameters (never split: decV only splits among the first d) */
  /* bits 8..: the split rule (`checkGridVImpl` / `gpuCheckV` pass d + 256 * sr, sr <= 1: 0 the
     rotation, 1 format 4c, the widest variable). The certificate walk (split_var, per box) is the
     same on the CPU and GPU paths; the GPU only evaluates leaves */
  const uint32_t sr = d >> 8;
  d &= 255u;
  if (sr > 1) return 0;
  size_t bsz = lean_sarray_size(box);
  if (bsz % 2 != 0) return 0;
  const uint32_t nv = (uint32_t)(bsz / 2);
  if (d == 0 || nv > RFG_MAXD || nv < d) return 0;
  if (l0 >= (1u << 20) || act > na) return 0;
  const uint32_t *M = (const uint32_t *)lean_sarray_cptr(meta);
  int anyq2 = 0;
  for (size_t a = 0; a < na; a++) {
    int q2 = M[5 * a + 4] >= 2;
    anyq2 |= q2;
    b_lean_obj_arg code = lean_array_get_core(codes, a);
    size_t nb = lean_sarray_size(code);
    if (nb % 12 != 0 || nb == 0 || nb / 12 > RFG_MAXREG) return 0;
    struct atom_s *X = &A[a];
    X->n = (uint32_t)(nb / 12);
    X->code = (const uint32_t *)lean_sarray_cptr(code);
    b_lean_obj_arg ks = lean_array_get_core(kss, a);
    X->nk = lean_sarray_size(ks) / 2;
    X->k = lean_float_array_cptr(ks);
    for (uint32_t k = 0; k < X->n; k++) {
      uint32_t op = X->code[3 * k], aa = X->code[3 * k + 1], b = X->code[3 * k + 2];
      if (op > 12) return 0;
      if (op == 1 && aa >= X->nk) return 0;
      if ((op >= 2 && op <= 12) && aa >= k) return 0;
      if (((op >= 2 && op <= 4) || op == 7 || op == 12) && b >= k) return 0;
      if (op == 9 && b >= lean_array_size(fns)) return 0;
    }
    b_lean_obj_arg outs = lean_array_get_core(outss, a);
    size_t no = q2 ? 1 + (size_t)nv + (size_t)nv * nv : (size_t)nv + 1;
    if (lean_sarray_size(outs) != 4 * no) return 0;
    X->outs = (const uint32_t *)lean_sarray_cptr(outs);
    for (size_t j = 0; j < no; j++) if (X->outs[j] >= X->n) return 0;
    b_lean_obj_arg conds = lean_array_get_core(condss, a);
    size_t cb = lean_sarray_size(conds);
    if (cb % 8 != 0) return 0;
    X->ncondAll = (uint32_t)(cb / 8);
    X->ncond = M[5 * a + 3];
    if (X->ncond > X->ncondAll) return 0;
    if (!q2 && X->ncond != X->ncondAll) return 0;
    X->conds = (const uint32_t *)lean_sarray_cptr(conds);
    for (uint32_t j = 0; j < X->ncondAll; j++) if (X->conds[2 * j] > 2 || X->conds[2 * j + 1] >= X->n) return 0;
    if (M[5 * a] > 1) return 0;
    X->upper = M[5 * a] != 0;
    X->c = (uint64_t)M[5 * a + 1] | ((uint64_t)M[5 * a + 2] << 32);
    X->ord = M[5 * a + 4];
  }
  memset(&S, 0, offsetof(st_t, env));
  S.fmt2 = 1;
  S.qk = NULL;
  if (anyq2) {
    if (lean_sarray_size(qk) != 6) return 0;
    S.qk = lean_float_array_cptr(qk);
  }
  S.atoms = A; S.natoms = (uint32_t)na;
  S.nreg = 0;
  for (size_t a = 0; a < na; a++) if (A[a].n > S.nreg) S.nreg = A[a].n;
  if (!(S.reg = reg_buf(S.nreg))) return 0;
  S.wk = wOf((uint32_t)na); S.wd = wOf(d);
  S.fns = (lean_object *)fns; S.atan2fn = (lean_object *)atan2fn;
  S.d = nv; S.ds = d; S.sr = sr;
  S.s = (const uint8_t *)lean_string_cstr(hex);
  S.slen = lean_string_size(hex) - 1;
  const double *bx = lean_float_array_cptr(box);
  for (uint32_t j = 0; j < nv; j++) { S.env[j].lo = bx[2 * j]; S.env[j].hi = bx[2 * j + 1]; }
  S.pos = 0;
  for (size_t a = 0; a < na; a++) for (uint32_t i = 0; i < RFG_MAXD; i++) A[a].cenReg[i] = NULL;
  int nopr = !gpu && getenv("RFG_NOPRUNE") != NULL;        /* tuning / A-B testing only */
  if (!nopr)
    for (size_t a = 0; a < na; a++)
      if (!cen_lists(&A[a], nv)) { cen_free(A, na, nv); return 0; }
  sel_atom(&S, 0);
  int a0 = act == 0 ? -1 : (int)(act - 1);
  int nt = n_threads();
  int prof = getenv("RFG_PROFILE") != NULL;
  gctx_t GC;
  if (gpu) {
    S.gc = gpu_setup(&GC, A, na, nv, prof) ? &GC : NULL;
    if (S.gc && !(S.gb = gb_new(&GC))) { gpu_teardown(&GC); S.gc = NULL; }
  }
  double t0 = 0;
  if (prof) {
    size_t lv = 0, mn = 0;
    t0 = now_s();
    size_t end = countV(&S, 0, a0 >= 0, &lv, &mn);
    fprintf(stderr, "rfg_check_v profile: %zu hex digits, %zu bits read, %zu leaves, %zu mono nodes; bit walk (1 thread) %.3f s\n",
            S.slen, end, lv, mn, now_s() - t0);
    t0 = now_s();
  }
  int ok;
  uint32_t cut = 0;
  tasks_t T = {NULL, 0, 0};
  double t1 = 0;
  if (nt == 1 || S.slen < 4096) {
    ok = walkV(&S, l0, a0);
    if (ok && S.gb) ok = gb_flush(&S);
    if (prof) fprintf(stderr, "rfg_check_v profile: serial check %.3f s -> %d\n", now_s() - t0, ok);
  } else {
    while ((1u << cut) < 64u * (unsigned)nt && cut < 24) cut++;
    uint32_t L = 0; while (L < 62 && (4 * (uint64_t)S.slen >> (L + 1)) != 0) L++;
    if (L >= 6 && L - 6 > cut) cut = L - 6;
    if (cut > 24) cut = 24;
    const char *ce = getenv("RFG_CUT");
    if (ce) { long v = atol(ce); if (v >= 0 && v <= 40) cut = (uint32_t)v; }
    else if (!getenv("RFG_FIXEDCUT")) {
      /* lopsided trees: the first depth with at least 256 subtrees per thread (at most 2^20),
         but never shallower than the size-based cut (a skewed tree can have 256/thread subtrees
         at a shallow depth that are still very unequal) */
      size_t cnt[64] = {0};
      levelsV(&S, 0, a0 >= 0, 0, cnt);
      uint32_t c = 0;
      while (c < 40 && cnt[c] < 256u * (size_t)nt && cnt[c + 1] != 0 && cnt[c + 1] <= (1u << 20)) c++;
      if (cnt[c] < 256u * (size_t)nt) {   /* small tree: never 256/thread; take the widest level */
        uint32_t b = 0;
        for (uint32_t k = 1; k <= c; k++) if (cnt[k] > cnt[b]) b = k;
        c = b;
      }
      if (c < cut && cnt[cut] != 0 && cnt[cut] <= (1u << 20)) c = cut;
      cut = c;
    }
    ok = topV(&S, l0, l0 + cut, a0, &T);
    if (ok && S.gb) ok = gb_flush(&S);
    t1 = prof ? now_s() : 0;
    if (ok && T.n > 0) {
      size_t next = 0; int fail = 0;
      lean_mark_mt((lean_object *)fns); lean_mark_mt((lean_object *)atan2fn);
      pthread_t th[64]; worker_t W[64]; int started = 0;
      for (int j = 0; j < nt; j++) {
        W[j].proto = &S; W[j].T = &T; W[j].next = &next; W[j].fail = &fail;
        if (pthread_create(&th[j], NULL, worker, &W[j]) != 0) { fail = 1; break; }
        started++;
      }
      for (int j = 0; j < started; j++) pthread_join(th[j], NULL);
      ok = !fail && next >= T.n;
    }
    if (prof) fprintf(stderr, "rfg_check_v profile: top (serial, cut %u) %.3f s, %zu tasks, %d threads %.3f s -> %d\n",
                      cut, t1 - t0, T.n, nt, now_s() - t1, ok);
  }
  if (S.gc) {
    if (prof || GC.verify)
      fprintf(stderr, "rfg_gpu_check_v: %zu leaves on the GPU in %zu batches, GPU calls %.3f s, %zu redone on the CPU%s%zu mismatches\n",
              GC.leaves, GC.batches, GC.gpuTime, GC.cpuRedo, GC.verify ? ", verify: " : ", ", GC.mism);
    if (GC.verify && GC.mism) ok = 0;    /* verify mode: a GPU/CPU disagreement fails the check */
    gb_free(S.gb); S.gb = NULL;
    gpu_teardown(&GC); S.gc = NULL;
  }
  free(T.t);
  cen_free(A, na, nv);
  return (uint8_t)ok;
}

/* @[extern "rfg_check_v"] (the CPU check, under native_decide) */
LEAN_EXPORT uint8_t rfg_check_v(b_lean_obj_arg codes, b_lean_obj_arg kss, b_lean_obj_arg outss,
                                b_lean_obj_arg condss, b_lean_obj_arg meta, b_lean_obj_arg qk,
                                uint32_t d, uint32_t l0, uint32_t act,
                                b_lean_obj_arg hex, b_lean_obj_arg box, b_lean_obj_arg fns,
                                b_lean_obj_arg atan2fn) {
  return check_v_common(codes, kss, outss, condss, meta, qk, d, l0, act, hex, box, fns, atan2fn, 0);
}

/* @[extern "rfg_gpu_check_v"] opaque gpuCheckTapeV (same arguments as checkTapeVExt): the same
   check with the leaves evaluated on the GPU. TRUSTED under the axiom
   RealFP.Grid.gpu_check_trusted (not under native_decide's Lean.ofReduceBool alone). Without a
   usable GPU it is the CPU check (one note on stderr). */
LEAN_EXPORT uint8_t rfg_gpu_check_v(b_lean_obj_arg codes, b_lean_obj_arg kss, b_lean_obj_arg outss,
                                    b_lean_obj_arg condss, b_lean_obj_arg meta, b_lean_obj_arg qk,
                                    uint32_t d, uint32_t l0, uint32_t act,
                                    b_lean_obj_arg hex, b_lean_obj_arg box, b_lean_obj_arg fns,
                                    b_lean_obj_arg atan2fn) {
  return check_v_common(codes, kss, outss, condss, meta, qk, d, l0, act, hex, box, fns, atan2fn, 1);
}
