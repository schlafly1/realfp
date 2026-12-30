/*
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* realfp grid: flat-tape leaf-batch evaluators for `iv-tape` (CPU pthreads) and `iv-gpu` (CUDA/NVRTC).
   NO certificate bit-decoding, NO tree-walking, NO box-splitting, NO monotonicity logic: all of
   those stay in Lean's proved `walkVFBatch` (RealFPGridX/VPureBatch.lean).
   This file ONLY evaluates a batch of validated flat tapes on leaf boxes. */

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
double iv64_dir_acos_down(double a);
double iv64_dir_acos_up(double a);

#define IVTB_MAXREG 65536
#define IVTB_MAXD 32
#define IVTB_MAXATOMS 1024

typedef struct { double lo, hi; } iv;
static const iv IV_INVALID = {NAN, NAN};

static inline uint64_t bits(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline double D_of(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
static inline int anynan(iv a, iv b) { return isnan(a.lo) || isnan(a.hi) || isnan(b.lo) || isnan(b.hi); }
static inline double fmax_l(double x, double y) { return (x > y) ? x : y; }
static inline double fmin_l(double x, double y) { return (x < y) ? x : y; }
static inline double midF(double lo, double hi) { return lo * 0.5 + hi * 0.5; }

static inline iv iv_add(iv a, iv b) {
  if (anynan(a, b)) return IV_INVALID;
  iv r = {iv64_dir_add_down(a.lo, b.lo), iv64_dir_add_up(a.hi, b.hi)}; return r;
}
static inline iv iv_sub(iv a, iv b) {
  if (anynan(a, b)) return IV_INVALID;
  iv r = {iv64_dir_sub_down(a.lo, b.hi), iv64_dir_sub_up(a.hi, b.lo)}; return r;
}
static inline void acc_corner(double x, double y, double *lo, double *hi, int *got) {
  if ((x == 0 && isinf(y)) || (y == 0 && isinf(x))) return;
  double d = iv64_dir_mul_down(x, y), u = iv64_dir_mul_up(x, y);
  if (isnan(d) || isnan(u)) return;
  if (!*got) { *lo = d; *hi = u; *got = 1; return; }
  if (d < *lo) *lo = d;
  if (u > *hi) *hi = u;
}
static inline iv iv_mul(iv a, iv b) {
  if (anynan(a, b)) return IV_INVALID;
  double lo = 0, hi = 0; int got = 0;
  acc_corner(a.lo, b.lo, &lo, &hi, &got);
  acc_corner(a.lo, b.hi, &lo, &hi, &got);
  acc_corner(a.hi, b.lo, &lo, &hi, &got);
  acc_corner(a.hi, b.hi, &lo, &hi, &got);
  if (!got) { iv w = {-INFINITY, INFINITY}; return w; }
  iv r = {lo, hi}; return r;
}
static inline iv iv_neg(iv a) { iv r = {-a.hi, -a.lo}; return r; }
static inline iv iv_abs(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (0 <= a.lo) return a;
  if (a.hi <= 0) { iv r = {-a.hi, -a.lo}; return r; }
  iv r = {0.0, fmax_l(-a.lo, a.hi)}; return r;
}
static inline iv iv_square(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (0 <= a.lo) { iv r = {iv64_dir_mul_down(a.lo, a.lo), iv64_dir_mul_up(a.hi, a.hi)}; return r; }
  if (a.hi <= 0) { iv r = {iv64_dir_mul_down(a.hi, a.hi), iv64_dir_mul_up(a.lo, a.lo)}; return r; }
  iv r = {0.0, fmax_l(iv64_dir_mul_up(a.lo, a.lo), iv64_dir_mul_up(a.hi, a.hi))}; return r;
}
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
static inline double pow_lo(double f, uint32_t n) { if (isinf(f)) return f; iv p = {f, f}; return iv_ipow(p, n).lo; }
static inline double pow_hi(double f, uint32_t n) { if (isinf(f)) return f; iv p = {f, f}; return iv_ipow(p, n).hi; }
static inline iv iv_pown(iv a, uint32_t n) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (n == 0) { iv r = {1.0, 1.0}; return r; }
  if (n % 2 == 1) { iv r = {pow_lo(a.lo, n), pow_hi(a.hi, n)}; return r; }
  iv b = iv_abs(a);
  iv r = {pow_lo(b.lo, n), pow_hi(b.hi, n)}; return r;
}
static inline int contains_zero(iv a) { return !(isnan(a.lo) || isnan(a.hi)) && a.lo <= 0 && 0 <= a.hi; }
static inline iv iv_inv(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (contains_zero(a)) { iv w = {-INFINITY, INFINITY}; return w; }
  iv r = {iv64_dir_div_down(1.0, a.hi), iv64_dir_div_up(1.0, a.lo)}; return r;
}
static inline iv iv_sqrt(iv a) {
  if (isnan(a.lo) || isnan(a.hi) || a.hi < 0) return IV_INVALID;
  double l = (a.lo < 0) ? 0.0 : a.lo;
  iv r = {iv64_dir_sqrt_down(l), iv64_dir_sqrt_up(a.hi)}; return r;
}
static inline iv iv_hull(iv a, iv b) {
  if (isnan(a.lo) || isnan(a.hi)) return b;
  if (isnan(b.lo) || isnan(b.hi)) return a;
  iv r = {fmin_l(a.lo, b.lo), fmax_l(a.hi, b.hi)}; return r;
}
static inline iv iv_sqrtI(iv a) {
  if (a.lo < 0) { iv z = {0.0, 0.0}; return iv_hull(z, iv_sqrt(a)); }
  return iv_sqrt(a);
}
static inline iv iv_exp(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  iv r = {iv64_dir_exp_down(a.lo), iv64_dir_exp_up(a.hi)}; return r;
}
static inline iv iv_atan(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  iv r = {iv64_dir_atan_down(a.lo), iv64_dir_atan_up(a.hi)}; return r;
}
static inline iv iv_acos(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  double lo = (a.hi < -1.0) ? D_of(0x400921FB54442D18ull) : (1.0 < a.hi) ? 0.0 : iv64_dir_acos_down(a.hi);
  double hi = (a.lo < -1.0) ? D_of(0x400921FB54442D19ull) : (1.0 < a.lo) ? 0.0 : iv64_dir_acos_up(a.lo);
  iv r = {lo, hi}; return r;
}
static inline double log_lo(double x) {
  if (isnan(x)) return NAN;
  if (isinf(x)) return x > 0 ? INFINITY : -INFINITY;
  return (x > 0) ? iv64_dir_log_down(x) : -INFINITY;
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

static inline lean_object *iv_box(iv x) {
  lean_object *o = lean_alloc_ctor(0, 0, 16);
  lean_ctor_set_float(o, 0, x.lo);
  lean_ctor_set_float(o, 8, x.hi);
  return o;
}
static inline iv iv_unbox(b_lean_obj_arg o) { iv r = {lean_ctor_get_float(o, 0), lean_ctor_get_float(o, 8)}; return r; }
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
  int okl = 0, oku = 0;
  int ok_fast = (fabs(a.lo) <= 0x1p20 && fabs(a.hi) <= 0x1p20) &&
                avoids_fast(a.lo, a.hi, cosine ? 2 : 3, &okl) &&
                avoids_fast(a.lo, a.hi, cosine ? 0 : 1, &oku);
  if (!ok_fast) {
    if (f) return call1(f, a);
    iv w = {-1.0, 1.0};
    return w;
  }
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


/* KF bit-pattern comparisons */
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
static inline int kf_lt(uint64_t a, uint64_t b) { return kf_cmp(a, b) == 0; }
static inline int posK_iv(iv X) { uint64_t lo = bits(X.lo), hi = bits(X.hi); return !kf_isnan(lo) && !kf_isnan(hi) && kf_lt(0, lo); }
static inline int nzK_iv(iv X) { uint64_t lo = bits(X.lo), hi = bits(X.hi); return !kf_isnan(lo) && !kf_isnan(hi) && (kf_lt(0, lo) || kf_lt(hi, 0)); }

typedef struct {
  const uint32_t *code;
  uint32_t n;
  const double *k;
  size_t nk;
  const uint32_t *outs;
  uint32_t nouts;
  const uint32_t *conds;
  uint32_t ncond, ncondAll;
  int upper;
  uint64_t c;
  uint32_t ord;
  int pure_c;   /* 1 iff no Lean closure callbacks needed (safe for pthreads) */
  int gpu_ok;   /* 1 iff ops supported by grid_gpu_kernel.cu */
  uint32_t *cenReg[IVTB_MAXD];
  uint32_t cenN[IVTB_MAXD];
} ivtb_atom;

static int ivtb_parse_atoms(b_lean_obj_arg codes, b_lean_obj_arg kss, b_lean_obj_arg outss,
                            b_lean_obj_arg condss, b_lean_obj_arg mt, uint32_t d,
                            ivtb_atom *A, size_t *na_out, uint32_t *maxn_out) {
  size_t na = lean_array_size(codes);
  if (na == 0 || na > IVTB_MAXATOMS || d == 0 || d > IVTB_MAXD) return 0;
  if (lean_array_size(kss) != na || lean_array_size(outss) != na || lean_array_size(condss) != na) return 0;
  if (lean_sarray_size(mt) != 20 * na) return 0;
  const uint32_t *m = (const uint32_t *)lean_sarray_cptr(mt);
  uint32_t maxn = 0;
  memset(A, 0, sizeof(ivtb_atom) * na);
  for (size_t j = 0; j < na; j++) {
    lean_object *cb = lean_array_get_core(codes, j);
    lean_object *kb = lean_array_get_core(kss, j);
    lean_object *ob = lean_array_get_core(outss, j);
    lean_object *db = lean_array_get_core(condss, j);
    size_t csz = lean_sarray_size(cb), osz = lean_sarray_size(ob), dsz = lean_sarray_size(db);
    size_t ksz = lean_sarray_size(kb);
    if (csz % 12 != 0 || osz % 4 != 0 || dsz % 8 != 0 || ksz % 2 != 0) return 0;
    uint32_t n = (uint32_t)(csz / 12);
    uint32_t nouts = (uint32_t)(osz / 4);
    uint32_t ncondAll = (uint32_t)(dsz / 8);
    if (n == 0 || n > IVTB_MAXREG || nouts == 0) return 0;
    const uint32_t *code = (const uint32_t *)lean_sarray_cptr(cb);
    const double *k = lean_float_array_cptr(kb);
    const uint32_t *outs = (const uint32_t *)lean_sarray_cptr(ob);
    const uint32_t *conds = (const uint32_t *)lean_sarray_cptr(db);
    uint32_t upper = m[5 * j], clo = m[5 * j + 1], chi = m[5 * j + 2];
    uint32_t ncond = m[5 * j + 3], ord = m[5 * j + 4];
    if (ncond > ncondAll) return 0;
    for (uint32_t t = 0; t < nouts; t++) if (outs[t] >= n) return 0;
    for (uint32_t t = 0; t < ncondAll; t++) if (conds[2 * t + 1] >= n) return 0;
    int pure_c = 1, gpu_ok = (d <= RFG_IVGPU_MAXD && na <= 128);
    size_t nk = ksz / 2;
    for (uint32_t t = 0; t < n; t++) {
      uint32_t op = code[3 * t], a = code[3 * t + 1], b = code[3 * t + 2];
      if (op == 1 && a >= nk) return 0;
      if (op >= 2 && op <= 12 && a >= t) return 0;
      if (((op >= 2 && op <= 4) || op == 7 || op == 12) && b >= t) return 0;
      if (op > 12) return 0;
      if (op == 12) { pure_c = 0; gpu_ok = 0; }
      if (op == 9) {
        if (b != 0 && b != 1 && b != 2 && b != 3 && b != 4 && b != 12) pure_c = 0;
        if (b != 2 && b != 3 && b != 4 && b != 12) gpu_ok = 0;
      }
    }
    A[j].code = code; A[j].n = n; A[j].k = k; A[j].nk = nk;
    A[j].outs = outs; A[j].nouts = nouts; A[j].conds = conds;
    A[j].ncond = ncond; A[j].ncondAll = ncondAll;
    A[j].upper = upper != 0; A[j].c = ((uint64_t)chi << 32) | (uint64_t)clo;
    A[j].ord = ord; A[j].pure_c = pure_c; A[j].gpu_ok = gpu_ok;
    if (n > maxn) maxn = n;
  }
  *na_out = na;
  *maxn_out = maxn;
  return 1;
}

static int ivtb_build_cen(ivtb_atom *X, uint32_t d) {
  if (X->nouts < d + 1) return 1;
  uint8_t *need = (uint8_t *)malloc(X->n);
  if (!need) return 0;
  for (uint32_t i = 0; i < d; i++) {
    memset(need, 0, X->n);
    need[X->outs[0]] = 1; need[X->outs[1 + i]] = 1;
    for (uint32_t j = 0; j < X->ncond; j++) need[X->conds[2 * j + 1]] = 1;
    uint32_t cnt = 0;
    for (uint32_t k = X->n; k-- > 0;) {
      if (!need[k]) continue;
      cnt++;
      uint32_t op = X->code[3 * k], a = X->code[3 * k + 1], b = X->code[3 * k + 2];
      if (op >= 2 && op <= 12) need[a] = 1;
      if ((op >= 2 && op <= 4) || op == 7 || op == 12) need[b] = 1;
    }
    X->cenReg[i] = (uint32_t *)malloc(sizeof(uint32_t) * (cnt ? cnt : 1));
    if (!X->cenReg[i]) { free(need); return 0; }
    X->cenN[i] = 0;
    for (uint32_t k = 0; k < X->n; k++) if (need[k]) X->cenReg[i][X->cenN[i]++] = k;
  }
  free(need);
  return 1;
}

static void ivtb_free_cen(ivtb_atom *A, size_t na, uint32_t d) {
  for (size_t j = 0; j < na; j++)
    for (uint32_t i = 0; i < d; i++) { free(A[j].cenReg[i]); A[j].cenReg[i] = NULL; }
}

static inline int ivtb_eval_reg(const ivtb_atom *A, const iv *E, uint32_t d, iv *R, uint32_t k,
                                lean_object *fns, lean_object *atan2fn) {
  uint32_t op = A->code[3 * k], a = A->code[3 * k + 1], b = A->code[3 * k + 2];
  switch (op) {
    case 0: { iv z = {0.0, 0.0}; R[k] = a < d ? E[a] : z; break; }
    case 1: R[k].lo = A->k[2 * a]; R[k].hi = A->k[2 * a + 1]; break;
    case 2: R[k] = iv_add(R[a], R[b]); break;
    case 3: R[k] = iv_sub(R[a], R[b]); break;
    case 4: R[k] = iv_mul(R[a], R[b]); break;
    case 5: R[k] = iv_neg(R[a]); break;
    case 6: R[k] = iv_pown(R[a], b); break;
    case 7: R[k] = iv_mul(R[a], iv_inv(R[b])); break;
    case 8: R[k] = iv_sqrtI(R[a]); break;
    case 9:
      switch (b) {
        case 0: R[k] = iv_exp(R[a]); break;
        case 1: R[k] = iv_logI(R[a]); break;
        case 2: R[k] = iv_trig(0, R[a], fns ? lean_array_get_core(fns, 2) : NULL); break;
        case 3: R[k] = iv_trig(1, R[a], fns ? lean_array_get_core(fns, 3) : NULL); break;
        case 4: R[k] = iv_atan(R[a]); break;
        case 12: R[k] = iv_acos(R[a]); break;
        default:
          if (!fns || b >= lean_array_size(fns)) return 0;
          R[k] = call1(lean_array_get_core(fns, b), R[a]);
          break;
      }
      break;
    case 10: R[k] = iv_abs(R[a]); break;
    case 11: R[k] = iv_inv(R[a]); break;
    case 12:
      if (!atan2fn) return 0;
      R[k] = call2(atan2fn, R[a], R[b]);
      break;
    default: return 0;
  }
  return 1;
}

static inline int ivtb_goal_ok(const ivtb_atom *A, iv F) {
  uint64_t lo = bits(F.lo), hi = bits(F.hi);
  if (kf_isnan(lo) || kf_isnan(hi) || kf_isnan(A->c)) return 0;
  return A->upper ? kf_le(hi, A->c) : kf_le(A->c, lo);
}

static int ivtb_eval_leaf(const ivtb_atom *A, iv *E, uint32_t d, int kind, iv *R,
                          lean_object *fns, lean_object *atan2fn) {
  iv F;
  if (kind == 0) {
    uint32_t top = A->outs[0];
    for (uint32_t k = 0; k <= top; k++)
      if (!ivtb_eval_reg(A, E, d, R, k, fns, atan2fn)) return 0;
    F = R[top];
    return ivtb_goal_ok(A, F);
  }
  if (A->nouts < d + 1) return 0;
  iv save[IVTB_MAXD], Ds[IVTB_MAXD], Xs[IVTB_MAXD], Ms[IVTB_MAXD];
  memcpy(save, E, sizeof(iv) * d);
  int nlev = 0, ok = 1;
  iv base = {0.0, 0.0};
  uint32_t i = 0;
  for (;;) {
    while (i < d && !(save[i].lo < save[i].hi)) i++;
    if (i == d) {
      uint32_t top = A->outs[0];
      for (uint32_t k = 0; k <= top; k++)
        if (!ivtb_eval_reg(A, E, d, R, k, fns, atan2fn)) { ok = 0; break; }
      if (ok) base = R[top];
      break;
    }
    double m = midF(save[i].lo, save[i].hi);
    uint64_t mb = bits(m);
    if (A->cenReg[i]) {
      const uint32_t *L = A->cenReg[i];
      uint32_t ln = A->cenN[i];
      for (uint32_t t = 0; t < ln; t++)
        if (!ivtb_eval_reg(A, E, d, R, L[t], fns, atan2fn)) { ok = 0; break; }
    } else {
      uint32_t top = A->outs[0];
      if (A->outs[1 + i] > top) top = A->outs[1 + i];
      for (uint32_t j = 0; j < A->ncond; j++)
        if (A->conds[2 * j + 1] > top) top = A->conds[2 * j + 1];
      for (uint32_t k = 0; k <= top; k++)
        if (!ivtb_eval_reg(A, E, d, R, k, fns, atan2fn)) { ok = 0; break; }
    }
    if (!ok) break;
    int c = 1;
    for (uint32_t j = 0; j < A->ncond && c; j++) {
      uint32_t ck = A->conds[2 * j];
      iv X = R[A->conds[2 * j + 1]];
      c = ck == 0 ? posK_iv(X) : ck == 1 ? nzK_iv(X) : 0;
    }
    iv X = E[i];
    uint64_t xl = bits(X.lo), xh = bits(X.hi);
    c = c && !kf_isnan(mb) && !kf_isinf(mb) && !kf_isnan(xl) && !kf_isnan(xh) &&
        kf_le(xl, mb) && kf_le(mb, xh);
    if (!c) { base = R[A->outs[0]]; break; }
    Ds[nlev] = R[A->outs[1 + i]];
    Xs[nlev] = X;
    Ms[nlev].lo = m; Ms[nlev].hi = m;
    E[i] = Ms[nlev];
    nlev++;
    i++;
  }
  memcpy(E, save, sizeof(iv) * d);
  if (!ok) return 0;
  for (int k = nlev - 1; k >= 0; k--)
    base = iv_add(base, iv_mul(Ds[k], iv_sub(Xs[k], Ms[k])));
  return ivtb_goal_ok(A, base);
}

/* ---- Optional profiling (REALFP_IV_BATCH_PROF=1) ---- */
static double ivtb_now_s(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + 1e-9 * ts.tv_nsec;
}
static struct {
  int init, on;
  size_t cpu_batches, cpu_leaves, gpu_batches, gpu_leaves;
  double cpu_time, gpu_time, unpack_time;
} P;
static void ivtb_prof_report(void) {
  if (!P.on) return;
  if (P.cpu_batches)
    fprintf(stderr, "[iv-tape prof] batches=%zu leaves=%zu eval=%.4fs unpack=%.4fs\n",
            P.cpu_batches, P.cpu_leaves, P.cpu_time, P.unpack_time);
  if (P.gpu_batches)
    fprintf(stderr, "[iv-gpu prof] batches=%zu leaves=%zu gpu=%.4fs unpack=%.4fs\n",
            P.gpu_batches, P.gpu_leaves, P.gpu_time, P.unpack_time);
}
static void ivtb_prof_init(void) {
  if (P.init) return;
  P.init = 1;
  const char *e = getenv("REALFP_IV_BATCH_PROF");
  if (e && e[0] && e[0] != '0') { P.on = 1; atexit(ivtb_prof_report); }
}

/* ---- Parallel CPU worker ---- */
typedef struct {
  const ivtb_atom *A;
  const iv *boxes;     /* ntasks * d */
  const uint32_t *tags;
  size_t start, end;
  uint32_t d, maxn;
  int *failed;
} cpu_work_t;

static void *cpu_worker(void *arg) {
  cpu_work_t *W = (cpu_work_t *)arg;
  iv *R = (iv *)malloc(sizeof(iv) * W->maxn);
  if (!R) { __atomic_store_n(W->failed, 1, __ATOMIC_RELAXED); return NULL; }
  iv E[IVTB_MAXD];
  for (size_t t = W->start; t < W->end; t++) {
    if ((t & 63) == 0 && __atomic_load_n(W->failed, __ATOMIC_RELAXED)) break;
    uint32_t tag = W->tags[t];
    memcpy(E, W->boxes + t * W->d, sizeof(iv) * W->d);
    if (!ivtb_eval_leaf(&W->A[tag >> 1], E, W->d, tag & 1, R, NULL, NULL)) {
      __atomic_store_n(W->failed, 1, __ATOMIC_RELAXED);
      break;
    }
  }
  free(R);
  return NULL;
}

static uint32_t ivtb_nthreads(size_t ntasks) {
  long n = 0;
  const char *e = getenv("RFG_THREADS");
  if (e && e[0]) n = atol(e);
  if (n <= 0) n = sysconf(_SC_NPROCESSORS_ONLN);
  if (n < 1) n = 1;
  if (n > 64) n = 64;
  size_t cap = ntasks / 64;
  if (cap < 1) cap = 1;
  if ((size_t)n > cap) n = (long)cap;
  return (uint32_t)n;
}

/* ---- Entry point 1: iv-tape (CPU batched flat-tape evaluator) ---- */
LEAN_EXPORT uint8_t rfg_iv_tape_batch_cpu(
    b_lean_obj_arg codes, b_lean_obj_arg kss, b_lean_obj_arg outss,
    b_lean_obj_arg condss, b_lean_obj_arg mt, uint32_t d,
    b_lean_obj_arg tasks, b_lean_obj_arg fns, b_lean_obj_arg atan2fn) {
  ivtb_prof_init();
  size_t ntasks = lean_array_size(tasks);
  if (ntasks == 0) return 1;

  double t0 = P.on ? ivtb_now_s() : 0.0;
  ivtb_atom A[IVTB_MAXATOMS];
  size_t na = 0;
  uint32_t maxn = 0;
  if (!ivtb_parse_atoms(codes, kss, outss, condss, mt, d, A, &na, &maxn)) return 0;

  int all_pure = 1;
  for (size_t j = 0; j < na; j++) {
    if (!A[j].pure_c) all_pure = 0;
    if (!ivtb_build_cen(&A[j], d)) { ivtb_free_cen(A, na, d); return 0; }
  }

  /* Unpack tasks from Lean objects (validates atomIdx and env.size == d) */
  iv *boxes = (iv *)malloc(sizeof(iv) * ntasks * d);
  uint32_t *tags = (uint32_t *)malloc(sizeof(uint32_t) * ntasks);
  if (!boxes || !tags) { free(boxes); free(tags); ivtb_free_cen(A, na, d); return 0; }

  for (size_t t = 0; t < ntasks; t++) {
    lean_object *task = lean_array_get_core(tasks, t);
    lean_object *env = lean_ctor_get(task, 0);
    uint32_t tag = lean_ctor_get_uint32(task, sizeof(void *));
    uint32_t ai = tag >> 1;
    if (ai >= na || lean_array_size(env) != d) {
      free(boxes); free(tags); ivtb_free_cen(A, na, d); return 0;
    }
    tags[t] = tag;
    iv *dst = boxes + t * d;
    for (uint32_t j = 0; j < d; j++) {
      lean_object *o = lean_array_get_core(env, j);
      dst[j].lo = lean_ctor_get_float(o, 0);
      dst[j].hi = lean_ctor_get_float(o, 8);
    }
  }
  double t1 = P.on ? ivtb_now_s() : 0.0;

  int failed = 0;
  uint32_t nth = (all_pure && ntasks >= 256) ? ivtb_nthreads(ntasks) : 1;
  if (nth <= 1) {
    iv *R = (iv *)malloc(sizeof(iv) * maxn);
    if (!R) { failed = 1; }
    else {
      iv E[IVTB_MAXD];
      for (size_t t = 0; t < ntasks; t++) {
        uint32_t tag = tags[t];
        memcpy(E, boxes + t * d, sizeof(iv) * d);
        if (!ivtb_eval_leaf(&A[tag >> 1], E, d, tag & 1, R, fns, atan2fn)) { failed = 1; break; }
      }
      free(R);
    }
  } else {
    pthread_t th[64];
    cpu_work_t w[64];
    for (uint32_t i = 0; i < nth; i++) {
      w[i].A = A; w[i].boxes = boxes; w[i].tags = tags;
      w[i].start = (ntasks * i) / nth;
      w[i].end = (ntasks * (i + 1)) / nth;
      w[i].d = d; w[i].maxn = maxn; w[i].failed = &failed;
      if (i > 0) pthread_create(&th[i], NULL, cpu_worker, &w[i]);
    }
    cpu_worker(&w[0]);
    for (uint32_t i = 1; i < nth; i++) pthread_join(th[i], NULL);
    if (failed) {
      /* Re-check single-threaded with exact Lean trig fallback in case avoids_fast was uncertain */
      failed = 0;
      iv *R = (iv *)malloc(sizeof(iv) * maxn);
      if (!R) { failed = 1; }
      else {
        iv E[IVTB_MAXD];
        for (size_t t = 0; t < ntasks; t++) {
          uint32_t tag = tags[t];
          memcpy(E, boxes + t * d, sizeof(iv) * d);
          if (!ivtb_eval_leaf(&A[tag >> 1], E, d, tag & 1, R, fns, atan2fn)) { failed = 1; break; }
        }
        free(R);
      }
    }
  }

  double t2 = P.on ? ivtb_now_s() : 0.0;
  if (P.on) {
    P.cpu_batches++;
    P.cpu_leaves += ntasks;
    P.unpack_time += (t1 - t0);
    P.cpu_time += (t2 - t1);
  }

  free(boxes); free(tags);
  ivtb_free_cen(A, na, d);
  return failed ? 0 : 1;
}

/* ---- GPU job cache (64-bit FNV-1a pre-filter + full byte comparison of tapes) ---- */
static pthread_mutex_t g_cache_mu = PTHREAD_MUTEX_INITIALIZER;
static uint64_t g_cache_hash = 0;
static rfg_gpu_job *g_cache_job = NULL;
static uint32_t g_cache_d = 0;
static size_t g_cache_na = 0;
static uint8_t *g_cache_key = NULL;
static size_t g_cache_key_len = 0;

static uint64_t fnv_bytes(uint64_t h, const void *p, size_t n) {
  const uint8_t *b = (const uint8_t *)p;
  for (size_t i = 0; i < n; i++) { h ^= b[i]; h *= 1099511628211ull; }
  return h;
}
static uint64_t hash_tapes(const ivtb_atom *A, size_t na, uint32_t d) {
  uint64_t h = 14695981039346656037ull;
  h = fnv_bytes(h, &d, sizeof d);
  h = fnv_bytes(h, &na, sizeof na);
  for (size_t j = 0; j < na; j++) {
    h = fnv_bytes(h, &A[j].n, sizeof A[j].n);
    h = fnv_bytes(h, &A[j].nk, sizeof A[j].nk);
    h = fnv_bytes(h, &A[j].nouts, sizeof A[j].nouts);
    h = fnv_bytes(h, &A[j].ncondAll, sizeof A[j].ncondAll);
    h = fnv_bytes(h, &A[j].upper, sizeof A[j].upper);
    h = fnv_bytes(h, &A[j].c, sizeof A[j].c);
    h = fnv_bytes(h, &A[j].ncond, sizeof A[j].ncond);
    h = fnv_bytes(h, &A[j].ord, sizeof A[j].ord);
    h = fnv_bytes(h, A[j].code, 12 * (size_t)A[j].n);
    h = fnv_bytes(h, A[j].k, 16 * A[j].nk);
    h = fnv_bytes(h, A[j].outs, 4 * (size_t)A[j].nouts);
    h = fnv_bytes(h, A[j].conds, 8 * (size_t)A[j].ncondAll);
  }
  return h;
}

typedef struct {
  uint32_t n;
  size_t nk;
  uint32_t nouts;
  uint32_t ncondAll;
  uint32_t ncond;
  uint32_t ord;
  uint64_t c;
  int upper;
} ivtb_key_hdr;

static size_t tapes_key_size(const ivtb_atom *A, size_t na) {
  size_t sz = sizeof(uint32_t) + sizeof(size_t);
  for (size_t j = 0; j < na; j++) {
    sz += sizeof(ivtb_key_hdr);
    sz += 12 * (size_t)A[j].n;
    sz += 16 * A[j].nk;
    sz += 4 * (size_t)A[j].nouts;
    sz += 8 * (size_t)A[j].ncondAll;
  }
  return sz;
}

static uint8_t *serialize_tapes_key(const ivtb_atom *A, size_t na, uint32_t d, size_t *out_len) {
  size_t sz = tapes_key_size(A, na);
  uint8_t *buf = (uint8_t *)malloc(sz ? sz : 1);
  if (!buf) { *out_len = 0; return NULL; }
  uint8_t *p = buf;
  memcpy(p, &d, sizeof d); p += sizeof d;
  memcpy(p, &na, sizeof na); p += sizeof na;
  for (size_t j = 0; j < na; j++) {
    ivtb_key_hdr hdr;
    memset(&hdr, 0, sizeof hdr);
    hdr.n = A[j].n; hdr.nk = A[j].nk; hdr.nouts = A[j].nouts;
    hdr.ncondAll = A[j].ncondAll; hdr.ncond = A[j].ncond;
    hdr.ord = A[j].ord; hdr.c = A[j].c; hdr.upper = A[j].upper;
    memcpy(p, &hdr, sizeof hdr); p += sizeof hdr;
    size_t nb;
    nb = 12 * (size_t)A[j].n; if (nb) { memcpy(p, A[j].code, nb); p += nb; }
    nb = 16 * A[j].nk; if (nb) { memcpy(p, A[j].k, nb); p += nb; }
    nb = 4 * (size_t)A[j].nouts; if (nb) { memcpy(p, A[j].outs, nb); p += nb; }
    nb = 8 * (size_t)A[j].ncondAll; if (nb) { memcpy(p, A[j].conds, nb); p += nb; }
  }
  *out_len = sz;
  return buf;
}

static int tapes_match_key(const uint8_t *key, size_t key_len,
                           const ivtb_atom *A, size_t na, uint32_t d) {
  if (!key || key_len != tapes_key_size(A, na)) return 0;
  const uint8_t *p = key;
  if (memcmp(p, &d, sizeof d) != 0) return 0; p += sizeof d;
  if (memcmp(p, &na, sizeof na) != 0) return 0; p += sizeof na;
  for (size_t j = 0; j < na; j++) {
    ivtb_key_hdr hdr;
    memset(&hdr, 0, sizeof hdr);
    hdr.n = A[j].n; hdr.nk = A[j].nk; hdr.nouts = A[j].nouts;
    hdr.ncondAll = A[j].ncondAll; hdr.ncond = A[j].ncond;
    hdr.ord = A[j].ord; hdr.c = A[j].c; hdr.upper = A[j].upper;
    if (memcmp(p, &hdr, sizeof hdr) != 0) return 0; p += sizeof hdr;
    size_t nb;
    nb = 12 * (size_t)A[j].n; if (nb && memcmp(p, A[j].code, nb) != 0) return 0; p += nb;
    nb = 16 * A[j].nk; if (nb && memcmp(p, A[j].k, nb) != 0) return 0; p += nb;
    nb = 4 * (size_t)A[j].nouts; if (nb && memcmp(p, A[j].outs, nb) != 0) return 0; p += nb;
    nb = 8 * (size_t)A[j].ncondAll; if (nb && memcmp(p, A[j].conds, nb) != 0) return 0; p += nb;
  }
  return 1;
}

/* own: NULL = use the process-wide cache (RFG_GPU_KEEP_CTX); otherwise the new job is returned
   through *own and not cached, so the caller frees it at the end of its GPU session */
static rfg_gpu_job *get_gpu_job(const ivtb_atom *A, size_t na, uint32_t d, uint32_t maxn,
                                rfg_gpu_job **own) {
  uint64_t h = hash_tapes(A, na, d);
  pthread_mutex_lock(&g_cache_mu);
  if (!own && g_cache_job && g_cache_hash == h && g_cache_d == d && g_cache_na == na &&
      tapes_match_key(g_cache_key, g_cache_key_len, A, na, d)) {
    rfg_gpu_job *J = g_cache_job;
    pthread_mutex_unlock(&g_cache_mu);
    return J;
  }
  size_t npool = 0, nk = 0;
  for (size_t j = 0; j < na; j++) {
    npool += 3 * (size_t)A[j].n + (size_t)(d + 1) + 2 * (size_t)A[j].ncondAll;
    for (uint32_t i = 0; i < d; i++) npool += A[j].cenN[i];
    nk += 2 * A[j].nk;
  }
  rfg_atom_g *AG = (rfg_atom_g *)calloc(na, sizeof(rfg_atom_g));
  uint32_t *pool = (uint32_t *)malloc(sizeof(uint32_t) * (npool ? npool : 1));
  double *kp = (double *)malloc(sizeof(double) * (nk ? nk : 1));
  rfg_gpu_job *J = NULL;
  if (AG && pool && kp) {
    size_t po = 0, ko = 0;
    for (size_t j = 0; j < na; j++) {
      rfg_atom_g *g = &AG[j];
      g->codeOff = (uint32_t)po; g->n = A[j].n;
      g->ncond = A[j].ncond; g->upper = (uint32_t)A[j].upper; g->ord = A[j].ord; g->c = A[j].c;
      memcpy(pool + po, A[j].code, 12 * (size_t)A[j].n); po += 3 * (size_t)A[j].n;
      g->outsOff = (uint32_t)po;
      uint32_t on = A[j].nouts < d + 1 ? A[j].nouts : d + 1;
      memcpy(pool + po, A[j].outs, 4 * (size_t)on);
      if (on < d + 1) memset(pool + po + on, 0, 4 * (size_t)(d + 1 - on));
      po += d + 1;
      g->condsOff = (uint32_t)po;
      memcpy(pool + po, A[j].conds, 8 * (size_t)A[j].ncondAll); po += 2 * (size_t)A[j].ncondAll;
      for (uint32_t i = 0; i < d; i++) {
        g->lstOff[i] = (uint32_t)po; g->lstN[i] = A[j].cenN[i];
        if (A[j].cenReg[i] && A[j].cenN[i]) {
          memcpy(pool + po, A[j].cenReg[i], 4 * (size_t)A[j].cenN[i]);
          po += A[j].cenN[i];
        }
      }
      g->kOff = (uint32_t)ko;
      memcpy(kp + ko, A[j].k, 16 * A[j].nk); ko += 2 * A[j].nk;
    }
    J = rfg_gpu_job_new(AG, (uint32_t)na, pool, npool, kp, nk, maxn);
  }
  free(AG); free(pool); free(kp);
  if (J && own) {
    *own = J;
  } else if (J) {
    if (g_cache_job) rfg_gpu_job_free(g_cache_job);
    free(g_cache_key);
    g_cache_key = serialize_tapes_key(A, na, d, &g_cache_key_len);
    g_cache_job = J; g_cache_hash = h; g_cache_d = d; g_cache_na = na;
  }
  pthread_mutex_unlock(&g_cache_mu);
  return J;
}

/* Counting sort GPU batch by meta = 2*atom + kind to reduce warp divergence */
static void sort_gpu_batch(double *env, uint8_t *meta, size_t n, uint32_t d) {
  int sorted = 1;
  for (size_t t = 1; t < n && sorted; t++) sorted = meta[t - 1] <= meta[t];
  if (sorted) return;
  size_t cnt[257] = {0};
  for (size_t t = 0; t < n; t++) cnt[meta[t] + 1]++;
  for (int k = 0; k < 256; k++) cnt[k + 1] += cnt[k];
  size_t *perm = (size_t *)malloc(sizeof(size_t) * n);
  double *col = (double *)malloc(sizeof(double) * n);
  uint8_t *m2 = (uint8_t *)malloc(n);
  if (!perm || !col || !m2) { free(perm); free(col); free(m2); return; }
  for (size_t t = 0; t < n; t++) perm[cnt[meta[t]]++] = t;
  for (uint32_t c = 0; c < 2 * d; c++) {
    double *e = env + c * n;
    for (size_t t = 0; t < n; t++) col[t] = e[perm[t]];
    memcpy(e, col, sizeof(double) * n);
  }
  for (size_t t = 0; t < n; t++) m2[t] = meta[perm[t]];
  memcpy(meta, m2, n);
  free(perm); free(col); free(m2);
}

static int keep_gpu_ctx(void) {
  const char *keep = getenv("RFG_GPU_KEEP_CTX");
  return keep && keep[0] && strcmp(keep, "0") != 0;
}

/* ---- Entry point 2: iv-gpu (CUDA/NVRTC batched flat-tape evaluator) ----
   A successful rfg_gpu_available() starts a GPU session (it holds a GPU slot and the CUDA
   context); every exit after it ends the session with rfg_gpu_release(), which releases the
   context and the slot once no session is open (unless RFG_GPU_KEEP_CTX is set). Unless
   RFG_GPU_KEEP_CTX is set, the job is this call's own (not cached) and is freed before. */
#define GPU_END(v) return (own_job ? rfg_gpu_job_free(own_job) : (void)0, rfg_gpu_release(), (uint8_t)(v))
LEAN_EXPORT uint8_t rfg_iv_tape_batch_gpu(
    b_lean_obj_arg codes, b_lean_obj_arg kss, b_lean_obj_arg outss,
    b_lean_obj_arg condss, b_lean_obj_arg mt, uint32_t d,
    b_lean_obj_arg tasks, b_lean_obj_arg fns, b_lean_obj_arg atan2fn) {
  ivtb_prof_init();
  size_t ntasks = lean_array_size(tasks);
  if (ntasks == 0) return 1;

  if (!rfg_gpu_available()) {
    static int warned = 0;
    if (!__atomic_exchange_n(&warned, 1, __ATOMIC_ACQ_REL))
      fprintf(stderr, "rfg_iv_tape_batch_gpu: no CUDA GPU available (%s); falling back to CPU\n", rfg_gpu_status());
    return rfg_iv_tape_batch_cpu(codes, kss, outss, condss, mt, d, tasks, fns, atan2fn);
  }
  rfg_gpu_job *own_job = NULL;   /* the job of this call when it is not cached */

  double t0 = P.on ? ivtb_now_s() : 0.0;
  ivtb_atom A[IVTB_MAXATOMS];
  size_t na = 0;
  uint32_t maxn = 0;
  if (!ivtb_parse_atoms(codes, kss, outss, condss, mt, d, A, &na, &maxn)) GPU_END(0);

  for (size_t j = 0; j < na; j++) {
    if (!ivtb_build_cen(&A[j], d)) { ivtb_free_cen(A, na, d); GPU_END(0); }
  }

  /* Count how many tasks go to GPU vs CPU fallback (atoms with unsupported opcodes) */
  size_t ngpu = 0, ncpu = 0;
  for (size_t t = 0; t < ntasks; t++) {
    lean_object *task = lean_array_get_core(tasks, t);
    lean_object *env = lean_ctor_get(task, 0);
    uint32_t tag = lean_ctor_get_uint32(task, sizeof(void *));
    uint32_t ai = tag >> 1;
    if (ai >= na || lean_array_size(env) != d) { ivtb_free_cen(A, na, d); GPU_END(0); }
    if (A[ai].gpu_ok && ((tag & 1) == 0 || A[ai].nouts >= d + 1)) ngpu++;
    else ncpu++;
  }

  int ok = 1;
  if (ngpu > 0) {
    rfg_gpu_job *J = get_gpu_job(A, na, d, maxn, keep_gpu_ctx() ? NULL : &own_job);
    if (!J) {
      fprintf(stderr, "rfg_iv_tape_batch_gpu: GPU job setup failed (%s); falling back to CPU\n", rfg_gpu_status());
      ivtb_free_cen(A, na, d);
      if (own_job) rfg_gpu_job_free(own_job);
      rfg_gpu_release();
      return rfg_iv_tape_batch_cpu(codes, kss, outss, condss, mt, d, tasks, fns, atan2fn);
    }
    double *genv = (double *)malloc(sizeof(double) * 2 * d * ngpu);
    uint8_t *gmeta = (uint8_t *)malloc(ngpu);
    if (!genv || !gmeta) {
      free(genv); free(gmeta); ivtb_free_cen(A, na, d);
      if (own_job) rfg_gpu_job_free(own_job);
      rfg_gpu_release();
      lean_internal_panic_out_of_memory();
    }
    size_t gi = 0;
    for (size_t t = 0; t < ntasks; t++) {
      lean_object *task = lean_array_get_core(tasks, t);
      uint32_t tag = lean_ctor_get_uint32(task, sizeof(void *));
      uint32_t ai = tag >> 1;
      if (!(A[ai].gpu_ok && ((tag & 1) == 0 || A[ai].nouts >= d + 1))) continue;
      lean_object *env = lean_ctor_get(task, 0);
      gmeta[gi] = (uint8_t)tag;
      for (uint32_t j = 0; j < d; j++) {
        lean_object *o = lean_array_get_core(env, j);
        genv[(2 * j) * ngpu + gi] = lean_ctor_get_float(o, 0);
        genv[(2 * j + 1) * ngpu + gi] = lean_ctor_get_float(o, 8);
      }
      gi++;
    }
    sort_gpu_batch(genv, gmeta, ngpu, d);
    double t1 = P.on ? ivtb_now_s() : 0.0;
    uint64_t fail = ngpu;
    int ran = rfg_gpu_job_run(J, genv, gmeta, ngpu, d, ngpu, &fail, NULL);
    double t2 = P.on ? ivtb_now_s() : 0.0;
    if (P.on) {
      P.gpu_batches++;
      P.gpu_leaves += ngpu;
      P.unpack_time += (t1 - t0);
      P.gpu_time += (t2 - t1);
    }
    if (!ran) {
      fprintf(stderr, "rfg_iv_tape_batch_gpu: GPU run failed (%s); falling back to CPU\n", rfg_gpu_status());
      free(genv); free(gmeta);
      ivtb_free_cen(A, na, d);
      if (own_job) rfg_gpu_job_free(own_job);
      rfg_gpu_release();
      return rfg_iv_tape_batch_cpu(codes, kss, outss, condss, mt, d, tasks, fns, atan2fn);
    } else if (fail < ngpu) {
      iv *R = (iv *)malloc(sizeof(iv) * maxn);
      if (!R) {
        free(genv); free(gmeta); ivtb_free_cen(A, na, d);
        if (own_job) rfg_gpu_job_free(own_job);
        rfg_gpu_release();
        lean_internal_panic_out_of_memory();
      }
      else {
        iv E[IVTB_MAXD];
        for (size_t i = (size_t)fail; i < ngpu && ok; i++) {
          uint32_t tag = gmeta[i];
          for (uint32_t j = 0; j < d; j++) {
            E[j].lo = genv[(2 * j) * ngpu + i];
            E[j].hi = genv[(2 * j + 1) * ngpu + i];
          }
          if (!ivtb_eval_leaf(&A[tag >> 1], E, d, tag & 1, R, fns, atan2fn)) ok = 0;
        }
        free(R);
      }
    }
    free(genv); free(gmeta);
  }

  /* Any leaves whose atom uses GPU-unsupported opcodes run on the CPU flat-tape evaluator */
  if (ok && ncpu > 0) {
    iv *R = (iv *)malloc(sizeof(iv) * maxn);
    if (!R) {
      ivtb_free_cen(A, na, d);
      if (own_job) rfg_gpu_job_free(own_job);
      rfg_gpu_release();
      lean_internal_panic_out_of_memory();
    }
    else {
      iv E[IVTB_MAXD];
      for (size_t t = 0; t < ntasks && ok; t++) {
        lean_object *task = lean_array_get_core(tasks, t);
        uint32_t tag = lean_ctor_get_uint32(task, sizeof(void *));
        uint32_t ai = tag >> 1;
        if (A[ai].gpu_ok && ((tag & 1) == 0 || A[ai].nouts >= d + 1)) continue;
        lean_object *env = lean_ctor_get(task, 0);
        for (uint32_t j = 0; j < d; j++) {
          lean_object *o = lean_array_get_core(env, j);
          E[j].lo = lean_ctor_get_float(o, 0);
          E[j].hi = lean_ctor_get_float(o, 8);
        }
        if (!ivtb_eval_leaf(&A[ai], E, d, tag & 1, R, fns, atan2fn)) ok = 0;
      }
      free(R);
    }
  }

  ivtb_free_cen(A, na, d);
  GPU_END(ok ? 1 : 0);
}
#undef GPU_END
