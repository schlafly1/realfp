/* realfp_wasm.c: WebAssembly exports for the JavaScript / TypeScript API
   (@realfp/interval, see docs/WASM.md).

   Scalar directed endpoint kernels (rn+err backend, software slow path on WASM),
   interval operations with Lean's Interval64 policies (via iv64_rn_interval_*,
   c/interval64.c), linear-memory allocation, and structure-of-arrays batch
   kernels, including fixed-order geometry kernels.

   Build: wasm/build.sh.  Copyright Roger Schlafly.  Apache-2.0. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include "interval64.h"
#include "iv64_rnerr.h"

#define RF_EXPORT(name) __attribute__((export_name(#name), used))

/* ---- allocation ---------------------------------------------------------- */
RF_EXPORT(rf_alloc) void *rf_alloc(uint32_t n) { return malloc(n ? n : 1); }
RF_EXPORT(rf_free) void rf_free(void *p) { free(p); }

/* ---- scalar directed endpoints ------------------------------------------ */
RF_EXPORT(rf_add_down) double rf_add_down(double a, double b) { return iv64r_add(a, b, 0); }
RF_EXPORT(rf_add_up)   double rf_add_up(double a, double b) { return iv64r_add(a, b, 1); }
RF_EXPORT(rf_sub_down) double rf_sub_down(double a, double b) { return iv64r_sub(a, b, 0); }
RF_EXPORT(rf_sub_up)   double rf_sub_up(double a, double b) { return iv64r_sub(a, b, 1); }
RF_EXPORT(rf_mul_down) double rf_mul_down(double a, double b) { return iv64r_mul(a, b, 0); }
RF_EXPORT(rf_mul_up)   double rf_mul_up(double a, double b) { return iv64r_mul(a, b, 1); }
RF_EXPORT(rf_div_down) double rf_div_down(double a, double b) { return iv64r_div(a, b, 0); }
RF_EXPORT(rf_div_up)   double rf_div_up(double a, double b) { return iv64r_div(a, b, 1); }
RF_EXPORT(rf_sqrt_down) double rf_sqrt_down(double a) { return iv64r_sqrt(a, 0); }
RF_EXPORT(rf_sqrt_up)   double rf_sqrt_up(double a) { return iv64r_sqrt(a, 1); }

/* ---- scalar intervals: endpoints in memory at p[0..1], p[2..3] -> p[4..5] -- */
/* op: 0 add, 1 sub, 2 mul, 3 div (Lean: tight IEEE 1788 style if 0 in divisor), 4 neg, 5 sqr,
   6 sqrt, 7 abs, 8 hull, 9 intersect.  neg/sqr/sqrt/abs use only the first input. */
static inline double lfmin(double x, double y) { return x < y ? x : y; }
static inline double lfmax(double x, double y) { return x > y ? x : y; }

static void rf_sqr(double lo, double hi, double *rlo, double *rhi) {
  if (isnan(lo) || isnan(hi)) { *rlo = *rhi = iv64r_from(0x7ff8000000000000ull); return; }
  if (0.0 <= lo) { *rlo = iv64r_mul(lo, lo, 0); *rhi = iv64r_mul(hi, hi, 1); return; }
  if (hi <= 0.0) { *rlo = iv64r_mul(hi, hi, 0); *rhi = iv64r_mul(lo, lo, 1); return; }
  *rlo = 0.0;
  *rhi = lfmax(iv64r_mul(lo, lo, 1), iv64r_mul(hi, hi, 1));
}

RF_EXPORT(rf_iop) void rf_iop(uint32_t op, const double *p) {
  double *q = (double *)p;   /* caller passes writable memory */
  double alo = p[0], ahi = p[1], blo = p[2], bhi = p[3];
  double *rlo = q + 4, *rhi = q + 5;
  switch (op) {
    case 0: iv64_rn_interval_add(alo, ahi, blo, bhi, rlo, rhi); break;
    case 1: iv64_rn_interval_sub(alo, ahi, blo, bhi, rlo, rhi); break;
    case 2: iv64_rn_interval_mul(alo, ahi, blo, bhi, rlo, rhi); break;
    case 3: iv64_rn_interval_div(alo, ahi, blo, bhi, rlo, rhi); break;
    case 4:
      if (isnan(alo) || isnan(ahi)) { *rlo = *rhi = iv64r_from(0x7ff8000000000000ull); }
      else { *rlo = -ahi; *rhi = -alo; }
      break;
    case 5: rf_sqr(alo, ahi, rlo, rhi); break;
    case 6: iv64_rn_interval_sqrt(alo, ahi, rlo, rhi); break;
    case 7:
      if (isnan(alo) || isnan(ahi)) { *rlo = *rhi = iv64r_from(0x7ff8000000000000ull); }
      else if (0.0 <= alo) { *rlo = alo; *rhi = ahi; }
      else if (ahi <= 0.0) { *rlo = -ahi; *rhi = -alo; }
      else { *rlo = 0.0; *rhi = lfmax(-alo, ahi); }
      break;
    case 8:
      if (isnan(alo) || isnan(ahi)) {
        if (isnan(blo) || isnan(bhi)) { *rlo = *rhi = iv64r_from(0x7ff8000000000000ull); }
        else { *rlo = blo; *rhi = bhi; }
      } else if (isnan(blo) || isnan(bhi)) { *rlo = alo; *rhi = ahi; }
      else { *rlo = lfmin(alo, blo); *rhi = lfmax(ahi, bhi); }
      break;
    case 9:
      if (isnan(alo) || isnan(ahi) || isnan(blo) || isnan(bhi)) { *rlo = *rhi = iv64r_from(0x7ff8000000000000ull); break; }
      { double lo = lfmax(alo, blo), hi = lfmin(ahi, bhi);
        if (lo <= hi) { *rlo = lo; *rhi = hi; }
        else { *rlo = *rhi = iv64r_from(0x7ff8000000000000ull); } }
      break;
    default: *rlo = *rhi = iv64r_from(0x7ff8000000000000ull); break;
  }
}

/* ---- batch kernels (structure of arrays: separate lo / hi arrays) --------- */
#define RF_BATCH2(name, fn) \
  RF_EXPORT(name) void rf_##name(const double *alo, const double *ahi, const double *blo, const double *bhi, \
                                 double *rlo, double *rhi, uint32_t n) { \
    for (uint32_t i = 0; i < n; i++) fn(alo[i], ahi[i], blo[i], bhi[i], &rlo[i], &rhi[i]); \
  }
RF_BATCH2(batch_add, iv64_rn_interval_add)
RF_BATCH2(batch_sub, iv64_rn_interval_sub)
RF_BATCH2(batch_mul, iv64_rn_interval_mul)
RF_BATCH2(batch_div, iv64_rn_interval_div)

RF_EXPORT(batch_sqrt) void rf_batch_sqrt(const double *alo, const double *ahi, double *rlo, double *rhi, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) iv64_rn_interval_sqrt(alo[i], ahi[i], &rlo[i], &rhi[i]);
}
RF_EXPORT(batch_sqr) void rf_batch_sqr(const double *alo, const double *ahi, double *rlo, double *rhi, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) rf_sqr(alo[i], ahi[i], &rlo[i], &rhi[i]);
}
RF_EXPORT(batch_neg) void rf_batch_neg(const double *alo, const double *ahi, double *rlo, double *rhi, uint32_t n) {
  double p[6];
  for (uint32_t i = 0; i < n; i++) { p[0] = alo[i]; p[1] = ahi[i]; rf_iop(4, p); rlo[i] = p[4]; rhi[i] = p[5]; }
}

typedef struct { double lo, hi; } rf_iv;
static inline rf_iv iv_add(rf_iv a, rf_iv b) { rf_iv r; iv64_rn_interval_add(a.lo, a.hi, b.lo, b.hi, &r.lo, &r.hi); return r; }
static inline rf_iv iv_sub(rf_iv a, rf_iv b) { rf_iv r; iv64_rn_interval_sub(a.lo, a.hi, b.lo, b.hi, &r.lo, &r.hi); return r; }
static inline rf_iv iv_mul(rf_iv a, rf_iv b) { rf_iv r; iv64_rn_interval_mul(a.lo, a.hi, b.lo, b.hi, &r.lo, &r.hi); return r; }
static inline rf_iv at(const double *lo, const double *hi, uint32_t i) { rf_iv r; r.lo = lo[i]; r.hi = hi[i]; return r; }

/* dot3: (ax*bx + ay*by) + az*bz */
RF_EXPORT(batch_dot3) void rf_batch_dot3(const double *axl, const double *axh, const double *ayl, const double *ayh,
                                           const double *azl, const double *azh, const double *bxl, const double *bxh,
                                           const double *byl, const double *byh, const double *bzl, const double *bzh,
                                           double *rlo, double *rhi, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) {
    rf_iv s = iv_add(iv_add(iv_mul(at(axl, axh, i), at(bxl, bxh, i)), iv_mul(at(ayl, ayh, i), at(byl, byh, i))),
                     iv_mul(at(azl, azh, i), at(bzl, bzh, i)));
    rlo[i] = s.lo; rhi[i] = s.hi;
  }
}

/* cross3: rx = ay*bz - az*by, ry = az*bx - ax*bz, rz = ax*by - ay*bx */
RF_EXPORT(batch_cross3) void rf_batch_cross3(const double *axl, const double *axh, const double *ayl, const double *ayh,
                                              const double *azl, const double *azh, const double *bxl, const double *bxh,
                                              const double *byl, const double *byh, const double *bzl, const double *bzh,
                                              double *rxl, double *rxh, double *ryl, double *ryh,
                                              double *rzl, double *rzh, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) {
    rf_iv ax = at(axl, axh, i), ay = at(ayl, ayh, i), az = at(azl, azh, i);
    rf_iv bx = at(bxl, bxh, i), by = at(byl, byh, i), bz = at(bzl, bzh, i);
    rf_iv rx = iv_sub(iv_mul(ay, bz), iv_mul(az, by));
    rf_iv ry = iv_sub(iv_mul(az, bx), iv_mul(ax, bz));
    rf_iv rz = iv_sub(iv_mul(ax, by), iv_mul(ay, bx));
    rxl[i] = rx.lo; rxh[i] = rx.hi;
    ryl[i] = ry.lo; ryh[i] = ry.hi;
    rzl[i] = rz.lo; rzh[i] = rz.hi;
  }
}

/* plane: ((a*x + b*y) + c*z) + d ; the plane coefficients are one interval each. */
RF_EXPORT(batch_plane) void rf_batch_plane(const double *pl, const double *ph,
                                             const double *xl, const double *xh, const double *yl, const double *yh,
                                             const double *zl, const double *zh, double *rlo, double *rhi, uint32_t n) {
  rf_iv a = at(pl, ph, 0), b = at(pl, ph, 1), c = at(pl, ph, 2), d = at(pl, ph, 3);
  for (uint32_t i = 0; i < n; i++) {
    rf_iv s = iv_add(iv_add(iv_add(iv_mul(a, at(xl, xh, i)), iv_mul(b, at(yl, yh, i))), iv_mul(c, at(zl, zh, i))), d);
    rlo[i] = s.lo; rhi[i] = s.hi;
  }
}

/* classify: plane value v: +1 (IN) if lo >= 0, -1 (OUT) if hi < 0, 0 (UNCERTAIN) otherwise.
   An invalid v (NaN endpoint) is UNCERTAIN.  Labels are int8. */
RF_EXPORT(batch_classify) void rf_batch_classify(const double *pl, const double *ph,
                                                   const double *xl, const double *xh, const double *yl, const double *yh,
                                                   const double *zl, const double *zh, int8_t *lab, uint32_t n) {
  rf_iv a = at(pl, ph, 0), b = at(pl, ph, 1), c = at(pl, ph, 2), d = at(pl, ph, 3);
  for (uint32_t i = 0; i < n; i++) {
    rf_iv s = iv_add(iv_add(iv_add(iv_mul(a, at(xl, xh, i)), iv_mul(b, at(yl, yh, i))), iv_mul(c, at(zl, zh, i))), d);
    int8_t v = 0;
    if (!(isnan(s.lo) || isnan(s.hi))) {
      if (s.lo >= 0.0) v = 1;
      else if (s.hi < 0.0) v = -1;
    }
    lab[i] = v;
  }
}
