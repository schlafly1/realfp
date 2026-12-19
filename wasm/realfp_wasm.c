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
    case 10: /* min */
      if (isnan(alo) || isnan(ahi) || isnan(blo) || isnan(bhi)) {
        *rlo = *rhi = iv64r_from(0x7ff8000000000000ull);
      } else {
        *rlo = lfmin(alo, blo); *rhi = lfmin(ahi, bhi);
      }
      break;
    case 11: /* max */
      if (isnan(alo) || isnan(ahi) || isnan(blo) || isnan(bhi)) {
        *rlo = *rhi = iv64r_from(0x7ff8000000000000ull);
      } else {
        *rlo = lfmax(alo, blo); *rhi = lfmax(ahi, bhi);
      }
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


#include "iv64_predicates.h"

/* ---- geometric predicates (interval filter + exact fallback) ------------- */
RF_EXPORT(rf_orient2d) int32_t rf_w_orient2d(
    double ax, double ay, double bx, double by, double cx, double cy) {
  double a[2] = {ax, ay}, b[2] = {bx, by}, c[2] = {cx, cy};
  return rf_orient2d(a, b, c);
}

RF_EXPORT(rf_orient3d) int32_t rf_w_orient3d(
    double ax, double ay, double az, double bx, double by, double bz,
    double cx, double cy, double cz, double dx, double dy, double dz) {
  double a[3] = {ax, ay, az}, b[3] = {bx, by, bz}, c[3] = {cx, cy, cz}, d[3] = {dx, dy, dz};
  return rf_orient3d(a, b, c, d);
}

RF_EXPORT(rf_incircle) int32_t rf_w_incircle(
    double ax, double ay, double bx, double by, double cx, double cy, double dx, double dy) {
  double a[2] = {ax, ay}, b[2] = {bx, by}, c[2] = {cx, cy}, d[2] = {dx, dy};
  return rf_incircle(a, b, c, d);
}

RF_EXPORT(rf_insphere) int32_t rf_w_insphere(
    double ax, double ay, double az, double bx, double by, double bz,
    double cx, double cy, double cz, double dx, double dy, double dz,
    double ex, double ey, double ez) {
  double a[3] = {ax, ay, az}, b[3] = {bx, by, bz}, c[3] = {cx, cy, cz},
         d[3] = {dx, dy, dz}, e[3] = {ex, ey, ez};
  return rf_insphere(a, b, c, d, e);
}

RF_EXPORT(rf_plane_side) int32_t rf_w_plane_side(
    double pa, double pb, double pc, double pd, double px, double py, double pz) {
  double plane[4] = {pa, pb, pc, pd}, pt[3] = {px, py, pz};
  return rf_plane_side(plane, pt);
}

/* Interval predicates: endpoints packed in scratch memory as (alo, ahi, blo, bhi, ...).
   Returns -1, 0, +1 if certain, or 2 (RF_PRED_UNCERTAIN) if uncertain/invalid. */
RF_EXPORT(rf_orient2d_iv) int32_t rf_w_orient2d_iv(const double *p) {
  int status = 0;
  int s = rf_orient2d_iv(p + 0, p + 2, p + 4, p + 6, p + 8, p + 10, &status);
  return status ? RF_PRED_UNCERTAIN : s;
}

RF_EXPORT(rf_orient3d_iv) int32_t rf_w_orient3d_iv(const double *p) {
  int status = 0;
  int s = rf_orient3d_iv(p + 0, p + 3, p + 6, p + 9, p + 12, p + 15, p + 18, p + 21, &status);
  return status ? RF_PRED_UNCERTAIN : s;
}

RF_EXPORT(rf_incircle_iv) int32_t rf_w_incircle_iv(const double *p) {
  int status = 0;
  int s = rf_incircle_iv(p + 0, p + 2, p + 4, p + 6, p + 8, p + 10, p + 12, p + 14, &status);
  return status ? RF_PRED_UNCERTAIN : s;
}

RF_EXPORT(rf_insphere_iv) int32_t rf_w_insphere_iv(const double *p) {
  int status = 0;
  int s = rf_insphere_iv(p + 0, p + 3, p + 6, p + 9, p + 12, p + 15,
                         p + 18, p + 21, p + 24, p + 27, &status);
  return status ? RF_PRED_UNCERTAIN : s;
}

RF_EXPORT(rf_plane_side_iv) int32_t rf_w_plane_side_iv(const double *p) {
  rf_piv r = rf_plane_side_eval(
      rf_piv_mk(p[0], p[4]), rf_piv_mk(p[1], p[5]), rf_piv_mk(p[2], p[6]), rf_piv_mk(p[3], p[7]),
      rf_piv_mk(p[8], p[11]), rf_piv_mk(p[9], p[12]), rf_piv_mk(p[10], p[13]));
  return rf_piv_sign(r);
}

/* Batch point predicates: points laid out as (n, dim) doubles, output int8[n]. */
RF_EXPORT(rf_orient2d_batch) void rf_w_orient2d_batch(
    const double *a, const double *b, const double *c, int8_t *out, uint32_t n) {
  rf_orient2d_batch(a, b, c, out, (uint64_t)n);
}

RF_EXPORT(rf_orient3d_batch) void rf_w_orient3d_batch(
    const double *a, const double *b, const double *c, const double *d, int8_t *out, uint32_t n) {
  rf_orient3d_batch(a, b, c, d, out, (uint64_t)n);
}

RF_EXPORT(rf_incircle_batch) void rf_w_incircle_batch(
    const double *a, const double *b, const double *c, const double *d, int8_t *out, uint32_t n) {
  rf_incircle_batch(a, b, c, d, out, (uint64_t)n);
}

RF_EXPORT(rf_insphere_batch) void rf_w_insphere_batch(
    const double *a, const double *b, const double *c, const double *d, const double *e,
    int8_t *out, uint32_t n) {
  rf_insphere_batch(a, b, c, d, e, out, (uint64_t)n);
}

/* Batch interval predicates: points laid out as (n, dim) lo/hi pairs, output int8[n] (-1, 0, +1, 2=uncertain). */
RF_EXPORT(rf_orient2d_iv_batch) void rf_w_orient2d_iv_batch(
    const double *alo, const double *ahi, const double *blo, const double *bhi,
    const double *clo, const double *chi, int8_t *out, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) {
    int st = 0;
    int s = rf_orient2d_iv(alo + 2*i, ahi + 2*i, blo + 2*i, bhi + 2*i, clo + 2*i, chi + 2*i, &st);
    out[i] = (int8_t)(st ? RF_PRED_UNCERTAIN : s);
  }
}

RF_EXPORT(rf_orient3d_iv_batch) void rf_w_orient3d_iv_batch(
    const double *alo, const double *ahi, const double *blo, const double *bhi,
    const double *clo, const double *chi, const double *dlo, const double *dhi,
    int8_t *out, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) {
    int st = 0;
    int s = rf_orient3d_iv(alo + 3*i, ahi + 3*i, blo + 3*i, bhi + 3*i,
                           clo + 3*i, chi + 3*i, dlo + 3*i, dhi + 3*i, &st);
    out[i] = (int8_t)(st ? RF_PRED_UNCERTAIN : s);
  }
}

RF_EXPORT(rf_incircle_iv_batch) void rf_w_incircle_iv_batch(
    const double *alo, const double *ahi, const double *blo, const double *bhi,
    const double *clo, const double *chi, const double *dlo, const double *dhi,
    int8_t *out, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) {
    int st = 0;
    int s = rf_incircle_iv(alo + 2*i, ahi + 2*i, blo + 2*i, bhi + 2*i,
                           clo + 2*i, chi + 2*i, dlo + 2*i, dhi + 2*i, &st);
    out[i] = (int8_t)(st ? RF_PRED_UNCERTAIN : s);
  }
}

RF_EXPORT(rf_insphere_iv_batch) void rf_w_insphere_iv_batch(
    const double *alo, const double *ahi, const double *blo, const double *bhi,
    const double *clo, const double *chi, const double *dlo, const double *dhi,
    const double *elo, const double *ehi, int8_t *out, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) {
    int st = 0;
    int s = rf_insphere_iv(alo + 3*i, ahi + 3*i, blo + 3*i, bhi + 3*i,
                           clo + 3*i, chi + 3*i, dlo + 3*i, dhi + 3*i,
                           elo + 3*i, ehi + 3*i, &st);
    out[i] = (int8_t)(st ? RF_PRED_UNCERTAIN : s);
  }
}
