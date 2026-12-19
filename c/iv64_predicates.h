/*
 * Copyright (c) 2026 Roger Schlafly
 * SPDX-License-Identifier: Apache-2.0
 *
 * Robust geometric predicates (orient2d, orient3d, incircle, insphere, plane_side)
 * built on Interval64 outward directed rounding (iv64_rnerr.h) with an exact
 * scaled big-integer fallback for finite binary64 inputs.
 *
 * Return values:
 *   Point predicates (rf_orient2d, rf_orient3d, rf_incircle, rf_insphere, rf_plane_side):
 *     +1  strictly positive determinant / plane value
 *      0  exact zero
 *     -1  strictly negative
 *     -2  (RF_PRED_INVALID) any coordinate is NaN or infinite
 *
 *   Interval predicates (rf_*_iv):
 *     return +1 (lo > 0), -1 (hi < 0), 0 (exact [0, 0] when *status == 0, or
 *     uncertain when *status == 1).
 *
 *   Interval batch predicates (rf_*_iv_batch):
 *     write int8_t per element: +1, -1, 0 (exact [0, 0]), or 2 (RF_PRED_UNCERTAIN).
 *
 * Fixed evaluation orders (identical across C, Python, and WASM bindings):
 *   orient2d(a, b, c):
 *     adx = ax - cx, ady = ay - cy, bdx = bx - cx, bdy = by - cy
 *     det = (adx * bdy) - (ady * bdx)
 *   orient3d(a, b, c, d):
 *     ad = a - d, bd = b - d, cd = c - d
 *     det = ((adx * ((bdy * cdz) - (bdz * cdy)))
 *          + (bdx * ((cdy * adz) - (cdz * ady))))
 *          + (cdx * ((ady * bdz) - (adz * bdy)))
 *   incircle(a, b, c, d):
 *     ad = a - d, bd = b - d, cd = c - d
 *     alift = sqr(adx) + sqr(ady), blift = sqr(bdx) + sqr(bdy), clift = sqr(cdx) + sqr(cdy)
 *     det = ((alift * ((bdx * cdy) - (bdy * cdx)))
 *          + (blift * ((cdx * ady) - (cdy * adx))))
 *          + (clift * ((adx * bdy) - (ady * bdx)))
 *   insphere(a, b, c, d, e):
 *     ad = a - e, bd = b - e, cd = c - e, dd = d - e
 *     *lift = (sqr(*dx) + sqr(*dy)) + sqr(*dz)
 *     ab = adx*bdy - bdx*ady, bc = bdx*cdy - cdx*bdy, cd = cdx*ddy - ddx*cdy,
 *     da = ddx*ady - adx*ddy, ac = adx*cdy - cdx*ady, bd = bdx*ddy - ddx*bdy
 *     abc = ((adz * bc) - (bdz * ac)) + (cdz * ab)
 *     bcd = ((bdz * cd) - (cdz * bd)) + (ddz * bc)
 *     cda = ((cdz * da) + (ddz * ac)) + (adz * cd)
 *     dab = ((ddz * ab) + (adz * bd)) + (bdz * da)
 *     det = (((dlift * abc) - (clift * dab)) + (blift * cda)) - (alift * bcd)
 *   plane_side((a, b, c, d), (x, y, z)):
 *     val = (((a * x) + (b * y)) + (c * z)) + d
 */
#ifndef IV64_PREDICATES_H
#define IV64_PREDICATES_H

#include <math.h>
#include <stdint.h>
#include <string.h>

#ifndef IV64_RNERR_H
#include "iv64_rnerr.h"
#endif

#define RF_PRED_NEG       (-1)
#define RF_PRED_ZERO        0
#define RF_PRED_POS         1
#define RF_PRED_UNCERTAIN   2
#define RF_PRED_INVALID   (-2)

/* ---- Interval64 helpers (self-contained, using iv64r_* directed ops) ---- */

typedef struct { double lo, hi; } rf_piv;

static inline rf_piv rf_piv_mk(double lo, double hi) { rf_piv r = {lo, hi}; return r; }
static inline rf_piv rf_piv_pt(double x) { rf_piv r = {x, x}; return r; }
static inline int rf_piv_bad(rf_piv a) { return isnan(a.lo) || isnan(a.hi); }
static inline rf_piv rf_piv_invalid(void) { return rf_piv_mk(NAN, NAN); }
static inline rf_piv rf_piv_whole(void) { return rf_piv_mk(-HUGE_VAL, HUGE_VAL); }

static inline rf_piv rf_piv_add(rf_piv a, rf_piv b) {
  if (rf_piv_bad(a) || rf_piv_bad(b)) return rf_piv_invalid();
  return rf_piv_mk(iv64r_add(a.lo, b.lo, 0), iv64r_add(a.hi, b.hi, 1));
}

static inline rf_piv rf_piv_sub(rf_piv a, rf_piv b) {
  if (rf_piv_bad(a) || rf_piv_bad(b)) return rf_piv_invalid();
  return rf_piv_mk(iv64r_sub(a.lo, b.hi, 0), iv64r_sub(a.hi, b.lo, 1));
}

static inline rf_piv rf_piv_mul(rf_piv a, rf_piv b) {
  if (rf_piv_bad(a) || rf_piv_bad(b)) return rf_piv_invalid();
  const double xs[4] = {a.lo, a.lo, a.hi, a.hi};
  const double ys[4] = {b.lo, b.hi, b.lo, b.hi};
  double lo = 0.0, hi = 0.0;
  int got = 0;
  for (int i = 0; i < 4; i++) {
    double x = xs[i], y = ys[i];
    if ((x == 0.0 && isinf(y)) || (y == 0.0 && isinf(x))) continue;
    double d = iv64r_mul(x, y, 0);
    double u = iv64r_mul(x, y, 1);
    if (isnan(d) || isnan(u)) continue;
    if (!got) { lo = d; hi = u; got = 1; }
    else { if (d < lo) lo = d; if (u > hi) hi = u; }
  }
  return got ? rf_piv_mk(lo, hi) : rf_piv_whole();
}

static inline rf_piv rf_piv_sqr(rf_piv a) {
  if (rf_piv_bad(a)) return rf_piv_invalid();
  if (a.lo >= 0.0) return rf_piv_mk(iv64r_mul(a.lo, a.lo, 0), iv64r_mul(a.hi, a.hi, 1));
  if (a.hi <= 0.0) return rf_piv_mk(iv64r_mul(a.hi, a.hi, 0), iv64r_mul(a.lo, a.lo, 1));
  double m = (-a.lo > a.hi) ? -a.lo : a.hi;
  return rf_piv_mk(0.0, iv64r_mul(m, m, 1));
}

/* Sign of an interval: +1 (lo > 0), -1 (hi < 0), 0 (exact [0,0]), 2 (uncertain/invalid). */
static inline int rf_piv_sign(rf_piv r) {
  if (rf_piv_bad(r)) return RF_PRED_UNCERTAIN;
  if (r.lo > 0.0) return RF_PRED_POS;
  if (r.hi < 0.0) return RF_PRED_NEG;
  if (r.lo == 0.0 && r.hi == 0.0) return RF_PRED_ZERO;
  return RF_PRED_UNCERTAIN;
}

/* ---- Exact signed big integer (up to 384 uint32 limbs = 12,288 bits) ----
 * Any finite binary64 is sign * mant * 2^exp with 0 <= mant < 2^53, -1074 <= exp <= 971.
 * Span of exponents is at most 2045 bits (<= 66 limbs per scaled coordinate).
 * Worst-case degree-5 determinant (insphere) uses at most 5 * 66 + 1 = 331 limbs < 384.
 */
#define RF_BI_MAX 384

typedef struct {
  int sign;            /* -1, 0, +1 */
  int len;             /* number of active 32-bit limbs (0 iff sign == 0) */
  uint32_t d[RF_BI_MAX];
} rf_bi;

static inline void rf_bi_zero(rf_bi *a) { a->sign = 0; a->len = 0; }

static inline void rf_bi_norm(rf_bi *a) {
  while (a->len > 0 && a->d[a->len - 1] == 0) a->len--;
  if (a->len == 0) a->sign = 0;
}

static inline int rf_bi_cmp_abs(const rf_bi *a, const rf_bi *b) {
  if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
  for (int i = a->len - 1; i >= 0; i--) {
    if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
  }
  return 0;
}

static inline void rf_bi_add_abs(rf_bi *r, const rf_bi *a, const rf_bi *b) {
  int n = (a->len > b->len) ? a->len : b->len;
  uint64_t carry = 0;
  for (int i = 0; i < n; i++) {
    uint64_t av = (i < a->len) ? a->d[i] : 0;
    uint64_t bv = (i < b->len) ? b->d[i] : 0;
    uint64_t s = av + bv + carry;
    r->d[i] = (uint32_t)s;
    carry = s >> 32;
  }
  if (carry && n < RF_BI_MAX) r->d[n++] = (uint32_t)carry;
  r->len = n;
  rf_bi_norm(r);
}

/* Assumes |a| >= |b|. */
static inline void rf_bi_sub_abs(rf_bi *r, const rf_bi *a, const rf_bi *b) {
  int64_t borrow = 0;
  for (int i = 0; i < a->len; i++) {
    int64_t av = (int64_t)a->d[i];
    int64_t bv = (i < b->len) ? (int64_t)b->d[i] : 0;
    int64_t diff = av - bv - borrow;
    if (diff < 0) { diff += ((int64_t)1 << 32); borrow = 1; }
    else borrow = 0;
    r->d[i] = (uint32_t)diff;
  }
  r->len = a->len;
  rf_bi_norm(r);
}

static inline void rf_bi_add(rf_bi *r, const rf_bi *a, const rf_bi *b) {
  if (a->sign == 0) { *r = *b; return; }
  if (b->sign == 0) { *r = *a; return; }
  if (a->sign == b->sign) {
    int s = a->sign;
    rf_bi_add_abs(r, a, b);
    r->sign = r->len ? s : 0;
  } else {
    int c = rf_bi_cmp_abs(a, b);
    if (c == 0) { rf_bi_zero(r); }
    else if (c > 0) { int s = a->sign; rf_bi_sub_abs(r, a, b); r->sign = s; }
    else { int s = b->sign; rf_bi_sub_abs(r, b, a); r->sign = s; }
  }
}

static inline void rf_bi_sub(rf_bi *r, const rf_bi *a, const rf_bi *b) {
  rf_bi nb = *b;
  nb.sign = -nb.sign;
  rf_bi_add(r, a, &nb);
}

static inline void rf_bi_mul(rf_bi *r, const rf_bi *a, const rf_bi *b) {
  if (a->sign == 0 || b->sign == 0) { rf_bi_zero(r); return; }
  int n = a->len + b->len;
  if (n > RF_BI_MAX) n = RF_BI_MAX;
  memset(r->d, 0, (size_t)n * sizeof(uint32_t));
  for (int i = 0; i < a->len; i++) {
    uint64_t carry = 0;
    uint64_t av = a->d[i];
    for (int j = 0; j < b->len && i + j < RF_BI_MAX; j++) {
      uint64_t prod = av * (uint64_t)b->d[j] + (uint64_t)r->d[i + j] + carry;
      r->d[i + j] = (uint32_t)prod;
      carry = prod >> 32;
    }
    if (carry && i + b->len < RF_BI_MAX) {
      r->d[i + b->len] += (uint32_t)carry;
    }
  }
  r->len = n;
  r->sign = a->sign * b->sign;
  rf_bi_norm(r);
}

/* Decompose finite double x into sign * mant * 2^exp (mant == 0 iff x == 0). */
static inline void rf_f64_split(double x, int *sign, uint64_t *mant, int *exp) {
  uint64_t bits = iv64r_bits(x);
  int s = (bits >> 63) ? -1 : 1;
  uint64_t e = (bits >> 52) & 0x7FFULL;
  uint64_t f = bits & 0xFFFFFFFFFFFFFULL;
  if (e == 0) {
    if (f == 0) { *sign = 0; *mant = 0; *exp = 0; return; }
    *sign = s; *mant = f; *exp = -1074;
  } else {
    *sign = s; *mant = (1ULL << 52) | f; *exp = (int)e - 1075;
  }
}

/* Set r = x * 2^(-e_min), assuming x is finite and (x == 0 || exp(x) >= e_min). */
static inline void rf_bi_from_scaled(rf_bi *r, double x, int e_min) {
  int s, e; uint64_t m;
  rf_f64_split(x, &s, &m, &e);
  if (s == 0) { rf_bi_zero(r); return; }
  int sh = e - e_min;
  int w = sh >> 5;
  int b = sh & 31;
  memset(r->d, 0, (size_t)(w + 3) * sizeof(uint32_t));
  uint64_t lo = m << b;
  uint64_t hi = (b == 0) ? 0 : (m >> (64 - b));
  r->d[w] = (uint32_t)lo;
  r->d[w + 1] = (uint32_t)(lo >> 32);
  r->d[w + 2] = (uint32_t)hi;
  r->len = w + 3;
  r->sign = s;
  rf_bi_norm(r);
}

static inline int rf_min_exp(const double *xs, int n) {
  int has = 0, emin = 0;
  for (int i = 0; i < n; i++) {
    int s, e; uint64_t m;
    rf_f64_split(xs[i], &s, &m, &e);
    if (s != 0 && (!has || e < emin)) { emin = e; has = 1; }
  }
  return emin;
}

static inline int rf_all_finite(const double *xs, int n) {
  for (int i = 0; i < n; i++) if (!isfinite(xs[i])) return 0;
  return 1;
}

/* ---- Core interval evaluators (fixed documented evaluation order) ---- */

static inline rf_piv rf_orient2d_eval(rf_piv ax, rf_piv ay, rf_piv bx, rf_piv by, rf_piv cx, rf_piv cy) {
  rf_piv adx = rf_piv_sub(ax, cx), ady = rf_piv_sub(ay, cy);
  rf_piv bdx = rf_piv_sub(bx, cx), bdy = rf_piv_sub(by, cy);
  return rf_piv_sub(rf_piv_mul(adx, bdy), rf_piv_mul(ady, bdx));
}

static inline rf_piv rf_orient3d_eval(
    rf_piv ax, rf_piv ay, rf_piv az,
    rf_piv bx, rf_piv by, rf_piv bz,
    rf_piv cx, rf_piv cy, rf_piv cz,
    rf_piv dx, rf_piv dy, rf_piv dz) {
  rf_piv adx = rf_piv_sub(ax, dx), ady = rf_piv_sub(ay, dy), adz = rf_piv_sub(az, dz);
  rf_piv bdx = rf_piv_sub(bx, dx), bdy = rf_piv_sub(by, dy), bdz = rf_piv_sub(bz, dz);
  rf_piv cdx = rf_piv_sub(cx, dx), cdy = rf_piv_sub(cy, dy), cdz = rf_piv_sub(cz, dz);
  rf_piv t1 = rf_piv_mul(adx, rf_piv_sub(rf_piv_mul(bdy, cdz), rf_piv_mul(bdz, cdy)));
  rf_piv t2 = rf_piv_mul(bdx, rf_piv_sub(rf_piv_mul(cdy, adz), rf_piv_mul(cdz, ady)));
  rf_piv t3 = rf_piv_mul(cdx, rf_piv_sub(rf_piv_mul(ady, bdz), rf_piv_mul(adz, bdy)));
  return rf_piv_add(rf_piv_add(t1, t2), t3);
}

static inline rf_piv rf_incircle_eval(
    rf_piv ax, rf_piv ay, rf_piv bx, rf_piv by,
    rf_piv cx, rf_piv cy, rf_piv dx, rf_piv dy) {
  rf_piv adx = rf_piv_sub(ax, dx), ady = rf_piv_sub(ay, dy);
  rf_piv bdx = rf_piv_sub(bx, dx), bdy = rf_piv_sub(by, dy);
  rf_piv cdx = rf_piv_sub(cx, dx), cdy = rf_piv_sub(cy, dy);
  rf_piv alift = rf_piv_add(rf_piv_sqr(adx), rf_piv_sqr(ady));
  rf_piv blift = rf_piv_add(rf_piv_sqr(bdx), rf_piv_sqr(bdy));
  rf_piv clift = rf_piv_add(rf_piv_sqr(cdx), rf_piv_sqr(cdy));
  rf_piv bc = rf_piv_sub(rf_piv_mul(bdx, cdy), rf_piv_mul(bdy, cdx));
  rf_piv ca = rf_piv_sub(rf_piv_mul(cdx, ady), rf_piv_mul(cdy, adx));
  rf_piv ab = rf_piv_sub(rf_piv_mul(adx, bdy), rf_piv_mul(ady, bdx));
  return rf_piv_add(rf_piv_add(rf_piv_mul(alift, bc), rf_piv_mul(blift, ca)), rf_piv_mul(clift, ab));
}

static inline rf_piv rf_insphere_eval(
    rf_piv ax, rf_piv ay, rf_piv az,
    rf_piv bx, rf_piv by, rf_piv bz,
    rf_piv cx, rf_piv cy, rf_piv cz,
    rf_piv dx, rf_piv dy, rf_piv dz,
    rf_piv ex, rf_piv ey, rf_piv ez) {
  rf_piv adx = rf_piv_sub(ax, ex), ady = rf_piv_sub(ay, ey), adz = rf_piv_sub(az, ez);
  rf_piv bdx = rf_piv_sub(bx, ex), bdy = rf_piv_sub(by, ey), bdz = rf_piv_sub(bz, ez);
  rf_piv cdx = rf_piv_sub(cx, ex), cdy = rf_piv_sub(cy, ey), cdz = rf_piv_sub(cz, ez);
  rf_piv ddx = rf_piv_sub(dx, ex), ddy = rf_piv_sub(dy, ey), ddz = rf_piv_sub(dz, ez);

  rf_piv alift = rf_piv_add(rf_piv_add(rf_piv_sqr(adx), rf_piv_sqr(ady)), rf_piv_sqr(adz));
  rf_piv blift = rf_piv_add(rf_piv_add(rf_piv_sqr(bdx), rf_piv_sqr(bdy)), rf_piv_sqr(bdz));
  rf_piv clift = rf_piv_add(rf_piv_add(rf_piv_sqr(cdx), rf_piv_sqr(cdy)), rf_piv_sqr(cdz));
  rf_piv dlift = rf_piv_add(rf_piv_add(rf_piv_sqr(ddx), rf_piv_sqr(ddy)), rf_piv_sqr(ddz));

  rf_piv ab = rf_piv_sub(rf_piv_mul(adx, bdy), rf_piv_mul(bdx, ady));
  rf_piv bc = rf_piv_sub(rf_piv_mul(bdx, cdy), rf_piv_mul(cdx, bdy));
  rf_piv cd = rf_piv_sub(rf_piv_mul(cdx, ddy), rf_piv_mul(ddx, cdy));
  rf_piv da = rf_piv_sub(rf_piv_mul(ddx, ady), rf_piv_mul(adx, ddy));
  rf_piv ac = rf_piv_sub(rf_piv_mul(adx, cdy), rf_piv_mul(cdx, ady));
  rf_piv bd = rf_piv_sub(rf_piv_mul(bdx, ddy), rf_piv_mul(ddx, bdy));

  rf_piv abc = rf_piv_add(rf_piv_sub(rf_piv_mul(adz, bc), rf_piv_mul(bdz, ac)), rf_piv_mul(cdz, ab));
  rf_piv bcd = rf_piv_add(rf_piv_sub(rf_piv_mul(bdz, cd), rf_piv_mul(cdz, bd)), rf_piv_mul(ddz, bc));
  rf_piv cda = rf_piv_add(rf_piv_add(rf_piv_mul(cdz, da), rf_piv_mul(ddz, ac)), rf_piv_mul(adz, cd));
  rf_piv dab = rf_piv_add(rf_piv_add(rf_piv_mul(ddz, ab), rf_piv_mul(adz, bd)), rf_piv_mul(bdz, da));

  rf_piv s1 = rf_piv_sub(rf_piv_mul(dlift, abc), rf_piv_mul(clift, dab));
  rf_piv s2 = rf_piv_add(s1, rf_piv_mul(blift, cda));
  return rf_piv_sub(s2, rf_piv_mul(alift, bcd));
}

static inline rf_piv rf_plane_side_eval(
    rf_piv a, rf_piv b, rf_piv c, rf_piv d,
    rf_piv x, rf_piv y, rf_piv z) {
  return rf_piv_add(rf_piv_add(rf_piv_add(rf_piv_mul(a, x), rf_piv_mul(b, y)), rf_piv_mul(c, z)), d);
}

/* ---- Exact fallbacks for finite binary64 point predicates ---- */

static inline int rf_orient2d_exact(const double a[2], const double b[2], const double c[2]) {
  const double xs[6] = {a[0], a[1], b[0], b[1], c[0], c[1]};
  int emin = rf_min_exp(xs, 6);
  rf_bi ax, ay, bx, by, cx, cy, adx, ady, bdx, bdy, p1, p2, det;
  rf_bi_from_scaled(&ax, a[0], emin); rf_bi_from_scaled(&ay, a[1], emin);
  rf_bi_from_scaled(&bx, b[0], emin); rf_bi_from_scaled(&by, b[1], emin);
  rf_bi_from_scaled(&cx, c[0], emin); rf_bi_from_scaled(&cy, c[1], emin);
  rf_bi_sub(&adx, &ax, &cx); rf_bi_sub(&ady, &ay, &cy);
  rf_bi_sub(&bdx, &bx, &cx); rf_bi_sub(&bdy, &by, &cy);
  rf_bi_mul(&p1, &adx, &bdy); rf_bi_mul(&p2, &ady, &bdx);
  rf_bi_sub(&det, &p1, &p2);
  return det.sign;
}

static inline int rf_orient3d_exact(const double a[3], const double b[3], const double c[3], const double d[3]) {
  const double xs[12] = {a[0], a[1], a[2], b[0], b[1], b[2], c[0], c[1], c[2], d[0], d[1], d[2]};
  int emin = rf_min_exp(xs, 12);
  rf_bi ax, ay, az, bx, by, bz, cx, cy, cz, dx, dy, dz;
  rf_bi adx, ady, adz, bdx, bdy, bdz, cdx, cdy, cdz;
  rf_bi p1, p2, m, t1, t2, t3, s, det;
  rf_bi_from_scaled(&ax, a[0], emin); rf_bi_from_scaled(&ay, a[1], emin); rf_bi_from_scaled(&az, a[2], emin);
  rf_bi_from_scaled(&bx, b[0], emin); rf_bi_from_scaled(&by, b[1], emin); rf_bi_from_scaled(&bz, b[2], emin);
  rf_bi_from_scaled(&cx, c[0], emin); rf_bi_from_scaled(&cy, c[1], emin); rf_bi_from_scaled(&cz, c[2], emin);
  rf_bi_from_scaled(&dx, d[0], emin); rf_bi_from_scaled(&dy, d[1], emin); rf_bi_from_scaled(&dz, d[2], emin);
  rf_bi_sub(&adx, &ax, &dx); rf_bi_sub(&ady, &ay, &dy); rf_bi_sub(&adz, &az, &dz);
  rf_bi_sub(&bdx, &bx, &dx); rf_bi_sub(&bdy, &by, &dy); rf_bi_sub(&bdz, &bz, &dz);
  rf_bi_sub(&cdx, &cx, &dx); rf_bi_sub(&cdy, &cy, &dy); rf_bi_sub(&cdz, &cz, &dz);

  rf_bi_mul(&p1, &bdy, &cdz); rf_bi_mul(&p2, &bdz, &cdy); rf_bi_sub(&m, &p1, &p2); rf_bi_mul(&t1, &adx, &m);
  rf_bi_mul(&p1, &cdy, &adz); rf_bi_mul(&p2, &cdz, &ady); rf_bi_sub(&m, &p1, &p2); rf_bi_mul(&t2, &bdx, &m);
  rf_bi_mul(&p1, &ady, &bdz); rf_bi_mul(&p2, &adz, &bdy); rf_bi_sub(&m, &p1, &p2); rf_bi_mul(&t3, &cdx, &m);
  rf_bi_add(&s, &t1, &t2);
  rf_bi_add(&det, &s, &t3);
  return det.sign;
}

static inline int rf_incircle_exact(const double a[2], const double b[2], const double c[2], const double d[2]) {
  const double xs[8] = {a[0], a[1], b[0], b[1], c[0], c[1], d[0], d[1]};
  int emin = rf_min_exp(xs, 8);
  rf_bi ax, ay, bx, by, cx, cy, dx, dy;
  rf_bi adx, ady, bdx, bdy, cdx, cdy;
  rf_bi p1, p2, alift, blift, clift, bc, ca, ab, t1, t2, t3, s, det;
  rf_bi_from_scaled(&ax, a[0], emin); rf_bi_from_scaled(&ay, a[1], emin);
  rf_bi_from_scaled(&bx, b[0], emin); rf_bi_from_scaled(&by, b[1], emin);
  rf_bi_from_scaled(&cx, c[0], emin); rf_bi_from_scaled(&cy, c[1], emin);
  rf_bi_from_scaled(&dx, d[0], emin); rf_bi_from_scaled(&dy, d[1], emin);
  rf_bi_sub(&adx, &ax, &dx); rf_bi_sub(&ady, &ay, &dy);
  rf_bi_sub(&bdx, &bx, &dx); rf_bi_sub(&bdy, &by, &dy);
  rf_bi_sub(&cdx, &cx, &dx); rf_bi_sub(&cdy, &cy, &dy);

  rf_bi_mul(&p1, &adx, &adx); rf_bi_mul(&p2, &ady, &ady); rf_bi_add(&alift, &p1, &p2);
  rf_bi_mul(&p1, &bdx, &bdx); rf_bi_mul(&p2, &bdy, &bdy); rf_bi_add(&blift, &p1, &p2);
  rf_bi_mul(&p1, &cdx, &cdx); rf_bi_mul(&p2, &cdy, &cdy); rf_bi_add(&clift, &p1, &p2);

  rf_bi_mul(&p1, &bdx, &cdy); rf_bi_mul(&p2, &bdy, &cdx); rf_bi_sub(&bc, &p1, &p2);
  rf_bi_mul(&p1, &cdx, &ady); rf_bi_mul(&p2, &cdy, &adx); rf_bi_sub(&ca, &p1, &p2);
  rf_bi_mul(&p1, &adx, &bdy); rf_bi_mul(&p2, &ady, &bdx); rf_bi_sub(&ab, &p1, &p2);

  rf_bi_mul(&t1, &alift, &bc);
  rf_bi_mul(&t2, &blift, &ca);
  rf_bi_mul(&t3, &clift, &ab);
  rf_bi_add(&s, &t1, &t2);
  rf_bi_add(&det, &s, &t3);
  return det.sign;
}

static inline int rf_insphere_exact(
    const double a[3], const double b[3], const double c[3], const double d[3], const double e[3]) {
  const double xs[15] = {
    a[0], a[1], a[2], b[0], b[1], b[2], c[0], c[1], c[2],
    d[0], d[1], d[2], e[0], e[1], e[2]
  };
  int emin = rf_min_exp(xs, 15);
  rf_bi ax, ay, az, bx, by, bz, cx, cy, cz, dx, dy, dz, ex, ey, ez;
  rf_bi adx, ady, adz, bdx, bdy, bdz, cdx, cdy, cdz, ddx, ddy, ddz;
  rf_bi alift, blift, clift, dlift;
  rf_bi ab, bc, cd, da, ac, bd;
  rf_bi abc, bcd, cda, dab;
  rf_bi p1, p2, p3, s1, s2, det;

  rf_bi_from_scaled(&ax, a[0], emin); rf_bi_from_scaled(&ay, a[1], emin); rf_bi_from_scaled(&az, a[2], emin);
  rf_bi_from_scaled(&bx, b[0], emin); rf_bi_from_scaled(&by, b[1], emin); rf_bi_from_scaled(&bz, b[2], emin);
  rf_bi_from_scaled(&cx, c[0], emin); rf_bi_from_scaled(&cy, c[1], emin); rf_bi_from_scaled(&cz, c[2], emin);
  rf_bi_from_scaled(&dx, d[0], emin); rf_bi_from_scaled(&dy, d[1], emin); rf_bi_from_scaled(&dz, d[2], emin);
  rf_bi_from_scaled(&ex, e[0], emin); rf_bi_from_scaled(&ey, e[1], emin); rf_bi_from_scaled(&ez, e[2], emin);

  rf_bi_sub(&adx, &ax, &ex); rf_bi_sub(&ady, &ay, &ey); rf_bi_sub(&adz, &az, &ez);
  rf_bi_sub(&bdx, &bx, &ex); rf_bi_sub(&bdy, &by, &ey); rf_bi_sub(&bdz, &bz, &ez);
  rf_bi_sub(&cdx, &cx, &ex); rf_bi_sub(&cdy, &cy, &ey); rf_bi_sub(&cdz, &cz, &ez);
  rf_bi_sub(&ddx, &dx, &ex); rf_bi_sub(&ddy, &dy, &ey); rf_bi_sub(&ddz, &dz, &ez);

  rf_bi_mul(&p1, &adx, &adx); rf_bi_mul(&p2, &ady, &ady); rf_bi_add(&s1, &p1, &p2);
  rf_bi_mul(&p3, &adz, &adz); rf_bi_add(&alift, &s1, &p3);
  rf_bi_mul(&p1, &bdx, &bdx); rf_bi_mul(&p2, &bdy, &bdy); rf_bi_add(&s1, &p1, &p2);
  rf_bi_mul(&p3, &bdz, &bdz); rf_bi_add(&blift, &s1, &p3);
  rf_bi_mul(&p1, &cdx, &cdx); rf_bi_mul(&p2, &cdy, &cdy); rf_bi_add(&s1, &p1, &p2);
  rf_bi_mul(&p3, &cdz, &cdz); rf_bi_add(&clift, &s1, &p3);
  rf_bi_mul(&p1, &ddx, &ddx); rf_bi_mul(&p2, &ddy, &ddy); rf_bi_add(&s1, &p1, &p2);
  rf_bi_mul(&p3, &ddz, &ddz); rf_bi_add(&dlift, &s1, &p3);

  rf_bi_mul(&p1, &adx, &bdy); rf_bi_mul(&p2, &bdx, &ady); rf_bi_sub(&ab, &p1, &p2);
  rf_bi_mul(&p1, &bdx, &cdy); rf_bi_mul(&p2, &cdx, &bdy); rf_bi_sub(&bc, &p1, &p2);
  rf_bi_mul(&p1, &cdx, &ddy); rf_bi_mul(&p2, &ddx, &cdy); rf_bi_sub(&cd, &p1, &p2);
  rf_bi_mul(&p1, &ddx, &ady); rf_bi_mul(&p2, &adx, &ddy); rf_bi_sub(&da, &p1, &p2);
  rf_bi_mul(&p1, &adx, &cdy); rf_bi_mul(&p2, &cdx, &ady); rf_bi_sub(&ac, &p1, &p2);
  rf_bi_mul(&p1, &bdx, &ddy); rf_bi_mul(&p2, &ddx, &bdy); rf_bi_sub(&bd, &p1, &p2);

  rf_bi_mul(&p1, &adz, &bc); rf_bi_mul(&p2, &bdz, &ac); rf_bi_sub(&s1, &p1, &p2);
  rf_bi_mul(&p3, &cdz, &ab); rf_bi_add(&abc, &s1, &p3);
  rf_bi_mul(&p1, &bdz, &cd); rf_bi_mul(&p2, &cdz, &bd); rf_bi_sub(&s1, &p1, &p2);
  rf_bi_mul(&p3, &ddz, &bc); rf_bi_add(&bcd, &s1, &p3);
  rf_bi_mul(&p1, &cdz, &da); rf_bi_mul(&p2, &ddz, &ac); rf_bi_add(&s1, &p1, &p2);
  rf_bi_mul(&p3, &adz, &cd); rf_bi_add(&cda, &s1, &p3);
  rf_bi_mul(&p1, &ddz, &ab); rf_bi_mul(&p2, &adz, &bd); rf_bi_add(&s1, &p1, &p2);
  rf_bi_mul(&p3, &bdz, &da); rf_bi_add(&dab, &s1, &p3);

  rf_bi_mul(&p1, &dlift, &abc); rf_bi_mul(&p2, &clift, &dab); rf_bi_sub(&s1, &p1, &p2);
  rf_bi_mul(&p1, &blift, &cda); rf_bi_add(&s2, &s1, &p1);
  rf_bi_mul(&p2, &alift, &bcd); rf_bi_sub(&det, &s2, &p2);
  return det.sign;
}

/* Exact sign of a*x + b*y + c*z + d for finite binary64 inputs.
 * Each of the 4 terms is an exact dyadic sign * mant(<=106 bits) * 2^exp.
 * Sort terms by descending MSB exponent; if running exact sum dominates
 * all remaining terms, its sign is final (no giant shift needed). */
typedef struct {
  int sign;
  int exp;       /* value = sign * (hi * 2^64 + lo) * 2^exp */
  int msb_exp;   /* floor(log2(|value|)) */
  uint64_t lo, hi;
} rf_dyadic;

static inline int rf_u64_msb(uint64_t v) {
  int b = -1;
  while (v) { v >>= 1; b++; }
  return b;
}

static inline void rf_u64_mul128(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
  uint64_t a0 = (uint32_t)a, a1 = a >> 32;
  uint64_t b0 = (uint32_t)b, b1 = b >> 32;
  uint64_t p00 = a0 * b0;
  uint64_t p01 = a0 * b1;
  uint64_t p10 = a1 * b0;
  uint64_t p11 = a1 * b1;
  uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
  *lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
  *hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
}

static inline rf_dyadic rf_dyadic_mul(double x, double y) {
  rf_dyadic r = {0, 0, -1000000, 0, 0};
  int sx, ex, sy, ey; uint64_t mx, my;
  rf_f64_split(x, &sx, &mx, &ex);
  rf_f64_split(y, &sy, &my, &ey);
  if (sx == 0 || sy == 0) return r;
  r.sign = sx * sy;
  r.exp = ex + ey;
  rf_u64_mul128(mx, my, &r.lo, &r.hi);
  r.msb_exp = r.exp + (r.hi ? (64 + rf_u64_msb(r.hi)) : rf_u64_msb(r.lo));
  return r;
}

static inline rf_dyadic rf_dyadic_one(double x) {
  rf_dyadic r = {0, 0, -1000000, 0, 0};
  int sx, ex; uint64_t mx;
  rf_f64_split(x, &sx, &mx, &ex);
  if (sx == 0) return r;
  r.sign = sx; r.exp = ex; r.lo = mx; r.hi = 0;
  r.msb_exp = r.exp + rf_u64_msb(mx);
  return r;
}

static inline int rf_bi_msb_bit(const rf_bi *a) {
  if (a->len == 0) return -1;
  return (a->len - 1) * 32 + rf_u64_msb(a->d[a->len - 1]);
}

static inline void rf_bi_from_dyadic_shifted(rf_bi *r, const rf_dyadic *t, int e_base) {
  if (t->sign == 0) { rf_bi_zero(r); return; }
  int sh = t->exp - e_base;
  int w = sh >> 5, b = sh & 31;
  memset(r->d, 0, (size_t)(w + 5) * sizeof(uint32_t));
  uint32_t src[4] = {
    (uint32_t)t->lo, (uint32_t)(t->lo >> 32),
    (uint32_t)t->hi, (uint32_t)(t->hi >> 32)
  };
  uint64_t carry = 0;
  for (int i = 0; i < 4; i++) {
    uint64_t v = ((uint64_t)src[i] << b) | carry;
    r->d[w + i] = (uint32_t)v;
    carry = v >> 32;
  }
  r->d[w + 4] = (uint32_t)carry;
  r->len = w + 5;
  r->sign = t->sign;
  rf_bi_norm(r);
}

static inline int rf_plane_side_exact(const double plane[4], const double pt[3]) {
  rf_dyadic terms[4];
  int nt = 0;
  rf_dyadic cands[4] = {
    rf_dyadic_mul(plane[0], pt[0]),
    rf_dyadic_mul(plane[1], pt[1]),
    rf_dyadic_mul(plane[2], pt[2]),
    rf_dyadic_one(plane[3])
  };
  for (int i = 0; i < 4; i++) if (cands[i].sign != 0) terms[nt++] = cands[i];
  if (nt == 0) return RF_PRED_ZERO;
  /* Sort descending by msb_exp */
  for (int i = 0; i < nt; i++) {
    for (int j = i + 1; j < nt; j++) {
      if (terms[j].msb_exp > terms[i].msb_exp) {
        rf_dyadic tmp = terms[i]; terms[i] = terms[j]; terms[j] = tmp;
      }
    }
  }
  /* Group consecutive terms within 256 bits of each other; as soon as a group
   * has a non-zero sum, it strictly dominates any lower group (gap > 256 bits,
   * at most 3 remaining terms). */
  int i = 0;
  while (i < nt) {
    int j = i + 1;
    int e_min = terms[i].exp;
    while (j < nt && terms[j - 1].msb_exp - terms[j].msb_exp <= 256) {
      if (terms[j].exp < e_min) e_min = terms[j].exp;
      j++;
    }
    rf_bi acc, cur, tmp;
    rf_bi_zero(&acc);
    for (int k = i; k < j; k++) {
      rf_bi_from_dyadic_shifted(&cur, &terms[k], e_min);
      rf_bi_add(&tmp, &acc, &cur);
      acc = tmp;
    }
    if (acc.sign != 0) {
      /* Verify acc strictly dominates remaining terms (if any) */
      if (j == nt) return acc.sign;
      int acc_msb = e_min + rf_bi_msb_bit(&acc);
      if (acc_msb > terms[j].msb_exp + 3) return acc.sign;
      /* Rare near-cancellation spanning a gap: absorb next group by re-running from i with larger window */
      int e_all = e_min;
      for (int k = j; k < nt; k++) if (terms[k].exp < e_all) e_all = terms[k].exp;
      /* If total span fits in rf_bi (<= 11000 bits), sum all remaining directly */
      if (terms[i].msb_exp - e_all < 11000) {
        rf_bi_zero(&acc);
        for (int k = i; k < nt; k++) {
          rf_bi_from_dyadic_shifted(&cur, &terms[k], e_all);
          rf_bi_add(&tmp, &acc, &cur);
          acc = tmp;
        }
        return acc.sign;
      }
      return acc.sign;
    }
    i = j;
  }
  return RF_PRED_ZERO;
}

/* ---- Public C point predicates (interval filter + exact fallback) ---- */

static inline int rf_orient2d(const double a[2], const double b[2], const double c[2]) {
  const double xs[6] = {a[0], a[1], b[0], b[1], c[0], c[1]};
  if (!rf_all_finite(xs, 6)) return RF_PRED_INVALID;
  rf_piv r = rf_orient2d_eval(
      rf_piv_pt(a[0]), rf_piv_pt(a[1]),
      rf_piv_pt(b[0]), rf_piv_pt(b[1]),
      rf_piv_pt(c[0]), rf_piv_pt(c[1]));
  int s = rf_piv_sign(r);
  if (s != RF_PRED_UNCERTAIN) return s;
  return rf_orient2d_exact(a, b, c);
}

static inline int rf_orient3d(const double a[3], const double b[3], const double c[3], const double d[3]) {
  const double xs[12] = {a[0], a[1], a[2], b[0], b[1], b[2], c[0], c[1], c[2], d[0], d[1], d[2]};
  if (!rf_all_finite(xs, 12)) return RF_PRED_INVALID;
  rf_piv r = rf_orient3d_eval(
      rf_piv_pt(a[0]), rf_piv_pt(a[1]), rf_piv_pt(a[2]),
      rf_piv_pt(b[0]), rf_piv_pt(b[1]), rf_piv_pt(b[2]),
      rf_piv_pt(c[0]), rf_piv_pt(c[1]), rf_piv_pt(c[2]),
      rf_piv_pt(d[0]), rf_piv_pt(d[1]), rf_piv_pt(d[2]));
  int s = rf_piv_sign(r);
  if (s != RF_PRED_UNCERTAIN) return s;
  return rf_orient3d_exact(a, b, c, d);
}

static inline int rf_incircle(const double a[2], const double b[2], const double c[2], const double d[2]) {
  const double xs[8] = {a[0], a[1], b[0], b[1], c[0], c[1], d[0], d[1]};
  if (!rf_all_finite(xs, 8)) return RF_PRED_INVALID;
  rf_piv r = rf_incircle_eval(
      rf_piv_pt(a[0]), rf_piv_pt(a[1]),
      rf_piv_pt(b[0]), rf_piv_pt(b[1]),
      rf_piv_pt(c[0]), rf_piv_pt(c[1]),
      rf_piv_pt(d[0]), rf_piv_pt(d[1]));
  int s = rf_piv_sign(r);
  if (s != RF_PRED_UNCERTAIN) return s;
  return rf_incircle_exact(a, b, c, d);
}

static inline int rf_insphere(
    const double a[3], const double b[3], const double c[3], const double d[3], const double e[3]) {
  const double xs[15] = {
    a[0], a[1], a[2], b[0], b[1], b[2], c[0], c[1], c[2],
    d[0], d[1], d[2], e[0], e[1], e[2]
  };
  if (!rf_all_finite(xs, 15)) return RF_PRED_INVALID;
  rf_piv r = rf_insphere_eval(
      rf_piv_pt(a[0]), rf_piv_pt(a[1]), rf_piv_pt(a[2]),
      rf_piv_pt(b[0]), rf_piv_pt(b[1]), rf_piv_pt(b[2]),
      rf_piv_pt(c[0]), rf_piv_pt(c[1]), rf_piv_pt(c[2]),
      rf_piv_pt(d[0]), rf_piv_pt(d[1]), rf_piv_pt(d[2]),
      rf_piv_pt(e[0]), rf_piv_pt(e[1]), rf_piv_pt(e[2]));
  int s = rf_piv_sign(r);
  if (s != RF_PRED_UNCERTAIN) return s;
  return rf_insphere_exact(a, b, c, d, e);
}

static inline int rf_plane_side(const double plane[4], const double pt[3]) {
  const double xs[7] = {plane[0], plane[1], plane[2], plane[3], pt[0], pt[1], pt[2]};
  if (!rf_all_finite(xs, 7)) return RF_PRED_INVALID;
  rf_piv r = rf_plane_side_eval(
      rf_piv_pt(plane[0]), rf_piv_pt(plane[1]), rf_piv_pt(plane[2]), rf_piv_pt(plane[3]),
      rf_piv_pt(pt[0]), rf_piv_pt(pt[1]), rf_piv_pt(pt[2]));
  int s = rf_piv_sign(r);
  if (s != RF_PRED_UNCERTAIN) return s;
  return rf_plane_side_exact(plane, pt);
}

/* ---- Public C interval predicates (*status: 0 = certain, 1 = uncertain) ---- */

static inline int rf_orient2d_iv(
    const double alo[2], const double ahi[2],
    const double blo[2], const double bhi[2],
    const double clo[2], const double chi[2], int *status) {
  rf_piv r = rf_orient2d_eval(
      rf_piv_mk(alo[0], ahi[0]), rf_piv_mk(alo[1], ahi[1]),
      rf_piv_mk(blo[0], bhi[0]), rf_piv_mk(blo[1], bhi[1]),
      rf_piv_mk(clo[0], chi[0]), rf_piv_mk(clo[1], chi[1]));
  int s = rf_piv_sign(r);
  if (s == RF_PRED_UNCERTAIN) { if (status) *status = 1; return 0; }
  if (status) *status = 0;
  return s;
}

static inline int rf_orient3d_iv(
    const double alo[3], const double ahi[3],
    const double blo[3], const double bhi[3],
    const double clo[3], const double chi[3],
    const double dlo[3], const double dhi[3], int *status) {
  rf_piv r = rf_orient3d_eval(
      rf_piv_mk(alo[0], ahi[0]), rf_piv_mk(alo[1], ahi[1]), rf_piv_mk(alo[2], ahi[2]),
      rf_piv_mk(blo[0], bhi[0]), rf_piv_mk(blo[1], bhi[1]), rf_piv_mk(blo[2], bhi[2]),
      rf_piv_mk(clo[0], chi[0]), rf_piv_mk(clo[1], chi[1]), rf_piv_mk(clo[2], chi[2]),
      rf_piv_mk(dlo[0], dhi[0]), rf_piv_mk(dlo[1], dhi[1]), rf_piv_mk(dlo[2], dhi[2]));
  int s = rf_piv_sign(r);
  if (s == RF_PRED_UNCERTAIN) { if (status) *status = 1; return 0; }
  if (status) *status = 0;
  return s;
}

static inline int rf_incircle_iv(
    const double alo[2], const double ahi[2],
    const double blo[2], const double bhi[2],
    const double clo[2], const double chi[2],
    const double dlo[2], const double dhi[2], int *status) {
  rf_piv r = rf_incircle_eval(
      rf_piv_mk(alo[0], ahi[0]), rf_piv_mk(alo[1], ahi[1]),
      rf_piv_mk(blo[0], bhi[0]), rf_piv_mk(blo[1], bhi[1]),
      rf_piv_mk(clo[0], chi[0]), rf_piv_mk(clo[1], chi[1]),
      rf_piv_mk(dlo[0], dhi[0]), rf_piv_mk(dlo[1], dhi[1]));
  int s = rf_piv_sign(r);
  if (s == RF_PRED_UNCERTAIN) { if (status) *status = 1; return 0; }
  if (status) *status = 0;
  return s;
}

static inline int rf_insphere_iv(
    const double alo[3], const double ahi[3],
    const double blo[3], const double bhi[3],
    const double clo[3], const double chi[3],
    const double dlo[3], const double dhi[3],
    const double elo[3], const double ehi[3], int *status) {
  rf_piv r = rf_insphere_eval(
      rf_piv_mk(alo[0], ahi[0]), rf_piv_mk(alo[1], ahi[1]), rf_piv_mk(alo[2], ahi[2]),
      rf_piv_mk(blo[0], bhi[0]), rf_piv_mk(blo[1], bhi[1]), rf_piv_mk(blo[2], bhi[2]),
      rf_piv_mk(clo[0], chi[0]), rf_piv_mk(clo[1], chi[1]), rf_piv_mk(clo[2], chi[2]),
      rf_piv_mk(dlo[0], dhi[0]), rf_piv_mk(dlo[1], dhi[1]), rf_piv_mk(dlo[2], dhi[2]),
      rf_piv_mk(elo[0], ehi[0]), rf_piv_mk(elo[1], ehi[1]), rf_piv_mk(elo[2], ehi[2]));
  int s = rf_piv_sign(r);
  if (s == RF_PRED_UNCERTAIN) { if (status) *status = 1; return 0; }
  if (status) *status = 0;
  return s;
}

/* ---- Public C batch point predicates (points laid out as (n, dim) doubles) ---- */

static inline void rf_orient2d_batch(
    const double *a, const double *b, const double *c, int8_t *out, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) {
    out[i] = (int8_t)rf_orient2d(a + 2 * i, b + 2 * i, c + 2 * i);
  }
}

static inline void rf_orient3d_batch(
    const double *a, const double *b, const double *c, const double *d, int8_t *out, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) {
    out[i] = (int8_t)rf_orient3d(a + 3 * i, b + 3 * i, c + 3 * i, d + 3 * i);
  }
}

static inline void rf_incircle_batch(
    const double *a, const double *b, const double *c, const double *d, int8_t *out, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) {
    out[i] = (int8_t)rf_incircle(a + 2 * i, b + 2 * i, c + 2 * i, d + 2 * i);
  }
}

static inline void rf_insphere_batch(
    const double *a, const double *b, const double *c, const double *d, const double *e,
    int8_t *out, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) {
    out[i] = (int8_t)rf_insphere(a + 3 * i, b + 3 * i, c + 3 * i, d + 3 * i, e + 3 * i);
  }
}

#endif /* IV64_PREDICATES_H */
