/* DRAFT (wip-n6mvs, N=6 minimal build): interval kernels for the format-5 checker, and the
 * bit-exact reference of argMod2 (docs/N6-draft.md 3.4.1, DRAFT 2, issue E4).
 *
 * The interval operations are copies of grid_tape.c's (Interval64.add / sub / mul / inv / atan),
 * which mirror the Lean definitions endpoint for endpoint; they call realfp's directed-rounding
 * kernels iv64_dir_* (c/interval64.c, c/iv64_transc.c with CORE-MATH). Link those, compile with
 * -ffp-contract=off -frounding-math. grid_tape.c is unchanged.
 *
 * argMod2 (Lean: Interval64.argMod2, RealFPGridN6/ArgMod2.lean):
 *   0 < X.lo  -> atan(Y * inv X)
 *   X.hi < 0  -> atan(Y * inv X) + PI
 *   0 < Y.lo  -> HALFPI - atan(X * inv Y)
 *   Y.hi < 0  -> (HALFPI - atan(X * inv Y)) - PI
 *   otherwise -> none ("full")
 * PI = [400921fb54442d18, 400921fb54442d19], HALFPI = [3ff921fb54442d18, 3ff921fb54442d19].
 * The tab leaf's U = S - A is rfx_sub (Interval64.sub). */
#ifndef RFX_IV_H
#define RFX_IV_H
#include <math.h>
#include <stdint.h>
#include <string.h>

double iv64_dir_add_down(double a, double b);
double iv64_dir_add_up(double a, double b);
double iv64_dir_sub_down(double a, double b);
double iv64_dir_sub_up(double a, double b);
double iv64_dir_mul_down(double a, double b);
double iv64_dir_mul_up(double a, double b);
double iv64_dir_div_down(double a, double b);
double iv64_dir_div_up(double a, double b);
double iv64_dir_atan_down(double a);
double iv64_dir_atan_up(double a);

typedef struct { double lo, hi; } rfx_iv;

static inline double rfx_fromBits(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
static inline int rfx_anynan(rfx_iv a, rfx_iv b) { return isnan(a.lo) || isnan(a.hi) || isnan(b.lo) || isnan(b.hi); }
static inline rfx_iv rfx_invalid(void) { rfx_iv r = {NAN, NAN}; return r; }

static inline rfx_iv rfx_add(rfx_iv a, rfx_iv b) {
  if (rfx_anynan(a, b)) return rfx_invalid();
  rfx_iv r = {iv64_dir_add_down(a.lo, b.lo), iv64_dir_add_up(a.hi, b.hi)}; return r;
}
static inline rfx_iv rfx_sub(rfx_iv a, rfx_iv b) {
  if (rfx_anynan(a, b)) return rfx_invalid();
  rfx_iv r = {iv64_dir_sub_down(a.lo, b.hi), iv64_dir_sub_up(a.hi, b.lo)}; return r;
}
static inline void rfx_acc_corner(double x, double y, double *lo, double *hi, int *got) {
  if ((x == 0 && isinf(y)) || (y == 0 && isinf(x))) return;
  double d = iv64_dir_mul_down(x, y), u = iv64_dir_mul_up(x, y);
  if (isnan(d) || isnan(u)) return;
  if (!*got) { *lo = d; *hi = u; *got = 1; return; }
  *lo = (d < *lo) ? d : *lo;
  *hi = (u > *hi) ? u : *hi;
}
static inline rfx_iv rfx_mul(rfx_iv a, rfx_iv b) {
  if (rfx_anynan(a, b)) return rfx_invalid();
  double lo = 0, hi = 0; int got = 0;
  rfx_acc_corner(a.lo, b.lo, &lo, &hi, &got);
  rfx_acc_corner(a.lo, b.hi, &lo, &hi, &got);
  rfx_acc_corner(a.hi, b.lo, &lo, &hi, &got);
  rfx_acc_corner(a.hi, b.hi, &lo, &hi, &got);
  if (!got) { rfx_iv w = {-INFINITY, INFINITY}; return w; }
  rfx_iv r = {lo, hi}; return r;
}
static inline rfx_iv rfx_inv(rfx_iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return rfx_invalid();
  if (a.lo <= 0 && 0 <= a.hi) { rfx_iv w = {-INFINITY, INFINITY}; return w; }
  rfx_iv r = {iv64_dir_div_down(1.0, a.hi), iv64_dir_div_up(1.0, a.lo)}; return r;
}
static inline rfx_iv rfx_atan(rfx_iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return rfx_invalid();
  rfx_iv r = {iv64_dir_atan_down(a.lo), iv64_dir_atan_up(a.hi)}; return r;
}

/* argMod2: returns 1 and *A, or 0 for "full". */
static inline int rfx_argmod2(rfx_iv Y, rfx_iv X, rfx_iv *A) {
  const rfx_iv PI = {rfx_fromBits(0x400921fb54442d18ULL), rfx_fromBits(0x400921fb54442d19ULL)};
  const rfx_iv HALFPI = {rfx_fromBits(0x3ff921fb54442d18ULL), rfx_fromBits(0x3ff921fb54442d19ULL)};
  if (0.0 < X.lo) { *A = rfx_atan(rfx_mul(Y, rfx_inv(X))); return 1; }
  if (X.hi < 0.0) { *A = rfx_add(rfx_atan(rfx_mul(Y, rfx_inv(X))), PI); return 1; }
  if (0.0 < Y.lo) { *A = rfx_sub(HALFPI, rfx_atan(rfx_mul(X, rfx_inv(Y)))); return 1; }
  if (Y.hi < 0.0) { *A = rfx_sub(rfx_sub(HALFPI, rfx_atan(rfx_mul(X, rfx_inv(Y)))), PI); return 1; }
  return 0;
}
#endif
