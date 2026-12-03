/* Interval64 matrix kernels (header-only, static inline).

   Bit-identical to the Lean specifications in Interval64/Matrix.lean
   (`Interval64.Mat.pdMarginsSpec`): the same `Interval64` operations
   (`add`, `sub`, `mul`, `abs`, with the same NaN / 0*inf policies) in the same order.
   Directed scalar ops come from interval128.h (AVX-512 embedded rounding, or
   RN + exact error term on aarch64), i.e. the same kernels as `iv64_dir_*`. */
#ifndef IV64_MATRIX_H
#define IV64_MATRIX_H

#if !defined(__CUDACC_RTC__)
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#endif
#include "interval128.h"

typedef struct { double lo, hi; } iv64m_t;

static inline iv64m_t ivm_invalid(void) { return (iv64m_t){ NAN, NAN }; }
static inline int ivm_any_nan(iv64m_t a, iv64m_t b) {
  return isnan(a.lo) || isnan(a.hi) || isnan(b.lo) || isnan(b.hi);
}
/* Interval64.add */
static inline iv64m_t ivm_add(iv64m_t a, iv64m_t b) {
  if (ivm_any_nan(a, b)) return ivm_invalid();
  return (iv64m_t){ add_dn(a.lo, b.lo), add_up(a.hi, b.hi) };
}
/* Interval64.sub */
static inline iv64m_t ivm_sub(iv64m_t a, iv64m_t b) {
  if (ivm_any_nan(a, b)) return ivm_invalid();
  return (iv64m_t){ sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo) };
}
/* Interval64.accCorner */
static inline void ivm_corner(double x, double y, double *lo, double *hi, int *got) {
  if ((x == 0.0 && isinf(y)) || (y == 0.0 && isinf(x))) return;
  double d = mul_dn(x, y), u = mul_up(x, y);
  if (isnan(d) || isnan(u)) return;
  if (!*got) { *lo = d; *hi = u; *got = 1; }
  else { if (d < *lo) *lo = d; if (u > *hi) *hi = u; }
}
/* Interval64.mul (four corners in the spec's order). */
static inline iv64m_t ivm_mul(iv64m_t a, iv64m_t b) {
  if (ivm_any_nan(a, b)) return ivm_invalid();
  double lo = 0.0, hi = 0.0; int got = 0;
  ivm_corner(a.lo, b.lo, &lo, &hi, &got);
  ivm_corner(a.lo, b.hi, &lo, &hi, &got);
  ivm_corner(a.hi, b.lo, &lo, &hi, &got);
  ivm_corner(a.hi, b.hi, &lo, &hi, &got);
  if (!got) return (iv64m_t){ -INFINITY, INFINITY };
  return (iv64m_t){ lo, hi };
}
/* Interval64.mul ⟨x, x⟩ b. Corners 3, 4 repeat corners 1, 2 and cannot change the
   result (a repeated corner is never strictly below lo / above hi), so this is
   bit-identical to ivm_mul((iv64m_t){x, x}, b). */
static inline iv64m_t ivm_pmul(double x, iv64m_t b) {
  if (isnan(x) || isnan(b.lo) || isnan(b.hi)) return ivm_invalid();
  double lo = 0.0, hi = 0.0; int got = 0;
  ivm_corner(x, b.lo, &lo, &hi, &got);
  ivm_corner(x, b.hi, &lo, &hi, &got);
  if (!got) return (iv64m_t){ -INFINITY, INFINITY };
  return (iv64m_t){ lo, hi };
}
/* Interval64.mul a ⟨x, x⟩ (corners 2, 4 repeat 1, 3). */
static inline iv64m_t ivm_mulp(iv64m_t a, double x) {
  if (isnan(a.lo) || isnan(a.hi) || isnan(x)) return ivm_invalid();
  double lo = 0.0, hi = 0.0; int got = 0;
  ivm_corner(a.lo, x, &lo, &hi, &got);
  ivm_corner(a.hi, x, &lo, &hi, &got);
  if (!got) return (iv64m_t){ -INFINITY, INFINITY };
  return (iv64m_t){ lo, hi };
}
static inline double ivm_fmax(double x, double y) { return x > y ? x : y; }
/* Interval64.abs */
static inline iv64m_t ivm_abs(iv64m_t a) {
  if (isnan(a.lo) || isnan(a.hi)) return ivm_invalid();
  if (0.0 <= a.lo) return a;
  if (a.hi <= 0.0) return (iv64m_t){ -a.hi, -a.lo };
  return (iv64m_t){ 0.0, ivm_fmax(-a.lo, a.hi) };
}

/* pdMarginsSpec, split into row ranges (each row's entries are computed by the same
   operations in the same order whatever the range; the multithreaded driver in
   c/iv64_matrix.c runs disjoint ranges on different threads, iv64m_pd_margins runs [0, n)). */
/* T i k = Σ_{j ≤ i} X i j * A j k, rows i0 ≤ i < i1 */
static inline void iv64m_pd_t_rows(size_t n, size_t i0, size_t i1, const double *alo,
                                   const double *ahi, const double *x, iv64m_t *T) {
  for (size_t i = i0; i < i1; i++) {
    for (size_t k = 0; k < n; k++) {
      iv64m_t acc = { 0.0, 0.0 };
      for (size_t j = 0; j <= i; j++) {
        iv64m_t a = { alo[j * n + k], ahi[j * n + k] };
        acc = ivm_add(acc, ivm_pmul(x[i * n + j], a));
      }
      T[i * n + k] = acc;
    }
  }
}
/* B i l = Σ_{k ≤ l} T i k * X l k, l ≤ i, rows i0 ≤ i < i1 */
static inline void iv64m_pd_b_rows(size_t n, size_t i0, size_t i1, const double *x,
                                   const iv64m_t *T, iv64m_t *B) {
  for (size_t i = i0; i < i1; i++) {
    for (size_t l = 0; l <= i; l++) {
      iv64m_t acc = { 0.0, 0.0 };
      for (size_t k = 0; k <= l; k++)
        acc = ivm_add(acc, ivm_mulp(T[i * n + k], x[l * n + k]));
      B[i * n + l] = acc;
    }
  }
}
/* margins, rows i0 ≤ i < i1 */
static inline void iv64m_pd_out_rows(size_t n, size_t i0, size_t i1, const iv64m_t *B,
                                     double *out) {
  for (size_t i = i0; i < i1; i++) {
    iv64m_t s = { 0.0, 0.0 };
    for (size_t l = 0; l < n; l++) {
      if (l == i) continue;
      iv64m_t b = l <= i ? B[i * n + l] : B[l * n + i];
      s = ivm_add(s, ivm_abs(b));
    }
    iv64m_t r = ivm_sub(B[i * n + i], s);
    out[2 * i] = r.lo;
    out[2 * i + 1] = r.hi;
  }
}
/* pdMarginsSpec on dense row-major n×n arrays alo, ahi, x (already padded with 0).
   out has 2n entries. Returns 0 on success, -1 on allocation failure. */
static inline int iv64m_pd_margins(size_t n, const double *alo, const double *ahi,
                                   const double *x, double *out) {
  iv64m_t *T = (iv64m_t *)malloc(sizeof(iv64m_t) * (n * n ? n * n : 1));
  iv64m_t *B = (iv64m_t *)malloc(sizeof(iv64m_t) * (n * n ? n * n : 1));
  if (!T || !B) { free(T); free(B); return -1; }
  iv64m_pd_t_rows(n, 0, n, alo, ahi, x, T);
  iv64m_pd_b_rows(n, 0, n, x, T, B);
  iv64m_pd_out_rows(n, 0, n, B, out);
  free(T); free(B);
  return 0;
}


/* Interval64.Lin.linSpec, split into three row-range phases (C/RHO, RES, output). Each
   entry is computed by the same operations in the same order whatever the range, so running
   disjoint ranges on different threads (c/iv64_matrix.c) gives bit-identical results. */
/* C i j = δ_ij - Σ_k R i k * A k j and RHO i = Σ_j |C i j|, rows i0 ≤ i < i1 */
static inline void iv64m_lin_c_rows(size_t n, size_t i0, size_t i1, const double *alo,
                                    const double *ahi, const double *r, iv64m_t *C,
                                    iv64m_t *RHO) {
  for (size_t i = i0; i < i1; i++) {
    iv64m_t *row = C + i * n;
    for (size_t j = 0; j < n; j++) row[j] = (iv64m_t){ 0.0, 0.0 };
    for (size_t k = 0; k < n; k++) {
      double x = r[i * n + k];
      const double *al = alo + k * n, *ah = ahi + k * n;
      for (size_t j = 0; j < n; j++)
        row[j] = ivm_add(row[j], ivm_pmul(x, (iv64m_t){ al[j], ah[j] }));
    }
    for (size_t j = 0; j < n; j++) {
      iv64m_t e = (i == j) ? (iv64m_t){ 1.0, 1.0 } : (iv64m_t){ 0.0, 0.0 };
      row[j] = ivm_sub(e, row[j]);
    }
    iv64m_t s = { 0.0, 0.0 };
    for (size_t j = 0; j < n; j++) s = ivm_add(s, ivm_abs(row[j]));
    RHO[i] = s;
  }
}
/* res k l = B k l - Σ_j A k j * Xt j l, rows k0 ≤ k < k1 */
static inline void iv64m_lin_res_rows(size_t n, size_t m, size_t k0, size_t k1,
                                      const double *alo, const double *ahi,
                                      const double *blo, const double *bhi,
                                      const double *xt, iv64m_t *RES) {
  for (size_t k = k0; k < k1; k++) {
    iv64m_t *row = RES + k * m;
    for (size_t l = 0; l < m; l++) row[l] = (iv64m_t){ 0.0, 0.0 };
    for (size_t j = 0; j < n; j++) {
      iv64m_t a = { alo[k * n + j], ahi[k * n + j] };
      const double *xr = xt + j * m;
      for (size_t l = 0; l < m; l++) row[l] = ivm_add(row[l], ivm_mulp(a, xr[l]));
    }
    for (size_t l = 0; l < m; l++)
      row[l] = ivm_sub((iv64m_t){ blo[k * m + l], bhi[k * m + l] }, row[l]);
  }
}
/* Output rows i0 ≤ i < i1 (Z: scratch of m entries). */
static inline void iv64m_lin_out_rows(size_t n, size_t m, size_t i0, size_t i1,
                                      const double *r, const double *xt, const double *d,
                                      const iv64m_t *C, const iv64m_t *RES,
                                      const iv64m_t *RHO, iv64m_t *Z, double *out) {
  for (size_t i = i0; i < i1; i++) {
    /* Z i l = Σ_k R i k * res k l */
    for (size_t l = 0; l < m; l++) Z[l] = (iv64m_t){ 0.0, 0.0 };
    for (size_t k = 0; k < n; k++) {
      double x = r[i * n + k];
      const iv64m_t *rr = RES + k * m;
      for (size_t l = 0; l < m; l++) Z[l] = ivm_add(Z[l], ivm_pmul(x, rr[l]));
    }
    for (size_t l = 0; l < m; l++) {
      double dl = d[l];
      iv64m_t t = ivm_add(ivm_abs(Z[l]), ivm_mulp(RHO[i], dl));
      iv64m_t acc = { 0.0, 0.0 };
      iv64m_t di = { -dl, dl };
      for (size_t j = 0; j < n; j++) acc = ivm_add(acc, ivm_mul(C[i * n + j], di));
      iv64m_t xv = { xt[i * m + l], xt[i * m + l] };
      iv64m_t e = ivm_add(xv, ivm_add(Z[l], acc));
      size_t p = i * m + l;
      out[3 * p] = t.hi;
      out[3 * p + 1] = e.lo;
      out[3 * p + 2] = e.hi;
    }
  }
}
/* Interval64.Lin.linSpec on dense row-major arrays (already padded with 0):
   alo/ahi n×n, blo/bhi n×m, r n×n, xt n×m, d m. out has 3nm + n entries.
   Same Interval64 operations in the same order as the Lean spec. Returns 0 / -1. */
static inline int iv64m_lin(size_t n, size_t m, const double *alo, const double *ahi,
                            const double *blo, const double *bhi, const double *r,
                            const double *xt, const double *d, double *out) {
  size_t nn = n * n, nm = n * m;
  iv64m_t *C = (iv64m_t *)malloc(sizeof(iv64m_t) * (nn ? nn : 1));
  iv64m_t *RES = (iv64m_t *)malloc(sizeof(iv64m_t) * (nm ? nm : 1));
  iv64m_t *RHO = (iv64m_t *)malloc(sizeof(iv64m_t) * (n ? n : 1));
  iv64m_t *Z = (iv64m_t *)malloc(sizeof(iv64m_t) * (m ? m : 1));
  if (!C || !RES || !RHO || !Z) { free(C); free(RES); free(RHO); free(Z); return -1; }
  iv64m_lin_c_rows(n, 0, n, alo, ahi, r, C, RHO);
  iv64m_lin_res_rows(n, m, 0, n, alo, ahi, blo, bhi, xt, RES);
  iv64m_lin_out_rows(n, m, 0, n, r, xt, d, C, RES, RHO, Z, out);
  for (size_t i = 0; i < n; i++) out[3 * nm + i] = RHO[i].hi;
  free(C); free(RES); free(RHO); free(Z);
  return 0;
}

/* Approximate inverse of a row-major n×n matrix by Gauss–Jordan elimination with partial
   pivoting, round to nearest. Untrusted (only an input to the checked computation).
   Writes NaN everywhere if a pivot is 0. Returns 0 / -1. */
static inline int iv64m_approx_inv(size_t n, const double *a, double *inv) {
  size_t nn = n * n;
  double *w = (double *)malloc(sizeof(double) * (nn ? nn : 1));
  if (!w) return -1;
  for (size_t k = 0; k < nn; k++) w[k] = a[k];
  for (size_t i = 0; i < n; i++)
    for (size_t j = 0; j < n; j++) inv[i * n + j] = (i == j) ? 1.0 : 0.0;
  for (size_t c = 0; c < n; c++) {
    size_t p = c;
    double best = fabs(w[c * n + c]);
    for (size_t i = c + 1; i < n; i++) {
      double v = fabs(w[i * n + c]);
      if (v > best) { best = v; p = i; }
    }
    if (!(best > 0.0)) {
      for (size_t k = 0; k < nn; k++) inv[k] = NAN;
      free(w);
      return 0;
    }
    if (p != c) {
      for (size_t j = 0; j < n; j++) {
        double t = w[c * n + j]; w[c * n + j] = w[p * n + j]; w[p * n + j] = t;
        t = inv[c * n + j]; inv[c * n + j] = inv[p * n + j]; inv[p * n + j] = t;
      }
    }
    double piv = w[c * n + c];
    for (size_t j = 0; j < n; j++) { w[c * n + j] /= piv; inv[c * n + j] /= piv; }
    for (size_t i = 0; i < n; i++) {
      if (i == c) continue;
      double f = w[i * n + c];
      if (f == 0.0) continue;
      for (size_t j = 0; j < n; j++) {
        w[i * n + j] -= f * w[c * n + j];
        inv[i * n + j] -= f * inv[c * n + j];
      }
    }
  }
  free(w);
  return 0;
}


/* LU with partial pivoting of a row-major n×n matrix (round to nearest, untrusted), then
   XL = L⁻¹ (unit lower) and XU = U⁻¹ (upper). out: [piv (n), XL (n²), XU (n²)], piv[k] = the row
   swapped with row k at step k. A zero pivot gives NaN in XU. Returns 0 / -1. */
static inline int iv64m_lu_inv(size_t n, const double *a, double *out) {
  size_t nn = n * n;
  double *w = (double *)malloc(sizeof(double) * (nn ? nn : 1));
  if (!w) return -1;
  for (size_t k = 0; k < nn; k++) w[k] = a[k];
  double *piv = out, *XL = out + n, *XU = out + n + nn;
  for (size_t k = 0; k < n; k++) {
    size_t p = k;
    double best = fabs(w[k * n + k]);
    for (size_t i = k + 1; i < n; i++) {
      double v = fabs(w[i * n + k]);
      if (v > best) { best = v; p = i; }
    }
    piv[k] = (double)p;
    if (p != k)
      for (size_t j = 0; j < n; j++) { double t = w[k * n + j]; w[k * n + j] = w[p * n + j]; w[p * n + j] = t; }
    double d = w[k * n + k];
    if (d == 0.0) continue;
    for (size_t i = k + 1; i < n; i++) {
      double l = w[i * n + k] / d;
      w[i * n + k] = l;
      if (l != 0.0)
        for (size_t j = k + 1; j < n; j++) w[i * n + j] -= l * w[k * n + j];
    }
  }
  for (size_t k = 0; k < nn; k++) { XL[k] = 0.0; XU[k] = 0.0; }
  for (size_t j = 0; j < n; j++) {
    XL[j * n + j] = 1.0;
    for (size_t i = j + 1; i < n; i++) {
      double s = 0.0;
      for (size_t k = j; k < i; k++) s += w[i * n + k] * XL[k * n + j];
      XL[i * n + j] = -s;
    }
  }
  for (size_t jj = n; jj-- > 0;) {
    XU[jj * n + jj] = 1.0 / w[jj * n + jj];
    for (size_t ii = jj; ii-- > 0;) {
      double s = 0.0;
      for (size_t k = ii + 1; k <= jj; k++) s += w[ii * n + k] * XU[k * n + jj];
      XU[ii * n + jj] = -s / w[ii * n + ii];
    }
  }
  for (size_t k = 0; k < nn; k++)
    if (!isfinite(XU[k]) || !isfinite(XL[k])) { for (size_t q = 0; q < nn; q++) XU[q] = NAN; break; }
  free(w);
  return 0;
}


/* Naive interval Gaussian elimination (for comparison only; not used by any certificate):
   solves A X = B (n×n, n×m interval) with pivoting on the largest mignitude, then interval
   back substitution. out: 2nm entries (lo, hi per entry, row-major). A pivot interval that
   contains 0 gives NaN everywhere. Returns 0 / -1. */
static inline double ivm_mig(iv64m_t a) {
  if (a.lo > 0.0) return a.lo;
  if (a.hi < 0.0) return -a.hi;
  return 0.0;
}
static inline iv64m_t ivm_div(iv64m_t a, iv64m_t b) {
  /* b does not contain 0 (checked by the caller) */
  double c[4][2] = {{a.lo, b.lo}, {a.lo, b.hi}, {a.hi, b.lo}, {a.hi, b.hi}};
  double lo = INFINITY, hi = -INFINITY;
  for (int k = 0; k < 4; k++) {
    double d = div_dn(c[k][0], c[k][1]), u = div_up(c[k][0], c[k][1]);
    if (d < lo) lo = d;
    if (u > hi) hi = u;
  }
  return (iv64m_t){ lo, hi };
}
static inline int iv64m_ige(size_t n, size_t m, const double *alo, const double *ahi,
                            const double *blo, const double *bhi, double *out) {
  size_t w = n + m;
  iv64m_t *W = (iv64m_t *)malloc(sizeof(iv64m_t) * (n * w ? n * w : 1));
  if (!W) return -1;
  for (size_t i = 0; i < n; i++) {
    for (size_t j = 0; j < n; j++) W[i * w + j] = (iv64m_t){ alo[i * n + j], ahi[i * n + j] };
    for (size_t l = 0; l < m; l++) W[i * w + n + l] = (iv64m_t){ blo[i * m + l], bhi[i * m + l] };
  }
  int ok = 1;
  for (size_t c = 0; c < n && ok; c++) {
    size_t p = c; double best = ivm_mig(W[c * w + c]);
    for (size_t i = c + 1; i < n; i++) { double v = ivm_mig(W[i * w + c]); if (v > best) { best = v; p = i; } }
    if (!(best > 0.0)) { ok = 0; break; }
    if (p != c) for (size_t j = 0; j < w; j++) { iv64m_t t = W[c * w + j]; W[c * w + j] = W[p * w + j]; W[p * w + j] = t; }
    iv64m_t piv = W[c * w + c];
    for (size_t i = c + 1; i < n; i++) {
      iv64m_t f = ivm_div(W[i * w + c], piv);
      for (size_t j = c + 1; j < w; j++) W[i * w + j] = ivm_sub(W[i * w + j], ivm_mul(f, W[c * w + j]));
      W[i * w + c] = (iv64m_t){ 0.0, 0.0 };
    }
  }
  for (size_t l = 0; l < m && ok; l++) {
    for (size_t ii = n; ii-- > 0;) {
      iv64m_t acc = W[ii * w + n + l];
      for (size_t j = ii + 1; j < n; j++) {
        iv64m_t xj = { out[2 * (j * m + l)], out[2 * (j * m + l) + 1] };
        acc = ivm_sub(acc, ivm_mul(W[ii * w + j], xj));
      }
      iv64m_t x = ivm_div(acc, W[ii * w + ii]);
      out[2 * (ii * m + l)] = x.lo; out[2 * (ii * m + l) + 1] = x.hi;
    }
  }
  if (!ok) for (size_t k = 0; k < 2 * n * m; k++) out[k] = NAN;
  free(W);
  return 0;
}

/* Interval64.Lin.detRhoSpec (c/iv64_matrix.c builds PA, the rows p k of A).
   T1 i j = Σ_{k ≤ i} xl(i,k) * PA k j with xl(i,i) = 1, rows i0 ≤ i < i1. */
static inline void iv64m_det_t1_rows(size_t n, size_t i0, size_t i1, const double *xl,
                                     const iv64m_t *PA, iv64m_t *T1) {
  for (size_t i = i0; i < i1; i++) {
    iv64m_t *row = T1 + i * n;
    for (size_t j = 0; j < n; j++) row[j] = (iv64m_t){ 0.0, 0.0 };
    for (size_t k = 0; k <= i; k++) {
      double x = (k == i) ? 1.0 : xl[i * n + k];
      const iv64m_t *pr = PA + k * n;
      for (size_t j = 0; j < n; j++) row[j] = ivm_add(row[j], ivm_pmul(x, pr[j]));
    }
  }
}
/* T2 i j = Σ_{t < n - i} xu(i, i+t) * T1 (i+t) j and out i = (Σ_j |δ_ij - T2 i j|).hi,
   rows i0 ≤ i < i1 (row: scratch of n entries). */
static inline void iv64m_det_out_rows(size_t n, size_t i0, size_t i1, const double *xu,
                                      const iv64m_t *T1, iv64m_t *row, double *out) {
  for (size_t i = i0; i < i1; i++) {
    for (size_t j = 0; j < n; j++) row[j] = (iv64m_t){ 0.0, 0.0 };
    for (size_t k = i; k < n; k++) {
      double x = xu[i * n + k];
      const iv64m_t *tr = T1 + k * n;
      for (size_t j = 0; j < n; j++) row[j] = ivm_add(row[j], ivm_pmul(x, tr[j]));
    }
    iv64m_t s = { 0.0, 0.0 };
    for (size_t j = 0; j < n; j++) {
      iv64m_t e = (i == j) ? (iv64m_t){ 1.0, 1.0 } : (iv64m_t){ 0.0, 0.0 };
      s = ivm_add(s, ivm_abs(ivm_sub(e, row[j])));
    }
    out[i] = s.hi;
  }
}
/* Interval64.Lin.mulXPSpec, rows i0 ≤ i < i1. */
static inline void iv64m_mul_xp_rows(size_t n, size_t i0, size_t i1, const double *alo,
                                     const double *ahi, const double *x, double *out) {
  for (size_t i = i0; i < i1; i++) {
    for (size_t l = 0; l < n; l++) {
      iv64m_t acc = { 0.0, 0.0 };
      for (size_t k = 0; k < n; k++) {
        iv64m_t a = { alo[i * n + k], ahi[i * n + k] };
        acc = ivm_add(acc, ivm_mulp(a, x[k * n + l]));
      }
      size_t p = i * n + l;
      out[2 * p] = acc.lo;
      out[2 * p + 1] = acc.hi;
    }
  }
}
/* Interval64.Lin.mulXPSpec: (A X) i l = Σ_k A i k * X k l, X an n×n point
   matrix, row-major. out has 2 n² entries (lo, hi per entry). Same operations
   in the same order as the Lean spec. Returns 0. */
static inline int iv64m_mul_xp(size_t n, const double *alo, const double *ahi,
                               const double *x, double *out) {
  iv64m_mul_xp_rows(n, 0, n, alo, ahi, x, out);
  return 0;
}

/* Interval64.Lin.mulIISpec, rows i0 <= i < i1: (P Q) i j = sum_k P i k * Q k j, both interval
   n x n matrices; Q is given transposed (qt[j * n + k] = Q k j) so the k loop is contiguous.
   Same operations in the same order as the Lean spec (left to right from [0, 0]). */
static inline void iv64m_mul_ii_rows(size_t n, size_t i0, size_t i1, const double *plo,
                                     const double *phi, const double *qtlo, const double *qthi,
                                     double *out) {
  for (size_t i = i0; i < i1; i++) {
    for (size_t j = 0; j < n; j++) {
      iv64m_t acc = { 0.0, 0.0 };
      for (size_t k = 0; k < n; k++) {
        iv64m_t a = { plo[i * n + k], phi[i * n + k] };
        iv64m_t b = { qtlo[j * n + k], qthi[j * n + k] };
        acc = ivm_add(acc, ivm_mul(a, b));
      }
      size_t p = i * n + j;
      out[2 * p] = acc.lo;
      out[2 * p + 1] = acc.hi;
    }
  }
}
static inline int iv64m_mul_ii(size_t n, const double *plo, const double *phi,
                               const double *qtlo, const double *qthi, double *out) {
  iv64m_mul_ii_rows(n, 0, n, plo, phi, qtlo, qthi, out);
  return 0;
}

/* ---- eigenvalue counting rows (Interval64.Lin.countRowsSpec, Interval64/LinGpu2.lean) ----
   M, G: dense n×n (lo, hi; the caller has applied the spec's indexing and zero padding).
   N i j = M i j - q * G i j. For one threshold q and scaling d (d_j = d[j * ds]):
   o[0], o[1] = d_i * N i i (lo, hi), o[2] = (Σ_{j≠i} |N i j| * d_j).hi, j left to right. */
static inline iv64m_t iv64m_cnt_ent(size_t n, size_t i, size_t j, const double *mlo,
                                    const double *mhi, const double *glo, const double *ghi,
                                    iv64m_t q) {
  iv64m_t m = { mlo[i * n + j], mhi[i * n + j] };
  iv64m_t g = { glo[i * n + j], ghi[i * n + j] };
  return ivm_sub(m, ivm_mul(q, g));
}
static inline void iv64m_count_row(size_t n, size_t i, const double *mlo, const double *mhi,
                                   const double *glo, const double *ghi, iv64m_t q,
                                   const double *d, size_t ds, double *o) {
  iv64m_t a = ivm_pmul(d[i * ds], iv64m_cnt_ent(n, i, i, mlo, mhi, glo, ghi, q));
  iv64m_t s = { 0.0, 0.0 };
  for (size_t j = 0; j < n; j++) {
    if (j == i) continue;
    s = ivm_add(s, ivm_mulp(ivm_abs(iv64m_cnt_ent(n, i, j, mlo, mhi, glo, ghi, q)), d[j * ds]));
  }
  o[0] = a.lo;
  o[1] = a.hi;
  o[2] = s.hi;
}
/* Pairs p0 ≤ p < p1 of (query t, row i), p = t * n + i; query t: q = [qlo[t], qhi[t]],
   d = D + t * n. out[3p .. 3p+2]. */
static inline void iv64m_count_rows(size_t n, size_t p0, size_t p1, const double *mlo,
                                    const double *mhi, const double *glo, const double *ghi,
                                    const double *qlo, const double *qhi, const double *D,
                                    double *out) {
  for (size_t p = p0; p < p1; p++) {
    size_t t = p / n, i = p % n;
    iv64m_t q = { qlo[t], qhi[t] };
    iv64m_count_row(n, i, mlo, mhi, glo, ghi, q, D + t * n, 1, out + 3 * p);
  }
}

/* ---- untrusted: data for Interval64.Lin.tightScale (tightDataSpec, Interval64/LinGpu2.lean) ----
   For target row k (threshold q_k = [qlo[k], qhi[k]]) and row j:
   o[0] = |N j k|.hi, o[1] = |N j j|.lo - (Σ_{l≠j} (l = k ? [0,0] : |N j l|)).hi (round to nearest),
   N = M - q_k G. Pairs p0 ≤ p < p1, p = k * n + j; out[2p], out[2p+1]. */
static inline void iv64m_tight_one(size_t n, size_t k, size_t j, const double *mlo,
                                   const double *mhi, const double *glo, const double *ghi,
                                   iv64m_t q, double *o) {
  double c = ivm_abs(iv64m_cnt_ent(n, j, k, mlo, mhi, glo, ghi, q)).hi;
  iv64m_t s = { 0.0, 0.0 };
  for (size_t l = 0; l < n; l++) {
    if (l == j) continue;
    iv64m_t e = l == k ? (iv64m_t){ 0.0, 0.0 } : ivm_abs(iv64m_cnt_ent(n, j, l, mlo, mhi, glo, ghi, q));
    s = ivm_add(s, e);
  }
  double w = ivm_abs(iv64m_cnt_ent(n, j, j, mlo, mhi, glo, ghi, q)).lo - s.hi;
  o[0] = c;
  o[1] = w;
}
static inline void iv64m_tight_rows(size_t n, size_t p0, size_t p1, const double *mlo,
                                    const double *mhi, const double *glo, const double *ghi,
                                    const double *qlo, const double *qhi, double *out) {
  for (size_t p = p0; p < p1; p++) {
    size_t k = p / n, j = p % n;
    iv64m_t q = { qlo[k], qhi[k] };
    iv64m_tight_one(n, k, j, mlo, mhi, glo, ghi, q, out + 2 * p);
  }
}

/* ---- interval Gram matrix Aᵀ A (Interval64.Lin.gramSpec, Interval64/LinGpu2.lean) ----
   A: m × n (rows × cols), given transposed: at[i * m + k] = A k i (lo, hi).
   (Aᵀ A) i j = Σ_{k < m} A k i * A k j, left to right from [0, 0]; rows i0 ≤ i < i1.
   out[2p], out[2p+1] (p = i * n + j) = lo, hi. */
static inline void iv64m_gram_rows(size_t m, size_t n, size_t i0, size_t i1,
                                   const double *atlo, const double *athi, double *out) {
  for (size_t i = i0; i < i1; i++)
    for (size_t j = 0; j < n; j++) {
      iv64m_t acc = { 0.0, 0.0 };
      for (size_t k = 0; k < m; k++) {
        iv64m_t a = { atlo[i * m + k], athi[i * m + k] };
        iv64m_t b = { atlo[j * m + k], athi[j * m + k] };
        acc = ivm_add(acc, ivm_mul(a, b));
      }
      size_t p = i * n + j;
      out[2 * p] = acc.lo;
      out[2 * p + 1] = acc.hi;
    }
}

/* Untrusted symmetric eigensolver (cyclic Jacobi). Input a is n×n row-major
   (symmetrised on entry). Output: n eigenvalues in ascending order, then n×n
   eigenvectors (row-major, column j for eigenvalue j). Returns 0 / -1. */
static inline int iv64m_approx_eig(size_t n, const double *a, double *out) {
  if (n == 0) return 0;
  size_t nn = n * n;
  double *A = (double *)malloc(sizeof(double) * nn);
  double *V = (double *)malloc(sizeof(double) * nn);
  if (!A || !V) { free(A); free(V); return -1; }
  for (size_t i = 0; i < n; i++) {
    for (size_t j = 0; j < n; j++)
      A[i * n + j] = 0.5 * (a[i * n + j] + a[j * n + i]);
  }
  for (size_t i = 0; i < n; i++)
    for (size_t j = 0; j < n; j++)
      V[i * n + j] = (i == j) ? 1.0 : 0.0;

  const int max_sweeps = 64;
  for (int sweep = 0; sweep < max_sweeps; sweep++) {
    double off = 0.0, ad = 0.0;
    for (size_t i = 0; i < n; i++) {
      ad += fabs(A[i * n + i]);
      for (size_t j = i + 1; j < n; j++) {
        double v = A[i * n + j];
        off += v * v;
      }
    }
    off = sqrt(off);
    if (off <= 1.1102230246251565e-16 * (1.0 + ad)) break;

    for (size_t p = 0; p + 1 < n; p++) {
      for (size_t q = p + 1; q < n; q++) {
        double app = A[p * n + p], aqq = A[q * n + q], apq = A[p * n + q];
        double scale = fabs(app) + fabs(aqq);
        if (apq == 0.0 || fabs(apq) <= 1.1102230246251565e-16 * scale) {
          A[p * n + q] = A[q * n + p] = 0.0;
          continue;
        }
        double tau = (aqq - app) / (2.0 * apq);
        double t;
        if (!isfinite(tau) || fabs(tau) > 1.0e18)
          t = 1.0 / (2.0 * tau);
        else
          t = copysign(1.0, tau) / (fabs(tau) + sqrt(1.0 + tau * tau));
        if (!isfinite(t)) continue;
        double c = 1.0 / sqrt(1.0 + t * t);
        double s = t * c;
        if (!isfinite(c) || !isfinite(s)) continue;
        for (size_t k = 0; k < n; k++) {
          if (k == p || k == q) continue;
          double akp = A[k * n + p], akq = A[k * n + q];
          double nkp = c * akp - s * akq;
          double nkq = s * akp + c * akq;
          A[k * n + p] = A[p * n + k] = nkp;
          A[k * n + q] = A[q * n + k] = nkq;
        }
        A[p * n + p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
        A[q * n + q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
        A[p * n + q] = A[q * n + p] = 0.0;
        for (size_t k = 0; k < n; k++) {
          double vkp = V[k * n + p], vkq = V[k * n + q];
          V[k * n + p] = c * vkp - s * vkq;
          V[k * n + q] = s * vkp + c * vkq;
        }
      }
    }
  }

  /* Sort eigenvalues ascending; permute columns of V. */
  size_t *idx = (size_t *)malloc(sizeof(size_t) * n);
  if (!idx) { free(A); free(V); return -1; }
  for (size_t i = 0; i < n; i++) idx[i] = i;
  for (size_t i = 0; i < n; i++) {
    size_t m = i;
    for (size_t j = i + 1; j < n; j++)
      if (A[idx[j] * n + idx[j]] < A[idx[m] * n + idx[m]]) m = j;
    size_t t = idx[i]; idx[i] = idx[m]; idx[m] = t;
  }
  for (size_t j = 0; j < n; j++) {
    size_t col = idx[j];
    out[j] = A[col * n + col];
    /* 2-norm of column col, then copy normalised (largest entry ≥ 0). */
    double n2 = 0.0, amax = 0.0; size_t imax = 0;
    for (size_t i = 0; i < n; i++) {
      double v = V[i * n + col];
      n2 += v * v;
      if (fabs(v) > fabs(amax)) { amax = v; imax = i; }
    }
    double inv = (n2 > 0.0 && isfinite(n2)) ? 1.0 / sqrt(n2) : 1.0;
    if (amax < 0.0) inv = -inv;
    (void)imax;
    for (size_t i = 0; i < n; i++)
      out[n + i * n + j] = V[i * n + col] * inv;
  }
  free(idx); free(A); free(V);
  return 0;
}



/* ---------- Interval128 residual (Interval64.Lin.linSpec128) ---------- */

static inline i128_t i128z(void) { return (i128_t){ 0.0, 0.0, 0.0, 0.0 }; }
static inline i128_t i128pt(double x) { return (i128_t){ x, 0.0, x, 0.0 }; }
static inline i128_t i128at4(const double *lh, const double *ll,
                            const double *uh, const double *ul, size_t k) {
  return (i128_t){ lh[k], ll[k], uh[k], ul[k] };
}
static inline i128_t i128dd(const double *hi, const double *lo, size_t k) {
  double h = hi[k], l = lo[k];
  return (i128_t){ h, l, h, l };
}

/* Interval64.Lin.linSpec128, split into row-range phases like iv64m_lin. */
static inline void iv64m_lin128_c_rows(size_t n, size_t i0, size_t i1,
                                       const double *Alh, const double *All,
                                       const double *Auh, const double *Aul,
                                       const double *Rhi, const double *Rlo,
                                       i128_t *C, i128_t *RHO) {
  for (size_t i = i0; i < i1; i++) {
    i128_t *row = C + i * n;
    for (size_t j = 0; j < n; j++) row[j] = i128z();
    for (size_t k = 0; k < n; k++) {
      i128_t x = i128dd(Rhi, Rlo, i * n + k);
      for (size_t j = 0; j < n; j++)
        row[j] = i128k_add(row[j], i128k_mul(x, i128at4(Alh, All, Auh, Aul, k * n + j)));
    }
    for (size_t j = 0; j < n; j++) {
      i128_t e = (i == j) ? i128pt(1.0) : i128z();
      row[j] = i128k_sub(e, row[j]);
    }
    i128_t s = i128z();
    for (size_t j = 0; j < n; j++) s = i128k_add(s, i128k_abs(row[j]));
    RHO[i] = s;
  }
}
static inline void iv64m_lin128_res_rows(size_t n, size_t m, size_t k0, size_t k1,
                                         const double *Alh, const double *All,
                                         const double *Auh, const double *Aul,
                                         const double *Blh, const double *Bll,
                                         const double *Buh, const double *Bul,
                                         const double *Xthi, const double *Xtlo,
                                         i128_t *RES) {
  /* res k l = B k l - Σ_j A k j * Xt j l */
  for (size_t k = k0; k < k1; k++) {
    i128_t *row = RES + k * m;
    for (size_t l = 0; l < m; l++) row[l] = i128z();
    for (size_t j = 0; j < n; j++) {
      i128_t a = i128at4(Alh, All, Auh, Aul, k * n + j);
      for (size_t l = 0; l < m; l++)
        row[l] = i128k_add(row[l], i128k_mul(a, i128dd(Xthi, Xtlo, j * m + l)));
    }
    for (size_t l = 0; l < m; l++)
      row[l] = i128k_sub(i128at4(Blh, Bll, Buh, Bul, k * m + l), row[l]);
  }
}
static inline void iv64m_lin128_out_rows(size_t n, size_t m, size_t i0, size_t i1,
                                         const double *Rhi, const double *Rlo,
                                         const double *Xthi, const double *Xtlo,
                                         const double *d, const i128_t *C,
                                         const i128_t *RES, const i128_t *RHO,
                                         i128_t *Z, double *out) {
  for (size_t i = i0; i < i1; i++) {
    /* Z i l = Σ_k R i k * res k l */
    for (size_t l = 0; l < m; l++) Z[l] = i128z();
    for (size_t k = 0; k < n; k++) {
      i128_t x = i128dd(Rhi, Rlo, i * n + k);
      const i128_t *rr = RES + k * m;
      for (size_t l = 0; l < m; l++) Z[l] = i128k_add(Z[l], i128k_mul(x, rr[l]));
    }
    for (size_t l = 0; l < m; l++) {
      double dl = d[l];
      i128_t t = i128k_add(i128k_abs(Z[l]), i128k_mul(RHO[i], i128pt(dl)));
      i128_t acc = i128z();
      i128_t di = (i128_t){ -dl, 0.0, dl, 0.0 };
      for (size_t j = 0; j < n; j++) acc = i128k_add(acc, i128k_mul(C[i * n + j], di));
      i128_t e = i128k_add(i128dd(Xthi, Xtlo, i * m + l), i128k_add(Z[l], acc));
      size_t p = i * m + l;
      i128_iv64 th = iv_hull(t), eh = iv_hull(e);
      out[3 * p] = th.hi;
      out[3 * p + 1] = eh.lo;
      out[3 * p + 2] = eh.hi;
    }
  }
}
/* Interval64.Lin.linSpec128 on dense row-major arrays (already padded with 0):
   A: 4 arrays n×n, B: 4 arrays n×m, R/Xt: hi,lo, D: m. out has 3nm + n
   binary64 hulls. Same Interval128 operations in the same order as the Lean
   spec. Returns 0 / -1. */
static inline int iv64m_lin128(size_t n, size_t m,
                               const double *Alh, const double *All,
                               const double *Auh, const double *Aul,
                               const double *Blh, const double *Bll,
                               const double *Buh, const double *Bul,
                               const double *Rhi, const double *Rlo,
                               const double *Xthi, const double *Xtlo,
                               const double *d, double *out) {
  size_t nn = n * n, nm = n * m;
  i128_t *C = (i128_t *)malloc(sizeof(i128_t) * (nn ? nn : 1));
  i128_t *RES = (i128_t *)malloc(sizeof(i128_t) * (nm ? nm : 1));
  i128_t *RHO = (i128_t *)malloc(sizeof(i128_t) * (n ? n : 1));
  i128_t *Z = (i128_t *)malloc(sizeof(i128_t) * (m ? m : 1));
  if (!C || !RES || !RHO || !Z) { free(C); free(RES); free(RHO); free(Z); return -1; }
  iv64m_lin128_c_rows(n, 0, n, Alh, All, Auh, Aul, Rhi, Rlo, C, RHO);
  iv64m_lin128_res_rows(n, m, 0, n, Alh, All, Auh, Aul, Blh, Bll, Buh, Bul, Xthi, Xtlo, RES);
  iv64m_lin128_out_rows(n, m, 0, n, Rhi, Rlo, Xthi, Xtlo, d, C, RES, RHO, Z, out);
  for (size_t i = 0; i < n; i++) out[3 * nm + i] = iv_hull(RHO[i]).hi;
  free(C); free(RES); free(RHO); free(Z);
  return 0;
}

/* Interval64.Lin.mulXPSpec128, rows i0 ≤ i < i1. */
static inline void iv64m_mul_xp128_rows(size_t n, size_t i0, size_t i1,
                                        const double *Alh, const double *All,
                                        const double *Auh, const double *Aul,
                                        const double *Xhi, const double *Xlo,
                                        double *out) {
  for (size_t i = i0; i < i1; i++) {
    for (size_t l = 0; l < n; l++) {
      i128_t acc = i128z();
      for (size_t k = 0; k < n; k++) {
        i128_t a = i128at4(Alh, All, Auh, Aul, i * n + k);
        acc = i128k_add(acc, i128k_mul(a, i128dd(Xhi, Xlo, k * n + l)));
      }
      size_t p = i * n + l;
      out[4 * p]     = acc.lh;
      out[4 * p + 1] = acc.ll;
      out[4 * p + 2] = acc.uh;
      out[4 * p + 3] = acc.ul;
    }
  }
}
/* Interval64.Lin.mulXPSpec128: (A X) i l = Σ_k A i k * X k l, X an n×n
   double-double point matrix. out has 4 n² entries (lh,ll,uh,ul per entry).
   Same operations in the same order as the Lean spec. Returns 0. */
static inline int iv64m_mul_xp128(size_t n,
                                  const double *Alh, const double *All,
                                  const double *Auh, const double *Aul,
                                  const double *Xhi, const double *Xlo,
                                  double *out) {
  iv64m_mul_xp128_rows(n, 0, n, Alh, All, Auh, Aul, Xhi, Xlo, out);
  return 0;
}

/* ---------- Untrusted round-to-nearest double-double arithmetic ---------- */

typedef struct { double hi, lo; } ivdd_t;

static inline ivdd_t ivdd_two_sum(double a, double b) {
  double s = a + b;
  double v = s - a;
  return (ivdd_t){ s, (a - (s - v)) + (b - v) };
}
static inline ivdd_t ivdd_quick_sum(double a, double b) {
  double s = a + b;
  return (ivdd_t){ s, b - (s - a) };
}
static inline ivdd_t ivdd_two_prod(double a, double b) {
  double p = a * b;
  return (ivdd_t){ p, fma(a, b, -p) };
}
static inline ivdd_t ivdd_add(ivdd_t a, ivdd_t b) {
  ivdd_t s = ivdd_two_sum(a.hi, b.hi);
  ivdd_t t = ivdd_two_sum(a.lo, b.lo);
  s.lo += t.hi;
  s = ivdd_quick_sum(s.hi, s.lo);
  s.lo += t.lo;
  return ivdd_quick_sum(s.hi, s.lo);
}
static inline ivdd_t ivdd_sub(ivdd_t a, ivdd_t b) {
  return ivdd_add(a, (ivdd_t){ -b.hi, -b.lo });
}
static inline ivdd_t ivdd_mul(ivdd_t a, ivdd_t b) {
  ivdd_t p = ivdd_two_prod(a.hi, b.hi);
  p.lo = fma(a.hi, b.lo, p.lo);
  p.lo = fma(a.lo, b.hi, p.lo);
  p = ivdd_quick_sum(p.hi, p.lo);
  p.lo = fma(a.lo, b.lo, p.lo);
  return ivdd_quick_sum(p.hi, p.lo);
}
static inline ivdd_t ivdd_div(ivdd_t a, ivdd_t b) {
  double q1 = a.hi / b.hi;
  ivdd_t r = ivdd_sub(a, ivdd_mul(b, (ivdd_t){ q1, 0.0 }));
  double q2 = r.hi / b.hi;
  r = ivdd_sub(r, ivdd_mul(b, (ivdd_t){ q2, 0.0 }));
  double q3 = r.hi / b.hi;
  ivdd_t s = ivdd_add((ivdd_t){ q1, 0.0 }, (ivdd_t){ q2, 0.0 });
  return ivdd_add(s, (ivdd_t){ q3, 0.0 });
}
static inline ivdd_t ivdd_sqrt(ivdd_t a) {
  if (!(a.hi > 0.0)) return (ivdd_t){ sqrt(a.hi), 0.0 };
  double s = sqrt(a.hi);
  ivdd_t ss = ivdd_mul((ivdd_t){ s, 0.0 }, (ivdd_t){ s, 0.0 });
  ivdd_t r = ivdd_sub(a, ss);
  ivdd_t den = (ivdd_t){ 2.0 * s, 0.0 };
  return ivdd_add((ivdd_t){ s, 0.0 }, ivdd_div(r, den));
}
static inline double ivdd_abs_hi(ivdd_t a) { return fabs(a.hi); }

/* Untrusted symmetric eigensolver in RN double-double (cyclic Jacobi).
   Input A is n×n, hi/lo row-major (symmetrised on entry). Output packed:
   2 n eigenvalue words (hi, lo) in ascending order, then 2 n² eigenvector
   words (hi, lo per entry, row-major, column j for eigenvalue j).
   Returns 0 / -1. */
static inline int iv64m_approx_eig_dd(size_t n, const double *ahi, const double *alo,
                                      double *out) {
  if (n == 0) return 0;
  size_t nn = n * n;
  ivdd_t *A = (ivdd_t *)malloc(sizeof(ivdd_t) * nn);
  ivdd_t *V = (ivdd_t *)malloc(sizeof(ivdd_t) * nn);
  if (!A || !V) { free(A); free(V); return -1; }
  for (size_t i = 0; i < n; i++) {
    for (size_t j = 0; j < n; j++) {
      ivdd_t x = { ahi[i * n + j], alo[i * n + j] };
      ivdd_t y = { ahi[j * n + i], alo[j * n + i] };
      A[i * n + j] = ivdd_mul(ivdd_add(x, y), (ivdd_t){ 0.5, 0.0 });
    }
  }
  for (size_t i = 0; i < n; i++)
    for (size_t j = 0; j < n; j++)
      V[i * n + j] = (ivdd_t){ (i == j) ? 1.0 : 0.0, 0.0 };

  const int max_sweeps = 80;
  const double eps = 1.232595164407831e-32; /* 2^-106 */
  for (int sweep = 0; sweep < max_sweeps; sweep++) {
    double off = 0.0, ad = 0.0;
    for (size_t i = 0; i < n; i++) {
      ad += fabs(A[i * n + i].hi);
      for (size_t j = i + 1; j < n; j++) {
        double v = A[i * n + j].hi;
        off += v * v;
      }
    }
    off = sqrt(off);
    if (off <= eps * (1.0 + ad)) break;

    for (size_t p = 0; p + 1 < n; p++) {
      for (size_t q = p + 1; q < n; q++) {
        ivdd_t app = A[p * n + p], aqq = A[q * n + q], apq = A[p * n + q];
        double scale = fabs(app.hi) + fabs(aqq.hi);
        if ((apq.hi == 0.0 && apq.lo == 0.0) || fabs(apq.hi) <= eps * scale) {
          A[p * n + q] = A[q * n + p] = (ivdd_t){ 0.0, 0.0 };
          continue;
        }
        ivdd_t two_apq = ivdd_add(apq, apq);
        ivdd_t tau = ivdd_div(ivdd_sub(aqq, app), two_apq);
        ivdd_t t, one = { 1.0, 0.0 };
        if (!isfinite(tau.hi) || fabs(tau.hi) > 1.0e18) {
          t = ivdd_div(one, ivdd_add(tau, tau));
        } else {
          ivdd_t at = (ivdd_t){ fabs(tau.hi), tau.hi < 0 ? -tau.lo : tau.lo };
          ivdd_t root = ivdd_sqrt(ivdd_add(one, ivdd_mul(tau, tau)));
          ivdd_t den = ivdd_add(at, root);
          t = ivdd_div(one, den);
          if (tau.hi < 0) { t.hi = -t.hi; t.lo = -t.lo; }
        }
        if (!isfinite(t.hi)) continue;
        ivdd_t c = ivdd_div(one, ivdd_sqrt(ivdd_add(one, ivdd_mul(t, t))));
        ivdd_t s = ivdd_mul(t, c);
        if (!isfinite(c.hi) || !isfinite(s.hi)) continue;
        for (size_t k = 0; k < n; k++) {
          if (k == p || k == q) continue;
          ivdd_t akp = A[k * n + p], akq = A[k * n + q];
          ivdd_t nkp = ivdd_sub(ivdd_mul(c, akp), ivdd_mul(s, akq));
          ivdd_t nkq = ivdd_add(ivdd_mul(s, akp), ivdd_mul(c, akq));
          A[k * n + p] = A[p * n + k] = nkp;
          A[k * n + q] = A[q * n + k] = nkq;
        }
        /* [c, -s; s, c]^T [app, apq; apq, aqq] [c, -s; s, c] */
        ivdd_t cc = ivdd_mul(c, c), ss = ivdd_mul(s, s), sc = ivdd_mul(s, c);
        A[p * n + p] = ivdd_add(ivdd_sub(ivdd_mul(cc, app), ivdd_mul(ivdd_add(sc, sc), apq)), ivdd_mul(ss, aqq));
        A[q * n + q] = ivdd_add(ivdd_add(ivdd_mul(ss, app), ivdd_mul(ivdd_add(sc, sc), apq)), ivdd_mul(cc, aqq));
        A[p * n + q] = A[q * n + p] = (ivdd_t){ 0.0, 0.0 };
        for (size_t k = 0; k < n; k++) {
          ivdd_t vkp = V[k * n + p], vkq = V[k * n + q];
          V[k * n + p] = ivdd_sub(ivdd_mul(c, vkp), ivdd_mul(s, vkq));
          V[k * n + q] = ivdd_add(ivdd_mul(s, vkp), ivdd_mul(c, vkq));
        }
      }
    }
  }

  size_t *idx = (size_t *)malloc(sizeof(size_t) * n);
  if (!idx) { free(A); free(V); return -1; }
  for (size_t i = 0; i < n; i++) idx[i] = i;
  for (size_t i = 0; i < n; i++) {
    size_t m = i;
    for (size_t j = i + 1; j < n; j++)
      if (A[idx[j] * n + idx[j]].hi < A[idx[m] * n + idx[m]].hi) m = j;
    size_t tmp = idx[i]; idx[i] = idx[m]; idx[m] = tmp;
  }
  for (size_t j = 0; j < n; j++) {
    size_t col = idx[j];
    out[2 * j] = A[col * n + col].hi;
    out[2 * j + 1] = A[col * n + col].lo;
    ivdd_t n2 = { 0.0, 0.0 };
    double amax = 0.0;
    for (size_t i = 0; i < n; i++) {
      ivdd_t v = V[i * n + col];
      n2 = ivdd_add(n2, ivdd_mul(v, v));
      if (fabs(v.hi) > fabs(amax)) amax = v.hi;
    }
    ivdd_t inv = (n2.hi > 0.0 && isfinite(n2.hi)) ? ivdd_div((ivdd_t){ 1.0, 0.0 }, ivdd_sqrt(n2))
                                                  : (ivdd_t){ 1.0, 0.0 };
    if (amax < 0.0) { inv.hi = -inv.hi; inv.lo = -inv.lo; }
    for (size_t i = 0; i < n; i++) {
      ivdd_t v = ivdd_mul(V[i * n + col], inv);
      size_t p = n + i * n + j;
      out[2 * p] = v.hi;
      out[2 * p + 1] = v.lo;
    }
  }
  free(idx); free(A); free(V);
  return 0;
}


/* Gauss–Jordan inverse in RN double-double with partial pivoting (untrusted).
   Input A is n×n, hi/lo row-major. Output packed 2 n² (hi, lo per entry).
   Writes NaN everywhere if a pivot is 0. Returns 0 / -1. */
static inline int iv64m_approx_inv_dd(size_t n, const double *ahi, const double *alo,
                                      double *out) {
  size_t nn = n * n, n2 = 2 * n;
  ivdd_t *w = (ivdd_t *)malloc(sizeof(ivdd_t) * (n ? n * n2 : 1));
  if (!w) return -1;
  for (size_t i = 0; i < n; i++) {
    for (size_t j = 0; j < n; j++) {
      w[i * n2 + j] = (ivdd_t){ ahi[i * n + j], alo[i * n + j] };
      w[i * n2 + n + j] = (ivdd_t){ (i == j) ? 1.0 : 0.0, 0.0 };
    }
  }
  int ok = 1;
  for (size_t c = 0; c < n; c++) {
    size_t p = c;
    double best = ivdd_abs_hi(w[c * n2 + c]);
    for (size_t i = c + 1; i < n; i++) {
      double v = ivdd_abs_hi(w[i * n2 + c]);
      if (v > best) { best = v; p = i; }
    }
    if (!(best > 0.0) || !isfinite(best)) { ok = 0; break; }
    if (p != c) {
      for (size_t j = 0; j < n2; j++) {
        ivdd_t tmp = w[c * n2 + j];
        w[c * n2 + j] = w[p * n2 + j];
        w[p * n2 + j] = tmp;
      }
    }
    ivdd_t piv = w[c * n2 + c];
    ivdd_t invp = ivdd_div((ivdd_t){ 1.0, 0.0 }, piv);
    for (size_t j = 0; j < n2; j++) w[c * n2 + j] = ivdd_mul(w[c * n2 + j], invp);
    for (size_t i = 0; i < n; i++) if (i != c) {
      ivdd_t f = w[i * n2 + c];
      if (f.hi == 0.0 && f.lo == 0.0) continue;
      for (size_t j = 0; j < n2; j++)
        w[i * n2 + j] = ivdd_sub(w[i * n2 + j], ivdd_mul(f, w[c * n2 + j]));
    }
  }
  if (!ok) {
    size_t outn = 2 * nn;
    for (size_t k = 0; k < outn; k++) out[k] = NAN;
  } else {
    for (size_t i = 0; i < n; i++)
      for (size_t j = 0; j < n; j++) {
        ivdd_t v = w[i * n2 + n + j];
        out[2 * (i * n + j)] = v.hi;
        out[2 * (i * n + j) + 1] = v.lo;
      }
  }
  free(w);
  return 0;
}

/* Untrusted RN double-double product: (R * b)_il = Σ_k R_ik * b_kl, left to
   right. R is n×n, b is n×m, hi/lo row-major. out packed 2 n m. Returns 0. */
static inline int iv64m_mul_dd(size_t n, size_t m,
                               const double *Rhi, const double *Rlo,
                               const double *bhi, const double *blo,
                               double *out) {
  for (size_t i = 0; i < n; i++) {
    for (size_t l = 0; l < m; l++) {
      ivdd_t s = { 0.0, 0.0 };
      for (size_t k = 0; k < n; k++) {
        ivdd_t r = { Rhi[i * n + k], Rlo[i * n + k] };
        ivdd_t b = { bhi[k * m + l], blo[k * m + l] };
        s = ivdd_add(s, ivdd_mul(r, b));
      }
      size_t p = i * m + l;
      out[2 * p] = s.hi;
      out[2 * p + 1] = s.lo;
    }
  }
  return 0;
}

/* Untrusted residual iteration: Xt ← Xt + R (B - A Xt), all RN double-double.
   A,R n×n; B,Xt n×m. out packed 2 n m. Returns 0 / -1. */
static inline int iv64m_refine_dd(size_t n, size_t m,
                                  const double *Ahi, const double *Alo,
                                  const double *Rhi, const double *Rlo,
                                  const double *Bhi, const double *Blo,
                                  const double *Xthi, const double *Xtlo,
                                  double *out) {
  size_t nm = n * m;
  double *rhi = (double *)malloc(sizeof(double) * (nm ? 2 * nm : 2));
  if (!rhi) return -1;
  double *rlo = rhi + (nm ? nm : 1);
  for (size_t k = 0; k < n; k++) {
    for (size_t l = 0; l < m; l++) {
      ivdd_t s = { Bhi[k * m + l], Blo[k * m + l] };
      for (size_t j = 0; j < n; j++) {
        ivdd_t a = { Ahi[k * n + j], Alo[k * n + j] };
        ivdd_t x = { Xthi[j * m + l], Xtlo[j * m + l] };
        s = ivdd_sub(s, ivdd_mul(a, x));
      }
      rhi[k * m + l] = s.hi;
      rlo[k * m + l] = s.lo;
    }
  }
  double *d = (double *)malloc(sizeof(double) * (nm ? 2 * nm : 2));
  if (!d) { free(rhi); return -1; }
  iv64m_mul_dd(n, m, Rhi, Rlo, rhi, rlo, d);
  for (size_t p = 0; p < nm; p++) {
    ivdd_t s = ivdd_add((ivdd_t){ Xthi[p], Xtlo[p] }, (ivdd_t){ d[2 * p], d[2 * p + 1] });
    out[2 * p] = s.hi;
    out[2 * p + 1] = s.lo;
  }
  free(rhi); free(d);
  return 0;
}


/* Untrusted midpoint of an Interval128 array: mid = (lo + hi) / 2 in RN
   double-double. length is the number of entries. Returns 0. */
static inline int iv64m_mid_dd(size_t len,
                               const double *lh, const double *ll,
                               const double *uh, const double *ul,
                               double *mhi, double *mlo) {
  for (size_t k = 0; k < len; k++) {
    ivdd_t s = ivdd_add((ivdd_t){ lh[k], ll[k] }, (ivdd_t){ uh[k], ul[k] });
    ivdd_t m = ivdd_mul(s, (ivdd_t){ 0.5, 0.0 });
    mhi[k] = m.hi;
    mlo[k] = m.lo;
  }
  return 0;
}

#endif
