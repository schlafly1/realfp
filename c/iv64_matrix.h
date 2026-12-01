/* Interval64 matrix kernels (header-only, static inline).

   Bit-identical to the Lean specifications in Interval64/Matrix.lean
   (`Interval64.Mat.pdMarginsSpec`): the same `Interval64` operations
   (`add`, `sub`, `mul`, `abs`, with the same NaN / 0*inf policies) in the same order.
   Directed scalar ops come from interval128.h (AVX-512 embedded rounding, or
   RN + exact error term on aarch64), i.e. the same kernels as `iv64_dir_*`. */
#ifndef IV64_MATRIX_H
#define IV64_MATRIX_H

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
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

/* pdMarginsSpec on dense row-major n×n arrays alo, ahi, x (already padded with 0).
   out has 2n entries. Returns 0 on success, -1 on allocation failure. */
static inline int iv64m_pd_margins(size_t n, const double *alo, const double *ahi,
                                   const double *x, double *out) {
  iv64m_t *T = (iv64m_t *)malloc(sizeof(iv64m_t) * (n * n ? n * n : 1));
  iv64m_t *B = (iv64m_t *)malloc(sizeof(iv64m_t) * (n * n ? n * n : 1));
  if (!T || !B) { free(T); free(B); return -1; }
  /* T i k = Σ_{j ≤ i} X i j * A j k */
  for (size_t i = 0; i < n; i++) {
    for (size_t k = 0; k < n; k++) {
      iv64m_t acc = { 0.0, 0.0 };
      for (size_t j = 0; j <= i; j++) {
        iv64m_t a = { alo[j * n + k], ahi[j * n + k] };
        acc = ivm_add(acc, ivm_pmul(x[i * n + j], a));
      }
      T[i * n + k] = acc;
    }
  }
  /* B i l = Σ_{k ≤ l} T i k * X l k, l ≤ i */
  for (size_t i = 0; i < n; i++) {
    for (size_t l = 0; l <= i; l++) {
      iv64m_t acc = { 0.0, 0.0 };
      for (size_t k = 0; k <= l; k++)
        acc = ivm_add(acc, ivm_mulp(T[i * n + k], x[l * n + k]));
      B[i * n + l] = acc;
    }
  }
  for (size_t i = 0; i < n; i++) {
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
  free(T); free(B);
  return 0;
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
  if (!C || !RES || !RHO) { free(C); free(RES); free(RHO); return -1; }
  /* C i j = δ_ij - Σ_k R i k * A k j */
  for (size_t i = 0; i < n; i++) {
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
  /* res k l = B k l - Σ_j A k j * Xt j l */
  for (size_t k = 0; k < n; k++) {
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
  iv64m_t *Z = (iv64m_t *)malloc(sizeof(iv64m_t) * (m ? m : 1));
  if (!Z) { free(C); free(RES); free(RHO); return -1; }
  for (size_t i = 0; i < n; i++) {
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

/* Interval64.Lin.mulXPSpec: (A X) i l = Σ_k A i k * X k l, X an n×n point
   matrix, row-major. out has 2 n² entries (lo, hi per entry). Same operations
   in the same order as the Lean spec. Returns 0. */
static inline int iv64m_mul_xp(size_t n, const double *alo, const double *ahi,
                               const double *x, double *out) {
  for (size_t i = 0; i < n; i++) {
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
  return 0;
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


#endif
