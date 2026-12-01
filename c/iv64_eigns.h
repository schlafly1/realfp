/* Untrusted approximate eigendecomposition of a general real matrix (complex Hessenberg
   reduction + shifted QR to the complex Schur form, then back-substitution for the
   eigenvectors). The result is only ever an input to the trusted check `nsCheck`
   (Interval64/LinEigNs.lean): a poor decomposition makes the check fail, never pass wrongly.

   Input: a is n×n row-major. Output (length 2n + 2n²): eigenvalues (re, im interleaved),
   then Xr (n×n row-major), then Xi (n×n); column j of X = Xr + i Xi is the unit-norm
   eigenvector of eigenvalue j (largest component real positive). Returns 0 / -1. */
#ifndef IV64_EIGNS_H
#define IV64_EIGNS_H
#include <complex.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

typedef double _Complex iv64e_c;

static inline double iv64e_abs(iv64e_c z) { return hypot(creal(z), cimag(z)); }

static inline int iv64m_approx_eig_ns(size_t n, const double *a, double *out) {
  if (n == 0) return 0;
  size_t nn = n * n;
  iv64e_c *H = (iv64e_c *)malloc(sizeof(iv64e_c) * nn);
  iv64e_c *Q = (iv64e_c *)malloc(sizeof(iv64e_c) * nn);
  iv64e_c *V = (iv64e_c *)malloc(sizeof(iv64e_c) * nn);
  iv64e_c *v = (iv64e_c *)malloc(sizeof(iv64e_c) * n);
  iv64e_c *cs = (iv64e_c *)malloc(sizeof(iv64e_c) * n);
  iv64e_c *sn = (iv64e_c *)malloc(sizeof(iv64e_c) * n);
  if (!H || !Q || !V || !v || !cs || !sn) { free(H); free(Q); free(V); free(v); free(cs); free(sn); return -1; }
  const double eps = 2.220446049250313e-16;
  double anorm = 0.0;
  for (size_t i = 0; i < n; i++)
    for (size_t j = 0; j < n; j++) {
      double x = a[i * n + j];
      if (!isfinite(x)) x = 0.0;
      H[i * n + j] = x;
      anorm += fabs(x);
      Q[i * n + j] = (i == j) ? 1.0 : 0.0;
    }
  if (anorm == 0.0) anorm = 1.0;

  /* Householder reduction to Hessenberg form: H <- P H P, Q <- Q P, P = I - 2 v v^H. */
  for (size_t k = 0; k + 2 < n; k++) {
    double nrm = 0.0;
    for (size_t i = k + 1; i < n; i++) { double t = iv64e_abs(H[i * n + k]); nrm = hypot(nrm, t); }
    if (nrm == 0.0) continue;
    iv64e_c x0 = H[(k + 1) * n + k];
    double ax0 = iv64e_abs(x0);
    iv64e_c ph = (ax0 == 0.0) ? 1.0 : x0 / ax0;
    iv64e_c alpha = -ph * nrm;
    for (size_t i = k + 1; i < n; i++) v[i] = H[i * n + k];
    v[k + 1] -= alpha;
    double vn = 0.0;
    for (size_t i = k + 1; i < n; i++) vn = hypot(vn, iv64e_abs(v[i]));
    if (vn == 0.0) continue;
    for (size_t i = k + 1; i < n; i++) v[i] /= vn;
    /* H <- P H (rows k+1..n-1) */
    for (size_t j = 0; j < n; j++) {
      iv64e_c s = 0.0;
      for (size_t i = k + 1; i < n; i++) s += conj(v[i]) * H[i * n + j];
      s *= 2.0;
      for (size_t i = k + 1; i < n; i++) H[i * n + j] -= v[i] * s;
    }
    /* H <- H P, Q <- Q P (columns k+1..n-1) */
    for (size_t i = 0; i < n; i++) {
      iv64e_c s = 0.0, t = 0.0;
      for (size_t j = k + 1; j < n; j++) { s += H[i * n + j] * v[j]; t += Q[i * n + j] * v[j]; }
      s *= 2.0; t *= 2.0;
      for (size_t j = k + 1; j < n; j++) { H[i * n + j] -= s * conj(v[j]); Q[i * n + j] -= t * conj(v[j]); }
    }
    for (size_t i = k + 2; i < n; i++) H[i * n + k] = 0.0;
  }

  /* Shifted QR iteration (Wilkinson shift) with Givens rotations on active windows. */
  long hi = (long)n - 1;
  int iter = 0, total = 0;
  const int max_total = (int)(60 * n + 100);
  while (hi >= 0 && total < max_total) {
    long l = 0;
    for (long k = hi; k >= 1; k--) {
      double s = iv64e_abs(H[k * n + k]) + iv64e_abs(H[(k - 1) * n + k - 1]);
      if (s == 0.0) s = anorm;
      if (iv64e_abs(H[k * n + k - 1]) <= eps * s) { H[k * n + k - 1] = 0.0; l = k; break; }
    }
    if (l == hi) { hi--; iter = 0; continue; }
    iter++; total++;
    iv64e_c mu;
    if (iter % 10 == 0) {
      mu = H[hi * n + hi] + (iv64e_abs(H[hi * n + hi - 1]) + (hi >= 2 ? iv64e_abs(H[(hi - 1) * n + hi - 2]) : 0.0));
    } else {
      iv64e_c aa = H[(hi - 1) * n + hi - 1], bb = H[(hi - 1) * n + hi];
      iv64e_c cc = H[hi * n + hi - 1], dd = H[hi * n + hi];
      iv64e_c tr = aa + dd, det = aa * dd - bb * cc;
      iv64e_c disc = csqrt(tr * tr / 4.0 - det);
      iv64e_c m1 = tr / 2.0 + disc, m2 = tr / 2.0 - disc;
      mu = (iv64e_abs(m1 - dd) < iv64e_abs(m2 - dd)) ? m1 : m2;
    }
    for (long k = l; k <= hi; k++) H[k * n + k] -= mu;
    for (long k = l; k < hi; k++) {
      iv64e_c x = H[k * n + k], y = H[(k + 1) * n + k];
      double r = hypot(iv64e_abs(x), iv64e_abs(y));
      iv64e_c c, s;
      if (r == 0.0) { c = 1.0; s = 0.0; } else { c = x / r; s = y / r; }
      cs[k] = c; sn[k] = s;
      for (size_t j = (size_t)k; j < n; j++) {
        iv64e_c u = H[k * n + j], w = H[(k + 1) * n + j];
        H[k * n + j] = conj(c) * u + conj(s) * w;
        H[(k + 1) * n + j] = -s * u + c * w;
      }
    }
    for (long k = l; k < hi; k++) {
      iv64e_c c = cs[k], s = sn[k];
      for (long i = 0; i <= k + 1; i++) {
        iv64e_c u = H[i * n + k], w = H[i * n + k + 1];
        H[i * n + k] = u * c + w * s;
        H[i * n + k + 1] = -u * conj(s) + w * conj(c);
      }
      for (size_t i = 0; i < n; i++) {
        iv64e_c u = Q[i * n + k], w = Q[i * n + k + 1];
        Q[i * n + k] = u * c + w * s;
        Q[i * n + k + 1] = -u * conj(s) + w * conj(c);
      }
    }
    for (long k = l; k <= hi; k++) H[k * n + k] += mu;
  }

  /* Eigenvectors of the triangular factor, then back-transform with Q. */
  double tnorm = 0.0;
  for (size_t i = 0; i < n; i++)
    for (size_t j = i; j < n; j++) tnorm += iv64e_abs(H[i * n + j]);
  if (tnorm == 0.0) tnorm = 1.0;
  double small = eps * tnorm;
  for (size_t k = 0; k < n; k++) {
    iv64e_c lam = H[k * n + k];
    out[2 * k] = creal(lam); out[2 * k + 1] = cimag(lam);
    for (size_t i = 0; i < n; i++) v[i] = 0.0;
    v[k] = 1.0;
    for (long i = (long)k - 1; i >= 0; i--) {
      iv64e_c s = 0.0;
      for (size_t j = (size_t)i + 1; j <= k; j++) s += H[i * n + j] * v[j];
      iv64e_c d = H[i * n + i] - lam;
      if (iv64e_abs(d) < small) d = small;
      v[i] = -s / d;
      double m = iv64e_abs(v[i]);
      if (m > 1e150) { for (size_t j = (size_t)i; j <= k; j++) v[j] *= 1e-150; }
    }
    double nrm = 0.0, big = 0.0; size_t bi = 0;
    for (size_t i = 0; i < n; i++) {
      iv64e_c s = 0.0;
      for (size_t j = 0; j <= k; j++) s += Q[i * n + j] * v[j];
      V[i * n + k] = s;
      double m = iv64e_abs(s);
      nrm = hypot(nrm, m);
      if (m > big) { big = m; bi = i; }
    }
    iv64e_c ph = (big == 0.0) ? 1.0 : conj(V[bi * n + k]) / big;
    double sc = (nrm == 0.0) ? 1.0 : 1.0 / nrm;
    for (size_t i = 0; i < n; i++) V[i * n + k] *= ph * sc;
  }
  for (size_t i = 0; i < n; i++)
    for (size_t j = 0; j < n; j++) {
      out[2 * n + i * n + j] = creal(V[i * n + j]);
      out[2 * n + nn + i * n + j] = cimag(V[i * n + j]);
    }
  free(H); free(Q); free(V); free(v); free(cs); free(sn);
  return 0;
}
#endif
