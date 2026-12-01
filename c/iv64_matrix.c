/* Lean wrappers for the Interval64 matrix kernels (c/iv64_matrix.h). */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <string.h>
#include "iv64_matrix.h"

/* Copy a FloatArray into a dense buffer of length m, reading 0 past its end
   (the spec's `fget`). */
static void ivm_pad(b_lean_obj_arg a, double *dst, size_t m) {
  size_t sz = lean_sarray_size(a);
  const double *src = lean_float_array_cptr(a);
  size_t c = sz < m ? sz : m;
  memcpy(dst, src, c * sizeof(double));
  for (size_t k = c; k < m; k++) dst[k] = 0.0;
}

/* Interval64.Mat.pdMarginsImpl (M : @& IMat) (X : @& FloatArray) : FloatArray */
LEAN_EXPORT lean_obj_res iv64_pd_margins(b_lean_obj_arg M, b_lean_obj_arg X) {
  b_lean_obj_arg nobj = lean_ctor_get(M, 0);
  if (!lean_is_scalar(nobj)) lean_internal_panic("iv64_pd_margins: matrix too large");
  size_t n = lean_unbox(nobj);
  if (n > (1u << 15)) lean_internal_panic("iv64_pd_margins: matrix too large");
  size_t m = n * n;
  double *alo = (double *)malloc(sizeof(double) * (m ? m : 1));
  double *ahi = (double *)malloc(sizeof(double) * (m ? m : 1));
  double *x = (double *)malloc(sizeof(double) * (m ? m : 1));
  if (!alo || !ahi || !x) lean_internal_panic_out_of_memory();
  ivm_pad(lean_ctor_get(M, 1), alo, m);
  ivm_pad(lean_ctor_get(M, 2), ahi, m);
  ivm_pad(X, x, m);
  lean_object *r = lean_alloc_sarray(sizeof(double), 2 * n, 2 * n);
  if (iv64m_pd_margins(n, alo, ahi, x, lean_float_array_cptr(r)) != 0)
    lean_internal_panic_out_of_memory();
  free(alo); free(ahi); free(x);
  return r;
}

static size_t ivm_nat(b_lean_obj_arg o, const char *who) {
  if (!lean_is_scalar(o)) lean_internal_panic(who);
  return lean_unbox(o);
}

static double *ivm_buf(b_lean_obj_arg a, size_t m) {
  double *p = (double *)malloc(sizeof(double) * (m ? m : 1));
  if (!p) lean_internal_panic_out_of_memory();
  ivm_pad(a, p, m);
  return p;
}

/* Interval64.Lin.linImpl (A : @& IMat) (B : @& IRect) (R Xt D : @& FloatArray) : FloatArray */
LEAN_EXPORT lean_obj_res iv64_lin_check(b_lean_obj_arg A, b_lean_obj_arg B, b_lean_obj_arg R,
                                        b_lean_obj_arg Xt, b_lean_obj_arg D) {
  size_t n = ivm_nat(lean_ctor_get(A, 0), "iv64_lin_check: matrix too large");
  size_t m = ivm_nat(lean_ctor_get(B, 1), "iv64_lin_check: too many columns");
  if (n > (1u << 15) || m > (1u << 20) || n * m > (1u << 28))
    lean_internal_panic("iv64_lin_check: matrix too large");
  size_t nn = n * n, nm = n * m;
  double *alo = ivm_buf(lean_ctor_get(A, 1), nn), *ahi = ivm_buf(lean_ctor_get(A, 2), nn);
  /* B is `rows × cols` row-major with stride cols = m: rows ≥ n are ignored, missing read 0. */
  double *blo = ivm_buf(lean_ctor_get(B, 2), nm), *bhi = ivm_buf(lean_ctor_get(B, 3), nm);
  double *r = ivm_buf(R, nn), *xt = ivm_buf(Xt, nm), *d = ivm_buf(D, m);
  size_t outn = 3 * nm + n;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  if (iv64m_lin(n, m, alo, ahi, blo, bhi, r, xt, d, lean_float_array_cptr(res)) != 0)
    lean_internal_panic_out_of_memory();
  free(alo); free(ahi); free(blo); free(bhi); free(r); free(xt); free(d);
  return res;
}

/* Interval64.Lin.approxInvF (n : Nat) (a : @& FloatArray) : FloatArray */
LEAN_EXPORT lean_obj_res iv64_approx_inv(b_lean_obj_arg nobj, b_lean_obj_arg a) {
  size_t n = ivm_nat(nobj, "iv64_approx_inv: matrix too large");
  if (n > (1u << 15)) lean_internal_panic("iv64_approx_inv: matrix too large");
  size_t nn = n * n;
  double *w = ivm_buf(a, nn);
  lean_object *res = lean_alloc_sarray(sizeof(double), nn, nn);
  if (iv64m_approx_inv(n, w, lean_float_array_cptr(res)) != 0) lean_internal_panic_out_of_memory();
  free(w);
  return res;
}

/* fget: entry k of a FloatArray, 0 past its end. */
static inline double ivm_fget(b_lean_obj_arg a, size_t k) {
  return k < lean_sarray_size(a) ? lean_float_array_cptr(a)[k] : 0.0;
}

/* Interval64.Lin.detRhoImpl (A : @& IMat) (p : @& Array Nat) (XL XU : @& FloatArray) : FloatArray
   Same operations in the same order as `detRhoSpec`. */
LEAN_EXPORT lean_obj_res iv64_det_rho(b_lean_obj_arg A, b_lean_obj_arg P, b_lean_obj_arg XLo,
                                      b_lean_obj_arg XUo) {
  size_t n = ivm_nat(lean_ctor_get(A, 0), "iv64_det_rho: matrix too large");
  if (n > (1u << 15)) lean_internal_panic("iv64_det_rho: matrix too large");
  size_t nn = n * n;
  b_lean_obj_arg alo = lean_ctor_get(A, 1), ahi = lean_ctor_get(A, 2);
  double *xl = ivm_buf(XLo, nn), *xu = ivm_buf(XUo, nn);
  size_t psz = lean_array_size(P);
  /* the rows p k of A, with fget semantics (0 past the end of the arrays) */
  iv64m_t *PA = (iv64m_t *)malloc(sizeof(iv64m_t) * (nn ? nn : 1));
  iv64m_t *T1 = (iv64m_t *)malloc(sizeof(iv64m_t) * (nn ? nn : 1));
  if (!PA || !T1) lean_internal_panic_out_of_memory();
  for (size_t k = 0; k < n; k++) {
    size_t pk = 0; int big = 0;
    if (k < psz) {
      b_lean_obj_arg o = lean_array_get_core(P, k);
      if (lean_is_scalar(o)) pk = lean_unbox(o); else big = 1;
    }
    for (size_t j = 0; j < n; j++) {
      if (big || pk >= ((size_t)1 << 40)) { PA[k * n + j] = (iv64m_t){ 0.0, 0.0 }; continue; }
      size_t idx = pk * n + j;
      PA[k * n + j] = (iv64m_t){ ivm_fget(alo, idx), ivm_fget(ahi, idx) };
    }
  }
  /* T1 i j = Σ_{k ≤ i} xl(i,k) * PA k j, xl(i,i) = 1 */
  for (size_t i = 0; i < n; i++) {
    iv64m_t *row = T1 + i * n;
    for (size_t j = 0; j < n; j++) row[j] = (iv64m_t){ 0.0, 0.0 };
    for (size_t k = 0; k <= i; k++) {
      double x = (k == i) ? 1.0 : xl[i * n + k];
      const iv64m_t *pr = PA + k * n;
      for (size_t j = 0; j < n; j++) row[j] = ivm_add(row[j], ivm_pmul(x, pr[j]));
    }
  }
  lean_object *res = lean_alloc_sarray(sizeof(double), n, n);
  double *out = lean_float_array_cptr(res);
  iv64m_t *row = (iv64m_t *)malloc(sizeof(iv64m_t) * (n ? n : 1));
  if (!row) lean_internal_panic_out_of_memory();
  for (size_t i = 0; i < n; i++) {
    /* T2 i j = Σ_{t < n - i} xu(i, i+t) * T1 (i+t) j */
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
  free(row); free(PA); free(T1); free(xl); free(xu);
  return res;
}

/* Interval64.Lin.luInvImpl (n : @& Nat) (a : @& FloatArray) : FloatArray */
LEAN_EXPORT lean_obj_res iv64_lu_inv(b_lean_obj_arg nobj, b_lean_obj_arg a) {
  size_t n = ivm_nat(nobj, "iv64_lu_inv: matrix too large");
  if (n > (1u << 15)) lean_internal_panic("iv64_lu_inv: matrix too large");
  size_t nn = n * n;
  double *w = ivm_buf(a, nn);
  size_t outn = n + 2 * nn;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  if (iv64m_lu_inv(n, w, lean_float_array_cptr(res)) != 0) lean_internal_panic_out_of_memory();
  free(w);
  return res;
}

/* Interval64.Lin.igeImpl (A : @& IMat) (B : @& IRect) : FloatArray (comparison only) */
LEAN_EXPORT lean_obj_res iv64_ige(b_lean_obj_arg A, b_lean_obj_arg B) {
  size_t n = ivm_nat(lean_ctor_get(A, 0), "iv64_ige: matrix too large");
  size_t m = ivm_nat(lean_ctor_get(B, 1), "iv64_ige: too many columns");
  if (n > (1u << 15) || m > (1u << 20) || n * m > (1u << 28)) lean_internal_panic("iv64_ige: too large");
  size_t nn = n * n, nm = n * m;
  double *alo = ivm_buf(lean_ctor_get(A, 1), nn), *ahi = ivm_buf(lean_ctor_get(A, 2), nn);
  double *blo = ivm_buf(lean_ctor_get(B, 2), nm), *bhi = ivm_buf(lean_ctor_get(B, 3), nm);
  lean_object *res = lean_alloc_sarray(sizeof(double), 2 * nm, 2 * nm);
  if (iv64m_ige(n, m, alo, ahi, blo, bhi, lean_float_array_cptr(res)) != 0) lean_internal_panic_out_of_memory();
  free(alo); free(ahi); free(blo); free(bhi);
  return res;
}

/* Interval64.Lin.mulXPImpl (A : @& IMat) (X : @& FloatArray) : FloatArray */
LEAN_EXPORT lean_obj_res iv64_mul_xp(b_lean_obj_arg A, b_lean_obj_arg X) {
  size_t n = ivm_nat(lean_ctor_get(A, 0), "iv64_mul_xp: matrix too large");
  if (n > (1u << 15)) lean_internal_panic("iv64_mul_xp: matrix too large");
  size_t nn = n * n;
  double *alo = ivm_buf(lean_ctor_get(A, 1), nn), *ahi = ivm_buf(lean_ctor_get(A, 2), nn);
  double *x = ivm_buf(X, nn);
  size_t outn = 2 * nn;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  if (iv64m_mul_xp(n, alo, ahi, x, lean_float_array_cptr(res)) != 0)
    lean_internal_panic_out_of_memory();
  free(alo); free(ahi); free(x);
  return res;
}

/* Interval64.Lin.approxEigImpl (n : @& Nat) (a : @& FloatArray) : FloatArray */
LEAN_EXPORT lean_obj_res iv64_approx_eig(b_lean_obj_arg nobj, b_lean_obj_arg a) {
  size_t n = ivm_nat(nobj, "iv64_approx_eig: matrix too large");
  if (n > (1u << 15)) lean_internal_panic("iv64_approx_eig: matrix too large");
  size_t nn = n * n;
  double *w = ivm_buf(a, nn);
  size_t outn = n + nn;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  if (iv64m_approx_eig(n, w, lean_float_array_cptr(res)) != 0) lean_internal_panic_out_of_memory();
  free(w);
  return res;
}
