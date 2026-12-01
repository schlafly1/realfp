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
