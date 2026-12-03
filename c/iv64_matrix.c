/* Lean wrappers for the Interval64 matrix kernels (c/iv64_matrix.h). */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <string.h>
#include "iv64_matrix.h"
#include "iv64_matrix_mt.h"
#include "iv64_eigns.h"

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
  if (iv64m_pd_margins_mt(n, alo, ahi, x, lean_float_array_cptr(r)) != 0)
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
  if (iv64m_lin_mt(n, m, alo, ahi, blo, bhi, r, xt, d, lean_float_array_cptr(res)) != 0)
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
  if (!PA) lean_internal_panic_out_of_memory();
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
  /* T1 i j = Σ_{k ≤ i} xl(i,k) * PA k j (xl(i,i) = 1), then
     T2 i j = Σ_{t < n - i} xu(i, i+t) * T1 (i+t) j: c/iv64_matrix.h, multithreaded by row */
  lean_object *res = lean_alloc_sarray(sizeof(double), n, n);
  if (iv64m_det_rho_mt(n, PA, xl, xu, lean_float_array_cptr(res)) != 0)
    lean_internal_panic_out_of_memory();
  free(PA); free(xl); free(xu);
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
  if (iv64m_mul_xp_mt(n, alo, ahi, x, lean_float_array_cptr(res)) != 0)
    lean_internal_panic_out_of_memory();
  free(alo); free(ahi); free(x);
  return res;
}

/* Interval64.Lin.mulIIImpl (P Q : @& IMat) : FloatArray. Q is read like the spec's
   `Q.get k j` (flat index k * Q.n + j, missing entries 0), then transposed. */
LEAN_EXPORT lean_obj_res iv64_mul_ii(b_lean_obj_arg P, b_lean_obj_arg Q) {
  size_t n = ivm_nat(lean_ctor_get(P, 0), "iv64_mul_ii: matrix too large");
  size_t qn = ivm_nat(lean_ctor_get(Q, 0), "iv64_mul_ii: matrix too large");
  if (n > (1u << 15) || qn > (1u << 15)) lean_internal_panic("iv64_mul_ii: matrix too large");
  size_t nn = n * n;
  size_t qlen = n ? (n - 1) * qn + n : 0;
  double *plo = ivm_buf(lean_ctor_get(P, 1), nn), *phi = ivm_buf(lean_ctor_get(P, 2), nn);
  double *qlo = ivm_buf(lean_ctor_get(Q, 1), qlen), *qhi = ivm_buf(lean_ctor_get(Q, 2), qlen);
  double *qtlo = (double *)malloc(sizeof(double) * (nn ? nn : 1));
  double *qthi = (double *)malloc(sizeof(double) * (nn ? nn : 1));
  if (!qtlo || !qthi) lean_internal_panic_out_of_memory();
  for (size_t k = 0; k < n; k++)
    for (size_t j = 0; j < n; j++) {
      qtlo[j * n + k] = qlo[k * qn + j];
      qthi[j * n + k] = qhi[k * qn + j];
    }
  size_t outn = 2 * nn;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  if (iv64m_mul_ii_mt(n, plo, phi, qtlo, qthi, lean_float_array_cptr(res)) != 0)
    lean_internal_panic_out_of_memory();
  free(plo); free(phi); free(qlo); free(qhi); free(qtlo); free(qthi);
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

/* Interval64.Lin.approxEigNsImpl (n : @& Nat) (a : @& FloatArray) : FloatArray (length 2n + 2n^2) */
LEAN_EXPORT lean_obj_res iv64_approx_eig_ns(b_lean_obj_arg nobj, b_lean_obj_arg a) {
  size_t n = ivm_nat(nobj, "iv64_approx_eig_ns: matrix too large");
  if (n > (1u << 14)) lean_internal_panic("iv64_approx_eig_ns: matrix too large");
  size_t nn = n * n;
  double *w = ivm_buf(a, nn);
  size_t outn = 2 * n + 2 * nn;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  if (iv64m_approx_eig_ns(n, w, lean_float_array_cptr(res)) != 0) lean_internal_panic_out_of_memory();
  free(w);
  return res;
}

/* Interval64.Lin.linImpl128 (A : @& IMat128) (B : @& IRect128) (R Xt : @& DDRect) (D : @& FloatArray) */
LEAN_EXPORT lean_obj_res iv64_lin_check128(b_lean_obj_arg A, b_lean_obj_arg B, b_lean_obj_arg R,
                                           b_lean_obj_arg Xt, b_lean_obj_arg D) {
  size_t n = ivm_nat(lean_ctor_get(A, 0), "iv64_lin_check128: matrix too large");
  size_t m = ivm_nat(lean_ctor_get(B, 1), "iv64_lin_check128: too many columns");
  if (n > (1u << 15) || m > (1u << 20) || n * m > (1u << 28))
    lean_internal_panic("iv64_lin_check128: matrix too large");
  size_t nn = n * n, nm = n * m;
  double *Alh = ivm_buf(lean_ctor_get(A, 1), nn), *All = ivm_buf(lean_ctor_get(A, 2), nn);
  double *Auh = ivm_buf(lean_ctor_get(A, 3), nn), *Aul = ivm_buf(lean_ctor_get(A, 4), nn);
  double *Blh = ivm_buf(lean_ctor_get(B, 2), nm), *Bll = ivm_buf(lean_ctor_get(B, 3), nm);
  double *Buh = ivm_buf(lean_ctor_get(B, 4), nm), *Bul = ivm_buf(lean_ctor_get(B, 5), nm);
  double *Rhi = ivm_buf(lean_ctor_get(R, 2), nn), *Rlo = ivm_buf(lean_ctor_get(R, 3), nn);
  double *Xthi = ivm_buf(lean_ctor_get(Xt, 2), nm), *Xtlo = ivm_buf(lean_ctor_get(Xt, 3), nm);
  double *d = ivm_buf(D, m);
  size_t outn = 3 * nm + n;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  int rc = iv64m_lin128_mt(n, m, Alh, All, Auh, Aul, Blh, Bll, Buh, Bul,
                        Rhi, Rlo, Xthi, Xtlo, d, lean_float_array_cptr(res));
  free(Alh); free(All); free(Auh); free(Aul);
  free(Blh); free(Bll); free(Buh); free(Bul);
  free(Rhi); free(Rlo); free(Xthi); free(Xtlo); free(d);
  if (rc != 0) lean_internal_panic_out_of_memory();
  return res;
}

/* Interval64.Lin.mulXPImpl128 */
LEAN_EXPORT lean_obj_res iv64_mul_xp128(b_lean_obj_arg A, b_lean_obj_arg X) {
  size_t n = ivm_nat(lean_ctor_get(A, 0), "iv64_mul_xp128: matrix too large");
  if (n > (1u << 15)) lean_internal_panic("iv64_mul_xp128: matrix too large");
  size_t nn = n * n;
  double *Alh = ivm_buf(lean_ctor_get(A, 1), nn), *All = ivm_buf(lean_ctor_get(A, 2), nn);
  double *Auh = ivm_buf(lean_ctor_get(A, 3), nn), *Aul = ivm_buf(lean_ctor_get(A, 4), nn);
  double *Xhi = ivm_buf(lean_ctor_get(X, 2), nn), *Xlo = ivm_buf(lean_ctor_get(X, 3), nn);
  size_t outn = 4 * nn;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  if (iv64m_mul_xp128_mt(n, Alh, All, Auh, Aul, Xhi, Xlo, lean_float_array_cptr(res)) != 0)
    lean_internal_panic_out_of_memory();
  free(Alh); free(All); free(Auh); free(Aul); free(Xhi); free(Xlo);
  return res;
}

/* Interval64.Lin.approxInvDDF (n : Nat) (hi lo : FloatArray) : FloatArray (length 2n²) */
LEAN_EXPORT lean_obj_res iv64_approx_inv_dd(b_lean_obj_arg nobj, b_lean_obj_arg hi, b_lean_obj_arg lo) {
  size_t n = ivm_nat(nobj, "iv64_approx_inv_dd: matrix too large");
  if (n > (1u << 15)) lean_internal_panic("iv64_approx_inv_dd: matrix too large");
  size_t nn = n * n;
  double *ahi = ivm_buf(hi, nn), *alo = ivm_buf(lo, nn);
  size_t outn = 2 * nn;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  if (iv64m_approx_inv_dd(n, ahi, alo, lean_float_array_cptr(res)) != 0)
    lean_internal_panic_out_of_memory();
  free(ahi); free(alo);
  return res;
}

/* Interval64.Lin.mulDDImpl */
LEAN_EXPORT lean_obj_res iv64_mul_dd(b_lean_obj_arg nobj, b_lean_obj_arg mobj,
                                     b_lean_obj_arg Rhi, b_lean_obj_arg Rlo,
                                     b_lean_obj_arg bhi, b_lean_obj_arg blo) {
  size_t n = ivm_nat(nobj, "iv64_mul_dd: matrix too large");
  size_t m = ivm_nat(mobj, "iv64_mul_dd: too many columns");
  if (n > (1u << 15) || m > (1u << 20) || n * m > (1u << 28))
    lean_internal_panic("iv64_mul_dd: matrix too large");
  size_t nn = n * n, nm = n * m;
  double *rh = ivm_buf(Rhi, nn), *rl = ivm_buf(Rlo, nn);
  double *bh = ivm_buf(bhi, nm), *bl = ivm_buf(blo, nm);
  size_t outn = 2 * nm;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  if (iv64m_mul_dd(n, m, rh, rl, bh, bl, lean_float_array_cptr(res)) != 0)
    lean_internal_panic_out_of_memory();
  free(rh); free(rl); free(bh); free(bl);
  return res;
}

/* Interval64.Lin.refineDDImpl */
LEAN_EXPORT lean_obj_res iv64_refine_dd(b_lean_obj_arg nobj, b_lean_obj_arg mobj,
                                        b_lean_obj_arg Ahi, b_lean_obj_arg Alo,
                                        b_lean_obj_arg Rhi, b_lean_obj_arg Rlo,
                                        b_lean_obj_arg Bhi, b_lean_obj_arg Blo,
                                        b_lean_obj_arg Xthi, b_lean_obj_arg Xtlo) {
  size_t n = ivm_nat(nobj, "iv64_refine_dd: matrix too large");
  size_t m = ivm_nat(mobj, "iv64_refine_dd: too many columns");
  if (n > (1u << 15) || m > (1u << 20) || n * m > (1u << 28))
    lean_internal_panic("iv64_refine_dd: matrix too large");
  size_t nn = n * n, nm = n * m;
  double *ah = ivm_buf(Ahi, nn), *al = ivm_buf(Alo, nn);
  double *rh = ivm_buf(Rhi, nn), *rl = ivm_buf(Rlo, nn);
  double *bh = ivm_buf(Bhi, nm), *bl = ivm_buf(Blo, nm);
  double *xh = ivm_buf(Xthi, nm), *xl = ivm_buf(Xtlo, nm);
  size_t outn = 2 * nm;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  int rc = iv64m_refine_dd(n, m, ah, al, rh, rl, bh, bl, xh, xl, lean_float_array_cptr(res));
  free(ah); free(al); free(rh); free(rl); free(bh); free(bl); free(xh); free(xl);
  if (rc != 0) lean_internal_panic_out_of_memory();
  return res;
}

/* Interval64.Lin.midDDImpl (len : Nat) (lh ll uh ul : FloatArray) : FloatArray (2 len, hi/lo packed) */
LEAN_EXPORT lean_obj_res iv64_mid_dd(b_lean_obj_arg lenobj,
                                     b_lean_obj_arg lh, b_lean_obj_arg ll,
                                     b_lean_obj_arg uh, b_lean_obj_arg ul) {
  size_t len = ivm_nat(lenobj, "iv64_mid_dd: too many entries");
  if (len > (1u << 28)) lean_internal_panic("iv64_mid_dd: too many entries");
  double *L1 = ivm_buf(lh, len), *L2 = ivm_buf(ll, len);
  double *U1 = ivm_buf(uh, len), *U2 = ivm_buf(ul, len);
  double *tmp = (double *)malloc(sizeof(double) * (len ? 2 * len : 2));
  if (!tmp) { free(L1); free(L2); free(U1); free(U2); lean_internal_panic_out_of_memory(); }
  if (iv64m_mid_dd(len, L1, L2, U1, U2, tmp, tmp + (len ? len : 1)) != 0)
    lean_internal_panic_out_of_memory();
  lean_object *pack = lean_alloc_sarray(sizeof(double), 2 * len, 2 * len);
  double *p = lean_float_array_cptr(pack);
  for (size_t k = 0; k < len; k++) { p[2 * k] = tmp[k]; p[2 * k + 1] = tmp[(len ? len : 1) + k]; }
  free(tmp); free(L1); free(L2); free(U1); free(U2);
  return pack;
}

/* Interval64.Lin.approxEigDDImpl (n : Nat) (hi lo : FloatArray) : FloatArray (2(n+n²)) */
LEAN_EXPORT lean_obj_res iv64_approx_eig_dd(b_lean_obj_arg nobj, b_lean_obj_arg hi, b_lean_obj_arg lo) {
  size_t n = ivm_nat(nobj, "iv64_approx_eig_dd: matrix too large");
  if (n > (1u << 12)) lean_internal_panic("iv64_approx_eig_dd: matrix too large");
  size_t nn = n * n;
  double *ahi = ivm_buf(hi, nn), *alo = ivm_buf(lo, nn);
  size_t outn = 2 * (n + nn);
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  if (iv64m_approx_eig_dd(n, ahi, alo, lean_float_array_cptr(res)) != 0)
    lean_internal_panic_out_of_memory();
  free(ahi); free(alo);
  return res;
}
