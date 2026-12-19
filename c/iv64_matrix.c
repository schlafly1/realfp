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

/* ===================================================================================== */
/* Sparse (CSR) kernels: Interval64.Lin.spmvSpec, lowerSpec, upperSpec, spLinSpec        */
/* (Interval64/Sparse.lean). Faithful to the Lean specifications for every input: missing */
/* array entries read as 0 (`getD` / `fget`), `Nat` subtraction truncates. Bit-identical. */
/* ===================================================================================== */
typedef struct {
  size_t rows, cols, nrp, nci, nlo, nhi;
  lean_object *rp, *ci;
  const double *lo, *hi;
} ivs_t;

static size_t ivs_nat(b_lean_obj_arg o, const char *who) {
  if (!lean_is_scalar(o)) lean_internal_panic(who);
  return lean_unbox(o);
}
static void ivs_load(b_lean_obj_arg S, ivs_t *s) {
  s->rows = ivs_nat(lean_ctor_get(S, 0), "sparse: rows too large");
  s->cols = ivs_nat(lean_ctor_get(S, 1), "sparse: cols too large");
  s->rp = lean_ctor_get(S, 2);
  s->ci = lean_ctor_get(S, 3);
  s->nrp = lean_array_size(s->rp);
  s->nci = lean_array_size(s->ci);
  lean_object *lo = lean_ctor_get(S, 4), *hi = lean_ctor_get(S, 5);
  s->nlo = lean_sarray_size(lo); s->nhi = lean_sarray_size(hi);
  s->lo = lean_float_array_cptr(lo); s->hi = lean_float_array_cptr(hi);
}
static inline size_t ivs_rp(const ivs_t *s, size_t i) {
  return i < s->nrp ? ivs_nat(lean_array_get_core(s->rp, i), "sparse: rowPtr entry too large") : 0;
}
static inline size_t ivs_ci(const ivs_t *s, size_t k) {
  return k < s->nci ? ivs_nat(lean_array_get_core(s->ci, k), "sparse: colIdx entry too large") : 0;
}
static inline iv64m_t ivs_val(const ivs_t *s, size_t k) {
  return (iv64m_t){ k < s->nlo ? s->lo[k] : 0.0, k < s->nhi ? s->hi[k] : 0.0 };
}
static inline size_t ivs_sub(size_t a, size_t b) { return a > b ? a - b : 0; }
static inline size_t ivs_len(const ivs_t *s, size_t i) {
  size_t a = ivs_rp(s, i), b = ivs_rp(s, i + 1);
  size_t len = ivs_sub(b, a);
  if (len > ((size_t)1 << 40)) lean_internal_panic("sparse: row too long");
  return len;
}
/* fget-style read of a FloatArray at r * w + c (0 if out of range, overflow-safe). */
static inline double ivs_fg(const double *a, size_t n, size_t r, size_t w, size_t c) {
  if (w == 0) return c < n ? a[c] : 0.0;
  if (r > (SIZE_MAX - c) / w) return 0.0;
  size_t idx = r * w + c;
  return idx < n ? a[idx] : 0.0;
}
typedef struct { size_t cols, nlo, nhi; const double *lo, *hi; } ivr_t;
static void ivr_load(b_lean_obj_arg B, ivr_t *b) {
  b->cols = ivs_nat(lean_ctor_get(B, 1), "sparse: rect too large");
  lean_object *lo = lean_ctor_get(B, 2), *hi = lean_ctor_get(B, 3);
  b->nlo = lean_sarray_size(lo); b->nhi = lean_sarray_size(hi);
  b->lo = lean_float_array_cptr(lo); b->hi = lean_float_array_cptr(hi);
}
/* IRect.get */
static inline iv64m_t ivr_get(const ivr_t *b, size_t r, size_t c) {
  return (iv64m_t){ ivs_fg(b->lo, b->nlo, r, b->cols, c), ivs_fg(b->hi, b->nhi, r, b->cols, c) };
}
/* Tight division (IEEE 1788 style) when the denominator b contains 0, as Lean's
   Interval64.divZeroWith (see c/interval64.c iv_div_zero). */
static inline iv64m_t ivm_div_zero_spec(iv64m_t a, iv64m_t b) {
  if (b.lo == 0.0 && b.hi == 0.0) return ivm_invalid();
  if (b.lo < 0.0 && 0.0 < b.hi) return ((iv64m_t){ -INFINITY, INFINITY });
  int bpos = (b.lo == 0.0);
  double lo, hi;
  if (a.lo == 0.0 && a.hi == 0.0) return (iv64m_t){ 0.0, 0.0 };
  if (0.0 <= a.lo) {
    if (bpos) { lo = div_dn(a.lo, b.hi); hi = INFINITY; }
    else      { lo = -INFINITY; hi = div_up(a.lo, b.lo); }
  } else if (a.hi <= 0.0) {
    if (bpos) { lo = -INFINITY; hi = div_up(a.hi, b.hi); }
    else      { lo = div_dn(a.hi, b.lo); hi = INFINITY; }
  } else return ((iv64m_t){ -INFINITY, INFINITY });
  if (isnan(lo) || isnan(hi)) return ((iv64m_t){ -INFINITY, INFINITY });
  return (iv64m_t){ lo, hi };
}
/* Interval64.div, faithfully (fmin/fmax corner order, NaN-corner slow path). */
static inline double ivs_fmin(double x, double y) { return x < y ? x : y; }
static inline double ivs_fmax(double x, double y) { return x > y ? x : y; }
static inline double ivs_fminN(double x, double y) { return isnan(x) ? y : isnan(y) ? x : ivs_fmin(x, y); }
static inline double ivs_fmaxN(double x, double y) { return isnan(x) ? y : isnan(y) ? x : ivs_fmax(x, y); }
static inline iv64m_t ivm_div_spec(iv64m_t a, iv64m_t b) {
  if (ivm_any_nan(a, b)) return ivm_invalid();
  if (b.lo <= 0.0 && 0.0 <= b.hi) return ivm_div_zero_spec(a, b);
  double d0 = div_dn(a.lo, b.lo), d1 = div_dn(a.lo, b.hi), d2 = div_dn(a.hi, b.lo), d3 = div_dn(a.hi, b.hi);
  double u0 = div_up(a.lo, b.lo), u1 = div_up(a.lo, b.hi), u2 = div_up(a.hi, b.lo), u3 = div_up(a.hi, b.hi);
  double lo = ivs_fmin(d0, ivs_fmin(d1, ivs_fmin(d2, d3)));
  double hi = ivs_fmax(u0, ivs_fmax(u1, ivs_fmax(u2, u3)));
  if (isnan(lo) || isnan(hi)) {
    lo = ivs_fminN(d0, ivs_fminN(d1, ivs_fminN(d2, d3)));
    hi = ivs_fmaxN(u0, ivs_fmaxN(u1, ivs_fmaxN(u2, u3)));
    if (isnan(lo) || isnan(hi)) return (iv64m_t){ -INFINITY, INFINITY };
  }
  return (iv64m_t){ lo, hi };
}

/* ---- spmv ---- */
typedef struct { const ivs_t *s; const ivr_t *x; size_t m; double *out; } ivs_mv_t;
static void ivs_mv_rows(void *p, size_t i0, size_t i1, unsigned tid) {
  ivs_mv_t *c = (ivs_mv_t *)p; (void)tid;
  const ivs_t *s = c->s;
  for (size_t i = i0; i < i1; i++) {
    size_t p0 = ivs_rp(s, i), len = ivs_len(s, i);
    for (size_t l = 0; l < c->m; l++) {
      iv64m_t acc = { 0.0, 0.0 };
      for (size_t t = 0; t < len; t++) {
        size_t k = p0 + t;
        acc = ivm_add(acc, ivm_mul(ivs_val(s, k), ivr_get(c->x, ivs_ci(s, k), l)));
      }
      size_t q = i * c->m + l;
      c->out[2 * q] = acc.lo;
      c->out[2 * q + 1] = acc.hi;
    }
  }
}
/* Interval64.Lin.spmvImpl (S : @& ISparse) (X : @& IRect) : FloatArray */
LEAN_EXPORT lean_obj_res iv64_spmv(b_lean_obj_arg S, b_lean_obj_arg X) {
  ivs_t s; ivs_load(S, &s);
  ivr_t x; ivr_load(X, &x);
  size_t m = x.cols;
  if (s.rows > (1u << 28) || m > (1u << 28) || (m && s.rows > ((size_t)1 << 28) / m))
    lean_internal_panic("iv64_spmv: too large");
  size_t outn = 2 * s.rows * m;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  ivs_mv_t c = { &s, &x, m, lean_float_array_cptr(res) };
  /* the Lean runtime objects are only read; worker threads do not allocate */
  double work = (double)(s.rows ? ivs_rp(&s, s.rows) : 0) * (double)(m ? m : 1);
  unsigned T = iv64t_threads_for(work, s.rows);
  if (T <= 1) ivs_mv_rows(&c, 0, s.rows, 0);
  else iv64t_run(s.rows, iv64t_grain(s.rows, T), T, ivs_mv_rows, &c);
  return res;
}

/* ---- triangular solves ---- */
/* Interval64.Lin.lowerImpl (S : @& ISparse) (B : @& IRect) : FloatArray */
LEAN_EXPORT lean_obj_res iv64_sp_lower(b_lean_obj_arg S, b_lean_obj_arg B) {
  ivs_t s; ivs_load(S, &s);
  ivr_t b; ivr_load(B, &b);
  size_t n = s.rows, m = b.cols;
  if (n > (1u << 28) || m > (1u << 28) || (m && n > ((size_t)1 << 28) / m))
    lean_internal_panic("iv64_sp_lower: too large");
  size_t nm = n * m;
  iv64m_t *X = (iv64m_t *)malloc(sizeof(iv64m_t) * (nm ? nm : 1));
  if (!X) lean_internal_panic_out_of_memory();
  for (size_t i = 0; i < n; i++) {
    size_t p = ivs_rp(&s, i), len = ivs_len(&s, i);
    size_t dpos = ivs_sub(ivs_rp(&s, i + 1), 1);
    iv64m_t d = ivs_val(&s, dpos);
    for (size_t l = 0; l < m; l++) {
      iv64m_t acc = { 0.0, 0.0 };
      size_t cnt = ivs_sub(len, 1);
      for (size_t t = 0; t < cnt; t++) {
        size_t j = ivs_ci(&s, p + t);
        /* X.getD (j * m + l) zeroI with X = rows 0 … i-1 (size i*m) */
        iv64m_t xj = (j < i) ? X[j * m + l] : (iv64m_t){ 0.0, 0.0 };
        acc = ivm_add(acc, ivm_mul(ivs_val(&s, p + t), xj));
      }
      X[i * m + l] = ivm_div_spec(ivm_sub(ivr_get(&b, i, l), acc), d);
    }
  }
  lean_object *res = lean_alloc_sarray(sizeof(double), 2 * nm, 2 * nm);
  double *o = lean_float_array_cptr(res);
  for (size_t q = 0; q < nm; q++) { o[2 * q] = X[q].lo; o[2 * q + 1] = X[q].hi; }
  free(X);
  return res;
}
/* Interval64.Lin.upperImpl (S : @& ISparse) (B : @& IRect) : FloatArray.
   The spec stores row r at block n-1-r; here X is indexed by row directly: block b of the
   spec array exists (has been computed) iff b < c, i.e. row r = n-1-b > n-1-c = i. */
LEAN_EXPORT lean_obj_res iv64_sp_upper(b_lean_obj_arg S, b_lean_obj_arg B) {
  ivs_t s; ivs_load(S, &s);
  ivr_t b; ivr_load(B, &b);
  size_t n = s.rows, m = b.cols;
  if (n > (1u << 28) || m > (1u << 28) || (m && n > ((size_t)1 << 28) / m))
    lean_internal_panic("iv64_sp_upper: too large");
  size_t nm = n * m;
  iv64m_t *X = (iv64m_t *)malloc(sizeof(iv64m_t) * (nm ? nm : 1));
  if (!X) lean_internal_panic_out_of_memory();
  for (size_t c = 0; c < n; c++) {
    size_t i = n - 1 - c;
    size_t p = ivs_rp(&s, i), len = ivs_len(&s, i);
    iv64m_t d = ivs_val(&s, p);
    for (size_t l = 0; l < m; l++) {
      iv64m_t acc = { 0.0, 0.0 };
      size_t cnt = ivs_sub(len, 1);
      for (size_t t = 0; t < cnt; t++) {
        size_t j = ivs_ci(&s, p + 1 + t);
        /* spec: X.getD ((n - 1 - j) * m + l), block bb = n-1-j (Nat-truncated), present iff
           bb < c. j ≥ n gives bb = 0, present iff c > 0, i.e. row n-1. */
        size_t bb = ivs_sub(n - 1, j);
        iv64m_t xj = (bb < c) ? X[(n - 1 - bb) * m + l] : (iv64m_t){ 0.0, 0.0 };
        acc = ivm_add(acc, ivm_mul(ivs_val(&s, p + 1 + t), xj));
      }
      X[i * m + l] = ivm_div_spec(ivm_sub(ivr_get(&b, i, l), acc), d);
    }
  }
  lean_object *res = lean_alloc_sarray(sizeof(double), 2 * nm, 2 * nm);
  double *o = lean_float_array_cptr(res);
  for (size_t q = 0; q < nm; q++) { o[2 * q] = X[q].lo; o[2 * q + 1] = X[q].hi; }
  free(X);
  return res;
}

/* ---- sparse linCheck ---- */
typedef struct {
  const ivs_t *s; const ivr_t *b; size_t n, m;
  const double *r, *xt, *d, *xraw; size_t nxraw; iv64m_t *C, *RES, *RHO, *Z; size_t *stamp; double *out;
} ivs_lin_t;
/* C rows: row i of C = δ_i - Σ_k R_ik * S_k· over the first occurrence of each column j < n
   in row k (findK), increasing k; then ρ_i = Σ_j |C_ij|. stamp: per-thread n entries. */
static void ivs_lin_c(void *p, size_t i0, size_t i1, unsigned tid) {
  ivs_lin_t *c = (ivs_lin_t *)p;
  const ivs_t *s = c->s;
  size_t n = c->n;
  size_t *stamp = c->stamp + (size_t)tid * (n ? n : 1);
  for (size_t i = i0; i < i1; i++) {
    iv64m_t *row = c->C + i * n;
    for (size_t j = 0; j < n; j++) row[j] = (iv64m_t){ 0.0, 0.0 };
    for (size_t k = 0; k < n; k++) {
      double x = c->r[i * n + k];
      size_t p0 = ivs_rp(s, k), len = ivs_len(s, k);
      for (size_t t = 0; t < len; t++) {
        size_t j = ivs_ci(s, p0 + t);
        if (j >= n) continue;
        if (stamp[j] == k + 1) continue;      /* not the first occurrence in row k */
        stamp[j] = k + 1;
        row[j] = ivm_add(row[j], ivm_pmul(x, ivs_val(s, p0 + t)));
      }
    }
    for (size_t j = 0; j < n; j++) stamp[j] = 0;
    for (size_t j = 0; j < n; j++) {
      iv64m_t e = (i == j) ? (iv64m_t){ 1.0, 1.0 } : (iv64m_t){ 0.0, 0.0 };
      row[j] = ivm_sub(e, row[j]);
    }
    iv64m_t sm = { 0.0, 0.0 };
    for (size_t j = 0; j < n; j++) sm = ivm_add(sm, ivm_abs(row[j]));
    c->RHO[i] = sm;
  }
}
static void ivs_lin_res(void *p, size_t k0, size_t k1, unsigned tid) {
  ivs_lin_t *c = (ivs_lin_t *)p; (void)tid;
  const ivs_t *s = c->s;
  size_t m = c->m;
  for (size_t k = k0; k < k1; k++) {
    size_t p0 = ivs_rp(s, k), len = ivs_len(s, k);
    for (size_t l = 0; l < m; l++) {
      iv64m_t acc = { 0.0, 0.0 };
      for (size_t t = 0; t < len; t++) {
        size_t j = ivs_ci(s, p0 + t);
        /* xtI m Xt j l = point (fget Xt (j * m + l)), read from the raw array (j may be ≥ n) */
        double xv = ivs_fg(c->xraw, c->nxraw, j, m, l);
        acc = ivm_add(acc, ivm_mulp(ivs_val(s, p0 + t), xv));
      }
      c->RES[k * m + l] = ivm_sub(ivr_get(c->b, k, l), acc);
    }
  }
}
static void ivs_lin_out(void *p, size_t i0, size_t i1, unsigned tid) {
  ivs_lin_t *c = (ivs_lin_t *)p;
  iv64m_lin_out_rows(c->n, c->m, i0, i1, c->r, c->xt, c->d, c->C, c->RES, c->RHO,
                     c->Z + (size_t)tid * (c->m ? c->m : 1), c->out);
}
/* Interval64.Lin.spLinImpl (S : @& ISparse) (B : @& IRect) (R Xt D : @& FloatArray) */
LEAN_EXPORT lean_obj_res iv64_sp_lin(b_lean_obj_arg S, b_lean_obj_arg B, b_lean_obj_arg R,
                                     b_lean_obj_arg Xt, b_lean_obj_arg D) {
  ivs_t s; ivs_load(S, &s);
  ivr_t b; ivr_load(B, &b);
  size_t n = s.rows, m = b.cols;
  if (n > (1u << 15) || m > (1u << 20) || n * m > (1u << 28))
    lean_internal_panic("iv64_sp_lin: too large");
  size_t nn = n * n, nm = n * m;
  double *r = ivm_buf(R, nn), *xt = ivm_buf(Xt, nm), *d = ivm_buf(D, m);
  size_t outn = 3 * nm + n;
  lean_object *res = lean_alloc_sarray(sizeof(double), outn, outn);
  double work = (double)n * (double)(ivs_rp(&s, n) + n) + 2.0 * (double)nn * (double)m;
  unsigned T = iv64t_threads_for(work, n);
  if (T < 1) T = 1;
  iv64m_t *C = (iv64m_t *)malloc(sizeof(iv64m_t) * (nn ? nn : 1));
  iv64m_t *RES = (iv64m_t *)malloc(sizeof(iv64m_t) * (nm ? nm : 1));
  iv64m_t *RHO = (iv64m_t *)malloc(sizeof(iv64m_t) * (n ? n : 1));
  iv64m_t *Z = (iv64m_t *)malloc(sizeof(iv64m_t) * (m ? m : 1) * T);
  size_t *stamp = (size_t *)calloc((n ? n : 1) * T, sizeof(size_t));
  if (!C || !RES || !RHO || !Z || !stamp) lean_internal_panic_out_of_memory();
  ivs_lin_t c = { &s, &b, n, m, r, xt, d, lean_float_array_cptr(Xt), lean_sarray_size(Xt), C, RES, RHO, Z, stamp, lean_float_array_cptr(res) };
  if (T <= 1) {
    ivs_lin_c(&c, 0, n, 0); ivs_lin_res(&c, 0, n, 0); ivs_lin_out(&c, 0, n, 0);
  } else {
    size_t g = iv64t_grain(n, T);
    iv64t_run(n, g, T, ivs_lin_c, &c);
    iv64t_run(n, g, T, ivs_lin_res, &c);
    iv64t_run(n, g, T, ivs_lin_out, &c);
  }
  for (size_t i = 0; i < n; i++) c.out[3 * nm + i] = RHO[i].hi;
  free(C); free(RES); free(RHO); free(Z); free(stamp); free(r); free(xt); free(d);
  return res;
}
