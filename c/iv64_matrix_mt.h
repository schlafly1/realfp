/* Multithreaded drivers for the trusted matrix kernels of c/iv64_matrix.h (host only).

   Each driver runs the same row-range helpers as the single-thread kernel (iv64m_lin,
   iv64m_lin128, iv64m_mul_xp, iv64m_mul_xp128, iv64m_pd_margins, detRhoSpec) on disjoint
   row ranges, one phase after another. An output entry is computed by exactly the same
   sequence of directed-rounding operations as in the single-thread kernel (no reduction is
   split or reordered), so the result is bit-identical for any thread count. Thread count and
   size threshold: c/iv64_threads.h. */
#ifndef IV64_MATRIX_MT_H
#define IV64_MATRIX_MT_H

#include "iv64_matrix.h"
#include "iv64_threads.h"

/* ---- iv64m_lin ---- */
typedef struct {
  size_t n, m; const double *alo, *ahi, *blo, *bhi, *r, *xt, *d;
  iv64m_t *C, *RES, *RHO, *Z; double *out;
} ivmt_lin_t;
static void ivmt_lin_c(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_lin_t *c = (ivmt_lin_t *)p; (void)tid;
  iv64m_lin_c_rows(c->n, lo, hi, c->alo, c->ahi, c->r, c->C, c->RHO);
}
static void ivmt_lin_res(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_lin_t *c = (ivmt_lin_t *)p; (void)tid;
  iv64m_lin_res_rows(c->n, c->m, lo, hi, c->alo, c->ahi, c->blo, c->bhi, c->xt, c->RES);
}
static void ivmt_lin_out(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_lin_t *c = (ivmt_lin_t *)p;
  iv64m_lin_out_rows(c->n, c->m, lo, hi, c->r, c->xt, c->d, c->C, c->RES, c->RHO,
                     c->Z + (size_t)tid * (c->m ? c->m : 1), c->out);
}
static inline int iv64m_lin_mt(size_t n, size_t m, const double *alo, const double *ahi,
                               const double *blo, const double *bhi, const double *r,
                               const double *xt, const double *d, double *out) {
  double work = (double)n * (double)n * (double)(n + 2 * m);
  unsigned T = iv64t_threads_for(work, n);
  if (T <= 1) return iv64m_lin(n, m, alo, ahi, blo, bhi, r, xt, d, out);
  size_t nn = n * n, nm = n * m, ms = m ? m : 1;
  iv64m_t *C = (iv64m_t *)malloc(sizeof(iv64m_t) * (nn ? nn : 1));
  iv64m_t *RES = (iv64m_t *)malloc(sizeof(iv64m_t) * (nm ? nm : 1));
  iv64m_t *RHO = (iv64m_t *)malloc(sizeof(iv64m_t) * (n ? n : 1));
  iv64m_t *Z = (iv64m_t *)malloc(sizeof(iv64m_t) * ms * T);
  if (!C || !RES || !RHO || !Z) { free(C); free(RES); free(RHO); free(Z); return -1; }
  ivmt_lin_t c = { n, m, alo, ahi, blo, bhi, r, xt, d, C, RES, RHO, Z, out };
  size_t g = iv64t_grain(n, T);
  iv64t_run(n, g, T, ivmt_lin_c, &c);
  iv64t_run(n, g, T, ivmt_lin_res, &c);
  iv64t_run(n, g, T, ivmt_lin_out, &c);
  for (size_t i = 0; i < n; i++) out[3 * nm + i] = RHO[i].hi;
  free(C); free(RES); free(RHO); free(Z);
  return 0;
}

/* ---- iv64m_lin128 ---- */
typedef struct {
  size_t n, m;
  const double *Alh, *All, *Auh, *Aul, *Blh, *Bll, *Buh, *Bul, *Rhi, *Rlo, *Xthi, *Xtlo, *d;
  i128_t *C, *RES, *RHO, *Z; double *out;
} ivmt_lin128_t;
static void ivmt_lin128_c(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_lin128_t *c = (ivmt_lin128_t *)p; (void)tid;
  iv64m_lin128_c_rows(c->n, lo, hi, c->Alh, c->All, c->Auh, c->Aul, c->Rhi, c->Rlo, c->C, c->RHO);
}
static void ivmt_lin128_res(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_lin128_t *c = (ivmt_lin128_t *)p; (void)tid;
  iv64m_lin128_res_rows(c->n, c->m, lo, hi, c->Alh, c->All, c->Auh, c->Aul,
                        c->Blh, c->Bll, c->Buh, c->Bul, c->Xthi, c->Xtlo, c->RES);
}
static void ivmt_lin128_out(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_lin128_t *c = (ivmt_lin128_t *)p;
  iv64m_lin128_out_rows(c->n, c->m, lo, hi, c->Rhi, c->Rlo, c->Xthi, c->Xtlo, c->d,
                        c->C, c->RES, c->RHO, c->Z + (size_t)tid * (c->m ? c->m : 1), c->out);
}
static inline int iv64m_lin128_mt(size_t n, size_t m,
                                  const double *Alh, const double *All,
                                  const double *Auh, const double *Aul,
                                  const double *Blh, const double *Bll,
                                  const double *Buh, const double *Bul,
                                  const double *Rhi, const double *Rlo,
                                  const double *Xthi, const double *Xtlo,
                                  const double *d, double *out) {
  /* an Interval128 multiply-add costs roughly 8 binary64 interval multiply-adds */
  double work = 8.0 * (double)n * (double)n * (double)(n + 2 * m);
  unsigned T = iv64t_threads_for(work, n);
  if (T <= 1)
    return iv64m_lin128(n, m, Alh, All, Auh, Aul, Blh, Bll, Buh, Bul, Rhi, Rlo, Xthi, Xtlo, d, out);
  size_t nn = n * n, nm = n * m, ms = m ? m : 1;
  i128_t *C = (i128_t *)malloc(sizeof(i128_t) * (nn ? nn : 1));
  i128_t *RES = (i128_t *)malloc(sizeof(i128_t) * (nm ? nm : 1));
  i128_t *RHO = (i128_t *)malloc(sizeof(i128_t) * (n ? n : 1));
  i128_t *Z = (i128_t *)malloc(sizeof(i128_t) * ms * T);
  if (!C || !RES || !RHO || !Z) { free(C); free(RES); free(RHO); free(Z); return -1; }
  ivmt_lin128_t c = { n, m, Alh, All, Auh, Aul, Blh, Bll, Buh, Bul, Rhi, Rlo, Xthi, Xtlo, d,
                      C, RES, RHO, Z, out };
  size_t g = iv64t_grain(n, T);
  iv64t_run(n, g, T, ivmt_lin128_c, &c);
  iv64t_run(n, g, T, ivmt_lin128_res, &c);
  iv64t_run(n, g, T, ivmt_lin128_out, &c);
  for (size_t i = 0; i < n; i++) out[3 * nm + i] = iv_hull(RHO[i]).hi;
  free(C); free(RES); free(RHO); free(Z);
  return 0;
}

/* ---- iv64m_mul_ii ---- */
typedef struct { size_t n; const double *plo, *phi, *qtlo, *qthi; double *out; } ivmt_mii_t;
static void ivmt_mii(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_mii_t *c = (ivmt_mii_t *)p; (void)tid;
  iv64m_mul_ii_rows(c->n, lo, hi, c->plo, c->phi, c->qtlo, c->qthi, c->out);
}
static inline int iv64m_mul_ii_mt(size_t n, const double *plo, const double *phi,
                                  const double *qtlo, const double *qthi, double *out) {
  unsigned T = iv64t_threads_for(2.0 * (double)n * (double)n * (double)n, n);
  if (T <= 1) return iv64m_mul_ii(n, plo, phi, qtlo, qthi, out);
  ivmt_mii_t c = { n, plo, phi, qtlo, qthi, out };
  iv64t_run(n, iv64t_grain(n, T), T, ivmt_mii, &c);
  return 0;
}

/* ---- iv64m_mul_xp / iv64m_mul_xp128 ---- */
typedef struct {
  size_t n; const double *alo, *ahi, *x, *All, *Aul, *Xlo; double *out;
} ivmt_mxp_t;
static void ivmt_mxp(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_mxp_t *c = (ivmt_mxp_t *)p; (void)tid;
  iv64m_mul_xp_rows(c->n, lo, hi, c->alo, c->ahi, c->x, c->out);
}
static void ivmt_mxp128(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_mxp_t *c = (ivmt_mxp_t *)p; (void)tid;
  iv64m_mul_xp128_rows(c->n, lo, hi, c->alo, c->All, c->ahi, c->Aul, c->x, c->Xlo, c->out);
}
static inline int iv64m_mul_xp_mt(size_t n, const double *alo, const double *ahi,
                                  const double *x, double *out) {
  unsigned T = iv64t_threads_for((double)n * (double)n * (double)n, n);
  if (T <= 1) return iv64m_mul_xp(n, alo, ahi, x, out);
  ivmt_mxp_t c = { n, alo, ahi, x, NULL, NULL, NULL, out };
  iv64t_run(n, iv64t_grain(n, T), T, ivmt_mxp, &c);
  return 0;
}
static inline int iv64m_mul_xp128_mt(size_t n,
                                     const double *Alh, const double *All,
                                     const double *Auh, const double *Aul,
                                     const double *Xhi, const double *Xlo, double *out) {
  unsigned T = iv64t_threads_for(8.0 * (double)n * (double)n * (double)n, n);
  if (T <= 1) return iv64m_mul_xp128(n, Alh, All, Auh, Aul, Xhi, Xlo, out);
  ivmt_mxp_t c = { n, Alh, Auh, Xhi, All, Aul, Xlo, out };
  iv64t_run(n, iv64t_grain(n, T), T, ivmt_mxp128, &c);
  return 0;
}

/* ---- iv64m_pd_margins ---- */
typedef struct { size_t n; const double *alo, *ahi, *x; iv64m_t *T, *B; double *out; } ivmt_pd_t;
static void ivmt_pd_tr(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_pd_t *c = (ivmt_pd_t *)p; (void)tid;
  iv64m_pd_t_rows(c->n, lo, hi, c->alo, c->ahi, c->x, c->T);
}
static void ivmt_pd_b(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_pd_t *c = (ivmt_pd_t *)p; (void)tid;
  iv64m_pd_b_rows(c->n, lo, hi, c->x, c->T, c->B);
}
static void ivmt_pd_o(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_pd_t *c = (ivmt_pd_t *)p; (void)tid;
  iv64m_pd_out_rows(c->n, lo, hi, c->B, c->out);
}
static inline int iv64m_pd_margins_mt(size_t n, const double *alo, const double *ahi,
                                      const double *x, double *out) {
  unsigned T = iv64t_threads_for(0.5 * (double)n * (double)n * (double)n, n);
  if (T <= 1) return iv64m_pd_margins(n, alo, ahi, x, out);
  iv64m_t *Tm = (iv64m_t *)malloc(sizeof(iv64m_t) * (n * n ? n * n : 1));
  iv64m_t *B = (iv64m_t *)malloc(sizeof(iv64m_t) * (n * n ? n * n : 1));
  if (!Tm || !B) { free(Tm); free(B); return -1; }
  ivmt_pd_t c = { n, alo, ahi, x, Tm, B, out };
  /* rows have unequal cost (triangular loops): small blocks, handed out dynamically */
  size_t g = n / (16 * (size_t)T); if (!g) g = 1;
  iv64t_run(n, g, T, ivmt_pd_tr, &c);
  iv64t_run(n, g, T, ivmt_pd_b, &c);
  iv64t_run(n, g, T, ivmt_pd_o, &c);
  free(Tm); free(B);
  return 0;
}

/* ---- detRhoSpec (PA: the permuted rows of A, built by the caller) ---- */
typedef struct { size_t n; const double *xl, *xu; const iv64m_t *PA; iv64m_t *T1, *rows; double *out; } ivmt_det_t;
static void ivmt_det_tr(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_det_t *c = (ivmt_det_t *)p; (void)tid;
  iv64m_det_t1_rows(c->n, lo, hi, c->xl, c->PA, c->T1);
}
static void ivmt_det_o(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_det_t *c = (ivmt_det_t *)p;
  iv64m_det_out_rows(c->n, lo, hi, c->xu, c->T1, c->rows + (size_t)tid * (c->n ? c->n : 1), c->out);
}
/* out: n entries. Returns 0 / -1. */
static inline int iv64m_det_rho_mt(size_t n, const iv64m_t *PA, const double *xl,
                                   const double *xu, double *out) {
  unsigned T = iv64t_threads_for((double)n * (double)n * (double)n, n);
  size_t ns = n ? n : 1;
  iv64m_t *T1 = (iv64m_t *)malloc(sizeof(iv64m_t) * ns * ns);
  iv64m_t *rows = (iv64m_t *)malloc(sizeof(iv64m_t) * ns * T);
  if (!T1 || !rows) { free(T1); free(rows); return -1; }
  ivmt_det_t c = { n, xl, xu, PA, T1, rows, out };
  size_t g = n / (16 * (size_t)T); if (!g) g = 1;
  iv64t_run(n, g, T, ivmt_det_tr, &c);
  iv64t_run(n, g, T, ivmt_det_o, &c);
  free(T1); free(rows);
  return 0;
}

/* ---- counting rows (Q thresholds × n rows; each pair independent) ---- */
typedef struct {
  size_t n; const double *mlo, *mhi, *glo, *ghi, *qlo, *qhi, *D; double *out;
} ivmt_cnt_t;
static void ivmt_cnt(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_cnt_t *c = (ivmt_cnt_t *)p; (void)tid;
  iv64m_count_rows(c->n, lo, hi, c->mlo, c->mhi, c->glo, c->ghi, c->qlo, c->qhi, c->D, c->out);
}
/* out: 3 Q n entries. */
static inline int iv64m_count_rows_mt(size_t n, size_t Q, const double *mlo, const double *mhi,
                                      const double *glo, const double *ghi, const double *qlo,
                                      const double *qhi, const double *D, double *out) {
  size_t items = Q * n;
  unsigned T = iv64t_threads_for((double)items * (double)n, items);
  ivmt_cnt_t c = { n, mlo, mhi, glo, ghi, qlo, qhi, D, out };
  if (T <= 1) { iv64m_count_rows(n, 0, items, mlo, mhi, glo, ghi, qlo, qhi, D, out); return 0; }
  iv64t_run(items, iv64t_grain(items, T), T, ivmt_cnt, &c);
  return 0;
}

/* ---- Gram matrix Aᵀ A ---- */
typedef struct { size_t m, n; const double *atlo, *athi; double *out; } ivmt_gram_t;
static void ivmt_gram(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_gram_t *c = (ivmt_gram_t *)p; (void)tid;
  iv64m_gram_rows(c->m, c->n, lo, hi, c->atlo, c->athi, c->out);
}
static inline int iv64m_gram_mt(size_t m, size_t n, const double *atlo, const double *athi,
                                double *out) {
  unsigned T = iv64t_threads_for((double)m * (double)n * (double)n, n);
  if (T <= 1) { iv64m_gram_rows(m, n, 0, n, atlo, athi, out); return 0; }
  ivmt_gram_t c = { m, n, atlo, athi, out };
  iv64t_run(n, iv64t_grain(n, T), T, ivmt_gram, &c);
  return 0;
}

/* ---- untrusted tightScale data (n targets × n rows) ---- */
typedef struct { size_t n; const double *mlo, *mhi, *glo, *ghi, *qlo, *qhi; double *out; } ivmt_tight_t;
static void ivmt_tight(void *p, size_t lo, size_t hi, unsigned tid) {
  ivmt_tight_t *c = (ivmt_tight_t *)p; (void)tid;
  iv64m_tight_rows(c->n, lo, hi, c->mlo, c->mhi, c->glo, c->ghi, c->qlo, c->qhi, c->out);
}
static inline int iv64m_tight_mt(size_t n, const double *mlo, const double *mhi, const double *glo,
                                 const double *ghi, const double *qlo, const double *qhi, double *out) {
  size_t items = n * n;
  unsigned T = iv64t_threads_for((double)items * (double)n, items);
  ivmt_tight_t c = { n, mlo, mhi, glo, ghi, qlo, qhi, out };
  if (T <= 1) { iv64m_tight_rows(n, 0, items, mlo, mhi, glo, ghi, qlo, qhi, out); return 0; }
  iv64t_run(items, iv64t_grain(items, T), T, ivmt_tight, &c);
  return 0;
}

#endif
