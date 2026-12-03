/* Standalone differential test and benchmark of the multithreaded matrix kernels
   (c/iv64_matrix_mt.h) against the single-thread kernels (c/iv64_matrix.h).
   usage: mt_test test            bit-identity: 1 thread vs 2,3,5,8,13 threads (and the default)
          mt_test hashes          hashes of the single-thread outputs (see build.sh: compares the
                                  row-range refactor with the kernels of an older c/ directory)
          mt_test bench N...      seconds, 1 thread vs the default thread count
   Build: tests/mtlin/build.sh. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include "iv64_matrix.h"
#ifndef REF_ONLY
#include "iv64_matrix_mt.h"
#endif

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static uint64_t rs = 88172645463325252ULL;
static double rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (double)(rs >> 11) / 9007199254740992.0 * 2 - 1; }
static int same(double a, double b) { uint64_t x, y; memcpy(&x, &a, 8); memcpy(&y, &b, 8); return x == y || (isnan(a) && isnan(b) && x == y); }
static size_t cmp(const double *a, const double *b, size_t k) {
  size_t bad = 0;
  for (size_t i = 0; i < k; i++) if (!same(a[i], b[i])) { if (bad < 3) fprintf(stderr, "  mismatch at %zu: %.17g vs %.17g\n", i, a[i], b[i]); bad++; }
  return bad;
}
static uint64_t hash(const double *a, size_t k) {
  uint64_t h = 1469598103934665603ULL;
  for (size_t i = 0; i < k; i++) { uint64_t x; memcpy(&x, &a[i], 8); h ^= x; h *= 1099511628211ULL; }
  return h;
}
static double *arr(size_t k) { double *p = malloc(sizeof(double) * (k ? k : 1)); if (!p) exit(2); return p; }
static void fill_A(size_t n, int kind, double rad, double *lo, double *hi) {
  for (size_t i = 0; i < n; i++) for (size_t j = 0; j < n; j++) {
    double v = kind == 1 ? 1.0 / (double)(i + j + 1) : rnd() + (i == j ? 4.0 : 0.0);
    double r = rad * fabs(rnd());
    lo[i * n + j] = v - r; hi[i * n + j] = v + r;
    if (kind == 2) {
      double u = rnd();
      if (u > 0.97) lo[i * n + j] = -INFINITY;
      else if (u > 0.94) hi[i * n + j] = INFINITY;
      else if (u > 0.92) lo[i * n + j] = hi[i * n + j] = 0.0;
      else if (u > 0.91) lo[i * n + j] = NAN;
      else if (u > 0.89) { lo[i * n + j] = -4.9e-324; hi[i * n + j] = 4.9e-324; }
      else if (u > 0.87) lo[i * n + j] = hi[i * n + j] = -0.0;
    }
  }
}
static void fill(size_t k, double *x, double s) { for (size_t i = 0; i < k; i++) x[i] = s * rnd(); }
static void special(size_t k, double *x) {  /* sprinkle inf / nan / 0 into a point array */
  for (size_t i = 0; i < k; i++) { double u = rnd(); if (u > 0.98) x[i] = INFINITY; else if (u > 0.97) x[i] = NAN; else if (u > 0.95) x[i] = 0.0; }
}

/* detRhoSpec, the single-thread loop as it was in c/iv64_matrix.c before the row split */
static void det_ref(size_t n, const iv64m_t *PA, const double *xl, const double *xu, double *out) {
  iv64m_t *T1 = malloc(sizeof(iv64m_t) * (n * n ? n * n : 1)), *row = malloc(sizeof(iv64m_t) * (n ? n : 1));
  for (size_t i = 0; i < n; i++) {
    iv64m_t *rw = T1 + i * n;
    for (size_t j = 0; j < n; j++) rw[j] = (iv64m_t){ 0.0, 0.0 };
    for (size_t k = 0; k <= i; k++) {
      double x = (k == i) ? 1.0 : xl[i * n + k];
      const iv64m_t *pr = PA + k * n;
      for (size_t j = 0; j < n; j++) rw[j] = ivm_add(rw[j], ivm_pmul(x, pr[j]));
    }
  }
  for (size_t i = 0; i < n; i++) {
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
  free(T1); free(row);
}

typedef struct {
  size_t n, m; int kind;
  double *alo, *ahi, *blo, *bhi, *r, *xt, *d, *rlo, *xtlo, *Alh, *All, *Auh, *Aul, *Blh, *Bll, *Buh, *Bul, *xu;
  iv64m_t *PA;
} prob_t;
static prob_t mk(size_t n, size_t m, int kind) {
  prob_t p = { n, m, kind };
  size_t nn = n * n, nm = n * m;
  p.alo = arr(nn); p.ahi = arr(nn); p.blo = arr(nm); p.bhi = arr(nm); p.r = arr(nn); p.xt = arr(nm); p.d = arr(m);
  p.rlo = arr(nn); p.xtlo = arr(nm); p.Alh = arr(nn); p.All = arr(nn); p.Auh = arr(nn); p.Aul = arr(nn);
  p.Blh = arr(nm); p.Bll = arr(nm); p.Buh = arr(nm); p.Bul = arr(nm); p.xu = arr(nn);
  fill_A(n, kind, kind == 1 ? 1e-15 : 1e-9, p.alo, p.ahi);
  for (size_t q = 0; q < nm; q++) { double v = rnd(); p.blo[q] = v - 1e-12; p.bhi[q] = v + 1e-12; }
  fill(nn, p.r, 0.3); fill(nm, p.xt, 1.0); fill(nn, p.rlo, 1e-17); fill(nm, p.xtlo, 1e-17);
  for (size_t l = 0; l < m; l++) p.d[l] = 1e-6 * fabs(rnd());
  fill(nn, p.xu, 0.5);
  if (kind == 2) { special(nn, p.r); special(nm, p.xt); special(nn, p.xu); }
  for (size_t q = 0; q < nn; q++) { p.Alh[q] = p.alo[q]; p.All[q] = isfinite(p.alo[q]) ? -1e-18 * fabs(rnd()) : 0.0; p.Auh[q] = p.ahi[q]; p.Aul[q] = isfinite(p.ahi[q]) ? 1e-18 * fabs(rnd()) : 0.0; }
  for (size_t q = 0; q < nm; q++) { p.Blh[q] = p.blo[q]; p.Bll[q] = 0.0; p.Buh[q] = p.bhi[q]; p.Bul[q] = 0.0; }
  p.PA = malloc(sizeof(iv64m_t) * (nn ? nn : 1));
  for (size_t q = 0; q < nn; q++) p.PA[q] = (iv64m_t){ p.alo[q], p.ahi[q] };
  return p;
}
static void drop(prob_t *p) {
  double *a[] = { p->alo, p->ahi, p->blo, p->bhi, p->r, p->xt, p->d, p->rlo, p->xtlo, p->Alh, p->All, p->Auh, p->Aul, p->Blh, p->Bll, p->Buh, p->Bul, p->xu };
  for (size_t i = 0; i < sizeof a / sizeof a[0]; i++) free(a[i]);
  free(p->PA);
}

enum { K_LIN, K_LIN128, K_MXP, K_MXP128, K_PD, K_DET, NK };
static const char *kname[NK] = { "lin", "lin128", "mul_xp", "mul_xp128", "pd_margins", "det_rho" };
static size_t outlen(int k, size_t n, size_t m) {
  switch (k) { case K_LIN: case K_LIN128: return 3 * n * m + n; case K_MXP: return 2 * n * n;
    case K_MXP128: return 4 * n * n; case K_PD: return 2 * n; default: return n; }
}
/* single-thread kernel (header) */
static void run1(int k, prob_t *p, double *o) {
  size_t n = p->n, m = p->m;
  switch (k) {
    case K_LIN: iv64m_lin(n, m, p->alo, p->ahi, p->blo, p->bhi, p->r, p->xt, p->d, o); break;
    case K_LIN128: iv64m_lin128(n, m, p->Alh, p->All, p->Auh, p->Aul, p->Blh, p->Bll, p->Buh, p->Bul, p->r, p->rlo, p->xt, p->xtlo, p->d, o); break;
    case K_MXP: iv64m_mul_xp(n, p->alo, p->ahi, p->r, o); break;
    case K_MXP128: iv64m_mul_xp128(n, p->Alh, p->All, p->Auh, p->Aul, p->r, p->rlo, o); break;
    case K_PD: iv64m_pd_margins(n, p->alo, p->ahi, p->r, o); break;
    default: det_ref(n, p->PA, p->r, p->xu, o); break;
  }
}
#ifndef REF_ONLY
static void runmt(int k, prob_t *p, double *o) {
  size_t n = p->n, m = p->m;
  switch (k) {
    case K_LIN: iv64m_lin_mt(n, m, p->alo, p->ahi, p->blo, p->bhi, p->r, p->xt, p->d, o); break;
    case K_LIN128: iv64m_lin128_mt(n, m, p->Alh, p->All, p->Auh, p->Aul, p->Blh, p->Bll, p->Buh, p->Bul, p->r, p->rlo, p->xt, p->xtlo, p->d, o); break;
    case K_MXP: iv64m_mul_xp_mt(n, p->alo, p->ahi, p->r, o); break;
    case K_MXP128: iv64m_mul_xp128_mt(n, p->Alh, p->All, p->Auh, p->Aul, p->r, p->rlo, o); break;
    case K_PD: iv64m_pd_margins_mt(n, p->alo, p->ahi, p->r, o); break;
    default: iv64m_det_rho_mt(n, p->PA, p->r, p->xu, o); break;
  }
}
#endif

static const size_t NS[] = { 0, 1, 2, 3, 5, 7, 16, 17, 31, 64, 100, 129, 200, 257 };

int main(int argc, char **argv) {
  const char *mode = argc > 1 ? argv[1] : "test";
  if (!strcmp(mode, "hashes")) {
    for (size_t a = 0; a < sizeof NS / sizeof NS[0]; a++) for (int kind = 0; kind < 3; kind++) {
      size_t n = NS[a], ms[3] = { 1, 3, n ? n : 1 };
      for (int mi = 0; mi < 3; mi++) {
        prob_t p = mk(n, ms[mi], kind);
        for (int k = 0; k < NK; k++) {
          size_t L = outlen(k, n, ms[mi]); double *o = arr(L); run1(k, &p, o);
          printf("%s n=%zu m=%zu kind=%d %016llx\n", kname[k], n, ms[mi], kind, (unsigned long long)hash(o, L)); free(o);
        }
        drop(&p);
      }
    }
    return 0;
  }
#ifndef REF_ONLY
  if (!strcmp(mode, "test")) {
    static const int TH[] = { 2, 3, 5, 8, 13, 0 };
    size_t cases = 0, bad = 0, entries = 0;
    for (size_t a = 0; a < sizeof NS / sizeof NS[0]; a++) for (int kind = 0; kind < 3; kind++) {
      size_t n = NS[a], ms[3] = { 1, 3, n ? n : 1 };
      for (int mi = 0; mi < 3; mi++) {
        prob_t p = mk(n, ms[mi], kind);
        for (int k = 0; k < NK; k++) {
          size_t L = outlen(k, n, ms[mi]);
          double *o1 = arr(L), *o2 = arr(L);
          run1(k, &p, o1);
          for (size_t t = 0; t < sizeof TH / sizeof TH[0]; t++) {
            iv64t_force = TH[t];   /* 0: the default thread count and size threshold */
            for (size_t q = 0; q < L; q++) o2[q] = -12345.0;
            runmt(k, &p, o2);
            size_t b = cmp(o1, o2, L);
            if (b) fprintf(stderr, "MISMATCH %s n=%zu m=%zu kind=%d threads=%d: %zu entries\n", kname[k], n, ms[mi], kind, TH[t], b);
            bad += b; entries += L; cases++;
          }
          iv64t_force = 0;
          free(o1); free(o2);
        }
        drop(&p);
      }
    }
    printf("mt_test: %zu cases, %zu output entries compared, %zu mismatches (default threads %u)\n",
           cases, entries, bad, iv64t_threads_for(1e30, 1u << 20));
    return bad != 0;
  }
  if (!strcmp(mode, "bench")) {
    printf("threads (default): %u\n", iv64t_threads_for(1e30, 1u << 20));
    printf("%-11s %6s %10s %10s %8s\n", "kernel", "n", "1 thread", "threads", "speedup");
    for (int i = 2; i < argc; i++) {
      size_t n = (size_t)atol(argv[i]);
      prob_t p = mk(n, n, 0);
      for (int k = 0; k < NK; k++) {
        if ((k == K_LIN128 || k == K_MXP128) && n > 1000 && !getenv("MT_BENCH_BIG128")) continue;
        size_t L = outlen(k, n, n); double *o1 = arr(L), *o2 = arr(L);
        double t0 = now(); run1(k, &p, o1); double t1 = now();
        runmt(k, &p, o2); double t2 = now();
        size_t b = cmp(o1, o2, L);
        printf("%-11s %6zu %10.3f %10.3f %7.2fx%s\n", kname[k], n, t1 - t0, t2 - t1, (t1 - t0) / (t2 - t1), b ? "  MISMATCH" : "");
        fflush(stdout);
        free(o1); free(o2);
      }
      drop(&p);
    }
    return 0;
  }
#endif
  fprintf(stderr, "usage: mt_test [test | hashes | bench N...]\n");
  return 2;
}
