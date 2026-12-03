/* Standalone differential test and benchmark of the GPU counting-rows and Gram kernels
   (c/iv64_gpu.c: iv64gpu_count_rows, iv64gpu_gram) against the single-thread CPU kernels
   (c/iv64_matrix.h: iv64m_count_rows, iv64m_gram_rows) and the multithreaded drivers
   (c/iv64_matrix_mt.h). Bit-for-bit comparison (NaN = NaN).
   usage: gpucount_test test | bench count n Q... | bench gram m n ...   (see build.sh) */
#define IV64GPU_NO_LEAN 1
#include "../../c/iv64_gpu.c"
#include <time.h>

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static uint64_t rs = 0x9E3779B97F4A7C15ULL;
static double rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (double)(rs >> 11) / 9007199254740992.0 * 2 - 1; }
static int same(double a, double b) {
  if (isnan(a) && isnan(b)) return 1;
  uint64_t x, y; memcpy(&x, &a, 8); memcpy(&y, &b, 8); return x == y;
}
static size_t cmp(const char *what, const double *a, const double *b, size_t k) {
  size_t bad = 0;
  for (size_t i = 0; i < k; i++) if (!same(a[i], b[i])) { if (bad < 3) fprintf(stderr, "  %s mismatch at %zu: %.17g vs %.17g\n", what, i, a[i], b[i]); bad++; }
  return bad;
}
static double *arr(size_t k) { double *p = malloc(sizeof(double) * (k ? k : 1)); if (!p) exit(2); return p; }
/* special values with probability ~pct */
static void special(double *lo, double *hi, double pct) {
  double u = (rnd() + 1) / 2;
  if (u > pct) return;
  int c = (int)(((rnd() + 1) / 2) * 8);
  switch (c) {
    case 0: *lo = -INFINITY; break;
    case 1: *hi = INFINITY; break;
    case 2: *lo = *hi = 0.0; break;
    case 3: *lo = NAN; break;
    case 4: *lo = -4.9e-324; *hi = 4.9e-324; break;
    case 5: *lo = *hi = -0.0; break;
    case 6: *lo = 1e308; *hi = 1.7e308; break;
    default: *hi = NAN; break;
  }
}
/* kind: 0 random narrow, 1 ill-conditioned (Hilbert-like, huge dynamic range), 2 special values */
static void fill_iv(size_t k, int kind, double *lo, double *hi, size_t cols) {
  for (size_t p = 0; p < k; p++) {
    size_t i = p / cols, j = p % cols;
    double v = kind == 1 ? 1.0 / (double)(i + j + 1) * (((i * 7 + j) % 5) == 0 ? 1e-12 : 1.0) : rnd();
    double r = (kind == 1 ? 1e-16 : 1e-9) * fabs(rnd());
    lo[p] = v - r; hi[p] = v + r;
    if (kind == 2) special(&lo[p], &hi[p], 0.12);
  }
}

static size_t test_count(size_t n, size_t Q, int kind) {
  size_t n2 = n * n, qn = Q * n;
  double *mlo = arr(n2), *mhi = arr(n2), *glo = arr(n2), *ghi = arr(n2);
  double *qlo = arr(Q), *qhi = arr(Q), *D = arr(qn);
  fill_iv(n2, kind, mlo, mhi, n); fill_iv(n2, kind, glo, ghi, n);
  for (size_t i = 0; i < n; i++) { mlo[i * n + i] += 3.0 * n; mhi[i * n + i] += 3.0 * n; }
  for (size_t t = 0; t < Q; t++) {
    double q = 4.0 * n * rnd(); qlo[t] = q - (t % 3 == 0 ? 0.0 : 1e-12); qhi[t] = q + (t % 4 == 0 ? 0.0 : 1e-12);
    if (kind == 2) special(&qlo[t], &qhi[t], 0.2);
  }
  for (size_t p = 0; p < qn; p++) {
    D[p] = (p / n) % 2 ? 1.0 : 0.5 + fabs(rnd());
    if (kind == 2) { double u = (rnd() + 1) / 2; if (u < 0.03) D[p] = 0.0; else if (u < 0.05) D[p] = -1.0; else if (u < 0.06) D[p] = NAN; else if (u < 0.07) D[p] = INFINITY; }
  }
  double *o1 = arr(3 * qn), *o2 = arr(3 * qn), *o3 = arr(3 * qn);
  iv64m_count_rows(n, 0, qn, mlo, mhi, glo, ghi, qlo, qhi, D, o1);
  iv64t_force = 7; iv64m_count_rows_mt(n, Q, mlo, mhi, glo, ghi, qlo, qhi, D, o2); iv64t_force = 0;
  iv64gpu_count_rows(n, Q, mlo, mhi, glo, ghi, qlo, qhi, D, o3);
  int used = iv64gpu_last_used();
  size_t bad = cmp("count mt", o1, o2, 3 * qn) + cmp("count gpu", o1, o3, 3 * qn);
  free(mlo); free(mhi); free(glo); free(ghi); free(qlo); free(qhi); free(D); free(o1); free(o2); free(o3);
  (void)used;
  return bad;
}

static size_t test_tight(size_t n, int kind) {
  size_t n2 = n * n;
  double *mlo = arr(n2), *mhi = arr(n2), *glo = arr(n2), *ghi = arr(n2), *qlo = arr(n), *qhi = arr(n);
  fill_iv(n2, kind, mlo, mhi, n); fill_iv(n2, kind, glo, ghi, n);
  for (size_t i = 0; i < n; i++) { mlo[i * n + i] += 2.0 * i; mhi[i * n + i] += 2.0 * i; }
  for (size_t k = 0; k < n; k++) { qlo[k] = 2.0 * k + 1e-3 * rnd(); qhi[k] = qlo[k] + (k % 2 ? 1e-15 : 0.0); if (kind == 2) special(&qlo[k], &qhi[k], 0.2); }
  double *o1 = arr(2 * n2), *o2 = arr(2 * n2), *o3 = arr(2 * n2);
  iv64m_tight_rows(n, 0, n2, mlo, mhi, glo, ghi, qlo, qhi, o1);
  iv64t_force = 7; iv64m_tight_mt(n, mlo, mhi, glo, ghi, qlo, qhi, o2); iv64t_force = 0;
  iv64gpu_tight(n, mlo, mhi, glo, ghi, qlo, qhi, o3);
  size_t bad = cmp("tight mt", o1, o2, 2 * n2) + cmp("tight gpu", o1, o3, 2 * n2);
  free(mlo); free(mhi); free(glo); free(ghi); free(qlo); free(qhi); free(o1); free(o2); free(o3);
  return bad;
}

static size_t test_gram(size_t m, size_t n, int kind) {
  size_t mn = m * n;
  double *alo = arr(mn), *ahi = arr(mn), *atlo = arr(mn), *athi = arr(mn);
  fill_iv(mn, kind, alo, ahi, n);
  for (size_t k = 0; k < m; k++) for (size_t i = 0; i < n; i++) { atlo[i * m + k] = alo[k * n + i]; athi[i * m + k] = ahi[k * n + i]; }
  double *o1 = arr(2 * n * n), *o2 = arr(2 * n * n), *o3 = arr(2 * n * n);
  iv64m_gram_rows(m, n, 0, n, atlo, athi, o1);
  iv64t_force = 7; iv64m_gram_mt(m, n, atlo, athi, o2); iv64t_force = 0;
  iv64gpu_gram(m, n, alo, ahi, o3);
  size_t bad = cmp("gram mt", o1, o2, 2 * n * n) + cmp("gram gpu", o1, o3, 2 * n * n);
  free(alo); free(ahi); free(atlo); free(athi); free(o1); free(o2); free(o3);
  return bad;
}

int main(int argc, char **argv) {
  const char *mode = argc > 1 ? argv[1] : "test";
  fprintf(stderr, "status: %s\n", iv64gpu_status());
  if (!strcmp(mode, "test")) {
    size_t cases = 0, entries = 0, bad = 0, gpu_cases = 0;
    size_t ns[] = { 1, 2, 3, 5, 8, 17, 33, 64, 100, 257 };
    size_t qs[] = { 1, 2, 3, 7, 32, 65 };
    for (int kind = 0; kind < 3; kind++)
      for (size_t a = 0; a < sizeof ns / sizeof ns[0]; a++)
        for (size_t b = 0; b < sizeof qs / sizeof qs[0]; b++) {
          size_t n = ns[a], Q = qs[b];
          bad += test_count(n, Q, kind); cases++; entries += 3 * Q * n; gpu_cases += iv64gpu_last_used();
        }
    size_t ms[] = { 1, 2, 5, 16, 40, 129, 300 };
    size_t gn[] = { 1, 2, 3, 7, 16, 50, 130 };
    for (int kind = 0; kind < 3; kind++)
      for (size_t a = 0; a < sizeof ms / sizeof ms[0]; a++)
        for (size_t b = 0; b < sizeof gn / sizeof gn[0]; b++) {
          bad += test_gram(ms[a], gn[b], kind); cases++; entries += 2 * gn[b] * gn[b]; gpu_cases += iv64gpu_last_used();
        }
    size_t tn[] = { 1, 2, 3, 6, 17, 64, 129, 300 };
    for (int kind = 0; kind < 3; kind++)
      for (size_t a = 0; a < sizeof tn / sizeof tn[0]; a++) {
        bad += test_tight(tn[a], kind); cases++; entries += 2 * tn[a] * tn[a]; gpu_cases += iv64gpu_last_used();
      }
    printf("gpucount_test: %zu cases (%zu on the GPU), %zu output entries, %zu mismatches\n", cases, gpu_cases, entries, bad);
    return bad ? 1 : 0;
  }
  if (!strcmp(mode, "bench") && argc > 2) {
    /* bench count n Q   |  bench gram m n ; prints cpu1, cpuMT, gpu seconds and mismatches */
    int isc = !strcmp(argv[2], "count");
    for (int a = 3; a + 1 < argc; a += 2) {
      size_t x = (size_t)atol(argv[a]), y = (size_t)atol(argv[a + 1]);
      size_t n = isc ? x : y, Q = isc ? y : 0, m = isc ? 0 : x;
      size_t n2 = n * n, qn = Q * n, mn = m * n;
      double t0, t1, t2, t3;
      size_t bad = 0;
      int skip1 = getenv("SKIP_CPU1") != NULL;
      if (isc) {
        double *mlo = arr(n2), *mhi = arr(n2), *glo = arr(n2), *ghi = arr(n2), *qlo = arr(Q), *qhi = arr(Q), *D = arr(qn);
        fill_iv(n2, 0, mlo, mhi, n); fill_iv(n2, 0, glo, ghi, n);
        for (size_t t = 0; t < Q; t++) { qlo[t] = rnd(); qhi[t] = qlo[t] + 1e-12; }
        for (size_t p = 0; p < qn; p++) D[p] = 1.0;
        double *o1 = arr(3 * qn), *o2 = arr(3 * qn), *o3 = arr(3 * qn);
        t0 = now(); if (!skip1) iv64m_count_rows(n, 0, qn, mlo, mhi, glo, ghi, qlo, qhi, D, o1);
        t1 = now(); iv64m_count_rows_mt(n, Q, mlo, mhi, glo, ghi, qlo, qhi, D, o2);
        t2 = now(); iv64gpu_count_rows(n, Q, mlo, mhi, glo, ghi, qlo, qhi, D, o3);
        t3 = now();
        if (!skip1) bad = cmp("mt", o1, o2, 3 * qn);
        bad += cmp("gpu", o2, o3, 3 * qn);
        printf("count n=%zu Q=%zu: cpu1 %.3f s, cpuMT %.3f s, gpu %.3f s (gpu used %d), mismatches %zu\n",
               n, Q, skip1 ? -1.0 : t1 - t0, t2 - t1, t3 - t2, iv64gpu_last_used(), bad);
        free(mlo); free(mhi); free(glo); free(ghi); free(qlo); free(qhi); free(D); free(o1); free(o2); free(o3);
      } else {
        double *alo = arr(mn), *ahi = arr(mn), *atlo = arr(mn), *athi = arr(mn);
        fill_iv(mn, 0, alo, ahi, n);
        for (size_t k = 0; k < m; k++) for (size_t i = 0; i < n; i++) { atlo[i * m + k] = alo[k * n + i]; athi[i * m + k] = ahi[k * n + i]; }
        double *o1 = arr(2 * n2), *o2 = arr(2 * n2), *o3 = arr(2 * n2);
        t0 = now(); if (!skip1) iv64m_gram_rows(m, n, 0, n, atlo, athi, o1);
        t1 = now(); iv64m_gram_mt(m, n, atlo, athi, o2);
        t2 = now(); iv64gpu_gram(m, n, alo, ahi, o3);
        t3 = now();
        if (!skip1) bad = cmp("mt", o1, o2, 2 * n2);
        bad += cmp("gpu", o2, o3, 2 * n2);
        printf("gram %zux%zu: cpu1 %.3f s, cpuMT %.3f s, gpu %.3f s (gpu used %d), mismatches %zu\n",
               m, n, skip1 ? -1.0 : t1 - t0, t2 - t1, t3 - t2, iv64gpu_last_used(), bad);
        free(alo); free(ahi); free(atlo); free(athi); free(o1); free(o2); free(o3);
      }
      fflush(stdout);
    }
    return 0;
  }
  fprintf(stderr, "usage: gpucount_test test | bench count n Q ... | bench gram m n ...\n");
  return 2;
}
