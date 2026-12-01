/* Standalone differential test and benchmark of the GPU interval matrix products
   (c/iv64_gpu.c) against the CPU kernels (c/iv64_matrix.h).
   usage: gpulin_bench [test | bench N... | bench128 N... | gpu N... | gpu128 N... | cpu N... | cpu128 N...]  (see tests/gpulin/build.sh) */
#define IV64GPU_NO_LEAN 1
#include "../../c/iv64_gpu.c"
#include <time.h>

static int g_skip_cpu = 0, g_skip_gpu = 0;
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static uint64_t rs = 88172645463325252ULL;
static double rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (double)(rs >> 11) / 9007199254740992.0 * 2 - 1; }
static int same(double a, double b) {
  if (isnan(a) && isnan(b)) return 1;
  uint64_t x, y; memcpy(&x, &a, 8); memcpy(&y, &b, 8); return x == y;
}
static size_t cmp(const double *a, const double *b, size_t k) {
  size_t bad = 0;
  for (size_t i = 0; i < k; i++) if (!same(a[i], b[i])) { if (bad < 3) fprintf(stderr, "  mismatch at %zu: %.17g vs %.17g\n", i, a[i], b[i]); bad++; }
  return bad;
}
static double *arr(size_t k) { double *p = malloc(sizeof(double) * (k ? k : 1)); if (!p) exit(2); return p; }

/* kind: 0 random, 1 Hilbert-like (1/(i+j+1)), 2 special values (0, ±inf, nan, tiny) */
static void fill_A(size_t n, int kind, double rad, double *lo, double *hi) {
  for (size_t i = 0; i < n; i++) for (size_t j = 0; j < n; j++) {
    double v = kind == 1 ? 1.0 / (double)(i + j + 1) : rnd() + (i == j ? 4.0 : 0.0);
    double r = rad * fabs(rnd());
    lo[i * n + j] = v - r; hi[i * n + j] = v + r;
    if (kind == 2) {
      double u = rnd();
      if (u > 0.97) { lo[i * n + j] = -INFINITY; }
      else if (u > 0.94) { hi[i * n + j] = INFINITY; }
      else if (u > 0.92) { lo[i * n + j] = hi[i * n + j] = 0.0; }
      else if (u > 0.91) { lo[i * n + j] = NAN; }
      else if (u > 0.89) { lo[i * n + j] = -4.9e-324; hi[i * n + j] = 4.9e-324; }
      else if (u > 0.87) { lo[i * n + j] = hi[i * n + j] = -0.0; }
    }
  }
}
static void fill(size_t k, double *x, double scale) { for (size_t i = 0; i < k; i++) x[i] = scale * rnd(); }

static size_t test64(size_t n, size_t m, int kind, double *tg, double *tc) {
  size_t nn = n * n, nm = n * m;
  double *alo = arr(nn), *ahi = arr(nn), *blo = arr(nm), *bhi = arr(nm), *r = arr(nn), *xt = arr(nm), *d = arr(m);
  fill_A(n, kind, kind == 1 ? 1e-15 : 1e-9, alo, ahi);
  for (size_t p = 0; p < nm; p++) { double v = rnd(); blo[p] = v - 1e-12; bhi[p] = v + 1e-12; }
  fill(nn, r, 0.3); fill(nm, xt, 1.0);
  for (size_t l = 0; l < m; l++) d[l] = 1e-6 * fabs(rnd());
  if (kind == 2) { r[0] = INFINITY; xt[1 % nm] = NAN; r[nn > 3 ? 3 : 0] = 0.0; }
  size_t outn = 3 * nm + n;
  double *o1 = arr(outn), *o2 = arr(outn);
  double t0 = now(); if (!g_skip_cpu) iv64m_lin(n, m, alo, ahi, blo, bhi, r, xt, d, o1); double t1 = now();
  if (g_skip_gpu) { *tc = now() - t0; *tg = 0; free(alo); free(ahi); free(blo); free(bhi); free(r); free(xt); free(d); free(o1); free(o2); return 0; }
  iv64gpu_lin(n, m, alo, ahi, blo, bhi, r, xt, d, o2); double t2 = now();
  if (!iv64gpu_last_used()) { fprintf(stderr, "GPU not used: %s\n", iv64gpu_status()); exit(3); }
  *tc = t1 - t0; *tg = t2 - t1;
  size_t bad = g_skip_cpu ? 0 : cmp(o1, o2, outn);
  double *x = arr(nn), *p1 = arr(2 * nn), *p2 = arr(2 * nn);
  fill(nn, x, 1.0);
  if (!g_skip_cpu) { iv64m_mul_xp(n, alo, ahi, x, p1); iv64gpu_mul_xp(n, alo, ahi, x, p2);
    bad += cmp(p1, p2, 2 * nn); }
  free(alo); free(ahi); free(blo); free(bhi); free(r); free(xt); free(d); free(o1); free(o2); free(x); free(p1); free(p2);
  return bad;
}

static void split(size_t k, double *hi, double *lo, double scale) {
  for (size_t i = 0; i < k; i++) { hi[i] = scale * rnd(); lo[i] = hi[i] * 1e-17 * rnd(); }
}
static size_t test128(size_t n, size_t m, int kind, double *tg, double *tc) {
  size_t nn = n * n, nm = n * m;
  double *Alh = arr(nn), *All = arr(nn), *Auh = arr(nn), *Aul = arr(nn);
  double *Blh = arr(nm), *Bll = arr(nm), *Buh = arr(nm), *Bul = arr(nm);
  double *Rhi = arr(nn), *Rlo = arr(nn), *Xhi = arr(nm), *Xlo = arr(nm), *d = arr(m);
  fill_A(n, kind, kind == 1 ? 1e-30 : 1e-20, Alh, Auh);
  for (size_t p = 0; p < nn; p++) { All[p] = Alh[p] * 1e-17 * rnd(); Aul[p] = isfinite(Auh[p]) ? Auh[p] * 1e-17 * rnd() + 1e-40 : 0.0; }
  for (size_t p = 0; p < nm; p++) { double v = rnd(); Blh[p] = v; Bll[p] = -1e-25; Buh[p] = v; Bul[p] = 1e-25; }
  split(nn, Rhi, Rlo, 0.3); split(nm, Xhi, Xlo, 1.0);
  for (size_t l = 0; l < m; l++) d[l] = 1e-20 * fabs(rnd());
  size_t outn = 3 * nm + n;
  double *o1 = arr(outn), *o2 = arr(outn);
  double t0 = now(); if (!g_skip_cpu) iv64m_lin128(n, m, Alh, All, Auh, Aul, Blh, Bll, Buh, Bul, Rhi, Rlo, Xhi, Xlo, d, o1); double t1 = now();
  if (g_skip_gpu) { *tc = now() - t0; *tg = 0; return 0; }
  iv64gpu_lin128(n, m, Alh, All, Auh, Aul, Blh, Bll, Buh, Bul, Rhi, Rlo, Xhi, Xlo, d, o2); double t2 = now();
  if (!iv64gpu_last_used()) { fprintf(stderr, "GPU not used: %s\n", iv64gpu_status()); exit(3); }
  *tc = t1 - t0; *tg = t2 - t1;
  size_t bad = g_skip_cpu ? 0 : cmp(o1, o2, outn);
  double *p1 = arr(4 * nn), *p2 = arr(4 * nn);
  if (!g_skip_cpu) { iv64m_mul_xp128(n, Alh, All, Auh, Aul, Rhi, Rlo, p1); iv64gpu_mul_xp128(n, Alh, All, Auh, Aul, Rhi, Rlo, p2);
    bad += cmp(p1, p2, 4 * nn); }
  free(Alh); free(All); free(Auh); free(Aul); free(Blh); free(Bll); free(Buh); free(Bul);
  free(Rhi); free(Rlo); free(Xhi); free(Xlo); free(d); free(o1); free(o2); free(p1); free(p2);
  return bad;
}

int main(int argc, char **argv) {
  const char *mode = argc > 1 ? argv[1] : "test";
  double ti = now();
  const char *st = iv64gpu_status();
  printf("status: %s (first-call setup incl. NVRTC compile: %.2f s)\n", st, now() - ti);
  double tg, tc;
  if (!strcmp(mode, "test")) {
    size_t total = 0, cases = 0;
    size_t ns[] = { 1, 2, 3, 7, 16, 33, 64, 100 };
    for (int kind = 0; kind < 3; kind++)
      for (size_t a = 0; a < sizeof ns / sizeof ns[0]; a++)
        for (size_t mm = 1; mm <= 3; mm += 2) {
          size_t n = ns[a], m = mm == 1 ? 1 : n;
          size_t b1 = test64(n, m, kind, &tg, &tc), b2 = test128(n, m, kind, &tg, &tc);
          cases += 2; total += b1 + b2;
          if (b1 || b2) printf("kind %d n %zu m %zu: %zu / %zu mismatches\n", kind, n, m, b1, b2);
        }
    printf("%zu cases (each: lin + mulXP), %zu mismatching entries\n", cases, total);
    return total != 0;
  }
  int dd = !strcmp(mode, "bench128") || !strcmp(mode, "gpu128") || !strcmp(mode, "cpu128");
  g_skip_gpu = !strcmp(mode, "cpu") || !strcmp(mode, "cpu128");
  g_skip_cpu = !strcmp(mode, "gpu") || !strcmp(mode, "gpu128");
  for (int a = 2; a < argc; a++) {
    size_t n = (size_t)atol(argv[a]);
    size_t bad = dd ? test128(n, n, 0, &tg, &tc) : test64(n, n, 0, &tg, &tc);
    if (g_skip_gpu) printf("%s n=%zu m=n: cpu %.3f s (lin check; one thread)\n", dd ? "dd" : "b64", n, tc);
    else if (g_skip_cpu) printf("%s n=%zu m=n: gpu %.3f s (lin check; CPU not run)\n", dd ? "dd" : "b64", n, tg);
    else printf("%s n=%zu m=n: cpu %.3f s  gpu %.3f s  speedup %.1fx  mismatches %zu\n",
           dd ? "dd" : "b64", n, tc, tg, tc / tg, bad);
    fflush(stdout);
  }
  return 0;
}
