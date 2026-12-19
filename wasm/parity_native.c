/* parity_native.c: native reference for the WASM parity test (wasm/test.mjs --parity).
   Reads input records from argv[1] and writes result records to argv[2], both as
   little-endian binary.  Built natively (rn+err backend by default; the AVX-512
   backend if compiled with -mavx512f), so it uses the fesetround tiny mul/div
   slow path.  Record formats:
     scalar   : in  [u32 0][f64 a][f64 b]           out 10 f64:
                add_down add_up sub_down sub_up mul_down mul_up div_down div_up
                sqrt_down(a) sqrt_up(a)
     interval : in  [u32 1][f64 alo ahi blo bhi]   out 16 f64:
                add sub mul div neg(a) sqr(a) sqrt(a) abs(a)   (lo, hi each)
   Interval results use Lean's policies (iv64_dir_interval_*).
   Copyright Roger Schlafly. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include "interval64.h"

static double lfmax(double x, double y) { return x > y ? x : y; }
static void sqr(double lo, double hi, double *rlo, double *rhi) {
  if (isnan(lo) || isnan(hi)) { *rlo = *rhi = 0.0 / 0.0; return; }
  if (0.0 <= lo) { *rlo = iv64_dir_mul_down(lo, lo); *rhi = iv64_dir_mul_up(hi, hi); return; }
  if (hi <= 0.0) { *rlo = iv64_dir_mul_down(hi, hi); *rhi = iv64_dir_mul_up(lo, lo); return; }
  *rlo = 0.0; *rhi = lfmax(iv64_dir_mul_up(lo, lo), iv64_dir_mul_up(hi, hi));
}
static void iabs(double lo, double hi, double *rlo, double *rhi) {
  if (isnan(lo) || isnan(hi)) { *rlo = *rhi = 0.0 / 0.0; return; }
  if (0.0 <= lo) { *rlo = lo; *rhi = hi; }
  else if (hi <= 0.0) { *rlo = -hi; *rhi = -lo; }
  else { *rlo = 0.0; *rhi = lfmax(-lo, hi); }
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: parity_native in.bin out.bin\n"); return 2; }
  FILE *fi = fopen(argv[1], "rb"), *fo = fopen(argv[2], "wb");
  if (!fi || !fo) { perror("open"); return 2; }
  uint32_t kind;
  while (fread(&kind, 4, 1, fi) == 1) {
    double v[4], o[16];
    if (kind == 0) {
      if (fread(v, 8, 2, fi) != 2) break;
      double a = v[0], b = v[1];
      o[0] = iv64_dir_add_down(a, b); o[1] = iv64_dir_add_up(a, b);
      o[2] = iv64_dir_sub_down(a, b); o[3] = iv64_dir_sub_up(a, b);
      o[4] = iv64_dir_mul_down(a, b); o[5] = iv64_dir_mul_up(a, b);
      o[6] = iv64_dir_div_down(a, b); o[7] = iv64_dir_div_up(a, b);
      o[8] = iv64_dir_sqrt_down(a);   o[9] = iv64_dir_sqrt_up(a);
      fwrite(o, 8, 10, fo);
    } else {
      if (fread(v, 8, 4, fi) != 4) break;
      iv64_dir_interval_add(v[0], v[1], v[2], v[3], &o[0], &o[1]);
      iv64_dir_interval_sub(v[0], v[1], v[2], v[3], &o[2], &o[3]);
      iv64_dir_interval_mul(v[0], v[1], v[2], v[3], &o[4], &o[5]);
      iv64_dir_interval_div(v[0], v[1], v[2], v[3], &o[6], &o[7]);
      o[8] = isnan(v[0]) || isnan(v[1]) ? 0.0 / 0.0 : -v[1];
      o[9] = isnan(v[0]) || isnan(v[1]) ? 0.0 / 0.0 : -v[0];
      sqr(v[0], v[1], &o[10], &o[11]);
      iv64_dir_interval_sqrt(v[0], v[1], &o[12], &o[13]);
      iabs(v[0], v[1], &o[14], &o[15]);
      fwrite(o, 8, 16, fo);
    }
  }
  fclose(fi); fclose(fo);
  return 0;
}
