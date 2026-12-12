/* Test the C sr = 2 rule (RealFPMathlib/c/rfx_split.h) on grid/n6/split_vectors.txt (DRAFT).
 * Build and run: grid/n6/test_split.sh */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "../../RealFPMathlib/c/rfx_split.h"

static double fb(const char *h) { uint64_t u = strtoull(h, NULL, 16); double x; memcpy(&x, &u, 8); return x; }

int main(int argc, char **argv) {
  FILE *f = fopen(argc > 1 ? argv[1] : "grid/n6/split_vectors.txt", "r");
  if (!f) { perror("open"); return 2; }
  char tok[64]; int n = 0, bad = 0;
  unsigned l; int e;
  while (fscanf(f, "%u %d", &l, &e) == 2) {
    double lo[15], hi[15], w[15]; unsigned char kind[15]; unsigned g[15];
    for (int i = 0; i < 15; i++) { fscanf(f, "%63s", tok); lo[i] = fb(tok); fscanf(f, "%63s", tok); hi[i] = fb(tok); }
    for (int i = 0; i < 15; i++) {
      fscanf(f, "%63s", tok);
      if (tok[0] == 'c') { kind[i] = RFX_W_CONST; g[i] = 0; fscanf(f, "%63s", tok); w[i] = fb(tok); }
      else { kind[i] = RFX_W_SINMAX; fscanf(f, "%u", &g[i]); fscanf(f, "%63s", tok); w[i] = fb(tok); }
    }
    int got = rfx_split_var_w(lo, hi, 15, l, 15, kind, g, w);
    if (got != e) { bad++; if (bad < 5) fprintf(stderr, "vector %d: C %d, expected %d\n", n, got, e); }
    n++;
  }
  printf("sr=2 C rule: %d vectors, %d mismatches\n", n, bad);
  return bad != 0 || n == 0;
}
