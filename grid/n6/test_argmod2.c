/* Check the C argMod2 reference (RealFPMathlib/c/rfx_iv.h) against Lean's results
 * (grid/n6/argmod2_vectors.txt). Build and run: grid/n6/test_argmod2.sh (DRAFT). */
#include <stdio.h>
#include <stdlib.h>
#include "../../RealFPMathlib/c/rfx_iv.h"

static uint64_t tb(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }

int main(int argc, char **argv) {
  FILE *f = fopen(argc > 1 ? argv[1] : "grid/n6/argmod2_vectors.txt", "r");
  if (!f) { perror("open"); return 2; }
  char line[256]; int n = 0, bad = 0, full = 0;
  while (fgets(line, sizeof line, f)) {
    unsigned long long a, b, c, d, e, g; char w[32];
    int k = sscanf(line, "%llx %llx %llx %llx %31s", &a, &b, &c, &d, w);
    if (k < 5) continue;
    rfx_iv Y = {rfx_fromBits(a), rfx_fromBits(b)}, X = {rfx_fromBits(c), rfx_fromBits(d)}, A;
    int got = rfx_argmod2(Y, X, &A), ok;
    if (strcmp(w, "none") == 0) { ok = !got; full++; }
    else { sscanf(line, "%*llx %*llx %*llx %*llx %llx %llx", &e, &g); ok = got && tb(A.lo) == e && tb(A.hi) == g; }
    if (!ok) { bad++; if (bad < 6) fprintf(stderr, "mismatch: %s", line); }
    n++;
  }
  printf("argMod2 C reference: %d vectors (%d full), %d mismatches\n", n, full, bad);
  return bad != 0 || n == 0;
}
