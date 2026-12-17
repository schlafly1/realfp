/* Differential test of the software oracles (iv64_soft_*) against fesetround
   (iv64_fe_*) and the Lean backend (iv64_dir_*), on structured random operands:
   random bits, random finite, nearby exponents, huge exponent gaps (incl. the
   53/64/65/128 sticky boundaries), cancellation, subnormals, and specials
   (+-0, +-inf, NaN, extremes).  Optionally dumps a sample of
   (op, a, b, down, up) as hex for an exact Fraction check
   (python/tests/soft_oracle_check.py).

     cc -O2 -ffp-contract=off -frounding-math -fno-math-errno -Ic \
        c/interval64.c tests/test_soft_oracle.c -o test_soft_oracle -lm
     ./test_soft_oracle [N=2000000] [dumpfile] [dump_every=10]

   Exit status 0 iff every op agrees bit for bit (NaN == NaN). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <fenv.h>
#include "interval64.h"

static uint64_t d2u(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static double u2d(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
static uint64_t sm(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15ull);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}
static int same(double x, double y) {
  if (isnan(x) && isnan(y)) return 1;
  return d2u(x) == d2u(y);
}
static const uint64_t SPEC[] = {
  0, 0x8000000000000000ull, 1, 0x8000000000000001ull, 2, 0x000fffffffffffffull,
  0x800fffffffffffffull, 0x0010000000000000ull, 0x8010000000000000ull,
  0x0010000000000001ull, 0x3ff0000000000000ull, 0xbff0000000000000ull,
  0x3ff0000000000001ull, 0x3fefffffffffffffull, 0x7fefffffffffffffull,
  0xffefffffffffffffull, 0x7fe0000000000000ull, 0x7ff0000000000000ull,
  0xfff0000000000000ull, 0x7ff8000000000000ull, 0xfff8000000000000ull,
  0x7ff0000000000001ull, 0x3ca0000000000000ull, 0x4340000000000000ull,
};
#define NSPEC ((int)(sizeof SPEC / sizeof SPEC[0]))

static uint64_t mk(int sign, int bexp, uint64_t frac) {
  return ((uint64_t)sign << 63) | ((uint64_t)bexp << 52) | (frac & 0x000fffffffffffffull);
}
static int clampe(int e) { return e < 0 ? 0 : (e > 2046 ? 2046 : e); }

static void gen(uint64_t *s, int cls, double *pa, double *pb) {
  uint64_t r1 = sm(s), r2 = sm(s), r3 = sm(s);
  uint64_t a, b;
  int ea = (int)(r3 % 2047), sa = (int)(r1 >> 63), sb = (int)(r2 >> 63);
  switch (cls) {
  case 0: a = r1; b = r2; break;
  case 1: a = mk(sa, ea, r1); b = mk(sb, (int)((r3 >> 16) % 2047), r2); break;
  case 2: { int d = (int)((r3 >> 20) % 7) - 3; a = mk(sa, ea, r1); b = mk(sb, clampe(ea + d), r2); break; }
  case 3: { /* gap 54..2100, both directions */
    int gaps[] = {52,53,54,55,63,64,65,66,100,112,113,114,127,128,129,200,1000,2000};
    int g = (r3 >> 40) & 1 ? gaps[(r3 >> 20) % 18] : 54 + (int)((r3 >> 20) % 2000);
    int eb = ea - g; if (eb < 0) { eb = ea; ea = clampe(eb + g); }
    a = mk(sa, ea, r1); b = mk(sb, clampe(eb), r2);
    if ((r3 >> 41) & 1) { uint64_t t = a; a = b; b = t; }
    break; }
  case 4: { /* cancellation: b ~ -a, a few ulps off, or -(a) exactly */
    a = mk(sa, ea, r1);
    int64_t k = (int64_t)((r3 >> 20) % 9) - 4;
    uint64_t bb = (a ^ 0x8000000000000000ull);
    uint64_t mag = (bb & 0x7fffffffffffffffull) + (uint64_t)k;
    if ((mag >> 52) >= 0x7ff) mag = bb & 0x7fffffffffffffffull;
    b = (bb & 0x8000000000000000ull) | mag; break; }
  case 5: { /* subnormals and tiny normals */
    a = mk(sa, (int)(r3 % 3), r1 >> (r3 >> 58));
    b = mk(sb, (int)((r3 >> 8) % 3), r2 >> ((r3 >> 52) & 63));
    if ((r3 >> 30) & 1) b = mk(sb, (int)((r3 >> 32) % 2047), r2);
    break; }
  case 6: a = SPEC[r1 % NSPEC]; b = ((r3 >> 5) & 1) ? SPEC[r2 % NSPEC] : r2; break;
  default: { /* huge / overflow region */
    a = mk(sa, 2046 - (int)(r3 % 4), r1); b = mk(sb, 2046 - (int)((r3 >> 8) % 60), r2); break; }
  }
  *pa = u2d(a); *pb = u2d(b);
}

typedef double (*bop)(double, double);
typedef double (*uop)(double);
static const char *names[] = {"add", "sub", "mul", "div", "sqrt"};
static bop SD[] = {iv64_soft_add_down, iv64_soft_sub_down, iv64_soft_mul_down, iv64_soft_div_down};
static bop SU[] = {iv64_soft_add_up, iv64_soft_sub_up, iv64_soft_mul_up, iv64_soft_div_up};
static bop FD[] = {iv64_fe_add_down, iv64_fe_sub_down, iv64_fe_mul_down, iv64_fe_div_down};
static bop FU[] = {iv64_fe_add_up, iv64_fe_sub_up, iv64_fe_mul_up, iv64_fe_div_up};
static bop DD[] = {iv64_dir_add_down, iv64_dir_sub_down, iv64_dir_mul_down, iv64_dir_div_down};
static bop DU[] = {iv64_dir_add_up, iv64_dir_sub_up, iv64_dir_mul_up, iv64_dir_div_up};

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 2000000;
  FILE *dump = argc > 2 ? fopen(argv[2], "w") : NULL;
  long every = argc > 3 ? atol(argv[3]) : 10;
  unsigned long long soft_bad[5] = {0}, dir_bad[5] = {0}, checked[5] = {0};
  int shown = 0;
  uint64_t s = 0x0ddba11c0ffee123ull;
  for (long i = 0; i < n; i++) {
    double a, b;
    gen(&s, (int)(i % 8), &a, &b);
    for (int op = 0; op < 5; op++) {
      double fd, fu, sd, su, dd, du;
      if (op < 4) {
        fd = FD[op](a, b); fu = FU[op](a, b); sd = SD[op](a, b); su = SU[op](a, b);
        dd = DD[op](a, b); du = DU[op](a, b);
      } else {
        fd = iv64_fe_sqrt_down(a); fu = iv64_fe_sqrt_up(a);
        sd = iv64_soft_sqrt_down(a); su = iv64_soft_sqrt_up(a);
        dd = iv64_dir_sqrt_down(a); du = iv64_dir_sqrt_up(a);
      }
      checked[op] += 2;
      int okS = same(fd, sd) + same(fu, su), okD = same(fd, dd) + same(fu, du);
      soft_bad[op] += 2 - okS; dir_bad[op] += 2 - okD;
      if ((okS < 2 || okD < 2) && shown < 10) {
        shown++;
        printf("MISMATCH %s a=%016llx b=%016llx fe=[%016llx,%016llx] soft=[%016llx,%016llx] dir=[%016llx,%016llx]\n",
               names[op], (unsigned long long)d2u(a), (unsigned long long)d2u(b),
               (unsigned long long)d2u(fd), (unsigned long long)d2u(fu),
               (unsigned long long)d2u(sd), (unsigned long long)d2u(su),
               (unsigned long long)d2u(dd), (unsigned long long)d2u(du));
      }
      if (dump && (i % every) == 0)
        fprintf(dump, "%s %016llx %016llx %016llx %016llx\n", names[op],
                (unsigned long long)d2u(a), (unsigned long long)d2u(b),
                (unsigned long long)d2u(sd), (unsigned long long)d2u(su));
    }
  }
  if (dump) fclose(dump);
  unsigned long long tot = 0;
  for (int op = 0; op < 5; op++) {
    printf("%-4s checked=%llu soft_vs_fe_mismatch=%llu dir_vs_fe_mismatch=%llu\n", names[op],
           checked[op], soft_bad[op], dir_bad[op]);
    tot += soft_bad[op] + dir_bad[op];
  }
  printf("pairs=%ld backend_id=%d fegetround=%d total_mismatches=%llu %s\n", n,
         (int)iv64_backend_id(), fegetround(), tot, tot ? "FAIL" : "PASS");
  return tot ? 1 : 0;
}
