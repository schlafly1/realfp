/* DRAFT (wip-n6mvs, N=6 minimal build): split rule sr = 2 ("weighted"), docs/N6-draft.md 3.2.
 * Bit-exact with Lean RealFP.Grid.splitVarWt (RealFPGridN6/Split.lean) and grid/n6/n6ref.py
 * split_var_w. binary64 round to nearest; compile with -ffp-contract=off (no FMA contraction).
 * fmin(a, b) = b < a ? b : a and fmax(a, b) = a < b ? b : a (Python's min/max, also with NaN). */
#ifndef RFX_SPLIT_H
#define RFX_SPLIT_H

#define RFX_W_CONST 0
#define RFX_W_SINMAX 1

static inline double rfx_fmin(double a, double b) { return b < a ? b : a; }
static inline double rfx_fmax(double a, double b) { return a < b ? b : a; }

/* min(1, t, pi - t) maximised over [lo, hi]; pi = 0x400921fb54442d18 rounded to nearest. */
static inline double rfx_msin(double lo, double hi) {
  const double PI = 3.141592653589793;
  volatile double pm1 = PI - 1.0;
  if (1.0 <= hi && lo <= pm1) return 1.0;
  double a = PI - lo, b = PI - hi;
  return rfx_fmin(rfx_fmax(rfx_fmin(lo, a), rfx_fmin(hi, b)), 1.0);
}

/* Weight of variable i: kind[i] RFX_W_CONST (w[i]) or RFX_W_SINMAX (w[i] * msin(x_g[i])).
 * A variable with no entry (i >= nw) has weight 1. A sinmax index g >= d reads [0, 0]. */
static inline double rfx_weight(const double *lo, const double *hi, int d, int nw,
                                const unsigned char *kind, const unsigned *g, const double *w, int i) {
  if (i >= nw) return 1.0;
  if (kind[i] == RFX_W_CONST) return w[i];
  double glo = 0.0, ghi = 0.0;
  if ((int)g[i] < d) { glo = lo[g[i]]; ghi = hi[g[i]]; }
  return w[i] * rfx_msin(glo, ghi);
}

/* sr = 2 split variable at depth l. */
static inline int rfx_split_var_w(const double *lo, const double *hi, int d, unsigned l, int nw,
                                  const unsigned char *kind, const unsigned *g, const double *w) {
  int i0 = (int)(l % (unsigned)d), best = -1;
  double bs = 0.0;
  for (int t = 0; t < d; t++) {
    int i = (i0 + t) % d;
    if (!(lo[i] < hi[i])) continue;
    double s = (hi[i] - lo[i]) * rfx_weight(lo, hi, d, nw, kind, g, w, i);
    if (best < 0 || bs < s) { best = i; bs = s; }
  }
  return best < 0 ? i0 : best;
}

#endif
