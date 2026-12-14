/* DRAFT (wip-n6mvs, docs/N6-draft.md): the format-5 checker rfg_check_x.

   TRUSTED (under native_decide): rfg_check_x computes
     checkX P Ts (decodeX P l0 hex env) env                    (RealFPGridN6/X.lean)
   when checkGridXTImpl calls it with the data xData P Ts (after it has checked Ts.all XTab.ok and
   env.length = P.d): the plain atoms' tapes as for rfg_check_v (tapesV P.as P.d), one tape per
   tab atom (tapeMulti [w, s0, y0, x0, s1, y1, x1]) and per family atom (tapeMulti [e]), and the
   metadata streams below.

   The format-4 machinery (tape evaluation, natural / centred / second-order leaves,
   monotonicity tests) is grid_tape.c itself, included here with its exported entry points renamed
   (so the existing checker's code is reused verbatim and unchanged). New here: the format-5
   decoder (walkX / walkXV), the split rule sr = 2 (rfx_split.h), the tab leaf (argMod2 from
   rfx_iv.h, idxRange, the table scan) and the fam leaf. Serial walk (no threads yet).

   DRAFT 3: cut nodes (E1, prop1 with lean's amendments; readCut in X.lean): 011111 v s [t i j], also
   inside a monotonicity subtree; the fam leaf is 011110 f r. Range minima (E5): the tab-leaf scan
   is answered from a per-row sparse table of K = (zlo < L ? L : -inf), built once per process per
   table (cache keyed by the L string object, which is kept alive by an extra reference). Equal to
   tabScan because XTab.ok (checked before rfg_check_x is called) rejects NaN entries: then
   "every cell passes" iff whi <= zlo or whi <= min K over the range, or the range is empty. A
   table with a NaN entry (not reachable) or an over-full cache falls back to the scan.

   xmeta (u32 little-endian):
     d, sr, ntab, ntbl, nfam, nfa, nw, auto                       ([D4] auto: the auto leaf flag)
     nw x (kind, g)                 weights (kind 0: c w, 1: sinmax g w)
     ntab x (o0..o6, table, g0, g1) tab atoms: output registers of w s0 Y0 X0 s1 Y1 X1
     ntbl x (n0, n1)
     nfam x (c, K, a0, na)          family: row constants, rows, first atom, atoms
     nfa x (out, upper, cb lo, cb hi)
   xf (doubles): nw weights; ntbl x (hlo0, hhi0, hlo1, hhi1, zlo); then each family's K x c x (lo, hi)
   xcodes / xks: ntab tab-atom tapes, then nfa family-atom tapes
   Ls: ntbl L literals (16 n0 n1 lower-case hex digits, checked by XTab.ok) 
   DRAFT wip-n6-fine (docs/N6-fine.md): refinements. Appended after the above:
   xmeta: per table mt words [has, sub, n0f, n1f, nrec]; xf: per table 4 doubles (fine hlo0, hhi0, hlo1, hhi1)
   Ls: then one D string per table with has = 1 (nrec records of 8 + 16 sub^2 hex digits: i, j as 4 hex
       digits, then sub^2 entries, a-major), so Ls has ntbl + nref strings.
   The fine leaf is 01110 E t (E = wOf(m) one bits, the tab-atom escape value), checked on the fine grid. */

#define rfg_check rfx_unused_rfg_check
#define rfg_check_tm rfx_unused_rfg_check_tm
#define rfg_check_q2 rfx_unused_rfg_check_q2
#define rfg_check_v rfx_unused_rfg_check_v
#define rfg_gpu_check_v rfx_unused_rfg_gpu_check_v
#include "grid_tape.c"
#undef rfg_check
#undef rfg_check_tm
#undef rfg_check_q2
#undef rfg_check_v
#undef rfg_gpu_check_v
#include "rfx_iv.h"
#include "rfx_split.h"

#define RFX_MAXTAB 64
#define RFX_MAXTBL 4
#define RFX_MAXFAM 8
#define RFX_MAXFA 128

typedef struct { const uint32_t *code; uint32_t n; const double *k; size_t nk; } xtape_t;
typedef struct { xtape_t t; uint32_t o[7]; uint32_t top, tab, g0, g1; } xtab_t;
typedef struct { uint32_t n[2]; double hlo[2], hhi[2], zlo; const char *L; b_lean_obj_arg Lo;
                 /* refinement (wip-n6-fine): ref = 0/1, sub, fine axes, records, D */
                 uint32_t ref, sub, fn[2], nrec; double fhlo[2], fhhi[2]; const char *D; } xtbl_t;
typedef struct { xtape_t t; uint32_t out; int upper; uint64_t c; } xfa_t;
typedef struct { uint32_t c, K, a0, na; const double *rows; } xfam_t;

typedef struct {
  uint32_t d, sr, nw;
  unsigned char kind[RFG_MAXD]; unsigned g[RFG_MAXD]; double w[RFG_MAXD];
  xtab_t tab[RFX_MAXTAB]; uint32_t ntab;
  xtbl_t tbl[RFX_MAXTBL]; uint32_t ntbl;
  xfam_t fam[RFX_MAXFAM]; uint32_t nfam;
  xfa_t fa[RFX_MAXFA]; uint32_t nfa;
  uint32_t wt, wf;
  uint32_t autoleaf;
} xctx_t;

/* splitVarX sr ws d l env */
static uint32_t xsplit(const xctx_t *X, st_t *S, uint32_t l) {
  if (X->sr == 2) {
    double lo[RFG_MAXD], hi[RFG_MAXD];
    for (uint32_t i = 0; i < X->d; i++) { lo[i] = S->env[i].lo; hi[i] = S->env[i].hi; }
    return (uint32_t)rfx_split_var_w(lo, hi, (int)X->d, l, (int)X->nw, X->kind, X->g, X->w);
  }
  return split_var(S, l);                                  /* splitVarR sr (S->sr = sr <= 1) */
}

/* evalFE env (compile e) for the outputs of an extra tape (registers 0..top) */
static int eval_x(st_t *S, const xtape_t *T, uint32_t top) {
  S->code = T->code; S->n = T->n; S->k = T->k; S->nk = T->nk;
  return eval_tape(S, top);
}

/* idxLo / idxHi (Tab.lean): floor of RD(u / dd) resp. RU(u / dd); 0 = none (whole axis) */
static int idx_lo(double u, double hlo, double hhi, int64_t *k) {
  if (!isfinite(u)) return 0;
  double q = iv64_dir_div_down(u, u >= 0.0 ? hhi : hlo);
  if (!isfinite(q) || q > 0x1p50 || q < -0x1p50) return 0;
  *k = (int64_t)floor(q);
  return 1;
}
static int idx_hi(double u, double hlo, double hhi, int64_t *k) {
  if (!isfinite(u)) return 0;
  double q = iv64_dir_div_up(u, u >= 0.0 ? hlo : hhi);
  if (!isfinite(q) || q > 0x1p50 || q < -0x1p50) return 0;
  *k = (int64_t)floor(q);
  return 1;
}

/* axisU: 1 and (a, b) = idxRange, or 0 = whole axis */
static int axis_range(const xtbl_t *T, int e, iv Sv, iv Yv, iv Xv, uint32_t isArg, int64_t *a, int64_t *b) {
  iv U = Sv;
  if (isArg) {
    rfx_iv Y = {Yv.lo, Yv.hi}, Xx = {Xv.lo, Xv.hi}, A;
    if (!rfx_argmod2(Y, Xx, &A)) return 0;
    iv Ai = {A.lo, A.hi};
    U = iv_sub(Sv, Ai);
  }
  if (!idx_lo(U.lo, T->hlo[e], T->hhi[e], a) || !idx_hi(U.hi, T->hlo[e], T->hhi[e], b)) return 0;
  return *b - *a + 1 < (int64_t)T->n[e];
}

static inline uint64_t hexd(char c) { return (unsigned char)c <= 57 ? (uint64_t)(c - 48) : (uint64_t)(c - 87); }

/* tabCellOK */
static int cell_ok(const xtbl_t *T, double whi, uint32_t i, uint32_t j) {
  const char *p = T->L + 16 * ((size_t)i * T->n[1] + j);
  uint64_t u = 0;
  for (int t = 0; t < 16; t++) u = (u << 4) | hexd(p[t]);
  double x = D_of(u);
  if (isnan(x)) return 0;
  return whi <= T->zlo || (T->zlo < x && whi <= x);
}

static inline uint32_t cell_of(int64_t a, int64_t t, uint32_t n) {
  int64_t r = (a + t) % (int64_t)n;
  if (r < 0) r += n;
  return (uint32_t)r;
}

static inline double entry_of(const char *L, size_t k) {
  const char *p = L + 16 * k;
  uint64_t u = 0;
  for (int t = 0; t < 16; t++) u = (u << 4) | hexd(p[t]);
  return D_of(u);
}

/* E5: range minima. sp[k][i * n1 + j] = min K over row i, columns [j, j + 2^k) (valid for
   j + 2^k <= n1); rowmin[i] = min K over row i. */
typedef struct { const lean_object *Lo; uint32_t n0, n1, lv; double zlo; double **sp; double *rowmin; int valid; } rmq_t;
#define RFX_RMQ_MAX 16
static rmq_t rmq_cache[RFX_RMQ_MAX];
static int rmq_n = 0;
static pthread_mutex_t rmq_mu = PTHREAD_MUTEX_INITIALIZER;

static const rmq_t *rmq_get(b_lean_obj_arg Lo, uint32_t n0, uint32_t n1, double zlo) {
  const rmq_t *r = NULL;
  pthread_mutex_lock(&rmq_mu);
  for (int c = 0; c < rmq_n; c++) {
    rmq_t *e = &rmq_cache[c];
    if (e->Lo == Lo && e->n0 == n0 && e->n1 == n1 && memcmp(&e->zlo, &zlo, 8) == 0) { r = e; break; }
  }
  if (!r && rmq_n < RFX_RMQ_MAX) {
    rmq_t *e = &rmq_cache[rmq_n];
    const char *L = lean_string_cstr(Lo);
    size_t N = (size_t)n0 * n1;
    uint32_t lv = 1; while ((1u << lv) <= n1) lv++;
    double **sp = calloc(lv, sizeof(double *));
    double *rowmin = malloc(sizeof(double) * n0);
    int ok = sp && rowmin, valid = 1;
    for (uint32_t k = 0; ok && k < lv; k++) { sp[k] = malloc(sizeof(double) * N); ok = sp[k] != NULL; }
    if (ok) {
      for (size_t q = 0; q < N; q++) {
        double x = entry_of(L, q);
        if (isnan(x)) valid = 0;
        sp[0][q] = (zlo < x) ? x : -INFINITY;
      }
      for (uint32_t k = 1; k < lv; k++) {
        uint32_t h = 1u << (k - 1);
        for (uint32_t i = 0; i < n0; i++)
          for (uint32_t j = 0; j + (1u << k) <= n1; j++) {
            double a = sp[k - 1][(size_t)i * n1 + j], b = sp[k - 1][(size_t)i * n1 + j + h];
            sp[k][(size_t)i * n1 + j] = a < b ? a : b;
          }
      }
      for (uint32_t i = 0; i < n0; i++) {
        double m = INFINITY;
        for (uint32_t j = 0; j < n1; j++) { double a = sp[0][(size_t)i * n1 + j]; if (a < m) m = a; }
        rowmin[i] = m;
      }
      lean_inc((lean_object *)Lo);                          /* keep the key alive: no address reuse */
      e->Lo = Lo; e->n0 = n0; e->n1 = n1; e->lv = lv; e->zlo = zlo; e->sp = sp; e->rowmin = rowmin;
      e->valid = valid;
      rmq_n++;
      r = e;
    } else {
      if (sp) { for (uint32_t k = 0; k < lv; k++) free(sp[k]); free(sp); }
      free(rowmin);
    }
  }
  pthread_mutex_unlock(&rmq_mu);
  return (r && r->valid) ? r : NULL;
}

/* min K over row i, columns [x, y], 0 <= x <= y < n1 */
static inline double rmq_row(const rmq_t *R, uint32_t i, uint32_t x, uint32_t y) {
  uint32_t len = y - x + 1, k = 0;
  while ((2u << k) <= len) k++;
  double a = R->sp[k][(size_t)i * R->n1 + x], b = R->sp[k][(size_t)i * R->n1 + y + 1 - (1u << k)];
  return a < b ? a : b;
}

/* tabScan Th L whi r0 r1 (r_e = 0: whole axis, else cells a_e .. b_e mod n_e) */
static int tab_query(const xtbl_t *T, b_lean_obj_arg Lo, double whi, int r0, int64_t a0, int64_t b0,
                     int r1, int64_t a1, int64_t b1) {
  int64_t c0 = r0 ? b0 - a0 + 1 : (int64_t)T->n[0];
  int64_t c1 = r1 ? b1 - a1 + 1 : (int64_t)T->n[1];
  if (c0 <= 0 || c1 <= 0) return 1;                        /* no cells: List.all of [] */
  const rmq_t *R = rmq_get(Lo, T->n[0], T->n[1], T->zlo);
  if (!R) {                                                /* the scan (tabScan itself) */
    for (int64_t s = 0; s < c0; s++) {
      uint32_t i = r0 ? cell_of(a0, s, T->n[0]) : (uint32_t)s;
      for (int64_t u = 0; u < c1; u++) {
        uint32_t j = r1 ? cell_of(a1, u, T->n[1]) : (uint32_t)u;
        if (!cell_ok(T, whi, i, j)) return 0;
      }
    }
    return 1;
  }
  if (whi <= T->zlo) return 1;                             /* every cell: not NaN, w <= zlo */
  uint32_t n0 = T->n[0], n1 = T->n[1];
  int whole1 = c1 >= (int64_t)n1;
  uint32_t j0 = whole1 ? 0 : cell_of(a1, 0, n1);
  uint32_t rows = c0 >= (int64_t)n0 ? n0 : (uint32_t)c0;
  for (uint32_t s = 0; s < rows; s++) {
    uint32_t i = (r0 && c0 < (int64_t)n0) ? cell_of(a0, s, n0) : s;
    double m;
    if (whole1) m = R->rowmin[i];
    else if ((int64_t)j0 + c1 <= (int64_t)n1) m = rmq_row(R, i, j0, (uint32_t)(j0 + c1 - 1));
    else {
      double a = rmq_row(R, i, j0, n1 - 1), b = rmq_row(R, i, 0, (uint32_t)(j0 + c1 - 1 - n1));
      m = a < b ? a : b;
    }
    if (!(whi <= m)) return 0;
  }
  return 1;
}

/* tabOK P Ts t env */
static int tab_leaf(const xctx_t *X, st_t *S, uint32_t t) {
  if (t >= X->ntab) return 0;
  const xtab_t *A = &X->tab[t];
  if (A->tab >= X->ntbl) return 0;
  const xtbl_t *T = &X->tbl[A->tab];
  if (!eval_x(S, &A->t, A->top)) return 0;
  const iv *R = S->reg;
  double whi = R[A->o[0]].hi;
  int64_t a0 = 0, b0 = 0, a1 = 0, b1 = 0;
  int r0 = axis_range(T, 0, R[A->o[1]], R[A->o[2]], R[A->o[3]], A->g0, &a0, &b0);
  int r1 = axis_range(T, 1, R[A->o[4]], R[A->o[5]], R[A->o[6]], A->g1, &a1, &b1);
  return tab_query(T, T->Lo, whi, r0, a0, b0, r1, a1, b1);
}

/* wip-n6-fine: XRef.find (binary search, fuel 64; a record matches only with exactly the key) */
static inline uint32_t hex4(const char *p) {
  uint32_t u = 0;
  for (int t = 0; t < 4; t++) u = (u << 4) | (uint32_t)hexd(p[t]);
  return u;
}
static int64_t fine_find(const xtbl_t *T, uint32_t ci, uint32_t cj) {
  size_t rl = 8 + 16 * (size_t)T->sub * T->sub;
  uint64_t lo = 0, hi = T->nrec;
  for (int f = 0; f < 64; f++) {
    if (!(lo < hi)) return -1;
    uint64_t m = (lo + hi) / 2;
    const char *p = T->D + rl * m;
    uint32_t a = hex4(p), b = hex4(p + 4);
    if (a == ci && b == cj) return (int64_t)m;
    if (a < ci || (a == ci && b < cj)) lo = m + 1; else hi = m;
  }
  return -1;
}
/* fineBits: the refined entry, or the coarse L(I div sub, J div sub) */
static double fine_entry(const xtbl_t *T, uint32_t I, uint32_t J) {
  uint32_t s = T->sub, ci = I / s, cj = J / s;
  int64_t k = fine_find(T, ci, cj);
  if (k >= 0) return entry_of(T->D + (8 + 16 * (size_t)s * s) * (size_t)k + 8, (size_t)(I % s) * s + J % s);
  return entry_of(T->L, (size_t)ci * T->n[1] + cj);
}
/* fineOK P Ts t env: tabLeafCoreF on the fine grid (a direct scan) */
static int fine_leaf(const xctx_t *X, st_t *S, uint32_t t) {
  if (t >= X->ntab) return 0;
  const xtab_t *A = &X->tab[t];
  if (A->tab >= X->ntbl) return 0;
  const xtbl_t *T = &X->tbl[A->tab];
  if (!T->ref) return 0;
  if (!eval_x(S, &A->t, A->top)) return 0;
  xtbl_t Fv = *T;
  for (int e = 0; e < 2; e++) { Fv.n[e] = T->fn[e]; Fv.hlo[e] = T->fhlo[e]; Fv.hhi[e] = T->fhhi[e]; }
  const iv *R = S->reg;
  double whi = R[A->o[0]].hi;
  int64_t a0 = 0, b0 = 0, a1 = 0, b1 = 0;
  int r0 = axis_range(&Fv, 0, R[A->o[1]], R[A->o[2]], R[A->o[3]], A->g0, &a0, &b0);
  int r1 = axis_range(&Fv, 1, R[A->o[4]], R[A->o[5]], R[A->o[6]], A->g1, &a1, &b1);
  int64_t c0 = r0 ? b0 - a0 + 1 : (int64_t)Fv.n[0];
  int64_t c1 = r1 ? b1 - a1 + 1 : (int64_t)Fv.n[1];
  if (c0 <= 0 || c1 <= 0) return 1;
  double zlo = T->zlo;
  for (int64_t s = 0; s < c0; s++) {
    uint32_t I = r0 ? cell_of(a0, s, Fv.n[0]) : (uint32_t)s;
    for (int64_t u = 0; u < c1; u++) {
      uint32_t J = r1 ? cell_of(a1, u, Fv.n[1]) : (uint32_t)u;
      double x = fine_entry(T, I, J);
      if (isnan(x)) return 0;
      if (!(whi <= zlo || (zlo < x && whi <= x))) return 0;
    }
  }
  return 1;
}

/* famOK P f r env (rows already checked by xData) */
static int fam_leaf(const xctx_t *X, st_t *S, uint32_t f, uint32_t r) {
  if (f >= X->nfam) return 0;
  const xfam_t *F = &X->fam[f];
  if (r >= F->K) return 0;
  uint32_t d = S->d;
  const double *row = F->rows + 2 * (size_t)r * F->c;
  for (uint32_t k = 0; k < F->c; k++) { S->env[d + k].lo = row[2 * k]; S->env[d + k].hi = row[2 * k + 1]; }
  S->d = d + F->c;
  int ok = 1;
  for (uint32_t a = 0; a < F->na && ok; a++) {
    const xfa_t *Q = &X->fa[F->a0 + a];
    if (!eval_x(S, &Q->t, Q->out)) { ok = 0; break; }
    S->upper = Q->upper; S->c = Q->c;
    ok = goal_ok(S, S->reg[Q->out]);
  }
  S->d = d;
  return ok;
}

/* readCut (X.lean): the fields v s [t i j] at S->pos; 1 and (v, p) with lo < p < hi, or 0 = bad */
static int read_cut(const xctx_t *X, st_t *S, uint32_t *v, double *p) {
  uint32_t vv = read_bits(S, S->wd);
  uint32_t sc = read_bits(S, 2);
  if (vv >= X->d) return 0;
  iv B = S->env[vv];
  double m = midF(B.lo, B.hi), q;
  if (sc == 3) {
    uint32_t t = read_bits(S, wOf(X->ntbl));
    if (t >= X->ntbl) return 0;
    const xtbl_t *T = &X->tbl[t];
    uint32_t i = read_bits(S, wOf(T->n[0]));
    uint32_t j = read_bits(S, wOf(T->n[1]));
    if (i >= T->n[0] || j >= T->n[1]) return 0;
    q = entry_of(T->L, (size_t)i * T->n[1] + j);
  } else q = sc == 0 ? midF(B.lo, m) : sc == 1 ? m : midF(m, B.hi);
  if (!(B.lo < q && q < B.hi)) return 0;
  *v = vv; *p = q;
  return 1;
}

/* the subtree of a monotonicity node of atom j (decXV, checked by checkV (some j)) */
static int walkXV(const xctx_t *X, st_t *S, uint32_t l, uint32_t j) {
  if (bit_at(S, S->pos)) {
    S->pos++;
    uint32_t i = xsplit(X, S, l);
    iv save = S->env[i];
    double m = midF(save.lo, save.hi);
    if (isnan(m)) return 0;
    S->env[i].hi = m;
    int ok = walkXV(X, S, l + 1, j);
    if (ok) { S->env[i].lo = m; S->env[i].hi = save.hi; ok = walkXV(X, S, l + 1, j); }
    S->env[i] = save;
    return ok;
  }
  int b1 = bit_at(S, S->pos + 1), b2 = bit_at(S, S->pos + 2);
  if (!b1 || !b2) {
    S->pos += 3;
    sel_atom(S, j);
    if (!b1) return b2 ? leaf_cen_ok(S) : leaf_nat_ok(S);
    return S->ord >= 2 ? leaf_q2_ok(S) : 0;
  }
  if (bit_at(S, S->pos + 3)) {                             /* 011111: cut, else bad */
    if (!bit_at(S, S->pos + 4) || !bit_at(S, S->pos + 5)) return 0;
    S->pos += 6;
    uint32_t v; double q;
    if (!read_cut(X, S, &v, &q)) return 0;
    iv save = S->env[v];
    S->env[v].hi = q;
    int ok = walkXV(X, S, l + 1, j);
    if (ok) { S->env[v].lo = q; S->env[v].hi = save.hi; ok = walkXV(X, S, l + 1, j); }
    S->env[v] = save;
    return ok;
  }
  S->pos += 4;
  uint32_t i = read_bits(S, S->wd);
  int inc = bit_at(S, S->pos); S->pos++;
  if (i >= S->ds) return 0;
  sel_atom(S, j);
  iv save = S->env[i];
  double pt = (inc == S->upper) ? save.hi : save.lo;
  if (!mono_ok(S, i, inc, pt)) return 0;
  S->env[i].lo = pt; S->env[i].hi = pt;
  int ok = walkXV(X, S, l, j);
  S->env[i] = save;
  return ok;
}

/* decX and checkX fused */
static int walkX(const xctx_t *X, st_t *S, uint32_t l) {
  if (bit_at(S, S->pos)) {
    S->pos++;
    uint32_t i = xsplit(X, S, l);
    iv save = S->env[i];
    double m = midF(save.lo, save.hi);
    if (isnan(m)) return 0;
    S->env[i].hi = m;
    int ok = walkX(X, S, l + 1);
    if (ok) { S->env[i].lo = m; S->env[i].hi = save.hi; ok = walkX(X, S, l + 1); }
    S->env[i] = save;
    return ok;
  }
  int b1 = bit_at(S, S->pos + 1), b2 = bit_at(S, S->pos + 2);
  if (X->autoleaf && b1 && !b2) {                          /* [D4] auto leaf (autoOK) */
    S->pos += 3;
    for (uint32_t j = 0; j < S->natoms; j++) { sel_atom(S, j); if (leaf_nat_ok(S)) return 1; }
    for (uint32_t t = 0; t < X->ntab; t++) if (tab_leaf(X, S, t)) return 1;
    return 0;
  }
  if (!b1 || !b2) {
    S->pos += 3;
    uint32_t j = read_bits(S, S->wk);
    if (j >= S->natoms) return 0;
    sel_atom(S, j);
    if (!b1) return b2 ? leaf_cen_ok(S) : leaf_nat_ok(S);
    return S->ord >= 2 ? leaf_q2_ok(S) : 0;
  }
  if (!bit_at(S, S->pos + 3)) {                            /* monotonicity node */
    S->pos += 4;
    uint32_t j = read_bits(S, S->wk);
    uint32_t i = read_bits(S, S->wd);
    int inc = bit_at(S, S->pos); S->pos++;
    if (j >= S->natoms || i >= S->ds) return 0;
    sel_atom(S, j);
    iv save = S->env[i];
    double pt = (inc == S->upper) ? save.hi : save.lo;
    if (!mono_ok(S, i, inc, pt)) return 0;
    S->env[i].lo = pt; S->env[i].hi = pt;
    int ok = walkXV(X, S, l, j);
    S->env[i] = save;
    return ok;
  }
  int b4 = bit_at(S, S->pos + 4);
  if (!b4) {
    S->pos += 5;
    uint32_t t = read_bits(S, X->wt);
    if (t + 1 == (1u << X->wt) && X->ntab < (1u << X->wt))   /* wip-n6-fine: 01110 E t */
      return fine_leaf(X, S, read_bits(S, X->wt));
    return tab_leaf(X, S, t);
  }
  int b5 = bit_at(S, S->pos + 5);
  S->pos += 6;
  if (b5) {                                                /* cut */
    uint32_t v; double q;
    if (!read_cut(X, S, &v, &q)) return 0;
    iv save = S->env[v];
    S->env[v].hi = q;
    int ok = walkX(X, S, l + 1);
    if (ok) { S->env[v].lo = q; S->env[v].hi = save.hi; ok = walkX(X, S, l + 1); }
    S->env[v] = save;
    return ok;
  }
  uint32_t f = read_bits(S, X->wf);
  uint32_t K = f < X->nfam ? X->fam[f].K : 0;
  uint32_t r = read_bits(S, wOf(K));
  return fam_leaf(X, S, f, r);
}

static int tape_ok(const uint32_t *code, uint32_t n, size_t nk, b_lean_obj_arg fns) {
  for (uint32_t k = 0; k < n; k++) {
    uint32_t op = code[3 * k], aa = code[3 * k + 1], b = code[3 * k + 2];
    if (op > 12) return 0;
    if (op == 1 && aa >= nk) return 0;
    if ((op >= 2 && op <= 12) && aa >= k) return 0;
    if (((op >= 2 && op <= 4) || op == 7 || op == 12) && b >= k) return 0;
    if (op == 9 && b >= lean_array_size(fns)) return 0;
  }
  return 1;
}

static int xtape_get(xtape_t *T, b_lean_obj_arg codes, b_lean_obj_arg kss, size_t idx, b_lean_obj_arg fns) {
  b_lean_obj_arg code = lean_array_get_core(codes, idx);
  size_t nb = lean_sarray_size(code);
  if (nb % 12 != 0 || nb == 0 || nb / 12 > RFG_MAXREG) return 0;
  T->n = (uint32_t)(nb / 12);
  T->code = (const uint32_t *)lean_sarray_cptr(code);
  b_lean_obj_arg ks = lean_array_get_core(kss, idx);
  T->nk = lean_sarray_size(ks) / 2;
  T->k = lean_float_array_cptr(ks);
  return tape_ok(T->code, T->n, T->nk, fns);
}

/* @[extern "rfg_check_x"] opaque checkTapeXExt (RealFPGridN6/X.lean) */
LEAN_EXPORT uint8_t rfg_check_x(b_lean_obj_arg codes, b_lean_obj_arg kss, b_lean_obj_arg outss,
                                b_lean_obj_arg condss, b_lean_obj_arg meta, b_lean_obj_arg qk,
                                b_lean_obj_arg xcodes, b_lean_obj_arg xks, b_lean_obj_arg xmeta,
                                b_lean_obj_arg xf, b_lean_obj_arg Ls, uint32_t l0,
                                b_lean_obj_arg hex, b_lean_obj_arg box, b_lean_obj_arg fns,
                                b_lean_obj_arg atan2fn) {
  static __thread st_t S;
  static __thread struct atom_s A[RFG_MAXATOMS];
  static __thread xctx_t X;
  const uint32_t one = 1;
  if (*(const uint8_t *)&one != 1) return 0;
  /* the extra metadata */
  size_t mlen = lean_sarray_size(xmeta);
  if (mlen % 4 != 0 || mlen < 32) return 0;
  const uint32_t *M = (const uint32_t *)lean_sarray_cptr(xmeta);
  size_t nm = mlen / 4, mp = 8;
  const double *F = lean_float_array_cptr(xf);
  size_t nf = lean_sarray_size(xf), fp = 0;
  uint32_t d = M[0];
  X.d = d; X.sr = M[1]; X.ntab = M[2]; X.ntbl = M[3]; X.nfam = M[4]; X.nfa = M[5]; X.nw = M[6]; X.autoleaf = M[7];
  if (d == 0 || d > RFG_MAXD || X.sr > 2 || X.ntab > RFX_MAXTAB || X.ntbl > RFX_MAXTBL ||
      X.nfam > RFX_MAXFAM || X.nfa > RFX_MAXFA || X.nw > d || X.autoleaf > 1) return 0;
  if (lean_sarray_size(box) != 2 * (size_t)d || l0 >= (1u << 20)) return 0;
  if (lean_array_size(xcodes) != (size_t)X.ntab + X.nfa || lean_array_size(xks) != lean_array_size(xcodes) ||
      lean_array_size(Ls) < X.ntbl) return 0;
  if (nm < mp + 2 * (size_t)X.nw + 10 * (size_t)X.ntab + 2 * (size_t)X.ntbl + 4 * (size_t)X.nfam + 4 * (size_t)X.nfa) return 0;
  if (nf < (size_t)X.nw + 5 * (size_t)X.ntbl) return 0;
  for (uint32_t i = 0; i < X.nw; i++) {
    X.kind[i] = (unsigned char)M[mp]; X.g[i] = M[mp + 1]; mp += 2;
    if (X.kind[i] > 1) return 0;
    X.w[i] = F[fp++];
  }
  for (uint32_t t = 0; t < X.ntab; t++) {
    xtab_t *T = &X.tab[t];
    if (!xtape_get(&T->t, xcodes, xks, t, fns)) return 0;
    T->top = 0;
    for (int e = 0; e < 7; e++) {
      T->o[e] = M[mp + e];
      if (T->o[e] >= T->t.n) return 0;
      if (T->o[e] > T->top) T->top = T->o[e];
    }
    T->tab = M[mp + 7]; T->g0 = M[mp + 8]; T->g1 = M[mp + 9]; mp += 10;
  }
  for (uint32_t b = 0; b < X.ntbl; b++) {
    xtbl_t *T = &X.tbl[b];
    T->n[0] = M[mp]; T->n[1] = M[mp + 1]; mp += 2;
    T->hlo[0] = F[fp]; T->hhi[0] = F[fp + 1]; T->hlo[1] = F[fp + 2]; T->hhi[1] = F[fp + 3];
    T->zlo = F[fp + 4]; fp += 5;
    b_lean_obj_arg Lo = lean_array_get_core(Ls, b);
    if (T->n[0] == 0 || T->n[1] == 0 ||
        lean_string_size(Lo) - 1 != 16 * (size_t)T->n[0] * T->n[1]) return 0;
    T->L = lean_string_cstr(Lo); T->Lo = Lo;
  }
  for (uint32_t f = 0; f < X.nfam; f++) {
    xfam_t *Q = &X.fam[f];
    Q->c = M[mp]; Q->K = M[mp + 1]; Q->a0 = M[mp + 2]; Q->na = M[mp + 3]; mp += 4;
    if (d + Q->c > RFG_MAXD || (size_t)Q->a0 + Q->na > X.nfa) return 0;
    size_t need = 2 * (size_t)Q->K * Q->c;
    if (fp + need > nf) return 0;
    Q->rows = F + fp; fp += need;
  }
  for (uint32_t a = 0; a < X.nfa; a++) {
    xfa_t *Q = &X.fa[a];
    if (!xtape_get(&Q->t, xcodes, xks, X.ntab + a, fns)) return 0;
    Q->out = M[mp]; Q->upper = M[mp + 1] != 0; Q->c = (uint64_t)M[mp + 2] | ((uint64_t)M[mp + 3] << 32);
    if (Q->out >= Q->t.n || M[mp + 1] > 1) return 0;
    mp += 4;
  }
  /* wip-n6-fine: refinements (per table: has, sub, n0, n1, records; 4 floats; D strings after the L's) */
  if (nm < mp + 5 * (size_t)X.ntbl || nf < fp + 4 * (size_t)X.ntbl) return 0;
  size_t nref = 0;
  for (uint32_t b = 0; b < X.ntbl; b++) {
    xtbl_t *T = &X.tbl[b];
    T->ref = M[mp]; T->sub = M[mp + 1]; T->fn[0] = M[mp + 2]; T->fn[1] = M[mp + 3]; T->nrec = M[mp + 4]; mp += 5;
    T->fhlo[0] = F[fp]; T->fhhi[0] = F[fp + 1]; T->fhlo[1] = F[fp + 2]; T->fhhi[1] = F[fp + 3]; fp += 4;
    T->D = NULL;
    if (T->ref > 1) return 0;
    if (T->ref) {
      if (T->sub == 0 || T->sub > 16 || (uint64_t)T->fn[0] != (uint64_t)T->sub * T->n[0] ||
          (uint64_t)T->fn[1] != (uint64_t)T->sub * T->n[1] || T->nrec >= (1u << 31)) return 0;
      if ((size_t)X.ntbl + nref >= lean_array_size(Ls)) return 0;
      b_lean_obj_arg Do = lean_array_get_core(Ls, X.ntbl + nref); nref++;
      if (lean_string_size(Do) - 1 != (8 + 16 * (size_t)T->sub * T->sub) * (size_t)T->nrec) return 0;
      T->D = lean_string_cstr(Do);
    }
  }
  if (lean_array_size(Ls) != (size_t)X.ntbl + nref) return 0;
  X.wt = wOf(X.ntab); X.wf = wOf(X.nfam);
  /* the plain atoms, as check_v_common */
  size_t na = lean_array_size(codes);
  if (na > RFG_MAXATOMS || lean_array_size(kss) != na || lean_array_size(outss) != na ||
      lean_array_size(condss) != na || lean_sarray_size(meta) != 20 * na) return 0;
  const uint32_t nv = d;
  const uint32_t *PM = (const uint32_t *)lean_sarray_cptr(meta);
  int anyq2 = 0;
  for (size_t a = 0; a < na; a++) {
    int q2 = PM[5 * a + 4] >= 2;
    anyq2 |= q2;
    struct atom_s *Y = &A[a];
    xtape_t T;
    if (!xtape_get(&T, codes, kss, a, fns)) return 0;
    Y->code = T.code; Y->n = T.n; Y->k = T.k; Y->nk = T.nk;
    b_lean_obj_arg outs = lean_array_get_core(outss, a);
    size_t no = q2 ? 1 + (size_t)nv + (size_t)nv * nv : (size_t)nv + 1;
    if (lean_sarray_size(outs) != 4 * no) return 0;
    Y->outs = (const uint32_t *)lean_sarray_cptr(outs);
    for (size_t j = 0; j < no; j++) if (Y->outs[j] >= Y->n) return 0;
    b_lean_obj_arg conds = lean_array_get_core(condss, a);
    size_t cb = lean_sarray_size(conds);
    if (cb % 8 != 0) return 0;
    Y->ncondAll = (uint32_t)(cb / 8);
    Y->ncond = PM[5 * a + 3];
    if (Y->ncond > Y->ncondAll) return 0;
    if (!q2 && Y->ncond != Y->ncondAll) return 0;
    Y->conds = (const uint32_t *)lean_sarray_cptr(conds);
    for (uint32_t j = 0; j < Y->ncondAll; j++) if (Y->conds[2 * j] > 2 || Y->conds[2 * j + 1] >= Y->n) return 0;
    if (PM[5 * a] > 1) return 0;
    Y->upper = PM[5 * a] != 0;
    Y->c = (uint64_t)PM[5 * a + 1] | ((uint64_t)PM[5 * a + 2] << 32);
    Y->ord = PM[5 * a + 4];
  }
  memset(&S, 0, offsetof(st_t, env));
  S.fmt2 = 1;
  S.qk = NULL;
  if (anyq2) {
    if (lean_sarray_size(qk) != 6) return 0;
    S.qk = lean_float_array_cptr(qk);
  }
  S.atoms = A; S.natoms = (uint32_t)na;
  S.nreg = 1;
  for (size_t a = 0; a < na; a++) if (A[a].n > S.nreg) S.nreg = A[a].n;
  for (uint32_t t = 0; t < X.ntab; t++) if (X.tab[t].t.n > S.nreg) S.nreg = X.tab[t].t.n;
  for (uint32_t a = 0; a < X.nfa; a++) if (X.fa[a].t.n > S.nreg) S.nreg = X.fa[a].t.n;
  if (!(S.reg = reg_buf(S.nreg))) return 0;
  S.wk = wOf((uint32_t)na); S.wd = wOf(d);
  S.fns = (lean_object *)fns; S.atan2fn = (lean_object *)atan2fn;
  S.d = nv; S.ds = d; S.sr = X.sr == 1 ? 1 : 0;
  S.s = (const uint8_t *)lean_string_cstr(hex);
  S.slen = lean_string_size(hex) - 1;
  const double *bx = lean_float_array_cptr(box);
  for (uint32_t j = 0; j < nv; j++) { S.env[j].lo = bx[2 * j]; S.env[j].hi = bx[2 * j + 1]; }
  S.pos = 0;
  for (size_t a = 0; a < na; a++) for (uint32_t i = 0; i < RFG_MAXD; i++) A[a].cenReg[i] = NULL;
  for (size_t a = 0; a < na; a++)
    if (!cen_lists(&A[a], nv)) { cen_free(A, na, nv); return 0; }
  int ok = walkX(&X, &S, l0);
  cen_free(A, na, nv);
  return (uint8_t)ok;
}

/* Test entry (RealFPGridN6/X.lean, tabQueryExt): tab_query on the table (L, n0, n1, zlo), the
   same function the tab leaf uses. a_e, b_e are two's complement 64-bit. */
LEAN_EXPORT uint8_t rfg_x_tabq(b_lean_obj_arg Lo, uint32_t n0, uint32_t n1, double zlo, double whi,
                               uint8_t r0, uint64_t a0, uint64_t b0, uint8_t r1, uint64_t a1, uint64_t b1) {
  if (n0 == 0 || n1 == 0 || lean_string_size(Lo) - 1 != 16 * (size_t)n0 * n1) return 0;
  xtbl_t T; memset(&T, 0, sizeof T);
  T.n[0] = n0; T.n[1] = n1; T.zlo = zlo; T.L = lean_string_cstr(Lo); T.Lo = Lo;
  return (uint8_t)tab_query(&T, Lo, whi, r0, (int64_t)a0, (int64_t)b0, r1, (int64_t)a1, (int64_t)b1);
}
