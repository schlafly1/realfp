/* The extended format-5 checker rfg_check_w (docs/wleaf.md).

   TRUSTED (under native_decide): rfg_check_w computes
     checkW P Ts (decodeW P Ts l0 hex env) env                   (RealFPGridX/W.lean)
   when checkGridWTImpl calls it with the data wData P Ts (after Ts.all XTab.ok, P.valid and
   env.length = P.d): xData of the format-5 view with all d variables and the atoms cAtoms (the
   slots, a placeholder for each conjunctive atom, then every component), and wmeta (u32):
     ds, wleaf, xcut, nslots, natoms, zero-goal bits (lo32, hi32)
     nslots x (kind, first, r)        kind 1: conjunctive, components at atoms nslots + first ..
     natoms x (cb lo32, cb hi32, cb lo32, cb hi32)        the atom's goal pattern cb (the point C_m)

   grid_x.c (and through it grid_tape.c) is included with every exported entry point renamed, so
   rfg_check_x and its code are unchanged and reused (tab, fine, fam leaves, cut fields, split
   rules). New here: the decoder walkW / walkWV (conjunctive leaves, the weighted leaf after the
   fam prefix when wleaf = 1, explicit cut points when xcut = 1, ds split variables) and the
   weighted-leaf rule w_core (wCore in W.lean: the same interval operations in the same order). */

#define rfx_unused_rfg_check rfw_unused_rfg_check
#define rfx_unused_rfg_check_tm rfw_unused_rfg_check_tm
#define rfx_unused_rfg_check_q2 rfw_unused_rfg_check_q2
#define rfx_unused_rfg_check_v rfw_unused_rfg_check_v
#define rfx_unused_rfg_gpu_check_v rfw_unused_rfg_gpu_check_v
#define rfg_check_x rfw_unused_rfg_check_x
#define rfg_x_tabq rfw_unused_rfg_x_tabq
#include "grid_x.c"
#undef rfg_check_x
#undef rfg_x_tabq

#define RFW_MAXATOMS 1024
#define RFW_MAXTERMS 32

typedef struct {
  const xctx_t *X;                 /* X->d = ds (split / cut variables) */
  uint32_t ds, wleaf, xcut, nslots, natoms;
  uint64_t zc;
  const uint32_t *slot;            /* nslots x (kind, first, r) */
  const uint32_t *cm;              /* natoms x 4 */
} wctx_t;

static inline uint32_t w_atom(const wctx_t *W, uint32_t j, uint32_t s) {
  const uint32_t *q = W->slot + 3 * j;
  return q[0] ? W->nslots + q[1] + s : j;
}

/* compOK a k env: 0 natural, 1 centred (ord >= 1), 2 second order (ord >= 2) */
static int comp_ok(st_t *S, uint32_t a, int k) {
  sel_atom(S, a);
  if (k == 0) return leaf_nat_ok(S);
  if (k == 1) return S->ord >= 1 && leaf_cen_ok(S);
  return S->ord >= 2 && leaf_q2_ok(S);
}
static int guard_ok(st_t *S, uint32_t a) {
  return comp_ok(S, a, 0) || comp_ok(S, a, 1) || comp_ok(S, a, 2);
}
/* conjOK P j k env */
static int conj_ok(const wctx_t *W, st_t *S, uint32_t j, int k) {
  const uint32_t *q = W->slot + 3 * j;
  for (uint32_t i = 0; i < q[2]; i++) if (!comp_ok(S, W->nslots + q[1] + i, k)) return 0;
  return 1;
}
/* autoOKW */
static int auto_w(const wctx_t *W, st_t *S) {
  for (uint32_t j = 0; j < W->nslots; j++) {
    if (W->slot[3 * j]) { if (conj_ok(W, S, j, 0)) return 1; }
    else { sel_atom(S, j); if (leaf_nat_ok(S)) return 1; }
  }
  for (uint32_t t = 0; t < W->X->ntab; t++) if (tab_leaf(W->X, S, t)) return 1;
  return 0;
}

static inline int cond_list_ok(const st_t *S, uint32_t nc) {
  for (uint32_t j = 0; j < nc; j++) {
    uint32_t kind = S->conds[2 * j];
    iv X = S->reg[S->conds[2 * j + 1]];
    if (!(kind == 0 ? posK_iv(X) : kind == 1 ? nzK_iv(X) : 0)) return 0;
  }
  return 1;
}

/* wCore o ws env: aidx[m] the slack atoms, sw[m] the signed weights */
static int w_core(const wctx_t *W, st_t *S, int o, uint32_t M, const uint32_t *aidx, const double *sw) {
  const uint32_t n = S->d;
  iv save[RFG_MAXD], P[RFG_MAXD];
  memcpy(save, S->env, sizeof(iv) * n);
  /* slacks: ord, domConds (o = 1: also those of every d_k e) on the box */
  for (uint32_t m = 0; m < M; m++) {
    sel_atom(S, aidx[m]);
    if (S->ord < (o ? 2u : 1u)) return 0;
    if (!eval_tape(S, S->n - 1)) return 0;
    if (!cond_list_ok(S, o ? S->ncondAll : S->ncond)) return 0;
    const uint32_t *cw = W->cm + 4 * (size_t)aidx[m];
    uint64_t cbb = (uint64_t)cw[0] | ((uint64_t)cw[1] << 32);
    if (kf_isnan(cbb) || kf_isinf(cbb)) return 0;   /* a.g <cb,cb> && cenOKF [cbPt a] (.rat 0) 0 cb */
  }
  /* cenOKF env (.rat 0) k (centreBits env_k) */
  for (uint32_t k = 0; k < n; k++) {
    iv X = save[k];
    double c = (X.lo < X.hi) ? midF(X.lo, X.hi) : X.lo;
    uint64_t mb = bits(c), xl = bits(X.lo), xh = bits(X.hi);
    if (!(!kf_isnan(mb) && !kf_isinf(mb) && !kf_isnan(xl) && !kf_isnan(xh) &&
          kf_le(xl, mb) && kf_le(mb, xh))) return 0;
    P[k].lo = c; P[k].hi = c;
  }
  const iv q0 = {S->qk[0], S->qk[1]}, qh = {S->qk[4], S->qk[5]};
  iv V = q0, G[RFG_MAXD], H[RFG_MAXD * RFG_MAXD];
  for (uint32_t k = 0; k < n; k++) G[k] = q0;
  if (o) for (uint32_t t = 0; t < n * n; t++) H[t] = q0;
  /* sumQ is right-nested: accumulate from the last term */
  for (uint32_t m = M; m-- > 0;) {
    sel_atom(S, aidx[m]);
    iv w = {sw[m], sw[m]};
    const uint32_t *cw = W->cm + 4 * (size_t)aidx[m];
    iv C = {D_of((uint64_t)cw[0] | ((uint64_t)cw[1] << 32)), D_of((uint64_t)cw[2] | ((uint64_t)cw[3] << 32))};
    /* on the box: o = 0 the gradient, o = 1 the Hessian */
    memcpy(S->env, save, sizeof(iv) * n);
    if (!eval_tape(S, S->n - 1)) return 0;
    if (o) {
      for (uint32_t t = 0; t < n * n; t++) H[t] = iv_add(iv_mul(w, S->reg[S->outs[1 + n + t]]), H[t]);
    } else {
      for (uint32_t k = 0; k < n; k++) G[k] = iv_add(iv_mul(w, S->reg[S->outs[1 + k]]), G[k]);
    }
    /* at the centre: the value (o = 1: and the gradient) */
    memcpy(S->env, P, sizeof(iv) * n);
    uint32_t top = S->outs[0];
    if (o) for (uint32_t k = 1; k <= n; k++) if (S->outs[k] > top) top = S->outs[k];
    int ok = eval_tape(S, top);
    memcpy(S->env, save, sizeof(iv) * n);
    if (!ok) return 0;
    V = iv_add(iv_mul(w, iv_sub(S->reg[S->outs[0]], C)), V);
    if (o) for (uint32_t k = 0; k < n; k++) G[k] = iv_add(iv_mul(w, S->reg[S->outs[1 + k]]), G[k]);
  }
  iv D[RFG_MAXD];
  for (uint32_t k = 0; k < n; k++) D[k] = iv_sub(save[k], P[k]);
  iv lin = q0;
  for (uint32_t k = n; k-- > 0;) lin = iv_add(iv_mul(G[k], D[k]), lin);
  iv U = iv_add(V, lin);
  if (o) {
    iv quad = q0;
    for (uint32_t k = n; k-- > 0;) {
      iv row = q0;
      for (uint32_t l = n; l-- > 0;) {
        iv h = H[k * n + l];
        iv T = (k == l) ? iv_mul(h, iv_pown(D[k], 2)) : iv_mul(iv_mul(h, D[k]), D[l]);
        row = iv_add(T, row);
      }
      quad = iv_add(row, quad);
    }
    U = iv_add(U, iv_mul(qh, quad));
  }
  S->upper = 1; S->c = W->zc;
  return goal_ok(S, U);
}

/* readCutW */
static int read_cut_w(const wctx_t *W, st_t *S, uint32_t *v, double *p) {
  const xctx_t *X = W->X;
  if (!W->xcut) return read_cut(X, S, v, p);
  uint32_t vv = read_bits(S, S->wd);
  uint32_t sc = read_bits(S, 2);
  if (vv >= X->d) return 0;
  iv B = S->env[vv];
  double m = midF(B.lo, B.hi), q;
  if (sc == 3) {
    int expl = bit_at(S, S->pos); S->pos++;
    if (expl) {
      uint64_t hi = read_bits(S, 32), lo = read_bits(S, 32);
      q = D_of((hi << 32) | lo);
    } else {
      uint32_t t = read_bits(S, wOf(X->ntbl));
      if (t >= X->ntbl) return 0;
      const xtbl_t *T = &X->tbl[t];
      uint32_t i = read_bits(S, wOf(T->n[0]));
      uint32_t j = read_bits(S, wOf(T->n[1]));
      if (i >= T->n[0] || j >= T->n[1]) return 0;
      q = entry_of(T->L, (size_t)i * T->n[1] + j);
    }
  } else q = sc == 0 ? midF(B.lo, m) : sc == 1 ? m : midF(m, B.hi);
  if (!(B.lo < q && q < B.hi)) return 0;
  *v = vv; *p = q;
  return 1;
}

/* decWV, checked by checkV (some j) */
static int walkWV(const wctx_t *W, st_t *S, uint32_t l, uint32_t j) {
  const xctx_t *X = W->X;
  if (bit_at(S, S->pos)) {
    S->pos++;
    uint32_t i = xsplit(X, S, l);
    iv save = S->env[i];
    double m = midF(save.lo, save.hi);
    if (isnan(m)) return 0;
    S->env[i].hi = m;
    int ok = walkWV(W, S, l + 1, j);
    if (ok) { S->env[i].lo = m; S->env[i].hi = save.hi; ok = walkWV(W, S, l + 1, j); }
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
  if (bit_at(S, S->pos + 3)) {
    if (!bit_at(S, S->pos + 4) || !bit_at(S, S->pos + 5)) return 0;
    S->pos += 6;
    uint32_t v; double q;
    if (!read_cut_w(W, S, &v, &q)) return 0;
    iv save = S->env[v];
    S->env[v].hi = q;
    int ok = walkWV(W, S, l + 1, j);
    if (ok) { S->env[v].lo = q; S->env[v].hi = save.hi; ok = walkWV(W, S, l + 1, j); }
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
  int ok = walkWV(W, S, l, j);
  S->env[i] = save;
  return ok;
}

/* decW and checkW fused */
static int walkW(const wctx_t *W, st_t *S, uint32_t l) {
  const xctx_t *X = W->X;
  if (bit_at(S, S->pos)) {
    S->pos++;
    uint32_t i = xsplit(X, S, l);
    iv save = S->env[i];
    double m = midF(save.lo, save.hi);
    if (isnan(m)) return 0;
    S->env[i].hi = m;
    int ok = walkW(W, S, l + 1);
    if (ok) { S->env[i].lo = m; S->env[i].hi = save.hi; ok = walkW(W, S, l + 1); }
    S->env[i] = save;
    return ok;
  }
  int b1 = bit_at(S, S->pos + 1), b2 = bit_at(S, S->pos + 2);
  if (X->autoleaf && b1 && !b2) { S->pos += 3; return auto_w(W, S); }
  if (!b1 || !b2) {
    S->pos += 3;
    uint32_t j = read_bits(S, S->wk);
    if (j >= W->nslots) return 0;
    if (W->slot[3 * j]) return conj_ok(W, S, j, !b1 ? (b2 ? 1 : 0) : 2);
    sel_atom(S, j);
    if (!b1) return b2 ? leaf_cen_ok(S) : leaf_nat_ok(S);
    return S->ord >= 2 ? leaf_q2_ok(S) : 0;
  }
  if (!bit_at(S, S->pos + 3)) {                            /* monotonicity node */
    S->pos += 4;
    uint32_t j = read_bits(S, S->wk);
    uint32_t i = read_bits(S, S->wd);
    int inc = bit_at(S, S->pos); S->pos++;
    if (j >= W->nslots || W->slot[3 * j] || i >= S->ds) return 0;
    sel_atom(S, j);
    iv save = S->env[i];
    double pt = (inc == S->upper) ? save.hi : save.lo;
    if (!mono_ok(S, i, inc, pt)) return 0;
    S->env[i].lo = pt; S->env[i].hi = pt;
    int ok = walkWV(W, S, l, j);
    S->env[i] = save;
    return ok;
  }
  int b4 = bit_at(S, S->pos + 4);
  if (!b4) {
    S->pos += 5;
    uint32_t t = read_bits(S, X->wt);
    if (t + 1 == (1u << X->wt) && X->ntab < (1u << X->wt))
      return fine_leaf(X, S, read_bits(S, X->wt));
    return tab_leaf(X, S, t);
  }
  int b5 = bit_at(S, S->pos + 5);
  if (!b5) {
    if (W->wleaf && bit_at(S, S->pos + 6)) {               /* weighted-combination leaf */
      int o = bit_at(S, S->pos + 7);
      S->pos += 8;
      uint32_t M = read_bits(S, 5) + 1;
      uint32_t aidx[RFW_MAXTERMS], js[RFW_MAXTERMS], ss[RFW_MAXTERMS];
      double sw[RFW_MAXTERMS];
      for (uint32_t m = 0; m < M; m++) {
        uint32_t j = read_bits(S, S->wk);
        if (j >= W->nslots) return 0;
        uint32_t r = W->slot[3 * j + 2];
        uint32_t s = read_bits(S, wOf(r));
        uint32_t e = read_bits(S, 6);
        uint32_t mm = read_bits(S, 16);
        if (s >= r || mm == 0) return 0;
        js[m] = j; ss[m] = s; aidx[m] = w_atom(W, j, s);
        double w = ldexp((double)mm, -(int)e);
        sw[m] = S->atoms[aidx[m]].upper ? w : -w;
      }
      for (uint32_t m = 0; m < M; m++) {
        const uint32_t *q = W->slot + 3 * js[m];
        if (!q[0]) continue;
        for (uint32_t i = 0; i < q[2]; i++)
          if (i != ss[m] && !guard_ok(S, W->nslots + q[1] + i)) return 0;
      }
      return w_core(W, S, o, M, aidx, sw);
    }
    S->pos += W->wleaf ? 7 : 6;
    uint32_t f = read_bits(S, X->wf);
    uint32_t K = f < X->nfam ? X->fam[f].K : 0;
    uint32_t r = read_bits(S, wOf(K));
    return fam_leaf(X, S, f, r);
  }
  S->pos += 6;                                             /* cut */
  uint32_t v; double q;
  if (!read_cut_w(W, S, &v, &q)) return 0;
  iv save = S->env[v];
  S->env[v].hi = q;
  int ok = walkW(W, S, l + 1);
  if (ok) { S->env[v].lo = q; S->env[v].hi = save.hi; ok = walkW(W, S, l + 1); }
  S->env[v] = save;
  return ok;
}

/* @[extern "rfg_check_w"] opaque checkTapeWExt (RealFPGridX/W.lean) */
LEAN_EXPORT uint8_t rfg_check_w(b_lean_obj_arg codes, b_lean_obj_arg kss, b_lean_obj_arg outss,
                                b_lean_obj_arg condss, b_lean_obj_arg meta, b_lean_obj_arg qk,
                                b_lean_obj_arg xcodes, b_lean_obj_arg xks, b_lean_obj_arg xmeta,
                                b_lean_obj_arg xf, b_lean_obj_arg Ls, b_lean_obj_arg wmeta, uint32_t l0,
                                b_lean_obj_arg hex, b_lean_obj_arg box, b_lean_obj_arg fns,
                                b_lean_obj_arg atan2fn) {
  static __thread st_t S;
  static __thread xctx_t X;
  const uint32_t one = 1;
  if (*(const uint8_t *)&one != 1) return 0;
  /* the format-5 metadata, as rfg_check_x (d = all variables) */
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
  /* the atoms (slots, then components), as rfg_check_x */
  size_t na = lean_array_size(codes);
  if (na == 0 || na > RFW_MAXATOMS || lean_array_size(kss) != na || lean_array_size(outss) != na ||
      lean_array_size(condss) != na || lean_sarray_size(meta) != 20 * na) return 0;
  /* wmeta */
  size_t wl = lean_sarray_size(wmeta);
  if (wl % 4 != 0 || wl < 28) return 0;
  const uint32_t *WM = (const uint32_t *)lean_sarray_cptr(wmeta);
  wctx_t W;
  W.X = &X; W.ds = WM[0]; W.wleaf = WM[1]; W.xcut = WM[2]; W.nslots = WM[3]; W.natoms = WM[4];
  W.zc = (uint64_t)WM[5] | ((uint64_t)WM[6] << 32);
  if (W.ds == 0 || W.ds > d || W.wleaf > 1 || W.xcut > 1 || W.natoms != na || W.nslots == 0 ||
      W.nslots > na) return 0;
  if (wl / 4 != 7 + 3 * (size_t)W.nslots + 4 * (size_t)na) return 0;
  W.slot = WM + 7;
  W.cm = WM + 7 + 3 * (size_t)W.nslots;
  for (uint32_t j = 0; j < W.nslots; j++) {
    const uint32_t *q = W.slot + 3 * j;
    if (q[0] > 1) return 0;
    if (q[0] == 0 ? q[2] != 1 : (q[2] == 0 || q[2] > 16 || (size_t)W.nslots + q[1] + q[2] > na)) return 0;
  }
  const uint32_t nv = d;
  const uint32_t *PM = (const uint32_t *)lean_sarray_cptr(meta);
  struct atom_s *A = (struct atom_s *)calloc(na, sizeof(struct atom_s));
  if (!A) rfg_oom("rfg_check_w");
  int ok = 0;
  for (size_t a = 0; a < na; a++) {
    int q2 = PM[5 * a + 4] >= 2;
    struct atom_s *Y = &A[a];
    xtape_t T;
    if (!xtape_get(&T, codes, kss, a, fns)) goto done;
    Y->code = T.code; Y->n = T.n; Y->k = T.k; Y->nk = T.nk;
    b_lean_obj_arg outs = lean_array_get_core(outss, a);
    size_t no = q2 ? 1 + (size_t)nv + (size_t)nv * nv : (size_t)nv + 1;
    if (lean_sarray_size(outs) != 4 * no) goto done;
    Y->outs = (const uint32_t *)lean_sarray_cptr(outs);
    for (size_t j = 0; j < no; j++) if (Y->outs[j] >= Y->n) goto done;
    b_lean_obj_arg conds = lean_array_get_core(condss, a);
    size_t cb = lean_sarray_size(conds);
    if (cb % 8 != 0) goto done;
    Y->ncondAll = (uint32_t)(cb / 8);
    Y->ncond = PM[5 * a + 3];
    if (Y->ncond > Y->ncondAll) goto done;
    if (!q2 && Y->ncond != Y->ncondAll) goto done;
    Y->conds = (const uint32_t *)lean_sarray_cptr(conds);
    for (uint32_t j = 0; j < Y->ncondAll; j++) if (Y->conds[2 * j] > 2 || Y->conds[2 * j + 1] >= Y->n) goto done;
    if (PM[5 * a] > 1) goto done;
    Y->upper = PM[5 * a] != 0;
    Y->c = (uint64_t)PM[5 * a + 1] | ((uint64_t)PM[5 * a + 2] << 32);
    Y->ord = PM[5 * a + 4];
  }
  memset(&S, 0, offsetof(st_t, env));
  S.fmt2 = 1;
  if (lean_sarray_size(qk) != 6) goto done;
  S.qk = lean_float_array_cptr(qk);
  S.atoms = A; S.natoms = (uint32_t)na;
  S.nreg = 1;
  for (size_t a = 0; a < na; a++) if (A[a].n > S.nreg) S.nreg = A[a].n;
  for (uint32_t t = 0; t < X.ntab; t++) if (X.tab[t].t.n > S.nreg) S.nreg = X.tab[t].t.n;
  for (uint32_t a = 0; a < X.nfa; a++) if (X.fa[a].t.n > S.nreg) S.nreg = X.fa[a].t.n;
  if (!(S.reg = reg_buf(S.nreg))) goto done;
  S.wk = wOf(W.nslots); S.wd = wOf(W.ds);
  S.fns = (lean_object *)fns; S.atan2fn = (lean_object *)atan2fn;
  S.d = nv; S.ds = W.ds; S.sr = X.sr == 1 ? 1 : 0;
  S.s = (const uint8_t *)lean_string_cstr(hex);
  S.slen = lean_string_size(hex) - 1;
  const double *bx = lean_float_array_cptr(box);
  for (uint32_t j = 0; j < nv; j++) { S.env[j].lo = bx[2 * j]; S.env[j].hi = bx[2 * j + 1]; }
  S.pos = 0;
  {
    int cl = 1;
    for (size_t a = 0; a < na && cl; a++) cl = cen_lists(&A[a], nv);
    if (cl) {
      X.d = W.ds;                                          /* split / cut variables */
      ok = walkW(&W, &S, l0);
    }
    cen_free(A, na, nv);
  }
done:
  free(A);
  return (uint8_t)ok;
}
