/* realfp-grid verify: file-based check of certificate files (docs/Campaign.md), in constant
   memory (the files are streamed; the tree walk keeps one box per level).

   realfp-grid verify FILE [--problem PROBLEM] [--replay] [--sealed] [-q]

   1. Integrity: the "# sha256" trailer and the FILE.sha256 sidecar (persist.hpp). Old files
      without a trailer are reported as unsealed (and rejected with --sealed).
   2. With --problem: the "# problem fnv" header must match the problem file, and the tree is
      decoded exactly as the Lean checker decodes it (split variable, binary64 midpoints, leaf
      kinds, atom indices, monotonicity faces), with counts of every node kind.
   3. With --replay: every leaf and monotonicity test is re-run with the tool's CPU arithmetic
      (the same tests as the checker; transcendental functions use libm widened by 4 ulp, so a
      replay can only be stricter than the checker, never looser).
   File kinds: single certificates (formats 1-4), split certificates (formats 1-3, `top` + `job`
   lines) and campaign chunk files (format 4, `top` + `job` / `open` records, campaign.cpp).
   Exit: 0 = valid and complete, 1 = valid but has open leaves, 3 = rejected, 2 = usage / IO.
   This is a fast pre-check only: the proofs are Lean's (`native_decide` on the C checker). */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <memory>
#include <string>
#include <vector>
#include "ops.hpp"
#include "grid.hpp"
#include "persist.hpp"
#include "verify.hpp"

static inline double midF_(double lo, double hi) { volatile double a = lo * 0.5, b = hi * 0.5; return a + b; }
static uint32_t wOf_(uint32_t n) { uint32_t w = 0; if (n <= 1) return 0; n -= 1; while (n) { w++; n >>= 1; } return w; }

/* buffered reader with tokens; '#' at the start of a line comments it out */
struct Rd {
  FILE *f = nullptr; int pk = -2; bool bol = true;
  explicit Rd(FILE *ff) : f(ff) {}
  int get() { int c; if (pk != -2) { c = pk; pk = -2; } else c = fgetc(f); return c; }
  void unget(int c) { pk = c; }
  /* next token (skips white space and comment lines); "" at end of file */
  std::string word() {
    for (;;) {
      int c = get();
      if (c == EOF) return "";
      if (c == '\n') { bol = true; continue; }
      if (c == ' ' || c == '\t' || c == '\r') { bol = false; continue; }
      if (c == '#' && bol) { while (c != '\n' && c != EOF) c = get(); bol = true; continue; }
      std::string w; bol = false;
      while (c != EOF && c != ' ' && c != '\t' && c != '\r' && c != '\n') { w.push_back((char)c); c = get(); }
      unget(c);
      return w;
    }
  }
  /* position at the start of the next token (for a HexIn) */
  bool skip_ws() {
    for (;;) {
      int c = get();
      if (c == EOF) return false;
      if (c == '\n') { bol = true; continue; }
      if (c == ' ' || c == '\t' || c == '\r') { bol = false; continue; }
      if (c == '#' && bol) { while (c != '\n' && c != EOF) c = get(); bol = true; continue; }
      unget(c); bol = false; return true;
    }
  }
};
/* bits of one hex token, as the checker reads them (missing bits = 0, non-hex digits = 0) */
struct HexIn {
  Rd &r; bool end = false; int v = 0, left = 0; uint64_t used = 0, digits = 0, extra = 0;
  explicit HexIn(Rd &rr) : r(rr) {}
  int bit() {
    if (!left) {
      if (end) { used++; return 0; }
      int c = r.get();
      if (c == EOF || c == ' ' || c == '\t' || c == '\r' || c == '\n') { r.unget(c); end = true; used++; return 0; }
      v = (c >= '0' && c <= '9') ? c - '0' : (c >= 'a' && c <= 'f') ? c - 'a' + 10 : 0;
      left = 4; digits++;
    }
    left--; used++;
    return (v >> left) & 1;
  }
  uint32_t num(uint32_t w) { uint32_t x = 0; for (uint32_t t = 0; t < w; t++) x = 2 * x + (uint32_t)bit(); return x; }
  /* consume the rest of the token; extra = whole hex digits after the tree's last one */
  void finish() {
    if (end) return;
    for (;;) {
      int c = r.get();
      if (c == EOF || c == ' ' || c == '\t' || c == '\r' || c == '\n') { r.unget(c); end = true; return; }
      extra++;
    }
  }
};

struct Walk {
  const VOpts &o; VStats &st;
  /* formats 1-3 */
  const Problem *P = nullptr; int lw = 1;
  /* format 4 */
  const Problem4 *P4 = nullptr; uint32_t d = 0, ds = 0, k = 0, wk = 0, wd = 0;   /* ds: split variables */
  std::vector<std::unique_ptr<AtomEval>> A; std::vector<IVT<double>> R;
  std::string why;
  Walk(const VOpts &oo, VStats &s) : o(oo), st(s) {}
  bool fail(const std::string &w, uint32_t l) { if (why.empty()) why = w + " (at depth " + std::to_string(l) + ")"; return false; }
  void depth(uint32_t l) { if ((int)l > st.maxDepth) st.maxDepth = (int)l; }
  /* formats 1-3 (decG / decT / decQ): split variable l % d */
  bool tree13_leaf(HexIn &h, uint32_t l, double *env) {
    int kind = 0;   /* 0 nat, 1 cen, 2 q2 */
    if (lw == 2) kind = h.bit();
    else if (lw == 3) { int b1 = h.bit(), b2 = h.bit(); if (b1 && b2) return fail("leaf code 11 (rejected by the checker)", l); kind = b1 ? 2 : b2; }
    st.leaves++; st.cen += kind == 1; st.q2 += kind == 2;
    if (o.replay) {
      bool ok = kind == 0 ? A[0]->nat(env, R.data()) : kind == 1 ? A[0]->cen(env, R.data()) : A[0]->q2(env, R.data());
      if (!ok) return fail("replay: leaf test fails", l);
    }
    return true;
  }
  bool tree13(HexIn &h, uint32_t l, double *env) {
    depth(l);
    if (h.bit()) {
      uint32_t i = l % P->d; double lo = env[2 * i], hi = env[2 * i + 1], m = midF_(lo, hi);
      if (m != m) return fail("NaN split point", l);
      st.splits++;
      env[2 * i + 1] = m; bool ok = tree13(h, l + 1, env); env[2 * i + 1] = hi;
      if (!ok) return false;
      env[2 * i] = m; ok = tree13(h, l + 1, env); env[2 * i] = lo;
      return ok;
    }
    return tree13_leaf(h, l, env);
  }
  uint32_t split_var(uint32_t l, const double *env) const { return rfg_split_var(P4 ? P4->sr : 0, ds, l, env); }
  /* format 4 (decV / checkV) */
  bool tree4_nonsplit(HexIn &h, int act, uint32_t l, double *env) {
    int b1 = h.bit(), b2 = h.bit();
    uint32_t j = act >= 0 ? (uint32_t)act : h.num(wk);
    if (!b1) {
      if (j >= k) return fail("atom index out of range", l);
      st.leaves++; st.cen += b2; st.perAtom[j]++;
      if (o.replay && !(b2 ? A[j]->cen(env, R.data()) : A[j]->nat(env, R.data()))) return fail("replay: leaf test fails", l);
      return true;
    }
    if (!b2) {
      if (j >= k) return fail("atom index out of range", l);
      if (P4->ord[j] < 2) return fail("second-order leaf for an atom with ord < 2", l);
      st.leaves++; st.q2++; st.perAtom[j]++;
      if (o.replay && !A[j]->q2(env, R.data())) return fail("replay: second-order leaf fails", l);
      return true;
    }
    uint32_t i = h.num(wd); int inc = h.bit();
    if (j >= k || i >= ds) return fail("monotonicity node out of range", l);
    st.mono++;
    const Problem &Q = P4->atoms[j];
    double pt = ((bool)inc == Q.upper) ? env[2 * i + 1] : env[2 * i];
    if (o.replay && !(A[j]->mono_ok(env, i, inc, R.data()) && isfinite(pt))) return fail("replay: monotonicity test fails", l);
    double sv0 = env[2 * i], sv1 = env[2 * i + 1];
    env[2 * i] = env[2 * i + 1] = pt;
    bool ok = tree4(h, (int)j, l, env);
    env[2 * i] = sv0; env[2 * i + 1] = sv1;
    return ok;
  }
  bool tree4(HexIn &h, int act, uint32_t l, double *env) {
    depth(l);
    if (h.bit()) {
      uint32_t i = split_var(l, env); double lo = env[2 * i], hi = env[2 * i + 1], m = midF_(lo, hi);
      if (m != m) return fail("NaN split point", l);
      st.splits++;
      env[2 * i + 1] = m; bool ok = tree4(h, act, l + 1, env); env[2 * i + 1] = hi;
      if (!ok) return false;
      env[2 * i] = m; ok = tree4(h, act, l + 1, env); env[2 * i] = lo;
      return ok;
    }
    return tree4_nonsplit(h, act, l, env);
  }
  /* structural skip of one subtree outside [begin, end) without replay or float arithmetic */
  bool skip_subtree(HexIn &h, bool firstBitZero) {
    if (!P4) {
      uint64_t pending = 1;
      bool first = true;
      while (pending) {
        pending--;
        int b = (first && firstBitZero) ? 0 : h.bit();
        first = false;
        if (b) {
          pending += 2;
        } else if (lw == 2) {
          (void)h.bit();
        } else if (lw == 3) {
          int b1 = h.bit(), b2 = h.bit();
          if (b1 && b2) return fail("leaf code 11 (rejected by the checker)", 0);
        }
      }
      return true;
    }
    std::vector<int> stk;
    stk.push_back(-1);
    bool first = true;
    while (!stk.empty()) {
      int act = stk.back(); stk.pop_back();
      int b = (first && firstBitZero) ? 0 : h.bit();
      first = false;
      if (b) {
        stk.push_back(act);
        stk.push_back(act);
      } else {
        int b1 = h.bit(), b2 = h.bit();
        uint32_t j = act >= 0 ? (uint32_t)act : h.num(wk);
        if (!b1) {
          if (j >= k) return fail("atom index out of range", 0);
        } else if (!b2) {
          if (j >= k) return fail("atom index out of range", 0);
          if (P4->ord[j] < 2) return fail("second-order leaf for an atom with ord < 2", 0);
        } else {
          uint32_t i = h.num(wd); (void)h.bit();
          if (j >= k || i >= ds) return fail("monotonicity node out of range", 0);
          stk.push_back((int)j);
        }
      }
    }
    return true;
  }
  /* frontier decomposition at depth o.depth: each node at depth K (and each non-split node at
     depth < K) is one subtree unit 0 .. M-1 partitioning the domain exactly once. */
  bool frontier(HexIn &h, uint32_t l, double *env) {
    depth(l);
    if (l == (uint32_t)o.depth) {
      uint64_t idx = st.subtreesTotal++;
      uint64_t startBit = h.used;
      bool inRange = !o.countSubtrees &&
                     (!o.hasBegin || idx >= (uint64_t)o.begin) &&
                     (!o.hasEnd || idx < (uint64_t)o.end);
      bool ok;
      if (inRange) {
        st.subtreesChecked++;
        ok = P4 ? tree4(h, -1, l, env) : tree13(h, l, env);
      } else {
        ok = skip_subtree(h, false);
      }
      if (!ok) return false;
      if (o.countSubtrees) st.subtrees.push_back({l, startBit, h.used - startBit});
      return true;
    }
    if (h.bit()) {
      uint32_t i = P4 ? split_var(l, env) : l % P->d;
      double lo = env[2 * i], hi = env[2 * i + 1], m = midF_(lo, hi);
      if (m != m) return fail("NaN split point", l);
      st.topSplits++;
      env[2 * i + 1] = m; bool ok = frontier(h, l + 1, env); env[2 * i + 1] = hi;
      if (!ok) return false;
      env[2 * i] = m; ok = frontier(h, l + 1, env); env[2 * i] = lo;
      return ok;
    }
    uint64_t idx = st.subtreesTotal++;
    uint64_t startBit = h.used - 1;
    bool inRange = !o.countSubtrees &&
                   (!o.hasBegin || idx >= (uint64_t)o.begin) &&
                   (!o.hasEnd || idx < (uint64_t)o.end);
    bool ok;
    if (inRange) {
      st.subtreesChecked++;
      ok = P4 ? tree4_nonsplit(h, -1, l, env) : tree13_leaf(h, l, env);
    } else {
      ok = skip_subtree(h, true);
    }
    if (!ok) return false;
    if (o.countSubtrees) st.subtrees.push_back({l, startBit, h.used - startBit});
    return true;
  }
};

/* walk one hex token (a whole tree or a sub-tree rooted at depth l0 on env) */
static bool walk_hex(Walk &W, Rd &r, uint32_t l0, double *env) {
  if (!r.skip_ws()) return W.fail("missing certificate", l0);
  HexIn h(r);
  bool ok = W.P4 ? W.tree4(h, -1, l0, env) : W.tree13(h, l0, env);
  h.finish();
  W.st.bits += h.used; W.st.hexDigits += h.digits + h.extra;
  if (h.used > 4 * h.digits) W.st.missingBits += h.used - 4 * h.digits;
  if (h.extra) W.st.extraDigits += h.extra;
  /* the checker reads missing bits as 0 (leaves), so a truncated hex can still decode; the tools
     always write every bit, so a tree that runs past the end is rejected here */
  if (ok && h.used > 4 * h.digits) return W.fail("the tree runs past the end of its hex (truncated?)", l0);
  return ok;
}

/* top tree of a container (split certificate or chunk): 1 = split (checker rule), 0 = the next
   record. rec(l, env) handles a record. */
template <class F>
static bool walk_top(Walk &W, HexIn &t, uint32_t l, double *env, std::string &path, F &rec) {
  W.depth(l);
  if (t.bit()) {
    uint32_t i = W.P4 ? W.split_var(l, env) : l % W.P->d;
    double lo = env[2 * i], hi = env[2 * i + 1], m = midF_(lo, hi);
    if (m != m) return W.fail("NaN split point in the top tree", l);
    W.st.topSplits++;
    path.push_back('0');
    env[2 * i + 1] = m; bool ok = walk_top(W, t, l + 1, env, path, rec); env[2 * i + 1] = hi;
    path.back() = '1';
    if (ok) { env[2 * i] = m; ok = walk_top(W, t, l + 1, env, path, rec); env[2 * i] = lo; }
    path.pop_back();
    return ok;
  }
  return rec(l, env, path);
}

static bool parse_bits(const std::string &s, double &x) {
  char *e = nullptr; unsigned long long u = strtoull(s.c_str(), &e, 16);
  if (s.empty() || !e || *e) return false;
  memcpy(&x, &u, 8); return true;
}

bool path_box(const Problem4 &P, const std::string &path, double *env, uint32_t &l, std::string &err) {
  uint32_t d = P.d, ds = P.ds ? P.ds : P.d;
  for (uint32_t j = 0; j < d; j++) { env[2 * j] = P.lo[j]; env[2 * j + 1] = P.hi[j]; }
  l = 0;
  for (char c : path) {
    if (c != '0' && c != '1') { err = "bad path"; return false; }
    uint32_t i = rfg_split_var(P.sr, ds, l, env);   /* the checker's rule (format 4c: widest) */
    double m = midF_(env[2 * i], env[2 * i + 1]);
    if (m != m) { err = "NaN split point on the path"; return false; }
    if (c == '0') env[2 * i + 1] = m; else env[2 * i] = m;
    l++;
  }
  return true;
}

int verify_file(const std::string &path, const VOpts &o, VStats &st, std::string &msg) {
  std::string sm;
  SealStatus s = check_sealed(path, o.sealed, sm);
  st.seal = s; st.sealMsg = sm;
  if (s == SEAL_MISSING) { msg = sm; return 2; }
  if (s == SEAL_BAD || (o.sealed && s != SEAL_OK)) { msg = "integrity: " + sm; return 3; }
  FILE *f = fopen(path.c_str(), "rb");
  if (!f) { msg = "cannot read " + path; return 2; }
  /* header comments */
  char line[4096]; std::string kind; int fmt = 0; std::string fnv;
  while (fgets(line, sizeof line, f)) {
    if (line[0] != '#') break;
    int v;
    if (sscanf(line, "# realfp-grid certificate v%d", &v) == 1) { kind = "cert"; fmt = v; }
    else if (sscanf(line, "# realfp-grid split certificate v%d", &v) == 1) { kind = "split"; fmt = v; }
    else if (sscanf(line, "# realfp-grid chunk v%d", &v) == 1) { kind = "chunk"; fmt = v; }
    else if (!strncmp(line, "# problem fnv ", 14)) { fnv = line + 14; while (!fnv.empty() && (fnv.back() == '\n' || fnv.back() == '\r' || fnv.back() == ' ')) fnv.pop_back(); }
  }
  st.kind = kind; st.fmt = fmt; st.fnv = fnv;
  if (kind.empty()) { fclose(f); msg = "no realfp-grid header (not a certificate file?)"; return 3; }
  if (!o.P && !o.P4) { fclose(f); msg = "integrity ok; give --problem to decode the tree"; return 0; }
  {
    char h[32]; snprintf(h, sizeof h, "%016llx", (unsigned long long)(o.P4 ? o.P4->fnv : o.P->fnv));
    /* the interval_grid tactic's cache key of a format-4 goal: FNV-1a of the problem text followed
       by "mono true" / "mono false" (RealFPGrid/Tactic.lean, proveDisj) */
    bool tacKey = false;
    if (o.P4 && fnv != h) {
      for (const char *suf : {"mono true", "mono false"}) {
        uint64_t x = o.P4->fnv;
        for (const char *c = suf; *c; c++) { x ^= (unsigned char)*c; x *= 1099511628211ull; }
        char g[32]; snprintf(g, sizeof g, "%016llx", (unsigned long long)x);
        if (fnv == g) tacKey = true;
      }
    }
    if (fnv != h && !tacKey) { fclose(f); msg = "problem fingerprint mismatch (certificate " + fnv + ", problem " + h + ")"; return 3; }
  }
  if ((fmt == 4) != (o.P4 != nullptr)) { fclose(f); msg = "format " + std::to_string(fmt) + " certificate, but the problem is version " + (o.P4 ? "4" : "1-3"); return 3; }
  if (!o.P4 && fmt != (o.P->fmt3 ? 3 : o.P->fmt2 ? 2 : 1)) { fclose(f); msg = "certificate format does not match the problem version"; return 3; }
  Walk W(o, st);
  double env[2 * RFG_MAXD];
  if (o.P4) {
    W.P4 = o.P4; W.d = o.P4->d; W.ds = o.P4->ds ? o.P4->ds : o.P4->d;
    W.k = (uint32_t)o.P4->atoms.size(); W.wk = wOf_(W.k); W.wd = wOf_(W.ds);
    st.perAtom.assign(W.k, 0);
    uint32_t nr = 1;
    if (o.replay) for (auto &a : o.P4->atoms) { W.A.emplace_back(make_atom_cpu(a)); nr = std::max(nr, W.A.back()->nregs()); }
    W.R.resize(nr);
    for (uint32_t j = 0; j < W.d; j++) { env[2 * j] = o.P4->lo[j]; env[2 * j + 1] = o.P4->hi[j]; }
  } else {
    W.P = o.P; W.lw = o.P->fmt3 ? 3 : o.P->fmt2 ? 2 : 1;
    if (o.replay) { W.A.emplace_back(make_atom_cpu(*o.P)); W.R.resize(W.A[0]->nregs()); }
    for (uint32_t j = 0; j < o.P->d; j++) { env[2 * j] = o.P->lo[j]; env[2 * j + 1] = o.P->hi[j]; }
  }
  rewind(f);
  Rd r(f);
  bool ok = true;
  int ret = 0;
  if (o.hasDepth && kind != "cert") {
    fclose(f);
    msg = "subtree slicing (--depth/--begin/--end/--count-subtrees) requires a single certificate, got " + kind;
    return 2;
  }
  if (kind == "cert") {
    if (o.hasDepth) {
      if (!r.skip_ws()) {
        ok = W.fail("missing certificate", 0);
      } else {
        HexIn h(r);
        ok = W.frontier(h, 0, env);
        h.finish();
        st.bits += h.used; st.hexDigits += h.digits + h.extra;
        if (h.used > 4 * h.digits) st.missingBits += h.used - 4 * h.digits;
        if (h.extra) st.extraDigits += h.extra;
        if (ok && h.used > 4 * h.digits) ok = W.fail("the tree runs past the end of its hex (truncated?)", 0);
      }
      if (ok && r.word() != "") ok = W.fail("extra data after the certificate", 0);
      if (ok && !o.countSubtrees) {
        uint64_t M = st.subtreesTotal;
        uint64_t b = o.hasBegin ? (uint64_t)o.begin : 0;
        uint64_t e = o.hasEnd ? (uint64_t)o.end : M;
        if (b >= M) ok = W.fail("--begin " + std::to_string(b) + " out of range (only " + std::to_string(M) + " subtrees at depth " + std::to_string(o.depth) + ")", 0);
        else if (e > M) ok = W.fail("--end " + std::to_string(e) + " out of range (only " + std::to_string(M) + " subtrees at depth " + std::to_string(o.depth) + ")", 0);
        else if (b >= e) ok = W.fail("empty subtree range [" + std::to_string(b) + ", " + std::to_string(e) + ")", 0);
      }
    } else {
      ok = walk_hex(W, r, 0, env);
      if (ok && r.word() != "") ok = W.fail("extra data after the certificate", 0);
    }
  } else {
    /* containers: the top line, then records read by a second reader */
    uint32_t l0 = 0;
    std::string w = r.word();
    if (kind == "chunk") {
      /* root <path> : the chunk's root, a path of the checker's splits from the problem box */
      if (w != "root") { fclose(f); msg = "chunk: expected root"; return 3; }
      std::string p = r.word(); if (p == "-") p = "";
      std::string err;
      if (!path_box(*o.P4, p, env, l0, err)) { fclose(f); msg = "chunk: " + err; return 3; }
      st.root = p;
      /* box lines (2d words) must equal the box of the path */
      if (r.word() != "box") { fclose(f); msg = "chunk: expected box"; return 3; }
      for (uint32_t j = 0; j < 2 * o.P4->d; j++) {
        double x; if (!parse_bits(r.word(), x) || memcmp(&x, &env[j], 8)) { fclose(f); msg = "chunk: root box differs from the box of its path"; return 3; }
      }
      w = r.word();
    }
    if (w != "top") { fclose(f); msg = "expected top"; return 3; }
    if (!r.skip_ws()) { fclose(f); msg = "missing top tree"; return 3; }
    FILE *g = fopen(path.c_str(), "rb");
    Rd rr(g);
    /* place rr after the top token */
    { std::string x; do { x = rr.word(); } while (x != "top" && x != ""); rr.word(); }
    HexIn t(r);
    auto rec = [&](uint32_t l, double *e, const std::string &pth) -> bool {
      std::string tag = rr.word();
      if (tag == "job") {
        uint32_t jl = (uint32_t)strtoul(rr.word().c_str(), nullptr, 10);
        if (jl != l) return W.fail("job depth " + std::to_string(jl) + " does not match its place in the top tree", l);
        st.jobs++;
        return walk_hex(W, rr, l, e);
      }
      if (tag == "open" && kind == "chunk") {
        uint32_t jl = (uint32_t)strtoul(rr.word().c_str(), nullptr, 10);
        if (jl != l) return W.fail("open depth does not match its place in the top tree", l);
        st.open++;
        if (o.openBoxes) { std::vector<double> b(e, e + 2 * W.d); o.openBoxes->push_back({l, b}); }
        if (o.openPaths) o.openPaths->push_back(pth);
        return true;
      }
      return W.fail("expected a job" + std::string(kind == "chunk" ? " or open" : "") + " record, got '" + tag + "'", l);
    };
    std::string pth = st.root;
    ok = walk_top(W, t, l0, env, pth, rec);
    t.finish();
    if (ok && t.used > 4 * t.digits) ok = W.fail("the top tree runs past the end of its hex (truncated?)", l0);
    if (ok) {
      std::string x = rr.word();
      if (x == "end") {
        /* the counts written by the tool must equal the counts of the walk */
        uint64_t nj = strtoull(rr.word().c_str(), nullptr, 10), no = strtoull(rr.word().c_str(), nullptr, 10);
        if (nj != st.jobs || no != st.open) ok = W.fail("end record counts differ from the records", 0);
        else if (rr.word() != "") ok = W.fail("extra data after end", 0);
      } else if (kind == "chunk") ok = W.fail("missing end record (truncated?)", 0);
      else if (x != "") ok = W.fail("extra records after the top tree", 0);
    }
    fclose(g);
  }
  fclose(f);
  if (!ok) { msg = "rejected: " + W.why; return 3; }
  if (st.open) ret = 1;
  if (o.hasDepth && o.countSubtrees) {
    msg = std::to_string(st.subtreesTotal) + " subtrees at depth " + std::to_string(o.depth);
  } else if (o.hasDepth) {
    uint64_t b = o.hasBegin ? (uint64_t)o.begin : 0;
    uint64_t e = o.hasEnd ? (uint64_t)o.end : st.subtreesTotal;
    msg = "valid (subtrees [" + std::to_string(b) + ", " + std::to_string(e) + ") of " + std::to_string(st.subtreesTotal) + " at depth " + std::to_string(o.depth) + ")";
  } else {
    msg = ret ? "valid, " + std::to_string(st.open) + " open leaves (incomplete: continued by the next pass)" : "valid";
  }
  return ret;
}

static bool parse_i64_(const char *s, int64_t &out) {
  if (!s || !*s) return false;
  char *e = nullptr; errno = 0;
  long long v = strtoll(s, &e, 10);
  if (errno || !e || *e != '\0') return false;
  out = (int64_t)v;
  return true;
}

int verify_main(int argc, char **argv) {
  std::vector<std::string> files; const char *pf = nullptr; VOpts o; bool quiet = false;
  for (int i = 2; i < argc; i++) {
    std::string a = argv[i];
    if (a == "--problem") {
      if (i + 1 >= argc) { fprintf(stderr, "realfp-grid verify: --problem needs a path\n"); return 2; }
      pf = argv[++i];
    } else if (a == "--replay") o.replay = true;
    else if (a == "--sealed") o.sealed = true;
    else if (a == "-q") quiet = true;
    else if (a == "--count-subtrees") o.countSubtrees = true;
    else if (a == "--depth") {
      int64_t v = 0;
      if (i + 1 >= argc || !parse_i64_(argv[i + 1], v) || v < 0 || v > 1000000) {
        fprintf(stderr, "realfp-grid verify: --depth needs a non-negative integer\n"); return 2;
      }
      o.hasDepth = true; o.depth = (int)v; i++;
    } else if (a == "--begin") {
      int64_t v = 0;
      if (i + 1 >= argc || !parse_i64_(argv[i + 1], v) || v < 0) {
        fprintf(stderr, "realfp-grid verify: --begin needs a non-negative integer\n"); return 2;
      }
      o.hasBegin = true; o.begin = v; i++;
    } else if (a == "--end") {
      int64_t v = 0;
      if (i + 1 >= argc || !parse_i64_(argv[i + 1], v) || v < 0) {
        fprintf(stderr, "realfp-grid verify: --end needs a non-negative integer\n"); return 2;
      }
      o.hasEnd = true; o.end = v; i++;
    } else if (a.size() && a[0] == '-') {
      fprintf(stderr, "realfp-grid verify: unknown option %s\n", a.c_str()); return 2;
    } else files.push_back(a);
  }
  if (files.empty()) {
    fprintf(stderr, "usage: realfp-grid verify FILE... [--problem PROBLEM] [--replay] [--sealed] [-q]\n"
                    "                          [--depth K [--count-subtrees | --begin B --end E]]\n");
    return 2;
  }
  if ((o.hasBegin || o.hasEnd) && !o.hasDepth) {
    fprintf(stderr, "realfp-grid verify: --begin/--end require --depth K\n"); return 2;
  }
  if (o.countSubtrees && !o.hasDepth) {
    fprintf(stderr, "realfp-grid verify: --count-subtrees requires --depth K\n"); return 2;
  }
  if (o.countSubtrees && (o.hasBegin || o.hasEnd)) {
    fprintf(stderr, "realfp-grid verify: --count-subtrees cannot be combined with --begin/--end\n"); return 2;
  }
  if (o.hasDepth && !o.countSubtrees && !o.hasBegin && !o.hasEnd) {
    fprintf(stderr, "realfp-grid verify: --depth requires --count-subtrees or --begin/--end\n"); return 2;
  }
  if (o.hasBegin && o.hasEnd && o.begin >= o.end) {
    fprintf(stderr, "realfp-grid verify: invalid range --begin %lld >= --end %lld\n",
            (long long)o.begin, (long long)o.end);
    return 2;
  }
  if (o.hasEnd && !o.hasBegin && o.end == 0) {
    fprintf(stderr, "realfp-grid verify: invalid range --end 0 (empty)\n"); return 2;
  }
  if (o.hasDepth && !pf) {
    fprintf(stderr, "realfp-grid verify: --depth/--begin/--end/--count-subtrees require --problem\n"); return 2;
  }
  Problem P; Problem4 P4; std::string err;
  if (pf) {
    if (is_problem4(pf)) { if (!read_problem4(pf, P4, err)) { fprintf(stderr, "realfp-grid: %s\n", err.c_str()); return 2; } o.P4 = &P4; }
    else { if (!read_problem(pf, P, err)) { fprintf(stderr, "realfp-grid: %s\n", err.c_str()); return 2; } o.P = &P; }
  }
  if (o.replay && !pf) { fprintf(stderr, "realfp-grid verify: --replay needs --problem\n"); return 2; }
  int worst = 0;
  for (auto &fn : files) {
    VStats st; std::string msg;
    int r = verify_file(fn, o, st, msg);
    worst = std::max(worst, r == 2 ? 3 : r);
    if (o.countSubtrees && quiet && r == 0) {
      if (files.size() > 1) printf("%s: %llu\n", fn.c_str(), (unsigned long long)st.subtreesTotal);
      else printf("%llu\n", (unsigned long long)st.subtreesTotal);
      continue;
    }
    printf("%s: %s: %s\n", fn.c_str(), r == 0 ? "OK" : r == 1 ? "OPEN" : "FAIL", msg.c_str());
    if (!quiet) {
      printf("  integrity: %s\n", st.sealMsg.c_str());
      if (o.countSubtrees && r == 0) {
        for (size_t idx = 0; idx < st.subtrees.size(); idx++) {
          const auto &s = st.subtrees[idx];
          printf("  subtree %zu: depth %u, %llu bits (offset %llu)\n",
                 idx, s.depth, (unsigned long long)s.bits, (unsigned long long)s.bitOffset);
        }
      } else if (pf && r != 2 && !st.kind.empty() && (r != 3 || st.bits))
        printf("  %s v%d: %llu splits, %llu leaves (%llu centred, %llu second order), %llu monotonicity nodes, "
               "%llu jobs, %llu top splits, %llu open, max depth %d, %llu bits%s%s\n",
               st.kind.c_str(), st.fmt, (unsigned long long)st.splits, (unsigned long long)st.leaves,
               (unsigned long long)st.cen, (unsigned long long)st.q2, (unsigned long long)st.mono,
               (unsigned long long)st.jobs, (unsigned long long)st.topSplits, (unsigned long long)st.open, st.maxDepth,
               (unsigned long long)st.bits, o.replay ? ", replayed" : "",
               st.extraDigits ? (", " + std::to_string(st.extraDigits) + " extra hex digits ignored").c_str() : "");
    }
  }
  return worst;
}
