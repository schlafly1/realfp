/* realfp-grid: format-4 CPU search (disjunctions with a per-leaf atom index, monotonicity face
   nodes; RealFPGridNative/Disj.lean, checked by rfg_check_v / RealFP.Grid.checkV_sound).
   The same depth-first search as the built-in `searchGridV` (RealFPGridNative/DisjSearch.lean):
   on a box, try the allowed atoms cheapest first (natural enclosure, then centred for ord >= 1,
   then second order for ord >= 2); then a monotonicity node (first atom and variable whose
   derivative has a sign, whose face passes a point test), with a face search of at most
   faceCap boxes; else split by splitVar. Parallel: the top `par` levels are forced splits and
   the 2^par subtrees are searched by a thread pool. Untrusted: Lean checks the output. */
#include <math.h>
#include <string.h>
#include <atomic>
#include <thread>
#include <algorithm>
#include <memory>
#include "ops.hpp"
#include "grid.hpp"

static uint32_t wOf(uint32_t n) { uint32_t w = 0; if (n <= 1) return 0; n -= 1; while (n) { w++; n >>= 1; } return w; }

struct Bits {
  std::vector<uint8_t> b;
  void push(int x) { b.push_back((uint8_t)(x ? 1 : 0)); }
  void num(uint32_t v, uint32_t w) { for (uint32_t t = 0; t < w; t++) push((v >> (w - 1 - t)) & 1); }
};

struct SearchV {
  const Problem4 &P; const OptsV &o;
  std::vector<std::unique_ptr<AtomEval>> A;
  std::vector<uint32_t> order;
  uint32_t d, wk, wd, nreg = 1;
  std::atomic<bool> *stop = nullptr;
  SearchV(const Problem4 &p, const OptsV &op) : P(p), o(op) {
    d = P.d; wk = wOf((uint32_t)P.atoms.size()); wd = wOf(d);
    for (auto &a : P.atoms) { A.emplace_back(make_atom_cpu(a)); nreg = std::max(nreg, A.back()->nregs()); }
    for (uint32_t j = 0; j < P.atoms.size(); j++) order.push_back(j);
    /* cheapest first: registers needed for f (the Lean search uses the tape length of e) */
    std::stable_sort(order.begin(), order.end(), [&](uint32_t a, uint32_t b) {
      return P.atoms[a].outs[0] < P.atoms[b].outs[0]; });
  }
  struct W {   /* per task */
    Bits bits; StatsV st; std::vector<IVT<double>> R; uint64_t maxBoxes;
  };
  uint32_t split_var(uint32_t l, const double *env) const {
    uint32_t i0 = l % d;
    for (uint32_t t = 0; t < d; t++) { uint32_t i = (i0 + t) % d; if (env[2 * i] < env[2 * i + 1]) return i; }
    return i0;
  }
  void leaf(W &w, int b1, int b2, uint32_t j, int act) {
    w.bits.push(0); w.bits.push(b1); w.bits.push(b2);
    if (act < 0) w.bits.num(j, wk);
    w.st.leaves++; w.st.perAtom[j]++;
  }
  void center(const double *env, double *c) const {
    for (uint32_t j = 0; j < d; j++) { double m = midF(env[2 * j], env[2 * j + 1]); c[2 * j] = c[2 * j + 1] = m; }
  }
  /* faceLim: 0 = not in a face search, else the box limit of the current face search */
  bool dfs(W &w, uint32_t l, double *env, int act, uint64_t faceLim) {
    if (stop && stop->load(std::memory_order_relaxed)) return false;
    w.st.boxes++;
    uint32_t one = (uint32_t)act;
    const uint32_t *js = act >= 0 ? &one : order.data();
    uint32_t nj = act >= 0 ? 1 : (uint32_t)order.size();
    void *R = w.R.data();
    for (uint32_t t = 0; t < nj; t++) if (A[js[t]]->nat(env, R)) { leaf(w, 0, 0, js[t], act); return true; }
    for (uint32_t t = 0; t < nj; t++)
      if (P.ord[js[t]] >= 1 && A[js[t]]->cen(env, R)) { leaf(w, 0, 1, js[t], act); w.st.cen++; return true; }
    for (uint32_t t = 0; t < nj; t++)
      if (P.ord[js[t]] >= 2 && A[js[t]]->q2(env, R)) { leaf(w, 1, 0, js[t], act); w.st.q2++; return true; }
    if ((int)l >= o.maxDepth || w.st.boxes >= w.maxBoxes || (faceLim && w.st.boxes >= faceLim)) return false;
    double c[2 * RFG_MAXD];
    if (faceLim) {   /* in a face search: give up as soon as the atom fails at the box centre */
      center(env, c);
      bool any = false;
      for (uint32_t t = 0; t < nj && !any; t++) any = A[js[t]]->nat(c, R);
      if (!any) return false;
    }
    if (o.mono) {
      for (uint32_t t = 0; t < nj; t++) {
        uint32_t j = js[t];
        const Problem &Q = P.atoms[j];
        for (uint32_t i = 0; i < d; i++) {
          if (!(env[2 * i] < env[2 * i + 1])) continue;
          int s = A[j]->mono_sign(env, i, R);
          if (!s) continue;
          int inc = s > 0;
          double pt = (inc == (int)Q.upper) ? env[2 * i + 1] : env[2 * i];
          if (!isfinite(pt)) continue;
          double sv[2] = {env[2 * i], env[2 * i + 1]};
          env[2 * i] = env[2 * i + 1] = pt;
          center(env, c);
          bool pass = A[j]->nat(c, R);
          if (!pass) { env[2 * i] = sv[0]; env[2 * i + 1] = sv[1]; continue; }
          /* try the face */
          size_t nb = w.bits.b.size(); StatsV keep = w.st;
          w.bits.push(0); w.bits.push(1); w.bits.push(1);
          if (act < 0) w.bits.num(j, wk);
          w.bits.num(i, wd); w.bits.push(inc);
          w.st.mono++;
          uint64_t lim = faceLim ? faceLim : std::min(w.maxBoxes, w.st.boxes + o.faceCap);
          bool ok = dfs(w, l, env, (int)j, lim);
          env[2 * i] = sv[0]; env[2 * i + 1] = sv[1];
          if (ok) return true;
          uint64_t boxes = w.st.boxes;
          w.st = keep; w.st.boxes = boxes; w.bits.b.resize(nb);
          goto split;   /* only the first candidate (as the Lean search) */
        }
      }
    }
  split:
    if (w.st.boxes >= w.maxBoxes) return false;
    {
      uint32_t i = split_var(l, env);
      double lo = env[2 * i], hi = env[2 * i + 1], m = midF(lo, hi);
      if (isn_(m)) return false;
      w.bits.push(1);
      env[2 * i + 1] = m;
      bool ok = dfs(w, l + 1, env, act, faceLim);
      env[2 * i + 1] = hi;
      if (!ok) return false;
      env[2 * i] = m;
      ok = dfs(w, l + 1, env, act, faceLim);
      env[2 * i] = lo;
      return ok;
    }
  }
  W fresh(uint64_t mb) const {
    W w; w.R.resize(nreg); w.st.perAtom.assign(P.atoms.size(), 0); w.maxBoxes = mb; return w;
  }
};

static void forced(const SearchV &S, uint32_t k, uint32_t l, std::vector<double> env, std::vector<std::vector<double>> &out) {
  if (k == 0) { out.push_back(env); return; }
  uint32_t i = S.split_var(l, env.data());
  double lo = env[2 * i], hi = env[2 * i + 1], m = midF(lo, hi);
  std::vector<double> a = env, b = env;
  a[2 * i + 1] = m; b[2 * i] = m;
  forced(S, k - 1, l + 1, a, out); forced(S, k - 1, l + 1, b, out);
}

static void forced_bits(uint32_t k, uint64_t &idx, const std::vector<Bits> &subs, Bits &o) {
  if (k == 0) { const Bits &s = subs[idx++]; o.b.insert(o.b.end(), s.b.begin(), s.b.end()); return; }
  o.push(1); forced_bits(k - 1, idx, subs, o); forced_bits(k - 1, idx, subs, o);
}

static std::string to_hex(const Bits &b) {
  std::string h; unsigned cur = 0, n = 0;
  for (uint8_t x : b.b) { cur = 2 * cur + x; if (++n == 4) { h.push_back("0123456789abcdef"[cur]); cur = n = 0; } }
  if (n) h.push_back("0123456789abcdef"[cur << (4 - n)]);
  return h;
}

static void add(StatsV &a, const StatsV &b) {
  a.boxes += b.boxes; a.leaves += b.leaves; a.cen += b.cen; a.q2 += b.q2; a.mono += b.mono;
  for (size_t j = 0; j < a.perAtom.size(); j++) a.perAtom[j] += b.perAtom[j];
}

int search_v4(const Problem4 &P, const OptsV &o, std::string &hex, StatsV &st) {
  SearchV S(P, o);
  std::vector<double> env(2 * P.d);
  for (uint32_t j = 0; j < P.d; j++) { env[2 * j] = P.lo[j]; env[2 * j + 1] = P.hi[j]; }
  uint64_t mb = o.maxBoxes ? o.maxBoxes : ~0ull;
  st.perAtom.assign(P.atoms.size(), 0);
  /* sequential first (small certificates for easy goals) */
  {
    SearchV::W w = S.fresh(std::min(mb, o.seqBoxes));
    std::vector<double> e = env;
    if (S.dfs(w, 0, e.data(), -1, 0)) { hex = to_hex(w.bits); add(st, w.st); return 0; }
    add(st, w.st);
  }
  uint32_t par = (uint32_t)std::max(0, std::min(o.par, o.maxDepth));
  std::vector<std::vector<double>> roots;
  forced(S, par, 0, env, roots);
  int T = o.threads > 0 ? o.threads : (int)std::max(1u, std::thread::hardware_concurrency());
  std::vector<SearchV::W> ws(roots.size());
  std::vector<char> okv(roots.size(), 0);
  std::atomic<size_t> next(0); std::atomic<bool> stop(false);
  S.stop = &stop;
  uint64_t per = std::max<uint64_t>(1, mb / roots.size());
  std::vector<std::thread> th;
  for (int t = 0; t < T; t++)
    th.emplace_back([&]() {
      for (;;) {
        size_t k = next.fetch_add(1);
        if (k >= roots.size() || stop.load()) break;
        ws[k] = S.fresh(per);
        std::vector<double> e = roots[k];
        okv[k] = S.dfs(ws[k], par, e.data(), -1, 0);
        if (!okv[k]) stop.store(true);
      }
    });
  for (auto &x : th) x.join();
  StatsV run; run.perAtom.assign(P.atoms.size(), 0);
  bool all = true;
  for (size_t k = 0; k < roots.size(); k++) { if (!ws[k].st.perAtom.empty()) add(run, ws[k].st); all = all && okv[k]; }
  if (!all) { add(st, run); return 1; }
  std::vector<Bits> subs; for (auto &w : ws) subs.push_back(std::move(w.bits));
  Bits b; uint64_t idx = 0; forced_bits(par, idx, subs, b);
  hex = to_hex(b);
  /* report the parallel run's tree (plus the work of the sequential try in boxes) */
  uint64_t seq = st.boxes;
  st = run; st.boxes += seq + ((1ull << par) - 1);
  return 0;
}
