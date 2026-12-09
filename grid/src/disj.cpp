/* realfp-grid: format-4 CPU search (disjunctions with a per-leaf atom index, monotonicity face
   nodes; RealFPGridNative/Disj.lean, checked by rfg_check_v / RealFP.Grid.checkV_sound).
   The same depth-first search as the built-in `searchGridV` (RealFPGridNative/DisjSearch.lean):
   on a box, try the allowed atoms cheapest first (natural enclosure, then centred for ord >= 1,
   then second order for ord >= 2); then a monotonicity node (first atom and variable whose
   derivative has a sign, whose face passes a point test), with a face search of at most
   faceCap boxes; else split by splitVar. Parallel: the top `par` levels are forced splits and
   the 2^par subtrees are searched by a thread pool. Untrusted: Lean checks the output. */
#include <math.h>
#include <stdio.h>
#include <string.h>
#include <atomic>
#include <thread>
#include <algorithm>
#include <memory>
#include <chrono>
#include <unordered_map>
#include <mutex>
#include <unistd.h>
#include <condition_variable>
#include <deque>
#include "ops.hpp"
#include "grid.hpp"

static uint32_t wOf(uint32_t n) { uint32_t w = 0; if (n <= 1) return 0; n -= 1; while (n) { w++; n >>= 1; } return w; }

struct Bits {
  std::vector<uint8_t> b;
  void push(int x) { b.push_back((uint8_t)(x ? 1 : 0)); }
  void mark_open() { b.push_back(2); }   /* campaign chunks: an open leaf (never written as hex) */
  void num(uint32_t v, uint32_t w) { for (uint32_t t = 0; t < w; t++) push((v >> (w - 1 - t)) & 1); }
};

/* Work sharing (depth-first search): a thread at a split node, outside face searches, gives the
   right child to the shared queue when some thread is idle, and goes on with the left child; its
   bits get a "hole" there, filled with the task's bits when the certificate is assembled. */
struct Task;
struct Sharer;
static bool sharer_want(Sharer *sh);
static Task *sharer_push(Sharer *sh, const double *env, uint32_t d, uint32_t l);

struct SearchV {
  const Problem4 &P; const OptsV &o;
  std::vector<std::unique_ptr<AtomEval>> A;
  std::vector<uint32_t> order;
  uint32_t d, ds, wk, wd, nreg = 1;   /* d: box variables; ds <= d: split variables (P.ds) */
  std::atomic<bool> *stop = nullptr;
  SearchV(const Problem4 &p, const OptsV &op) : P(p), o(op) {
    d = P.d; ds = P.ds ? P.ds : P.d; wk = wOf((uint32_t)P.atoms.size()); wd = wOf(ds);
    for (auto &a : P.atoms) { A.emplace_back(make_atom_cpu(a)); nreg = std::max(nreg, A.back()->nregs()); }
    for (uint32_t j = 0; j < P.atoms.size(); j++) order.push_back(j);
    /* cheapest first: registers needed for f (the Lean search uses the tape length of e) */
    std::stable_sort(order.begin(), order.end(), [&](uint32_t a, uint32_t b) {
      return P.atoms[a].outs[0] < P.atoms[b].outs[0]; });
  }
  struct W {   /* per task */
    Bits bits; StatsV st; std::vector<IVT<double>> R; uint64_t maxBoxes;
    std::atomic<uint64_t> *gl = nullptr; uint64_t glMax = 0;   /* parallel: shared box budget */
    Sharer *sh = nullptr; std::vector<std::pair<size_t, Task *>> *holes = nullptr;   /* work sharing */
    bool openMode = false;   /* OptsV::openLeaves, outside the sequential first try */
    bool nodeBudget = false;   /* OptsV::nodeBudget: the budget counts tree nodes (st.nodes), not face boxes */
    bool over() const {
      return gl ? gl->load(std::memory_order_relaxed) >= glMax : (nodeBudget ? st.nodes : st.boxes) >= maxBoxes;
    }
  };
  uint32_t split_var(uint32_t l, const double *env, int act = -1) const {
    uint32_t i0 = l % ds;
    if (o.splitRule) return split_var_exp(l, env, act);
    for (uint32_t t = 0; t < ds; t++) { uint32_t i = (i0 + t) % ds; if (env[2 * i] < env[2 * i + 1]) return i; }
    return i0;
  }
  /* EXPERIMENTAL split rules (OptsV::splitRule != 0; search statistics only, no certificate).
     Candidates: the split variables (i < ds) with lo < hi. Ties go to the first candidate in the
     rotation's cyclic order from l mod ds. The atom used by sens / hybrid / trial is act inside a
     restricted subtree, else the atom whose natural enclosure is closest to passing, measured
     as excess / enclosure width. */
  uint32_t split_var_exp(uint32_t l, const double *env, int act) const {
    uint32_t i0 = l % ds;
    uint32_t cand[RFG_MAXD], nc = 0;
    for (uint32_t t = 0; t < ds; t++) { uint32_t i = (i0 + t) % ds; if (env[2 * i] < env[2 * i + 1]) cand[nc++] = i; }
    if (nc == 0) return i0;
    if (nc == 1) return cand[0];
    double sc[RFG_MAXD];
    int r = o.splitRule;
    if (r == 1 || r == 2) {
      for (uint32_t t = 0; t < nc; t++) {
        uint32_t i = cand[t]; double w = env[2 * i + 1] - env[2 * i];
        if (r == 2) { double w0 = P.hi[i] - P.lo[i]; w = w0 > 0 ? w / w0 : 0; }
        sc[t] = w;
      }
    } else {
      static thread_local std::vector<IVT<double>> R;
      if (R.size() < nreg) R.resize(nreg);
      /* the atom */
      int j = act;
      double mag[RFG_MAXD], bestMag[RFG_MAXD]; bool have = false;
      if (j < 0) {
        double bestG = __builtin_huge_val();
        for (uint32_t t = 0; t < order.size(); t++) {
          double flo, fhi;
          if (!A[order[t]]->grad(env, R.data(), &flo, &fhi, mag)) continue;
          double ex = A[order[t]]->upper() ? fhi - P.atoms[order[t]].c : P.atoms[order[t]].c - flo;
          double g = ex / (fhi - flo);
          if (!(g == g)) g = __builtin_huge_val();
          if (!have || g < bestG) { bestG = g; j = (int)order[t]; memcpy(bestMag, mag, sizeof mag); have = true; }
        }
      } else {
        double flo, fhi;
        have = A[j]->grad(env, R.data(), &flo, &fhi, bestMag);
      }
      if (!have || j < 0) return cand[0];
      if (r == 5) {
        /* trial splits: the worse child's excess (centred enclosure when ord >= 1) */
        int kind = P.ord[j] >= 1 ? 1 : 0;
        double b[2 * RFG_MAXD];
        memcpy(b, env, 16 * d);
        for (uint32_t t = 0; t < nc; t++) {
          uint32_t i = cand[t]; double lo = env[2 * i], hi = env[2 * i + 1], m = midF(lo, hi);
          b[2 * i + 1] = m; double e1 = A[j]->excess(b, R.data(), kind);
          b[2 * i + 1] = hi; b[2 * i] = m; double e2 = A[j]->excess(b, R.data(), kind);
          b[2 * i] = lo;
          sc[t] = -std::max(e1, e2);   /* larger score is better */
        }
      } else {
        /* r == 6 (sens2): a non-finite gradient bound (a division by an interval around 0 gives
           +inf) must not win every time: it is replaced by the largest finite bound among the
           candidates (1 if none), so such variables are ranked by width like the others */
        double fm = 0; bool anyf = false;
        if (r == 6) for (uint32_t t = 0; t < nc; t++) { double g = bestMag[cand[t]]; if (g == g && g < __builtin_huge_val()) { fm = std::max(fm, g); anyf = true; } }
        if (r == 6 && !anyf) fm = 1;
        for (uint32_t t = 0; t < nc; t++) {
          uint32_t i = cand[t]; double w = env[2 * i + 1] - env[2 * i];
          double g = bestMag[i];
          if (r == 6 && !(g == g && g < __builtin_huge_val())) g = fm;
          double s = g * w;
          sc[t] = s == s ? s : __builtin_huge_val();
        }
        if (r == 4) {
          double mx = sc[0];
          for (uint32_t t = 1; t < nc; t++) mx = std::max(mx, sc[t]);
          if (sc[0] >= 0.5 * mx) return cand[0];
        }
      }
    }
    uint32_t bt = 0;
    for (uint32_t t = 1; t < nc; t++) if (sc[t] > sc[bt]) bt = t;
    if (l == 150 && getenv("RFG_SPLITDBG")) {   /* debugging aid for the experiment */
      fprintf(stderr, "splitdbg l=%u rule=%d act=%d chose %u of:", l, r, act, cand[bt]);
      for (uint32_t t = 0; t < nc; t++) fprintf(stderr, " [v%u w=%.3g sc=%.3g]", cand[t], env[2*cand[t]+1]-env[2*cand[t]], sc[t]);
      fprintf(stderr, "\n");
    }
    return cand[bt];
  }
  void leaf(W &w, int b1, int b2, uint32_t j, int act) {
    w.bits.push(0); w.bits.push(b1); w.bits.push(b2);
    if (act < 0) w.bits.num(j, wk);
    w.st.leaves++; w.st.perAtom[j]++;
  }
  void center(const double *env, double *c) const {
    for (uint32_t j = 0; j < d; j++) { double m = midF(env[2 * j], env[2 * j + 1]); c[2 * j] = c[2 * j + 1] = m; }
  }
  /* A monotonicity node on this box (after its leaf tests failed): the first atom (of js) and
     variable whose derivative has a sign and whose face passes the centre point test; its face
     is searched with at most faceCap boxes (or within the enclosing face search's limit).
     true: the node's bits are written to w; false: nothing written (boxes still counted). Only
     the first candidate is tried (as the Lean search). */
  bool try_mono(W &w, uint32_t l, double *env, int act, uint64_t faceLim, const uint32_t *js, uint32_t nj) {
    void *R = w.R.data();
    double c[2 * RFG_MAXD];
    for (uint32_t t = 0; t < nj; t++) {
      uint32_t j = js[t];
      const Problem &Q = P.atoms[j];
      for (uint32_t i = 0; i < ds; i++) {   /* the certificate's mono index is < ds */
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
        uint64_t lim = faceLim ? faceLim : w.nodeBudget ? w.st.boxes + o.faceCap : std::min(w.maxBoxes, w.st.boxes + o.faceCap);
        bool ok = dfs(w, l, env, (int)j, lim);
        env[2 * i] = sv[0]; env[2 * i + 1] = sv[1];
        if (ok) return true;
        uint64_t boxes = w.st.boxes;
        w.st = keep; w.st.boxes = boxes; w.bits.b.resize(nb);
        return false;
      }
    }
    return false;
  }
  /* faceLim: 0 = not in a face search, else the box limit of the current face search */
  bool dfs(W &w, uint32_t l, double *env, int act, uint64_t faceLim) {
    if (stop && stop->load(std::memory_order_relaxed)) return false;
    w.st.boxes++;
    if (!faceLim) w.st.nodes++;
    if (l > w.st.maxl) w.st.maxl = l;
    if (w.gl && (!w.nodeBudget || !faceLim)) w.gl->fetch_add(1, std::memory_order_relaxed);
    uint32_t one = (uint32_t)act;
    const uint32_t *js = act >= 0 ? &one : order.data();
    uint32_t nj = act >= 0 ? 1 : (uint32_t)order.size();
    void *R = w.R.data();
    for (uint32_t t = 0; t < nj; t++) if (A[js[t]]->nat(env, R)) { leaf(w, 0, 0, js[t], act); return true; }
    for (uint32_t t = 0; t < nj; t++)
      if (P.ord[js[t]] >= 1 && A[js[t]]->cen(env, R)) { leaf(w, 0, 1, js[t], act); w.st.cen++; return true; }
    for (uint32_t t = 0; t < nj; t++)
      if (P.ord[js[t]] >= 2 && A[js[t]]->q2(env, R)) { leaf(w, 1, 0, js[t], act); w.st.q2++; return true; }
    if ((int)l >= o.maxDepth || w.over() || (faceLim && w.st.boxes >= faceLim)) {
      if (w.openMode && !faceLim) { w.bits.mark_open(); w.st.open++; return true; }
      return false;
    }
    double c[2 * RFG_MAXD];
    if (faceLim) {   /* in a face search: give up as soon as the atom fails at the box centre */
      center(env, c);
      bool any = false;
      for (uint32_t t = 0; t < nj && !any; t++) any = A[js[t]]->nat(c, R);
      if (!any) return false;
    }
    if (o.mono && try_mono(w, l, env, act, faceLim, js, nj)) return true;
    if (w.over()) {
      if (w.openMode && !faceLim) { w.bits.mark_open(); w.st.open++; return true; }
      return false;
    }
    {
      uint32_t i = split_var(l, env, act);
      double lo = env[2 * i], hi = env[2 * i + 1], m = midF(lo, hi);
      if (isn_(m)) return false;
      w.bits.push(1);
      if (!faceLim && w.sh && sharer_want(w.sh)) {
        /* give the right child away, search the left one here */
        env[2 * i] = m;
        Task *t = sharer_push(w.sh, env, d, l + 1);
        env[2 * i] = lo; env[2 * i + 1] = m;
        bool ok = dfs(w, l + 1, env, act, faceLim);
        env[2 * i + 1] = hi;
        if (!ok) return false;
        w.holes->push_back({w.bits.b.size(), t});
        return true;
      }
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
    W w; w.R.resize(nreg); w.st.perAtom.assign(P.atoms.size(), 0); w.maxBoxes = mb; w.nodeBudget = o.nodeBudget; return w;
  }
};

struct Task {
  std::vector<double> env; uint32_t l = 0; SearchV::W w; std::vector<std::pair<size_t, Task *>> holes; bool ok = false;
};
struct Sharer {
  std::mutex mu; std::condition_variable cv;
  std::deque<Task *> q; std::vector<std::unique_ptr<Task>> all;
  std::atomic<int> idle{0}, qn{0}; int active = 0; bool stopped = false; uint64_t donated = 0;
  Task *add(const double *env, uint32_t d, uint32_t l, bool count) {
    std::unique_ptr<Task> t(new Task);
    t->env.assign(env, env + 2 * d); t->l = l;
    Task *r = t.get();
    { std::lock_guard<std::mutex> lk(mu); all.push_back(std::move(t)); q.push_back(r); qn++; if (count) donated++; }
    cv.notify_one();
    return r;
  }
  /* next task, or nullptr when the queue is empty and no thread is working (or stopped) */
  Task *pop() {
    std::unique_lock<std::mutex> lk(mu);
    idle++;
    cv.wait(lk, [&] { return stopped || !q.empty() || active == 0; });
    idle--;
    if (stopped || q.empty()) { cv.notify_all(); return nullptr; }
    Task *t = q.front(); q.pop_front(); qn--; active++;
    return t;
  }
  void done() { std::lock_guard<std::mutex> lk(mu); active--; if (active == 0 && q.empty()) cv.notify_all(); }
  void stop() { std::lock_guard<std::mutex> lk(mu); stopped = true; cv.notify_all(); }
};
static bool sharer_want(Sharer *sh) {
  int id = sh->idle.load(std::memory_order_relaxed);
  return id > 0 && sh->qn.load(std::memory_order_relaxed) < id;
}
static Task *sharer_push(Sharer *sh, const double *env, uint32_t d, uint32_t l) { return sh->add(env, d, l, true); }
/* a task's bits with its holes filled (preorder) */
static void emit_task(const Task *t, Bits &out) {
  size_t pos = 0;
  for (auto &h : t->holes) {
    out.b.insert(out.b.end(), t->w.bits.b.begin() + pos, t->w.bits.b.begin() + h.first);
    emit_task(h.second, out); pos = h.first;
  }
  out.b.insert(out.b.end(), t->w.bits.b.begin() + pos, t->w.bits.b.end());
}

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
  a.boxes += b.boxes; a.nodes += b.nodes; a.leaves += b.leaves; a.cen += b.cen; a.q2 += b.q2; a.mono += b.mono; a.open += b.open; a.maxl = std::max(a.maxl, b.maxl);
  /* tasks never started (the search stopped early) have empty statistics */
  for (size_t j = 0; j < a.perAtom.size() && j < b.perAtom.size(); j++) a.perAtom[j] += b.perAtom[j];
}

/* the search's bits (0, 1, and 2 = open leaf with o.openLeaves), from depth o.l0 */
int search_v4_raw(const Problem4 &P, const OptsV &o, std::vector<uint8_t> &out, StatsV &st);
int search_v4(const Problem4 &P, const OptsV &o, std::string &hex, StatsV &st) {
  std::vector<uint8_t> b;
  int r = search_v4_raw(P, o, b, st);
  if (r == 0) { Bits x; x.b.swap(b); hex = to_hex(x); }
  return r;
}
int search_v4_raw(const Problem4 &P, const OptsV &o, std::vector<uint8_t> &out, StatsV &st) {
  SearchV S(P, o);
  std::vector<double> env(2 * P.d);
  for (uint32_t j = 0; j < P.d; j++) { env[2 * j] = P.lo[j]; env[2 * j + 1] = P.hi[j]; }
  uint64_t mb = o.maxBoxes ? o.maxBoxes : ~0ull;
  st.perAtom.assign(P.atoms.size(), 0);
  /* sequential first (small certificates for easy goals) */
  {
    SearchV::W w = S.fresh(std::min(mb, o.seqBoxes));
    std::vector<double> e = env;
    if (S.dfs(w, o.l0, e.data(), -1, 0)) { out.swap(w.bits.b); add(st, w.st); return 0; }
    add(st, w.st);
  }
  uint32_t par = (uint32_t)std::max(0, std::min(o.par, o.maxDepth - (int)o.l0));
  std::vector<std::vector<double>> roots;
  forced(S, par, o.l0, env, roots);
  int T = o.threads > 0 ? o.threads : (int)std::max(1u, std::thread::hardware_concurrency());
  std::atomic<bool> stop(false);
  S.stop = &stop;
  /* one shared budget (the Lean search gives each subtree maxBoxes / 2^par) */
  std::atomic<uint64_t> used(o.nodeBudget ? st.nodes : st.boxes);
  Sharer sh;
  std::vector<Task *> rootT;
  for (auto &r : roots) rootT.push_back(sh.add(r.data(), P.d, o.l0 + par, false));
  bool share = !getenv("RFG_NO_SHARE");
  std::atomic<uint64_t> nfin(0);
  std::vector<std::thread> th;
  for (int t = 0; t < T; t++)
    th.emplace_back([&]() {
      for (;;) {
        Task *k = sh.pop();
        if (!k) break;
        if (o.openLeaves) {
          /* campaign chunks: each forced subtree gets its own budget (maxBoxes / 2^par) and no work
             sharing, so a chunk's tree depends only on its root box and the parameters, not on
             thread timing (docs/Campaign.md) */
          k->w = S.fresh(std::max<uint64_t>(1, mb >> par));
          k->w.openMode = true;
        } else {
          k->w = S.fresh(~0ull); k->w.gl = &used; k->w.glMax = mb;
          if (share) { k->w.sh = &sh; k->w.holes = &k->holes; }
        }
        std::vector<double> e = k->env;
        k->ok = S.dfs(k->w, k->l, e.data(), -1, 0);
        /* the register scratch is per thread of work, not per task: every finished task stays in
           sh.all (bits, stats), and with millions of tasks (work sharing) its scratch alone filled the RAM */
        std::vector<IVT<double>>().swap(k->w.R);
        uint64_t f = ++nfin;
        if (o.verbose && (k->w.st.boxes > 1000000 || !k->ok)) {
          fprintf(stderr, "realfp-grid: task %llu (level %u) %s, %llu boxes, %zu given away, box", (unsigned long long)f, k->l,
                  k->ok ? "ok" : "FAILED", (unsigned long long)k->w.st.boxes, k->holes.size());
          for (uint32_t j = 0; j < P.d; j++) fprintf(stderr, " [%.6g, %.6g]", k->env[2 * j], k->env[2 * j + 1]);
          fprintf(stderr, "\n");
        }
        if (!k->ok) { stop.store(true); sh.stop(); }
        sh.done();
      }
    });
  for (auto &x : th) x.join();
  StatsV run; run.perAtom.assign(P.atoms.size(), 0);
  bool all = true;
  for (auto &t : sh.all) { add(run, t->w.st); all = all && t->ok; }
  if (o.verbose) fprintf(stderr, "realfp-grid: %zu tasks (%zu roots, %llu given away by work sharing)\n", sh.all.size(),
                         rootT.size(), (unsigned long long)sh.donated);
  if (!all || stop.load()) { add(st, run); return 1; }
  std::vector<Bits> subs;
  for (Task *t : rootT) { Bits b; emit_task(t, b); subs.push_back(std::move(b)); }
  Bits b; uint64_t idx = 0; forced_bits(par, idx, subs, b);
  out.swap(b.b);
  /* report the parallel run's tree (plus the work of the sequential try in boxes) */
  uint64_t seq = st.boxes;
  uint64_t seqN = st.nodes;
  st = run; st.boxes += seq + ((1ull << par) - 1); st.nodes += seqN + ((1ull << par) - 1);
  return 0;
}

/* MemAvailable of /proc/meminfo in bytes (else free physical pages; 0 if unknown) */
static double host_mem_available() {
  if (FILE *f = fopen("/proc/meminfo", "r")) {
    char line[256]; double kb = -1;
    while (fgets(line, sizeof line, f)) if (sscanf(line, "MemAvailable: %lf kB", &kb) == 1) break;
    fclose(f);
    if (kb > 0) return kb * 1024.0;
  }
  long pg = sysconf(_SC_AVPHYS_PAGES), ps = sysconf(_SC_PAGESIZE);
  return pg > 0 && ps > 0 ? (double)pg * (double)ps : 0;
}

/* ---- breadth-first, batch leaf tests (GPU or CPU threads); monotonicity nodes on CPU threads ---- */
Engine *make_gpu(const Problem &P, const Opts &o, bool fp32);

int search_v4_bfs(const Problem4 &P, const OptsV &o, bool gpu, std::string &hex, StatsV &st,
                  std::string &engName, double &batchSecs) {
  const uint32_t d = P.d, k = (uint32_t)P.atoms.size();
  SearchV S(P, o);
  std::vector<std::unique_ptr<Engine>> G;
  if (gpu) {
    /* one engine per atom, built in parallel (their NVRTC compiles dominate for long tapes) */
    Opts eo; eo.verbose = o.verbose;
    std::vector<Engine *> es(k, nullptr);
    std::vector<char> ok(k, 0);
    {
      std::vector<std::thread> th;
      for (uint32_t t = 0; t < k; t++)
        th.emplace_back([&, t]() {
          const Problem &a = P.atoms[t];
          Engine *e = make_gpu(a, eo, false);
          uint8_t c; double b[2 * RFG_MAXD];
          for (uint32_t j = 0; j < d; j++) { b[2 * j] = a.lo[j]; b[2 * j + 1] = a.hi[j]; }
          es[t] = e; ok[t] = e && e->leaf_batch(b, 1, &c);
        });
      for (auto &x : th) x.join();
    }
    bool all = true;
    for (uint32_t t = 0; t < k; t++) all = all && ok[t];
    if (all) for (uint32_t t = 0; t < k; t++) G.emplace_back(es[t]);
    else {
      for (auto e : es) delete e;
      std::string ge = gpu_leaf_error();
      if (!ge.empty()) {   /* a CUDA error (out of memory ...), not a missing feature: status 3 */
        fprintf(stderr, "realfp-grid: GPU breadth-first search not started: %s\n", ge.c_str());
        engName = "gpu-fp64 (format 4, breadth-first; " + ge + ")";
        return 3;
      }
      gpu = false;
    }
  }
  int T = o.threads > 0 ? o.threads : (int)std::max(1u, std::thread::hardware_concurrency());
  engName = gpu ? "gpu-fp64 (format 4, breadth-first)" : "cpu-fp64 (format 4, breadth-first, " + std::to_string(T) + " threads)";
  if (o.mono) engName += " + monotonicity nodes";
  st.perAtom.assign(k, 0);
  batchSecs = 0;
  /* levels: per node, code = 0 split, else 1 + 4 * atom + kind (kind 0 nat, 1 cen, 2 q2) */
  std::vector<std::vector<uint32_t>> lev;
  std::vector<std::unordered_map<uint64_t, Bits>> monoLev;   /* per level: the bits of its monotonicity nodes */
  std::vector<double> cur(2 * d);   /* AoS */
  for (uint32_t j = 0; j < d; j++) { cur[2 * j] = P.lo[j]; cur[2 * j + 1] = P.hi[j]; }
  uint64_t n = 1;
  uint64_t mb = o.maxBoxes ? o.maxBoxes : ~0ull;
  std::vector<double> soa; std::vector<uint8_t> code, best;
  std::vector<uint64_t> idx;
  for (int L = 0;; L++) {
    st.boxes += n;
    std::vector<uint32_t> res(n, 0);
    best.assign(n, 0);               /* best kind found so far + 1 (per box) */
    std::vector<int> bestAtom(n, -1);
    /* atoms cheapest first; a box leaves the batch once a natural test holds */
    idx.clear(); for (uint64_t i = 0; i < n; i++) idx.push_back(i);
    for (uint32_t t = 0; t < k && !idx.empty(); t++) {
      uint32_t a = S.order[t];
      uint64_t m = idx.size();
      code.assign(m, 0);
      auto t0 = std::chrono::steady_clock::now();
      if (gpu) {
        /* in host chunks of at most 2^22 boxes (the engine splits further to fit its device buffer) */
        const uint64_t HC = 1ull << 22;
        for (uint64_t off = 0; off < m; off += HC) {
          uint64_t len = std::min(HC, m - off);
          soa.resize(2 * d * len);
          for (uint64_t r = 0; r < len; r++)
            for (uint32_t j = 0; j < 2 * d; j++) soa[j * len + r] = cur[2 * d * idx[off + r] + j];
          if (!G[a]->leaf_batch(soa.data(), len, code.data() + off)) {
            std::string ge = gpu_leaf_error();
            fprintf(stderr, "realfp-grid: GPU leaf batch failed at level %d (%llu boxes): %s\n", L,
                    (unsigned long long)m, ge.empty() ? "unknown error" : ge.c_str());
            engName += "; GPU failure at level " + std::to_string(L) + ": " + (ge.empty() ? "unknown error" : ge);
            return 3;
          }
        }
      } else {
        std::atomic<uint64_t> nx(0);
        std::vector<std::thread> th;
        for (int w = 0; w < T; w++)
          th.emplace_back([&]() {
            std::vector<IVT<double>> R(S.nreg);
            for (;;) {
              uint64_t r0 = nx.fetch_add(256);
              if (r0 >= m) break;
              for (uint64_t r = r0; r < std::min(m, r0 + 256); r++) {
                const double *b = &cur[2 * d * idx[r]];
                code[r] = S.A[a]->nat(b, R.data()) ? 1 : P.atoms[a].fmt2 && S.A[a]->cen(b, R.data()) ? 2
                        : P.atoms[a].fmt3 && S.A[a]->q2(b, R.data()) ? 3 : 0;
              }
            }
          });
        for (auto &x : th) x.join();
      }
      batchSecs += std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
      std::vector<uint64_t> rest;
      for (uint64_t r = 0; r < m; r++) {
        uint8_t c = code[r];
        if (c == 2 && P.ord[a] < 1) c = 0;
        if (c == 3 && P.ord[a] < 2) c = 0;
        uint64_t i = idx[r];
        if (c == 1) { best[i] = 1; bestAtom[i] = (int)a; continue; }
        if (c && (best[i] == 0 || c < best[i])) { best[i] = c; bestAtom[i] = (int)a; }
        rest.push_back(i);
      }
      idx.swap(rest);
    }
    /* monotonicity nodes (CPU threads, also with the GPU engine): on each box without a leaf,
       the same test and face search (S.try_mono, at most faceCap boxes) as the depth-first search */
    std::unordered_map<uint64_t, Bits> monoL;
    if (o.mono && L + (int)o.l0 < o.maxDepth) {
      std::vector<uint64_t> cand;
      for (uint64_t i = 0; i < n; i++) if (!best[i]) cand.push_back(i);
      std::atomic<uint64_t> nx(0);
      std::vector<std::vector<std::pair<uint64_t, Bits>>> found(T);
      std::vector<StatsV> mst(T);
      auto t0 = std::chrono::steady_clock::now();
      std::vector<std::thread> th;
      for (int w = 0; w < T; w++)
        th.emplace_back([&, w]() {
          SearchV::W W0 = S.fresh(~0ull);
          double env[2 * RFG_MAXD];
          for (;;) {
            uint64_t r0 = nx.fetch_add(64);
            if (r0 >= cand.size()) break;
            for (uint64_t r = r0; r < std::min<uint64_t>(cand.size(), r0 + 64); r++) {
              uint64_t i = cand[r];
              memcpy(env, &cur[2 * d * i], 16 * d);
              W0.bits.b.clear();
              if (S.try_mono(W0, (uint32_t)L + o.l0, env, -1, 0, S.order.data(), k))
                found[w].emplace_back(i, std::move(W0.bits));
              W0.bits = Bits();
            }
          }
          mst[w] = W0.st;
        });
      for (auto &x : th) x.join();
      for (int w = 0; w < T; w++) {
        add(st, mst[w]);
        for (auto &pr : found[w]) { best[pr.first] = 4; monoL.emplace(pr.first, std::move(pr.second)); }
      }
      if (o.verbose)
        fprintf(stderr, "realfp-grid: level %d: %llu boxes, %zu without a leaf, %zu monotonicity nodes (%.3f s)\n", L,
                (unsigned long long)n, cand.size(), monoL.size(),
                std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
    }
    monoLev.push_back(std::move(monoL));
    uint64_t splits = 0;
    for (uint64_t i = 0; i < n; i++) {
      if (best[i] == 4) { res[i] = 4; continue; }   /* kind 3 (code 4 + 4a): a monotonicity node, bits in monoLev */
      if (best[i]) {
        res[i] = 1 + 4 * (uint32_t)bestAtom[i] + (best[i] - 1);
        st.leaves++; st.perAtom[bestAtom[i]]++;
        st.cen += best[i] == 2; st.q2 += best[i] == 3;
      } else splits++;
    }
    lev.push_back(std::move(res));
    if (splits == 0) break;
    if (L + (int)o.l0 >= o.maxDepth || st.boxes + 2 * splits > mb) return 1;
    /* the frontier lives in host memory; if the next level cannot fit, stop with status 3 (as a
       GPU failure: --engine fast then runs the depth-first search, which needs little memory) */
    {
      double avail = host_mem_available();
      double need = 16.0 * d * 2.0 * (double)splits;
      if (avail > 0 && need > 0.8 * avail) {
        fprintf(stderr, "realfp-grid: breadth-first level %d needs %.1f GB of host memory, %.1f GB available\n", L + 1,
                need / 1e9, avail / 1e9);
        engName += "; level " + std::to_string(L + 1) + " too big for host memory";
        return 3;
      }
    }
    std::vector<double> nxt(2 * d * 2 * splits);
    uint64_t q = 0;
    const std::vector<uint32_t> &R0 = lev.back();
    for (uint64_t i = 0; i < n; i++) {
      if (R0[i]) continue;
      const double *b = &cur[2 * d * i];
      uint32_t v = S.split_var((uint32_t)L + o.l0, b);
      double m = midF(b[2 * v], b[2 * v + 1]);
      if (isn_(m)) return 1;
      double *x = &nxt[2 * d * q], *y = &nxt[2 * d * (q + 1)];
      memcpy(x, b, 16 * d); memcpy(y, b, 16 * d);
      x[2 * v + 1] = m; y[2 * v] = m;
      q += 2;
    }
    cur.swap(nxt); n = 2 * splits;
  }
  /* preorder bits from the levels */
  std::vector<std::vector<uint64_t>> rank(lev.size());
  for (size_t L = 0; L < lev.size(); L++) {
    rank[L].resize(lev[L].size()); uint64_t c = 0;
    for (size_t i = 0; i < lev[L].size(); i++) { rank[L][i] = c; c += lev[L][i] == 0; }
  }
  Bits b;
  uint32_t wk = wOf(k);
  std::vector<std::pair<uint32_t, uint64_t>> stk{{0, 0}};
  while (!stk.empty()) {
    auto [L, i] = stk.back(); stk.pop_back();
    uint32_t c = lev[L][i];
    if (c == 0) {
      b.push(1);
      uint64_t r = rank[L][i];
      stk.push_back({L + 1, 2 * r + 1}); stk.push_back({L + 1, 2 * r});
    } else if ((c - 1) % 4 == 3) {
      const Bits &m = monoLev[L].at(i);
      b.b.insert(b.b.end(), m.b.begin(), m.b.end());
    } else {
      uint32_t a = (c - 1) / 4, kind = (c - 1) % 4;
      b.push(0); b.push(kind == 2); b.push(kind == 1); b.num(a, wk);
    }
  }
  hex = to_hex(b);
  return 0;
}
