/* realfp-grid CPU engine: fp64 with realfp's portable directed-rounding kernels (round to
   nearest + exact error term, c/iv64_rnerr.h: exactly the results of the checker), std::thread. */
#include <math.h>
#include <string.h>
#include <thread>
#include <atomic>
#include <algorithm>
#include "../../c/iv64_rnerr.h"
#include "ops.hpp"
#include "grid.hpp"

struct C64 {
  typedef double T;
  static inline double add_d(double a, double b) { return iv64r_add(a, b, 0); }
  static inline double add_u(double a, double b) { return iv64r_add(a, b, 1); }
  static inline double sub_d(double a, double b) { return iv64r_sub(a, b, 0); }
  static inline double sub_u(double a, double b) { return iv64r_sub(a, b, 1); }
  static inline double mul_d(double a, double b) { return iv64r_mul(a, b, 0); }
  static inline double mul_u(double a, double b) { return iv64r_mul(a, b, 1); }
  static inline double div_d(double a, double b) { return iv64r_div(a, b, 0); }
  static inline double div_u(double a, double b) { return iv64r_div(a, b, 1); }
  static inline double sqrt_d(double a) { return iv64r_sqrt(a, 0); }
  static inline double sqrt_u(double a) { return iv64r_sqrt(a, 1); }
  static inline double inf() { return INFINITY; }
  static inline double lo_of(double x) { return x; }
  static inline double hi_of(double x) { return x; }
  static inline double nan() { return NAN; }
  /* elementary functions: libm (glibc), round to nearest, padded by 4 ulp. Untrusted: too narrow a
     result could only make the checker reject a certificate. */
  static const int PAD = 4;
  static constexpr double TWO_OVER_PI = 0x1.45f306dc9c883p-1, HALF_PI = 0x1.921fb54442d18p0;
  static constexpr double TRIG_MAX = 0x1p20, TRIG_M = 0x1p-20;
  static inline double abs_(double x) { return fabs(x); }
  static inline double floor_(double x) { return floor(x); }
  static inline double f(int k, double x) {
    switch (k) {
      case 0: return exp(x); case 1: return log(x); case 2: return sin(x); case 3: return cos(x);
      case 4: return atan(x); case 5: return sinh(x); case 6: return cosh(x); case 7: return tanh(x);
      case 8: return log2(x); case 9: return log10(x); case 10: return tan(x); case 11: return asin(x);
      default: return acos(x);
    }
  }
  static inline double dn(double y) { for (int i = 0; i < PAD; i++) y = nextafter(y, -INFINITY); return y; }
  static inline double up(double y) { for (int i = 0; i < PAD; i++) y = nextafter(y, INFINITY); return y; }
};

template <class F> static void par_for(int T, uint64_t n, F f) {
  if (T <= 1 || n < 4096) { f(0, 0, n); return; }
  std::vector<std::thread> th;
  uint64_t chunk = (n + T - 1) / T;
  for (int t = 0; t < T; t++) {
    uint64_t a = t * chunk, b = std::min(n, a + chunk);
    if (a >= b) break;
    th.emplace_back([=]() { f(t, a, b); });
  }
  for (auto &x : th) x.join();
}

struct CpuEngine : Engine {
  Problem P; Opts o; int T;
  std::vector<IVT<double>> K;
  CpuEngine(const Problem &p, const Opts &op) : P(p), o(op) {
    T = o.threads > 0 ? o.threads : (int)std::max(1u, std::thread::hardware_concurrency());
    for (size_t j = 0; j + 1 < P.k.size(); j += 2) K.push_back({P.k[j], P.k[j + 1]});
    for (uint32_t j = 0; j < P.outs.size() && j <= P.d; j++) top = std::max(top, P.outs[j]);
    for (uint32_t k = 0; k < P.ncond(); k++) top = std::max(top, P.conds[2 * k + 1]);
    topAll = top;
    for (uint32_t r : P.outs) topAll = std::max(topAll, r);
    for (uint32_t k = 0; k < P.ncondAll(); k++) { topAll = std::max(topAll, P.conds[2 * k + 1]); kinds.push_back(P.conds[2 * k]); }
  }
  const char *name() const override { return "cpu-fp64"; }

  inline IVT<double> eval1(const double *box, uint64_t stride, uint64_t i, IVT<double> *R) const {
    IVT<double> X[RFG_MAXD];
    for (uint32_t j = 0; j < P.d; j++) { X[j].lo = box[(2 * j) * stride + i]; X[j].hi = box[(2 * j + 1) * stride + i]; }
    return tape_eval<C64>(P.code.data(), P.nf(), K.data(), X, P.d, R);
  }
  /* format 2: the nested centred-form enclosure of box i (encF e (cenOf env) env) */
  struct Ev {
    const CpuEngine *E; IVT<double> *R;
    void operator()(const IVT<double> *X, IVT<double> *O) const {
      const Problem &P = E->P;
      tape_eval<C64>(P.code.data(), E->top + 1, E->K.data(), X, P.d, R);
      for (uint32_t j = 0; j <= P.d; j++) O[j] = R[P.outs[j]];
      for (uint32_t k = 0; k < P.ncond(); k++) O[1 + P.d + k] = R[P.conds[2 * k + 1]];
    }
  };
  /* format 3: all outputs (gradient, Hessian) and all side conditions */
  struct EvQ {
    const CpuEngine *E; IVT<double> *R;
    void operator()(const IVT<double> *X, IVT<double> *O) const {
      const Problem &P = E->P;
      tape_eval<C64>(P.code.data(), E->topAll + 1, E->K.data(), X, P.d, R);
      const uint32_t no = (uint32_t)P.outs.size();
      for (uint32_t j = 0; j < no; j++) O[j] = R[P.outs[j]];
      for (uint32_t k = 0; k < P.ncondAll(); k++) O[no + k] = R[P.conds[2 * k + 1]];
    }
  };
  inline IVT<double> q2_1(const double *box, uint64_t stride, uint64_t i, IVT<double> *R) const {
    IVT<double> X[RFG_MAXD]; double blo[RFG_MAXD], bhi[RFG_MAXD];
    for (uint32_t j = 0; j < P.d; j++) {
      blo[j] = box[(2 * j) * stride + i]; bhi[j] = box[(2 * j + 1) * stride + i];
      X[j].lo = blo[j]; X[j].hi = bhi[j];
    }
    IVT<double> O[1 + RFG_MAXD + RFG_MAXD * RFG_MAXD + 64];
    std::vector<IVT<double>> Ov;
    IVT<double> *Op = O;
    if (P.outs.size() + P.ncondAll() > sizeof O / sizeof O[0]) { Ov.resize(P.outs.size() + P.ncondAll()); Op = Ov.data(); }
    EvQ ev{this, R};
    return q2_enc<C64>(ev, X, blo, bhi, P.d, kinds.data(), P.ncondAll(), P.upper, Op);
  }
  uint32_t top = 0;                 /* highest register needed by the centred form */
  uint32_t topAll = 0;              /* format 3: highest register of the second-order leaf */
  std::vector<uint32_t> kinds;
  inline IVT<double> cen1(const double *box, uint64_t stride, uint64_t i, IVT<double> *R) const {
    IVT<double> X[RFG_MAXD]; double blo[RFG_MAXD], bhi[RFG_MAXD];
    for (uint32_t j = 0; j < P.d; j++) {
      blo[j] = box[(2 * j) * stride + i]; bhi[j] = box[(2 * j + 1) * stride + i];
      X[j].lo = blo[j]; X[j].hi = bhi[j];
    }
    std::vector<IVT<double>> O(1 + P.d + P.ncond());
    Ev ev{this, R};
    return cen_enc<C64>(ev, X, blo, bhi, P.d, kinds.data(), P.ncond(), O.data());
  }
  inline bool ok(IVT<double> F) const {
    if (isn_(F.lo) || isn_(F.hi)) return false;
    return P.upper ? F.hi <= P.c : P.c <= F.lo;
  }

  uint64_t default_cap() override { return 1ull << 23; }

  RunStatus run(const double *roots, uint64_t R, int l0, int maxLevel, uint64_t cap,
                std::vector<std::vector<uint8_t>> &flags, std::vector<double> &holes, Stats &st,
                FailInfo &fi) override {
    const uint32_t d = P.d;
    std::vector<double> cur(2 * d * R), nxt;
    for (uint64_t r = 0; r < R; r++)
      for (uint32_t j = 0; j < 2 * d; j++) cur[j * R + r] = roots[2 * d * r + j];
    uint64_t n = R;
    flags.clear();
    for (int L = l0;; L++) {
      std::vector<uint8_t> fl(n);
      std::vector<uint64_t> cnt(T + 1, 0);
      std::atomic<uint64_t> failAt(~0ull);
      const uint32_t vi = L % d;
      par_for(T, n, [&](int t, uint64_t a, uint64_t b) {
        std::vector<IVT<double>> R(P.n());
        uint64_t c = 0;
        for (uint64_t i = a; i < b; i++) {
          IVT<double> F = eval1(cur.data(), n, i, R.data());
          if (ok(F)) { fl[i] = 0; continue; }
          if (P.fmt2 && ok(cen1(cur.data(), n, i, R.data()))) { fl[i] = 3; continue; }   /* centred leaf */
          if (P.fmt3 && ok(q2_1(cur.data(), n, i, R.data()))) { fl[i] = 4; continue; }   /* second order */
          double m = midF(cur[(2 * vi) * n + i], cur[(2 * vi + 1) * n + i]);
          if (L >= maxLevel || isn_(m)) {
            fl[i] = 2;
            uint64_t e = failAt.load();
            while (i < e && !failAt.compare_exchange_weak(e, i)) {}
            continue;
          }
          fl[i] = 1; c++;
        }
        cnt[t + 1] = c;
      });
      st.boxes += n;
      if (L > st.maxLevel) st.maxLevel = L;
      if (failAt.load() != ~0ull) {
        uint64_t i = failAt.load();
        std::vector<IVT<double>> R(P.n());
        IVT<double> F = eval1(cur.data(), n, i, R.data());
        fi.level = L; fi.flo = F.lo; fi.fhi = F.hi;
        for (uint32_t j = 0; j < 2 * d; j++) fi.box[j] = cur[j * n + i];
        return RUN_FAIL;
      }
      uint64_t splits = 0;
      for (int t = 0; t < T; t++) { cnt[t + 1] += cnt[t]; }
      splits = cnt[T];
      st.leaves += n - splits;
      if (P.fmt2) for (uint64_t i = 0; i < n; i++) { st.cen += fl[i] == 3; st.q2 += fl[i] == 4; }
      flags.push_back(std::move(fl));
      if (splits == 0) return RUN_OK;
      if (o.maxBoxes && st.boxes + 2 * splits > o.maxBoxes) { fi.level = -1; return RUN_FAIL; }
      if (2 * splits > cap) {
        holes.assign(2 * d * splits, 0.0);
        const std::vector<uint8_t> &F = flags.back();
        uint64_t h = 0;
        for (uint64_t i = 0; i < n; i++)
          if (F[i] == 1) { for (uint32_t j = 0; j < 2 * d; j++) holes[2 * d * h + j] = cur[j * n + i]; h++; }
        return RUN_OVERFLOW;
      }
      uint64_t n2 = 2 * splits;
      nxt.assign(2 * d * n2, 0.0);
      const std::vector<uint8_t> &F = flags.back();
      par_for(T, n, [&](int t, uint64_t a, uint64_t b) {
        uint64_t o2 = 2 * cnt[t];
        for (uint64_t i = a; i < b; i++) {
          if (F[i] != 1) continue;
          for (uint32_t j = 0; j < 2 * d; j++) { double v = cur[j * n + i]; nxt[j * n2 + o2] = v; nxt[j * n2 + o2 + 1] = v; }
          double m = midF(cur[(2 * vi) * n + i], cur[(2 * vi + 1) * n + i]);
          nxt[(2 * vi + 1) * n2 + o2] = m;      /* left: hi = m */
          nxt[(2 * vi) * n2 + o2 + 1] = m;      /* right: lo = m */
          o2 += 2;
        }
      });
      cur.swap(nxt); n = n2;
    }
  }

  void eval_mm(const double *box, uint64_t n, double *flo, double *fhi, double *plo,
               double *phi) override {
    par_for(T, n, [&](int, uint64_t a, uint64_t b) {
      std::vector<IVT<double>> R(P.n());
      std::vector<double> pt(2 * P.d);
      for (uint64_t i = a; i < b; i++) {
        IVT<double> F = eval1(box, n, i, R.data());
        flo[i] = F.lo; fhi[i] = F.hi;
        IVT<double> X[RFG_MAXD];
        for (uint32_t j = 0; j < P.d; j++) {
          double m = midF(box[(2 * j) * n + i], box[(2 * j + 1) * n + i]);
          X[j].lo = m; X[j].hi = m;
        }
        IVT<double> G = tape_eval<C64>(P.code.data(), P.nf(), K.data(), X, P.d, R.data());
        plo[i] = G.lo; phi[i] = G.hi;
      }
    });
  }
};

Engine *make_cpu(const Problem &P, const Opts &o) { return new CpuEngine(P, o); }

/* ---- format 4: one atom's leaf and monotonicity tests (the checker's leaf_nat_ok,
   leaf_cen_ok, leaf_q2_ok and mono_ok in RealFPMathlib/c/grid_tape.c) ---- */
struct AtomCpu : AtomEval {
  CpuEngine E;
  explicit AtomCpu(const Problem &P) : E(P, Opts()) {}
  uint32_t nregs() const override { return E.P.n(); }
  bool nat(const double *box, void *R) const override { return E.ok(E.eval1(box, 1, 0, (IVT<double> *)R)); }
  bool cen(const double *box, void *R) const override { return E.ok(E.cen1(box, 1, 0, (IVT<double> *)R)); }
  bool q2(const double *box, void *R) const override {
    return E.P.fmt3 && E.ok(E.q2_1(box, 1, 0, (IVT<double> *)R));
  }
  int mono_sign(const double *box, uint32_t i, void *Rv) const override {
    const Problem &P = E.P;
    IVT<double> *R = (IVT<double> *)Rv;
    uint32_t top = P.outs[1 + i];
    for (uint32_t k = 0; k < P.ncond(); k++) top = std::max(top, P.conds[2 * k + 1]);
    IVT<double> X[RFG_MAXD];
    for (uint32_t j = 0; j < P.d; j++) { X[j].lo = box[2 * j]; X[j].hi = box[2 * j + 1]; }
    tape_eval<C64>(P.code.data(), top + 1, E.K.data(), X, P.d, R);
    for (uint32_t k = 0; k < P.ncond(); k++)
      if (!cond_ok<C64>(P.conds[2 * k], R[P.conds[2 * k + 1]])) return 0;
    IVT<double> D = R[P.outs[1 + i]];
    if (isn_(D.lo) || isn_(D.hi)) return 0;
    if (0.0 <= D.lo) return 1;
    if (D.hi <= 0.0) return -1;
    return 0;
  }
  bool mono_ok(const double *box, uint32_t i, bool inc, void *Rv) const override {
    const Problem &P = E.P;
    IVT<double> *R = (IVT<double> *)Rv;
    uint32_t top = P.outs[1 + i];
    for (uint32_t k = 0; k < P.ncond(); k++) top = std::max(top, P.conds[2 * k + 1]);
    IVT<double> X[RFG_MAXD];
    for (uint32_t j = 0; j < P.d; j++) { X[j].lo = box[2 * j]; X[j].hi = box[2 * j + 1]; }
    tape_eval<C64>(P.code.data(), top + 1, E.K.data(), X, P.d, R);
    for (uint32_t k = 0; k < P.ncond(); k++)
      if (!cond_ok<C64>(P.conds[2 * k], R[P.conds[2 * k + 1]])) return false;
    IVT<double> D = R[P.outs[1 + i]];
    if (isn_(D.lo) || isn_(D.hi)) return false;
    return inc ? 0.0 <= D.lo : D.hi <= 0.0;
  }
  bool grad(const double *box, void *Rv, double *flo, double *fhi, double *mag) const override {
    const Problem &P = E.P;
    if (P.outs.size() < 1 + P.d) return false;
    IVT<double> *R = (IVT<double> *)Rv;
    uint32_t top = 0;
    for (uint32_t j = 0; j <= P.d; j++) top = std::max(top, P.outs[j]);
    IVT<double> X[RFG_MAXD];
    for (uint32_t j = 0; j < P.d; j++) { X[j].lo = box[2 * j]; X[j].hi = box[2 * j + 1]; }
    tape_eval<C64>(P.code.data(), top + 1, E.K.data(), X, P.d, R);
    IVT<double> F = R[P.outs[0]];
    *flo = F.lo; *fhi = F.hi;
    for (uint32_t i = 0; i < P.d; i++) {
      IVT<double> D = R[P.outs[1 + i]];
      double m = std::max(std::fabs(D.lo), std::fabs(D.hi));
      mag[i] = (isn_(D.lo) || isn_(D.hi) || isn_(m)) ? __builtin_huge_val() : m;
    }
    return true;
  }
  double excess(const double *box, void *Rv, int kind) const override {
    IVT<double> F = kind ? E.cen1(box, 1, 0, (IVT<double> *)Rv) : E.eval1(box, 1, 0, (IVT<double> *)Rv);
    if (isn_(F.lo) || isn_(F.hi)) return __builtin_huge_val();
    double x = E.P.upper ? F.hi - E.P.c : E.P.c - F.lo;
    return isn_(x) ? __builtin_huge_val() : x;
  }
  bool upper() const override { return E.P.upper; }
};
AtomEval *make_atom_cpu(const Problem &P) { return new AtomCpu(P); }
