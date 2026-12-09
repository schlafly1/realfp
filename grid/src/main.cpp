/* realfp-grid: search tool for realfp's many-box certificates (docs/GPU.md).

   realfp-grid info
   realfp-grid prove  PROBLEM -o CERT [--engine auto|cpu|gpu|gpu32|gpu64] [--depth N]
                      [--max-boxes N] [--cap N] [--threads N] [--split K] [-v]
   realfp-grid minmax PROBLEM [--max] [--engine ...] [--depth N] [--cap N] [--tol X] [--time S]
   realfp-grid batch  LIST [prove options]   (LIST: lines "PROBLEM CERT [prove options]")

   PROBLEM files are written by the `interval_grid` tactic (RealFPGrid/Tactic.lean). Nothing this
   tool computes is trusted: certificates are checked by Lean. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <chrono>
#include <string>
#include <vector>
#include <algorithm>
#include <functional>
#include <memory>
#include "grid.hpp"
#include "persist.hpp"
int verify_main(int argc, char **argv);
int campaign_main(int argc, char **argv);
#include "verify.hpp"

static double now() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

struct BitW {
  std::string hex; unsigned cur = 0, n = 0; uint64_t bits = 0;
  void put(int b) {
    cur = 2 * cur + (b ? 1 : 0); n++; bits++;
    if (n == 4) { hex.push_back("0123456789abcdef"[cur]); cur = 0; n = 0; }
  }
  std::string done() { std::string h = hex; if (n) h.push_back("0123456789abcdef"[cur << (4 - n)]); return h; }
};

struct Ctx {
  const Problem *P; Engine *E; Opts o; int maxLevel; Stats st; FailInfo fi; int runs = 0, overflows = 0;
  uint64_t cap = 0;
};

/* Preorder emission of a run's tree(s) with "holes": split nodes at the last level D whose subtrees
   are solved later; their bits (including their own 1) are written by the sub-solve, in order. */
static bool g_fmt2 = false;   /* format 2: leaves are 00 (natural) / 01 (centred) */
static int g_lw = 1;          /* bits per leaf: 1, 2 (format 2), 3 (format 3: 000 / 001 / 010 second order) */

struct TopIter {
  const std::vector<std::vector<uint8_t>> &fl; int D; uint64_t R, r = 0; BitW &w;
  const std::function<void(uint64_t)> &before;
  std::vector<size_t> idx; std::vector<int> stk;
  TopIter(const std::vector<std::vector<uint8_t>> &f, uint64_t R_, BitW &w_, const std::function<void(uint64_t)> &b)
      : fl(f), D((int)f.size() - 1), R(R_), w(w_), before(b), idx(f.size() + 1, 0) {}
  /* emit bits up to the next hole (true) or to the end (false) */
  bool next_hole() {
    for (;;) {
      if (stk.empty()) { if (r == R) return false; before(r); r++; stk.push_back(0); }
      int l = stk.back(); stk.pop_back();
      uint8_t f = fl[l][idx[l]++];
      if (f == 0 || f == 3 || f == 4) {
        w.put(0);
        if (g_lw == 3) { w.put(f == 4); w.put(f == 3); } else if (g_lw == 2) w.put(f == 3);
        continue;
      }
      if (l == D) return true;
      w.put(1); stk.push_back(l + 1); stk.push_back(l + 1);
    }
  }
};

/* Solve a forest of R roots at depth l, writing each root's preorder bits to w in order, calling
   before(k) just before root k's bits (so that a caller can interleave its own bits). */
static RunStatus solve_forest(Ctx &C, const double *roots, uint64_t R, int l, BitW &w,
                              const std::function<void(uint64_t)> &before) {
  std::vector<std::vector<uint8_t>> fl; std::vector<double> holes;
  C.runs++;
  RunStatus r = C.E->run(roots, R, l, C.maxLevel, C.cap, fl, holes, C.st, C.fi);
  if (r == RUN_FAIL) return r;
  TopIter it(fl, R, w, before);
  if (r == RUN_OK) { it.next_hole(); return RUN_OK; }
  C.overflows++;
  const uint32_t d2 = 2 * C.P->d;
  uint64_t H = holes.size() / d2, Ch = std::max<uint64_t>(1, C.cap / 4);
  std::function<void(uint64_t)> cb = [&](uint64_t) { it.next_hole(); };
  int D = (int)fl.size() - 1;
  fl.shrink_to_fit();
  for (uint64_t s = 0; s < H; s += Ch) {
    RunStatus q = solve_forest(C, holes.data() + s * d2, std::min(Ch, H - s), l + D, w, cb);
    if (q != RUN_OK) return q;
  }
  it.next_hole();
  return RUN_OK;
}

struct Job { int l0; std::string hex; };

/* Bit reader over a hex certificate (missing bits = 0, as in the checker). */
struct BitR {
  const std::string &h; explicit BitR(const std::string &s) : h(s) {}
  inline int at(uint64_t i) const {
    uint64_t j = i / 4; if (j >= h.size()) return 0;
    char c = h[j]; int v = (c >= '0' && c <= '9') ? c - '0' : (c >= 'a' && c <= 'f') ? c - 'a' + 10 : 0;
    return (v >> (3 - i % 4)) & 1;
  }
};
static uint64_t skip_tree(const BitR &r, uint64_t pos) {
  uint64_t pending = 1;
  while (pending) { pending--; if (r.at(pos++)) pending += 2; else pos += g_lw - 1; }
  return pos;
}
/* Split a certificate at depth K: the top tree (1 = split, 0 = sub-check) and the sub-checks
   (`Top.sub l0 hex`: the subtree rooted at depth l0 <= K; a leaf above K is a sub-check "0"). */
static void split_cert(const std::string &hex, int K, BitW &top, std::vector<Job> &jobs) {
  BitR r(hex);
  struct Fr { int l; };
  std::vector<int> stk; stk.push_back(0);
  uint64_t pos = 0;
  while (!stk.empty()) {
    int l = stk.back(); stk.pop_back();
    if (l == K || !r.at(pos)) {
      uint64_t q = (l == K) ? skip_tree(r, pos) : pos + g_lw;
      BitW w; for (uint64_t i = pos; i < q; i++) w.put(r.at(i));
      jobs.push_back({l, w.done()}); top.put(0); pos = q;
    } else { top.put(1); pos++; stk.push_back(l + 1); stk.push_back(l + 1); }
  }
}

static bool read_cert_line(const char *path, std::string &line) {
  FILE *f = fopen(path, "rb"); if (!f) return false;
  std::string cur; int ch;
  line.clear();
  while ((ch = fgetc(f)) != EOF) {
    if (ch == '\n') { if (!cur.empty() && cur[0] != '#') { line = cur; break; } cur.clear(); }
    else cur.push_back((char)ch);
  }
  if (line.empty() && !cur.empty() && cur[0] != '#') line = cur;
  fclose(f); return !line.empty();
}

/* Certificates are written sealed (persist.hpp): atomically, with a "# sha256" trailer line and a
   FILE.sha256 sidecar. Readers take the first line not starting with '#', so old files still load. */
static bool write_cert_file(const char *out, const std::string &body) {
  std::string err;
  if (!write_sealed(out, body, err)) { fprintf(stderr, "realfp-grid: %s\n", err.c_str()); return false; }
  return true;
}

static bool write_split(const char *out, const Problem &P, const std::string &info, BitW &top,
                        std::vector<Job> &jobs) {
  char h[256];
  snprintf(h, sizeof h, "# realfp-grid split certificate v%d\n# problem fnv %016llx\n", P.fmt3 ? 3 : P.fmt2 ? 2 : 1,
           (unsigned long long)P.fnv);
  std::string b = std::string(h) + "# " + info + "\ntop " + top.done() + "\n";
  for (auto &j : jobs) b += "job " + std::to_string(j.l0) + " " + j.hex + "\n";
  return write_cert_file(out, b);
}

static void usage() {
  fprintf(stderr,
    "usage: realfp-grid info\n"
    "       realfp-grid prove PROBLEM -o CERT [--engine auto|fast|cpu|gpu|gpu32|gpu64|cpu-bfs] [--depth N]\n"
    "                         [--max-boxes N] [--cap N] [--threads N] [--split K] [-v]\n"
    "                         version-4 problems also: [--face-cap N] [--no-mono] [--par K]\n"
    "                         [--budget boxes|nodes] [--split-rule rotate|widest|widestrel|sens|hybrid|trial|sens2] (experimental:\n"
    "                         statistics only; any rule but rotate writes no certificate)\n"
    "       realfp-grid split PROBLEM CERT K -o SPLITCERT\n"
    "       realfp-grid minmax PROBLEM [--max] [--engine E] [--depth N] [--cap N] [--tol X] [--time S]\n"
    "       realfp-grid batch LIST [prove options]   (LIST lines: PROBLEM CERT [prove options]; '#' comments)\n"
    "                  batch also: [--resume] [--journal FILE]\n"
    "       realfp-grid verify FILE... [--problem PROBLEM] [--replay] [--sealed] [-q]\n"
    "       realfp-grid manifest -o MANIFEST FILE...\n"
    "       realfp-grid campaign init|run|status|check|manifest DIR ...   (docs/Campaign.md)\n");
  exit(2);
}

static Engine *pick(const std::string &eng, const Problem &P, const Opts &o) {
  Engine *E = nullptr;
  if (eng == "gpu" || eng == "gpu32" || eng == "auto" || eng == "fast") E = make_gpu(P, o, true);
  else if (eng == "gpu64") E = make_gpu(P, o, false);
  if (!E && eng != "auto" && eng != "cpu" && eng != "fast") { fprintf(stderr, "realfp-grid: no usable GPU (engine %s)\n", eng.c_str()); exit(4); }
  if (!E) E = make_cpu(P, o);
  return E;
}

static void print_box(const Problem &P, const double *b) {
  for (uint32_t j = 0; j < P.d; j++) printf("%s[%.17g, %.17g]", j ? " x " : "", b[2 * j], b[2 * j + 1]);
}

/* prove on a version-4 problem (format-4 certificate): CPU search (disj.cpp). Options as for
   prove, plus --face-cap N, --no-mono, --par K. --engine gpu (or cpu-bfs): breadth-first batch
   search (leaf tests on the GPU, or CPU threads if no GPU; monotonicity nodes on CPU threads);
   else the CPU depth-first search. */
static int prove_v4(int argc, char **argv) {
  const char *pf = argv[2], *out = nullptr;
  OptsV o; std::string eng = "auto";
  bool statsLine = false; std::string ruleName = "rotate";
  for (int i = 3; i < argc; i++) {
    std::string a = argv[i];
    auto val = [&]() -> const char * { if (i + 1 >= argc) usage(); return argv[++i]; };
    if (a == "-o") out = val();
    else if (a == "--engine") eng = val();
    else if (a == "--depth") o.maxDepth = atoi(val());
    else if (a == "--max-boxes") o.maxBoxes = strtoull(val(), nullptr, 10);
    else if (a == "--threads") o.threads = atoi(val());
    else if (a == "--face-cap") o.faceCap = strtoull(val(), nullptr, 10);
    else if (a == "--no-mono") o.mono = false;
    else if (a == "--par") o.par = atoi(val());
    else if (a == "--cap") val();
    else if (a == "-v") o.verbose = true;
    else if (a == "--budget") { std::string v = val(); if (v != "nodes" && v != "boxes") usage(); o.nodeBudget = v == "nodes"; }
    else if (a == "--split-rule") {
      /* EXPERIMENTAL (docs/SplitExperiment.md): search statistics only */
      std::string r = val(); statsLine = true;
      const char *names[] = {"rotate", "widest", "widestrel", "sens", "hybrid", "trial", "sens2"};
      int k = -1;
      for (int t = 0; t < 7; t++) if (r == names[t]) k = t;
      if (k < 0) { fprintf(stderr, "realfp-grid: --split-rule rotate|widest|widestrel|sens|hybrid|trial|sens2\n"); return 2; }
      o.splitRule = k; ruleName = r;
    }
    else usage();
  }
  if (!out) usage();
  Problem4 P; std::string err;
  if (!read_problem4(pf, P, err)) { fprintf(stderr, "realfp-grid: %s\n", err.c_str()); return 2; }
  if (o.maxDepth <= 0) o.maxDepth = std::min(1000, 30 * (int)P.d);
  if (o.faceCap == 0) o.faceCap = 128;
  double t0 = now();
  std::string hex; StatsV st; std::string engName = "cpu-fp64 (format 4)"; double bs = -1;
  std::string gpuNote;   /* fast mode: why the GPU search stopped (printed, not in the certificate) */
  /* --engine gpu / cpu-bfs: breadth-first batch search */
  bool bfs = eng == "gpu" || eng == "gpu64" || eng == "cpu-bfs";
  int r;
  if (eng == "fast") {
    /* --engine fast (interval_grid (fast := true), docs/Flyspeck.md). With a GPU: a short CPU
       depth-first probe (monotonicity nodes, work sharing; small certificates for easy problems,
       RFG_FAST_PROBE boxes, default 2M), then the GPU breadth-first search without monotonicity
       nodes (fastest on big problems), then, if that fails, the full CPU depth-first search.
       Without a GPU: the CPU depth-first search (as --engine cpu). */
    std::string d;
    bool g = gpu_available(d) && !getenv("RFG_FAST_NO_GPU");
    r = 1;
    if (g) {
      OptsV q = o;
      uint64_t probe = getenv("RFG_FAST_PROBE") ? strtoull(getenv("RFG_FAST_PROBE"), nullptr, 10) : 2000000ull;
      q.maxBoxes = o.maxBoxes ? std::min<uint64_t>(o.maxBoxes, probe) : probe;
      StatsV s0;
      r = probe ? search_v4(P, q, hex, s0) : 1;
      if (r == 0) { st = s0; engName = "cpu-fp64 (format 4; fast: CPU probe)"; }
      else {
        if (o.verbose) fprintf(stderr, "realfp-grid: fast: the CPU probe (%llu boxes) did not finish; GPU breadth-first search\n",
                               (unsigned long long)q.maxBoxes);
        OptsV gq = o; gq.mono = false;
        StatsV s1;
        r = search_v4_bfs(P, gq, true, hex, s1, engName, bs);
        s1.boxes += s0.boxes; st = s1;
        engName += "; fast";
        if (r == 3) {
          /* a GPU (or host memory) failure: not fatal here, the CPU depth-first search follows */
          gpuNote = "; the GPU search stopped: " + engName;
          fprintf(stderr, "realfp-grid: fast: the GPU search stopped (%s); CPU depth-first search\n", engName.c_str());
        } else if (r != 0 && o.verbose) fprintf(stderr, "realfp-grid: fast: the GPU search failed; CPU depth-first search\n");
      }
    }
    if (r != 0) {
      StatsV s2;
      r = search_v4(P, o, hex, s2);
      s2.boxes += st.boxes; st = s2;
      engName = g ? "cpu-fp64 (format 4; fast: depth-first after GPU)" : "cpu-fp64 (format 4; fast: no GPU)";
    }
  } else
    r = bfs ? search_v4_bfs(P, o, eng != "cpu-bfs", hex, st, engName, bs) : search_v4(P, o, hex, st);
  double t1 = now();
  if (statsLine)
    printf("STATS rule=%s closed=%d boxes=%llu nodes=%llu leaves=%llu cen=%llu q2=%llu mono=%llu maxdepth=%u secs=%.3f engine=%s\n",
           ruleName.c_str(), r == 0, (unsigned long long)st.boxes, (unsigned long long)st.nodes,
           (unsigned long long)st.leaves, (unsigned long long)st.cen, (unsigned long long)st.q2,
           (unsigned long long)st.mono, st.maxl, t1 - t0, engName.c_str());
  if (o.splitRule != 0) {
    /* an experimental rule's tree is not a format-4 certificate (the checker splits by splitVar) */
    printf("%s: experimental --split-rule %s, no certificate written\n", r == 0 ? "CLOSED" : "OPEN", ruleName.c_str());
    return r == 0 ? 0 : 1;
  }
  if (r == 3) {
    /* exit 3: a GPU failure (as a CUDA error), not "no certificate" */
    printf("FAIL: GPU failure, no certificate (%s, %.3f s, %llu boxes evaluated); try --engine cpu or fast\n",
           engName.c_str(), t1 - t0, (unsigned long long)st.boxes);
    return 3;
  }
  if (r != 0) {
    printf("FAIL: no format-4 certificate within depth %d / %llu boxes (%s, %.3f s, %llu boxes evaluated%s)\n",
           o.maxDepth, (unsigned long long)o.maxBoxes, engName.c_str(), t1 - t0, (unsigned long long)st.boxes,
           gpuNote.c_str());
    return 1;
  }
  std::string per;
  for (size_t j = 0; j < st.perAtom.size(); j++) per += (j ? ", " : "") + std::to_string(st.perAtom[j]);
  char info[768];
  std::string bst = bs >= 0 ? ", leaf batches " + std::to_string(bs) + " s" : "";
  snprintf(info, sizeof info, "engine %s, %llu boxes evaluated, certificate %llu hex / %llu leaves "
           "(%llu centred, %llu second order; per disjunct [%s]), %llu monotonicity nodes",
           engName.c_str(), (unsigned long long)st.boxes, (unsigned long long)hex.size(), (unsigned long long)st.leaves,
           (unsigned long long)st.cen, (unsigned long long)st.q2, per.c_str(), (unsigned long long)st.mono);
  /* the certificate's comment has no timings, so the file is reproducible; they are printed only */
  char tim[128]; snprintf(tim, sizeof tim, ", %.3f s%s", t1 - t0, bst.c_str());
  {
    char h[128]; snprintf(h, sizeof h, "# realfp-grid certificate v4\n# problem fnv %016llx\n", (unsigned long long)P.fnv);
    if (!write_cert_file(out, std::string(h) + "# " + info + "\n" + hex + "\n")) return 2;
  }
  printf("OK: %s%s%s -> %s\n", info, tim, gpuNote.c_str(), out);
  return 0;
}

static int main1(int argc, char **argv) {
  if (argc < 2) usage();
  std::string mode = argv[1];
  if (mode == "info") {
    std::string d; bool g = gpu_available(d);
    printf("realfp-grid 1\nengines: cpu-fp64%s\ngpu: %s\n", g ? ", gpu-fp32, gpu-fp64" : "", d.c_str());
    return 0;
  }
  if (mode == "verify") return verify_main(argc, argv);
  if (mode == "campaign") return campaign_main(argc, argv);
  if (mode == "manifest") {
    /* realfp-grid manifest -o MANIFEST FILE...: sha256sum-format digests (check with
       `sha256sum -c MANIFEST` in the files' directory) */
    if (argc < 5 || strcmp(argv[2], "-o") != 0) usage();
    std::string out, err;
    for (int i = 4; i < argc; i++) {
      FILE *f = fopen(argv[i], "rb"); if (!f) { fprintf(stderr, "realfp-grid: cannot read %s\n", argv[i]); return 2; }
      Sha256 h; char buf[1 << 16]; size_t n;
      while ((n = fread(buf, 1, sizeof buf, f)) > 0) h.update(buf, n);
      fclose(f);
      out += h.hex() + "  " + argv[i] + "\n";
    }
    if (!atomic_write(argv[3], out, err)) { fprintf(stderr, "realfp-grid: %s\n", err.c_str()); return 2; }
    printf("OK: %d files -> %s\n", argc - 4, argv[3]);
    return 0;
  }
  if (mode == "split") {
    if (argc != 7 || strcmp(argv[5], "-o") != 0) usage();
    Problem P; std::string err;
    if (!read_problem(argv[2], P, err)) { fprintf(stderr, "realfp-grid: %s\n", err.c_str()); return 2; }
    g_fmt2 = P.fmt2; g_lw = P.fmt3 ? 3 : P.fmt2 ? 2 : 1;
    std::string hex;
    if (!read_cert_line(argv[3], hex)) { fprintf(stderr, "realfp-grid: cannot read %s\n", argv[3]); return 2; }
    int K = atoi(argv[4]);
    double t0 = now();
    BitW top; std::vector<Job> jobs;
    split_cert(hex, K, top, jobs);
    if (!write_split(argv[6], P, std::string("split of ") + argv[3], top, jobs)) { fprintf(stderr, "realfp-grid: cannot write %s\n", argv[6]); return 2; }
    printf("OK: %zu sub-checks (depth %d), %.3f s -> %s\n", jobs.size(), K, now() - t0, argv[6]);
    return 0;
  }
  if (argc < 3) usage();
  if (mode == "prove" && is_problem4(argv[2])) return prove_v4(argc, argv);
  const char *pf = argv[2], *out = nullptr;
  Opts o; std::string eng = "auto"; int K = -1; bool mx = false; double tol = 0, tmax = 0;
  for (int i = 3; i < argc; i++) {
    std::string a = argv[i];
    auto val = [&]() -> const char * { if (i + 1 >= argc) usage(); return argv[++i]; };
    if (a == "-o") out = val();
    else if (a == "--engine") eng = val();
    else if (a == "--depth") o.maxDepth = atoi(val());
    else if (a == "--max-boxes") o.maxBoxes = strtoull(val(), nullptr, 10);
    else if (a == "--cap") o.cap = strtoull(val(), nullptr, 10);
    else if (a == "--threads") o.threads = atoi(val());
    else if (a == "--split") K = atoi(val());
    else if (a == "--max") mx = true;
    else if (a == "--tol") tol = atof(val());
    else if (a == "--time") tmax = atof(val());
    else if (a == "-v") o.verbose = true;
    else usage();
  }
  Problem P; std::string err;
  if (!read_problem(pf, P, err)) { fprintf(stderr, "realfp-grid: %s\n", err.c_str()); return 2; }
  g_fmt2 = P.fmt2; g_lw = P.fmt3 ? 3 : P.fmt2 ? 2 : 1;
  if (o.maxDepth <= 0) o.maxDepth = std::min(1000, 30 * (int)P.d);
  Engine *E = pick(eng, P, o);
  std::unique_ptr<Engine> Eown(E);   /* freed per problem (batch mode) */
  double box[2 * RFG_MAXD];
  for (uint32_t j = 0; j < P.d; j++) { box[2 * j] = P.lo[j]; box[2 * j + 1] = P.hi[j]; }

  if (mode == "prove") {
    if (!out) usage();
    Ctx C; C.P = &P; C.E = E; C.o = o; C.maxLevel = o.maxDepth;
    C.cap = o.cap ? o.cap : E->default_cap();
    double t0 = now();
    BitW w; std::function<void(uint64_t)> none = [](uint64_t) {};
    RunStatus r = solve_forest(C, box, 1, 0, w, none);
    double t1 = now();
    if (r != RUN_OK) {
      if (C.fi.level < 0) printf("FAIL: box budget %llu exhausted after %.3f s\n", (unsigned long long)o.maxBoxes, t1 - t0);
      else {
        printf("FAIL: no certificate within depth %d (%s, %.3f s, %llu boxes).\n  box at level %d: ", o.maxDepth, E->name(),
               t1 - t0, (unsigned long long)C.st.boxes, C.fi.level);
        print_box(P, C.fi.box);
        printf("\n  fp64 enclosure of f there: [%.17g, %.17g], bound %s %.17g\n", C.fi.flo, C.fi.fhi, P.upper ? "<=" : ">=", P.c);
        bool refuted = P.upper ? C.fi.flo > P.c : C.fi.fhi < P.c;
        if (refuted) printf("  REFUTED: the bound is false on this whole box.\n");
        else {
          double mid[2 * RFG_MAXD];
          for (uint32_t j = 0; j < P.d; j++) {
            volatile double a = C.fi.box[2 * j] * 0.5, b = C.fi.box[2 * j + 1] * 0.5; mid[2 * j] = mid[2 * j + 1] = a + b;
          }
          Engine *ex = make_cpu(P, o); double flo, fhi, plo, phi;
          ex->eval_mm(mid, 1, &flo, &fhi, &plo, &phi); delete ex;
          printf("  at its midpoint f in [%.17g, %.17g]%s\n", flo, fhi,
                 (P.upper ? flo > P.c : fhi < P.c) ? ": REFUTED, the bound is false at this point" : "");
        }
      }
      return 1;
    }
    char info[512];
    char cen[64] = "";
    if (P.fmt3) snprintf(cen, sizeof cen, " (%llu centred, %llu second order)", (unsigned long long)C.st.cen, (unsigned long long)C.st.q2);
    else if (P.fmt2) snprintf(cen, sizeof cen, " (%llu centred)", (unsigned long long)C.st.cen);
    snprintf(info, sizeof info, "engine %s, %llu boxes evaluated, certificate %llu bits / %llu leaves%s, depth %d, %d runs",
             E->name(), (unsigned long long)C.st.boxes, (unsigned long long)w.bits,
             (unsigned long long)C.st.leaves, cen, C.st.maxLevel, C.runs);
    /* no timing in the file (reproducible bytes); printed only */
    char tim[64]; snprintf(tim, sizeof tim, ", %.3f s", t1 - t0);
    std::string hex = w.done();
    if (K >= 0) {
      BitW top; std::vector<Job> jobs;
      split_cert(hex, K, top, jobs);
      if (!write_split(out, P, info, top, jobs)) { fprintf(stderr, "realfp-grid: cannot write %s\n", out); return 2; }
      printf("OK: %s%s, %zu sub-checks (split at depth %d) -> %s\n", info, tim, jobs.size(), K, out);
      return 0;
    }
    {
      char h[128];
      snprintf(h, sizeof h, "# realfp-grid certificate v%d\n# problem fnv %016llx\n", P.fmt3 ? 3 : P.fmt2 ? 2 : 1,
               (unsigned long long)P.fnv);
      if (!write_cert_file(out, std::string(h) + "# " + info + "\n" + hex + "\n")) return 2;
    }
    printf("OK: %s%s -> %s\n", info, tim, out);
    return 0;
  }

  if (mode == "minmax") {
    /* branch and bound for min f (or max f with --max) over the box; rigorous enclosure [L, U]
       of the extremum: U from point evaluations (midpoints), L from box enclosures. */
    const uint32_t d = P.d;
    uint64_t cap = o.cap ? o.cap : (1ull << 22);
    double t0 = now();
    std::vector<double> cur(2 * d); for (uint32_t j = 0; j < 2 * d; j++) cur[j] = box[(j % 2) ? 2 * (j / 2) + 1 : 2 * (j / 2)];
    for (uint32_t j = 0; j < d; j++) { cur[2 * j] = box[2 * j]; cur[2 * j + 1] = box[2 * j + 1]; }
    /* SoA with n = 1 equals AoS */
    uint64_t n = 1; double U = INFINITY, dropped = INFINITY; std::vector<double> arg(d);
    uint64_t evals = 0; int L = 0; double Lb = -INFINITY;
    for (L = 0; L <= o.maxDepth; L++) {
      std::vector<double> flo(n), fhi(n), plo(n), phi(n);
      E->eval_mm(cur.data(), n, flo.data(), fhi.data(), plo.data(), phi.data());
      evals += n;
      /* work with g = f (min) or g = -f (max) */
      std::vector<double> glo(n), gpu(n);
      for (uint64_t i = 0; i < n; i++) {
        double lo = mx ? -fhi[i] : flo[i], pu = mx ? -plo[i] : phi[i];
        glo[i] = (lo != lo) ? -INFINITY : lo;
        gpu[i] = (pu != pu) ? INFINITY : pu;
        if (pu == pu && pu < U) {
          U = pu;
          for (uint32_t j = 0; j < d; j++) arg[j] = 0.5 * cur[(2 * j) * n + i] + 0.5 * cur[(2 * j + 1) * n + i];
        }
      }
      double mn = dropped;
      std::vector<uint64_t> keep;
      for (uint64_t i = 0; i < n; i++) { if (glo[i] <= U) { keep.push_back(i); mn = std::min(mn, glo[i]); } }
      Lb = mn;
      bool stop = keep.empty() || (tol > 0 && U - Lb <= tol) || L == o.maxDepth || (tmax > 0 && now() - t0 > tmax);
      if (o.verbose) fprintf(stderr, "level %d: %llu boxes, %zu kept, [%.17g, %.17g]\n", L, (unsigned long long)n, keep.size(), Lb, U);
      if (stop) break;
      if (2 * keep.size() > cap) {
        /* keep 3/4 by lowest enclosure (to raise the lower bound) and 1/4 by lowest midpoint
           value (to find better points); the lower bound of the dropped boxes is remembered */
        std::sort(keep.begin(), keep.end(), [&](uint64_t a, uint64_t b) { return glo[a] < glo[b]; });
        size_t k = cap / 2, k1 = 3 * k / 4;
        std::sort(keep.begin() + k1, keep.end(), [&](uint64_t a, uint64_t b) { return gpu[a] < gpu[b]; });
        for (size_t t = k; t < keep.size(); t++) dropped = std::min(dropped, glo[keep[t]]);
        keep.resize(k);
      }
      uint64_t n2 = 2 * keep.size(); uint32_t vi = L % d;
      std::vector<double> nx(2 * d * n2);
      for (uint64_t t = 0; t < keep.size(); t++) {
        uint64_t i = keep[t];
        for (uint32_t j = 0; j < 2 * d; j++) { nx[j * n2 + 2 * t] = cur[j * n + i]; nx[j * n2 + 2 * t + 1] = cur[j * n + i]; }
        volatile double a = cur[(2 * vi) * n + i] * 0.5, b = cur[(2 * vi + 1) * n + i] * 0.5; double m = a + b;
        nx[(2 * vi + 1) * n2 + 2 * t] = m; nx[(2 * vi) * n2 + 2 * t + 1] = m;
      }
      cur.swap(nx); n = n2;
    }
    double t1 = now();
    double lo = mx ? -U : Lb, hi = mx ? -Lb : U;
    printf("%s f in [%.17g, %.17g] (%s, %llu boxes, depth %d, %.3f s)\n", mx ? "max" : "min", lo, hi,
           E->name(), (unsigned long long)evals, L, t1 - t0);
    printf("  attained (rigorously, at a point) %s %.17g at (", mx ? ">=" : "<=", mx ? -U : U);
    for (uint32_t j = 0; j < d; j++) printf("%s%.17g", j ? ", " : "", arg[j]);
    printf(")\n");
    return 0;
  }
  usage();
  return 2;
}

/* realfp-grid batch LIST [options]: many `prove` runs in one process, so the CUDA context, the
   NVRTC-compiled tapes (one module per distinct tape, also shared between problems) and the
   process start are paid once. Each LIST line is "PROBLEM CERT [options]" (blank lines and lines
   starting with '#' are skipped); the options after LIST apply to every line, a line's own
   options come after them (and so override). Output: one OK / FAIL block per problem, prefixed
   with "[i/N] PROBLEM", then a summary line. Exit 0 if all were proved, else 1. */
static int batch(int argc, char **argv) {
  if (argc < 3) usage();
  FILE *f = fopen(argv[2], "rb");
  if (!f) { fprintf(stderr, "realfp-grid: cannot read %s\n", argv[2]); return 2; }
  std::vector<std::vector<std::string>> lines;
  char buf[8192];
  while (fgets(buf, sizeof buf, f)) {
    std::vector<std::string> w; std::string cur;
    for (char *c = buf; *c; c++) {
      if (*c == ' ' || *c == '\t' || *c == '\n' || *c == '\r') { if (!cur.empty()) { w.push_back(cur); cur.clear(); } }
      else cur.push_back(*c);
    }
    if (!cur.empty()) w.push_back(cur);
    if (w.empty() || w[0][0] == '#') continue;
    if (w.size() < 2) { fprintf(stderr, "realfp-grid: batch line needs PROBLEM CERT: %s", buf); fclose(f); return 2; }
    lines.push_back(w);
  }
  fclose(f);
  /* --resume: skip lines whose certificate is already there, sealed, with a matching sidecar and
     problem fingerprint (a crash or kill loses at most the problem in progress: certificates are
     written atomically). --journal FILE: one CRC'd JSON line per proved problem (persist.hpp). */
  bool resume = false; std::string journal;
  std::vector<std::string> pass;
  for (int j = 3; j < argc; j++) {
    std::string a = argv[j];
    if (a == "--resume") resume = true;
    else if (a == "--journal" && j + 1 < argc) journal = argv[++j];
    else pass.push_back(a);
  }
  /* warm up CUDA once if a GPU engine may be used */
  { std::string d; (void)gpu_available(d); }
  double t0 = now(); int ok = 0, fail = 0, skipped = 0;
  for (size_t i = 0; i < lines.size(); i++) {
    if (resume && file_exists(lines[i][1])) {
      Problem P; Problem4 P4; std::string err, msg; VOpts vo; VStats vs; vo.sealed = true;
      bool v4 = is_problem4(lines[i][0].c_str());
      bool rd = v4 ? read_problem4(lines[i][0].c_str(), P4, err) : read_problem(lines[i][0].c_str(), P, err);
      if (rd) {
        if (v4) vo.P4 = &P4; else vo.P = &P;
        if (verify_file(lines[i][1], vo, vs, msg) == 0) {
          printf("[%zu/%zu] %s: already proved (%s)\n", i + 1, lines.size(), lines[i][0].c_str(), vs.sealMsg.c_str());
          ok++; skipped++; continue;
        }
        printf("[%zu/%zu] %s: existing %s not usable (%s); proving again\n", i + 1, lines.size(), lines[i][0].c_str(),
               lines[i][1].c_str(), msg.c_str());
      }
    }
    std::vector<std::string> a = {argv[0], "prove", lines[i][0], "-o", lines[i][1]};
    for (auto &x : pass) a.push_back(x);
    for (size_t j = 2; j < lines[i].size(); j++) a.push_back(lines[i][j]);
    std::vector<char *> av; for (auto &x : a) av.push_back(&x[0]);
    printf("[%zu/%zu] %s\n", i + 1, lines.size(), lines[i][0].c_str()); fflush(stdout);
    double t1 = now();
    int r = main1((int)av.size(), av.data());
    printf("[%zu/%zu] %s: %s (%.3f s)\n", i + 1, lines.size(), lines[i][0].c_str(), r == 0 ? "proved" : "FAILED", now() - t1);
    fflush(stdout);
    (r == 0 ? ok : fail)++;
    if (!journal.empty() && r == 0) {
      std::string body, err;
      std::string side;
      if (read_file(lines[i][1] + ".sha256", side)) side = side.substr(0, 64);
      char b[256]; snprintf(b, sizeof b, "{\"line\":%zu,\"secs\":%.3f,\"sha256\":\"%s\"", i + 1, now() - t1, side.c_str());
      body = std::string(b) + ",\"problem\":\"" + lines[i][0] + "\",\"cert\":\"" + lines[i][1] + "\"";
      if (!journal_append(journal, journal_line(body), err)) fprintf(stderr, "realfp-grid: %s\n", err.c_str());
    }
  }
  printf("batch: %d proved (%d already), %d failed, %.3f s\n", ok, skipped, fail, now() - t0);
  return fail ? 1 : 0;
}

int main(int argc, char **argv) {
  if (argc >= 2 && std::string(argv[1]) == "batch") return batch(argc, argv);
  return main1(argc, argv);
}
