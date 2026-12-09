/* realfp-grid campaign: multi-pass certified search over chunks (docs/Campaign.md).

   A campaign directory DIR holds
     campaign.cfg        parameters (sealed key/value lines)
     problem.problem     the version-4 problem (its SHA-256 is in campaign.cfg)
     LOCK                flock(2) of the single writer (campaign run)
     journal.jsonl       one CRC'd JSON line per finished chunk (informational: every total is
                         recomputed from the chunk files)
     pass<p>/<i>.chunk   chunk i of pass p (sealed, with a .sha256 sidecar)
     bad/                chunk files that failed validation (moved, never deleted)
     MANIFEST.sha256, manifest.tsv   written when the campaign is complete (campaign manifest)

   A chunk is named by a path: a string of 0/1 split choices from the problem box under the
   checker's split rule (verify.cpp path_box); its depth is the length of the path. Pass 0 is all
   2^depth0 paths of length depth0 (in binary counting order). A chunk's file is a format-4 search
   from its root box with at most caps[p] boxes; boxes left over when the budget is used up are
   "open" leaves. Pass p+1 consists of, for each chunk of pass p in order and each of its open
   leaves (path q) in preorder, the 2^resplit paths q s (s in {0,1}^resplit, binary counting
   order). The campaign is complete when a pass has no open leaves.

   Nothing here is trusted: chunk files are re-validated (sealed, root = box of its path, the tree
   structure, the end counts) every time they are read, and the Lean side checks every tree
   again (RealFPGrid/Campaign.lean). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <unistd.h>
#include <atomic>
#include <chrono>
#include <map>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
#include "ops.hpp"
#include "grid.hpp"
#include "persist.hpp"
#include "verify.hpp"

static double now_() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
static uint32_t wOfC(uint32_t n) { uint32_t w = 0; if (n <= 1) return 0; n -= 1; while (n) { w++; n >>= 1; } return w; }

struct Cfg {
  std::string problemSha, problemFnv, engine = "cpu";
  uint32_t depth0 = 0, resplit = 3, maxPasses = 8; int maxDepth = 0;
  std::vector<uint64_t> caps;
  bool mono = true; uint64_t faceCap = 128; int par = 6;
  bool nodeBudget = false;   /* "budget nodes": caps count tree nodes, not face-search boxes */
  uint64_t cap(uint32_t p) const { return caps.empty() ? 1000000 : caps[std::min<size_t>(p, caps.size() - 1)]; }
};

static std::string cfg_text(const Cfg &c) {
  std::string s = "# realfp-grid campaign v1\n";
  s += "problem_sha256 " + c.problemSha + "\n";
  s += "problem_fnv " + c.problemFnv + "\n";
  s += "depth0 " + std::to_string(c.depth0) + "\n";
  s += "resplit " + std::to_string(c.resplit) + "\n";
  s += "caps";
  for (size_t i = 0; i < c.caps.size(); i++) s += (i ? "," : " ") + std::to_string(c.caps[i]);
  s += "\nmax_passes " + std::to_string(c.maxPasses) + "\n";
  s += "maxdepth " + std::to_string(c.maxDepth) + "\n";
  s += "engine " + c.engine + "\n";
  s += "mono " + std::string(c.mono ? "1" : "0") + "\n";
  s += "face_cap " + std::to_string(c.faceCap) + "\n";
  s += "par " + std::to_string(c.par) + "\n";
  if (c.nodeBudget) s += "budget nodes\n";   /* absent: boxes (campaigns made before the key existed) */
  return s;
}

static std::vector<uint64_t> parse_caps(const std::string &s) {
  std::vector<uint64_t> v; size_t i = 0;
  while (i < s.size()) {
    size_t j = s.find(',', i); if (j == std::string::npos) j = s.size();
    v.push_back((uint64_t)strtod(s.substr(i, j - i).c_str(), nullptr));
    i = j + 1;
  }
  return v;
}

static bool read_cfg(const std::string &dir, Cfg &c, std::string &err) {
  std::string body, m;
  SealStatus s = check_sealed(dir + "/campaign.cfg", true, m, &body);
  if (s != SEAL_OK) { err = "campaign.cfg: " + m; return false; }
  if (body.rfind("# realfp-grid campaign v1\n", 0) != 0) { err = "campaign.cfg: bad header"; return false; }
  size_t i = 0;
  while (i < body.size()) {
    size_t j = body.find('\n', i); if (j == std::string::npos) j = body.size();
    std::string ln = body.substr(i, j - i); i = j + 1;
    if (ln.empty() || ln[0] == '#') continue;
    size_t sp = ln.find(' ');
    std::string k = ln.substr(0, sp), v = sp == std::string::npos ? "" : ln.substr(sp + 1);
    if (k == "problem_sha256") c.problemSha = v;
    else if (k == "problem_fnv") c.problemFnv = v;
    else if (k == "depth0") c.depth0 = (uint32_t)atoi(v.c_str());
    else if (k == "resplit") c.resplit = (uint32_t)atoi(v.c_str());
    else if (k == "caps") c.caps = parse_caps(v);
    else if (k == "max_passes") c.maxPasses = (uint32_t)atoi(v.c_str());
    else if (k == "maxdepth") c.maxDepth = atoi(v.c_str());
    else if (k == "engine") c.engine = v;
    else if (k == "mono") c.mono = v == "1";
    else if (k == "face_cap") c.faceCap = strtoull(v.c_str(), nullptr, 10);
    else if (k == "par") c.par = atoi(v.c_str());
    else if (k == "budget" && (v == "nodes" || v == "boxes")) c.nodeBudget = v == "nodes";
    else { err = "campaign.cfg: unknown key " + k; return false; }
  }
  return true;
}

/* the campaign's problem, checked against the SHA-256 recorded in campaign.cfg */
static bool load_problem(const std::string &dir, const Cfg &c, Problem4 &P, std::string &err) {
  std::string pf = dir + "/problem.problem", text;
  if (!read_file(pf, text)) { err = "cannot read " + pf; return false; }
  if (sha256_hex(text.data(), text.size()) != c.problemSha) { err = "problem.problem: SHA-256 differs from campaign.cfg"; return false; }
  if (!read_problem4(pf.c_str(), P, err)) return false;
  if (P.ds != P.d) { err = "problems with parameters (a `split` line) are not supported by campaigns"; return false; }
  if (P.sr != 0) { err = "format-4c problems (a `splitrule widest` line) are not supported by campaigns yet"; return false; }
  char h[32]; snprintf(h, sizeof h, "%016llx", (unsigned long long)P.fnv);
  if (c.problemFnv != h) { err = "problem.problem: fingerprint differs from campaign.cfg"; return false; }
  return true;
}

static std::string pass_dir(const std::string &dir, uint32_t p) { return dir + "/pass" + std::to_string(p); }
static std::string chunk_file(const std::string &dir, uint32_t p, size_t i) {
  char b[32]; snprintf(b, sizeof b, "/%08zu.chunk", i);
  return pass_dir(dir, p) + b;
}
static std::string bits_str(uint64_t x, uint32_t n) {
  std::string s(n, '0');
  for (uint32_t t = 0; t < n; t++) if ((x >> (n - 1 - t)) & 1) s[t] = '1';
  return s;
}
static std::vector<std::string> pass0_paths(const Cfg &c) {
  std::vector<std::string> v;
  for (uint64_t x = 0; x < (1ull << c.depth0); x++) v.push_back(bits_str(x, c.depth0));
  return v;
}
static std::vector<std::string> next_paths(const Cfg &c, const std::vector<std::vector<std::string>> &opens) {
  std::vector<std::string> v;
  for (auto &o : opens)
    for (auto &q : o)
      for (uint64_t x = 0; x < (1ull << c.resplit); x++) v.push_back(q + bits_str(x, c.resplit));
  return v;
}

/* ---- bits (0, 1, 2 = open) -> chunk container: a top tree over the open leaves, a job record
   for each maximal closed subtree, an open record for each open leaf ---- */
struct Conv {
  const std::vector<uint8_t> &b; uint32_t wk, wd;
  std::vector<uint32_t> end; std::vector<char> hasOpen;
  std::vector<uint8_t> topBits; std::vector<std::string> recs; std::vector<std::string> openPaths;
  uint64_t nj = 0, no = 0;
  Conv(const std::vector<uint8_t> &bb, uint32_t k, uint32_t d) : b(bb), wk(wOfC(k)), wd(wOfC(d)), end(bb.size() + 1, 0), hasOpen(bb.size() + 1, 0) {}
  uint32_t rd(size_t p, uint32_t w) const { uint32_t x = 0; for (uint32_t t = 0; t < w; t++) x = 2 * x + (p + t < b.size() ? b[p + t] : 0); return x; }
  /* end of the subtree at pos (act: the mono face's atom, or -1) */
  bool scan(size_t pos, int act, size_t &e) {
    if (pos >= b.size()) return false;
    uint8_t x = b[pos];
    if (x == 2) { hasOpen[pos] = 1; e = pos + 1; end[pos] = (uint32_t)e; return true; }
    if (x == 1) {
      size_t e1, e2;
      if (!scan(pos + 1, act, e1) || !scan(e1, act, e2)) return false;
      hasOpen[pos] = hasOpen[pos + 1] || hasOpen[e1];
      e = e2; end[pos] = (uint32_t)e; return true;
    }
    if (pos + 2 >= b.size()) return false;
    int b1 = b[pos + 1], b2 = b[pos + 2];
    if (b1 > 1 || b2 > 1) return false;
    size_t p = pos + 3;
    int j = act;
    if (act < 0) { j = (int)rd(p, wk); p += wk; }
    if (b1 && b2) {
      p += wd + 1;
      size_t ef;
      if (!scan(p, j, ef)) return false;
      if (hasOpen[p]) return false;   /* never: face searches have no open leaves */
      e = ef;
    } else e = p;
    end[pos] = (uint32_t)e; return true;
  }
  static void hexOf(const std::vector<uint8_t> &b, size_t s, size_t e, std::string &h) {
    unsigned cur = 0, n = 0;
    for (size_t i = s; i < e; i++) { cur = 2 * cur + b[i]; if (++n == 4) { h.push_back("0123456789abcdef"[cur]); cur = n = 0; } }
    if (n) h.push_back("0123456789abcdef"[cur << (4 - n)]);
  }
  size_t emit(size_t pos, uint32_t l, std::string &path) {
    if (b[pos] == 2) {
      topBits.push_back(0); recs.push_back("open " + std::to_string(l)); openPaths.push_back(path); no++;
      return pos + 1;
    }
    if (b[pos] == 1 && hasOpen[pos]) {
      topBits.push_back(1);
      path.push_back('0'); size_t p = emit(pos + 1, l + 1, path);
      path.back() = '1'; p = emit(p, l + 1, path);
      path.pop_back();
      return p;
    }
    topBits.push_back(0);
    std::string h = "job " + std::to_string(l) + " ";
    hexOf(b, pos, end[pos], h);
    recs.push_back(h); nj++;
    return end[pos];
  }
};

/* one chunk: search, convert, write. Returns 0 ok, 1 search failed, 2 io */
struct ChunkRes { uint64_t nj = 0, no = 0, boxes = 0, nodes = 0, leaves = 0; double secs = 0; std::string sha, err; };

static int run_chunk(const std::string &dir, const Cfg &c, const Problem4 &P, uint32_t pass, size_t idx,
                     const std::string &path, int threads, ChunkRes &res) {
  double t0 = now_();
  double env[2 * RFG_MAXD]; uint32_t l0; std::string err;
  if (!path_box(P, path, env, l0, err)) { res.err = err; return 1; }
  Problem4 Q = P;
  for (uint32_t j = 0; j < P.d; j++) { Q.lo[j] = env[2 * j]; Q.hi[j] = env[2 * j + 1]; }
  OptsV o;
  o.maxDepth = c.maxDepth; o.maxBoxes = c.cap(pass); o.faceCap = c.faceCap; o.mono = c.mono;
  o.threads = threads; o.par = c.par; o.l0 = l0; o.nodeBudget = c.nodeBudget;
  std::vector<uint8_t> bits; StatsV st;
  std::string engName = "cpu-fp64 (format 4, open leaves)";
  int r;
  if (c.engine == "cpu") {
    o.openLeaves = true;
    r = search_v4_raw(Q, o, bits, st);
    if (r != 0) { res.err = "search failed (a NaN split point or a failed face search?)"; return 1; }
  } else {
    /* breadth-first engines: all or nothing per chunk (a failed chunk is one open leaf) */
    std::string hex; double bs = -1;
    r = search_v4_bfs(Q, o, c.engine == "gpu", hex, st, engName, bs);
    /* status 3: a GPU (or host memory) failure, not a property of the chunk: an error, not an open leaf */
    if (r == 3) { res.err = "GPU failure: " + engName; return 1; }
    if (r == 0) {
      for (char ch : hex) { int v = ch <= '9' ? ch - '0' : ch - 'a' + 10; for (int t = 3; t >= 0; t--) bits.push_back((uint8_t)((v >> t) & 1)); }
      /* the hex is padded with zero bits: cut the tree at its end below */
    } else { bits.assign(1, 2); st.open = 1; }
  }
  Conv C(bits, (uint32_t)P.atoms.size(), P.d);
  size_t e;
  if (!C.scan(0, -1, e)) { res.err = "internal: malformed search bits"; return 1; }
  std::string pth = path;
  C.emit(0, l0, pth);
  std::string top; Conv::hexOf(C.topBits, 0, C.topBits.size(), top);
  char h[256];
  snprintf(h, sizeof h, "# realfp-grid chunk v4\n# problem fnv %016llx\n# campaign pass %u index %zu\n",
           (unsigned long long)P.fnv, pass, idx);
  std::string body = h;
  char info[512];
  snprintf(info, sizeof info, "# engine %s, %llu boxes evaluated, %llu leaves, %llu open, max %s %llu\n",
           engName.c_str(), (unsigned long long)st.boxes, (unsigned long long)st.leaves, (unsigned long long)C.no,
           c.nodeBudget ? "tree nodes" : "boxes", (unsigned long long)o.maxBoxes);   /* no wall time: the file (and its SHA-256) is reproducible; time goes to the journal */
  body += info;
  body += "root " + (path.empty() ? std::string("-") : path) + "\nbox";
  for (uint32_t j = 0; j < 2 * P.d; j++) { uint64_t u; memcpy(&u, &env[j], 8); char w[24]; snprintf(w, sizeof w, " %016llx", (unsigned long long)u); body += w; }
  body += "\ntop " + top + "\n";
  for (auto &rc : C.recs) body += rc + "\n";
  body += "end " + std::to_string(C.nj) + " " + std::to_string(C.no) + "\n";
  if (!make_dirs(pass_dir(dir, pass))) { res.err = "cannot create " + pass_dir(dir, pass); return 2; }
  std::string f = chunk_file(dir, pass, idx);
  if (!write_sealed(f, body, err)) { res.err = err; return 2; }
  std::string sealed = seal_text(body);
  res.sha = sha256_hex(sealed.data(), sealed.size());
  res.nj = C.nj; res.no = C.no; res.boxes = st.boxes; res.nodes = st.nodes; res.leaves = st.leaves; res.secs = now_() - t0;
  return 0;
}

/* validate chunk file (pass, idx) against its expected path. 0 valid, 1 missing, 3 invalid */
struct ChunkInfo { VStats st; std::vector<std::string> opens; std::string msg; };
static int check_chunk(const std::string &dir, const Problem4 &P, uint32_t pass, size_t idx, const std::string &path,
                       bool replay, ChunkInfo &ci) {
  std::string f = chunk_file(dir, pass, idx);
  if (!file_exists(f)) { ci.msg = "missing"; return 1; }
  VOpts o; o.P4 = &P; o.replay = replay; o.sealed = true; o.openPaths = &ci.opens;
  int r = verify_file(f, o, ci.st, ci.msg);
  if (r == 2) return 3;
  if (r == 3) return 3;
  if (ci.st.kind != "chunk") { ci.msg = "not a chunk file"; return 3; }
  if (ci.st.root != path) { ci.msg = "root path differs from the chunk's place in the campaign"; return 3; }
  return 0;
}

static void move_bad(const std::string &dir, uint32_t pass, size_t idx) {
  make_dirs(dir + "/bad");
  std::string f = chunk_file(dir, pass, idx);
  char b[96]; snprintf(b, sizeof b, "/bad/pass%u_%08zu.%lld", pass, idx, (long long)time(nullptr));
  std::string g = dir + b;
  rename(f.c_str(), g.c_str());
  std::string s1 = f + ".sha256", s2 = g + ".sha256";
  if (file_exists(s1)) rename(s1.c_str(), s2.c_str());
}

static void cusage() {
  fprintf(stderr,
    "usage: realfp-grid campaign init DIR PROBLEM [--depth0 K] [--resplit M] [--caps C0,C1,...]\n"
    "                    [--max-passes P] [--depth D] [--engine cpu|cpu-bfs|gpu] [--no-mono] [--face-cap N] [--par K]\n"
    "                    [--budget boxes|nodes]\n"
    "       realfp-grid campaign run DIR [--jobs J] [--threads T] [--shard I/N] [--passes N] [-v]\n"
    "       realfp-grid campaign status DIR\n"
    "       realfp-grid campaign check DIR [--replay] [--jobs J]\n"
    "       realfp-grid campaign manifest DIR\n");
  exit(2);
}

static int c_init(int argc, char **argv) {
  if (argc < 5) cusage();
  std::string dir = argv[3], pf = argv[4];
  Cfg c; c.depth0 = 6; c.resplit = 3; c.caps = {1000000};
  for (int i = 5; i < argc; i++) {
    std::string a = argv[i];
    auto val = [&]() -> const char * { if (i + 1 >= argc) cusage(); return argv[++i]; };
    if (a == "--depth0") c.depth0 = (uint32_t)atoi(val());
    else if (a == "--resplit") c.resplit = (uint32_t)atoi(val());
    else if (a == "--caps" || a == "--max-boxes") c.caps = parse_caps(val());
    else if (a == "--max-passes") c.maxPasses = (uint32_t)atoi(val());
    else if (a == "--depth") c.maxDepth = atoi(val());
    else if (a == "--engine") c.engine = val();
    else if (a == "--no-mono") c.mono = false;
    else if (a == "--face-cap") c.faceCap = strtoull(val(), nullptr, 10);
    else if (a == "--par") c.par = atoi(val());
    else if (a == "--budget") { std::string v = val(); if (v != "nodes" && v != "boxes") cusage(); c.nodeBudget = v == "nodes"; }
    else cusage();
  }
  if (c.engine != "cpu" && c.engine != "cpu-bfs" && c.engine != "gpu") { fprintf(stderr, "campaign: engine must be cpu, cpu-bfs or gpu\n"); return 2; }
  if (c.depth0 > 24 || c.resplit < 1 || c.resplit > 12 || c.caps.empty()) { fprintf(stderr, "campaign: need depth0 <= 24, 1 <= resplit <= 12, caps\n"); return 2; }
  Problem4 P; std::string err, text;
  if (!read_problem4(pf.c_str(), P, err)) { fprintf(stderr, "realfp-grid: %s\n", err.c_str()); return 2; }
  if (P.ds != P.d) {
    /* the Lean side of campaigns (RealFPGrid/Pass.lean) splits all d variables */
    fprintf(stderr, "campaign: problems with parameters (a `split` line) are not supported yet\n"); return 2;
  }
  if (P.sr != 0) {
    fprintf(stderr, "campaign: format-4c problems (a `splitrule widest` line) are not supported yet\n"); return 2;
  }
  if (!read_file(pf, text)) { fprintf(stderr, "cannot read %s\n", pf.c_str()); return 2; }
  if (c.maxDepth <= 0) c.maxDepth = std::min(1000, 30 * (int)P.d);
  if ((int)c.depth0 >= c.maxDepth) { fprintf(stderr, "campaign: depth0 must be below the depth limit\n"); return 2; }
  if (file_exists(dir + "/campaign.cfg")) { fprintf(stderr, "campaign: %s/campaign.cfg exists (not overwritten)\n", dir.c_str()); return 2; }
  c.problemSha = sha256_hex(text.data(), text.size());
  char h[32]; snprintf(h, sizeof h, "%016llx", (unsigned long long)P.fnv); c.problemFnv = h;
  if (!make_dirs(dir)) { fprintf(stderr, "cannot create %s\n", dir.c_str()); return 2; }
  int lk = lock_dir(dir, err); if (lk < 0) { fprintf(stderr, "campaign: %s\n", err.c_str()); return 2; }
  if (!atomic_write(dir + "/problem.problem", text, err) || !write_sealed(dir + "/campaign.cfg", cfg_text(c), err)) {
    fprintf(stderr, "campaign: %s\n", err.c_str()); return 2;
  }
  /* the problem's Lean source (interval_grid (export := ...)), for grid/campaign_lean.py */
  std::string src;
  if (read_file(pf + ".lean.txt", src) && !atomic_write(dir + "/problem.problem.lean.txt", src, err)) {
    fprintf(stderr, "campaign: %s\n", err.c_str()); return 2;
  }
  printf("campaign %s: %u pass-0 chunks (depth0 %u), resplit %u, caps", dir.c_str(), 1u << c.depth0, c.depth0, c.resplit);
  for (auto x : c.caps) printf(" %llu", (unsigned long long)x);
  printf(", engine %s%s\n", c.engine.c_str(), c.nodeBudget ? ", budget in tree nodes" : "");
  return 0;
}

/* walk the passes from the files; on each pass call f(p, paths, infos, codes) */
struct PassState { std::vector<std::string> paths; std::vector<ChunkInfo> info; std::vector<int> code; };

static void check_pass(const std::string &dir, const Problem4 &P, uint32_t p, PassState &S, bool replay, int jobs) {
  size_t n = S.paths.size();
  S.info.assign(n, ChunkInfo()); S.code.assign(n, 1);
  std::atomic<size_t> next{0};
  auto work = [&]() {
    for (;;) { size_t i = next++; if (i >= n) return; S.code[i] = check_chunk(dir, P, p, i, S.paths[i], replay, S.info[i]); }
  };
  std::vector<std::thread> th;
  for (int t = 0; t < std::max(1, jobs); t++) th.emplace_back(work);
  for (auto &t : th) t.join();
}

static int hw() { unsigned h = std::thread::hardware_concurrency(); return h ? (int)h : 4; }

static int c_run(int argc, char **argv) {
  if (argc < 4) cusage();
  std::string dir = argv[3];
  int jobs = hw(), threads = 1; uint32_t sh = 0, nsh = 1; uint32_t maxRun = 1000; bool verbose = false;
  for (int i = 4; i < argc; i++) {
    std::string a = argv[i];
    auto val = [&]() -> const char * { if (i + 1 >= argc) cusage(); return argv[++i]; };
    if (a == "--jobs") jobs = atoi(val());
    else if (a == "--threads") threads = atoi(val());
    else if (a == "--shard") { if (sscanf(val(), "%u/%u", &sh, &nsh) != 2 || nsh == 0 || sh >= nsh) cusage(); }
    else if (a == "--passes") maxRun = (uint32_t)atoi(val());
    else if (a == "-v") verbose = true;
    else cusage();
  }
  std::string err;
  int lk = lock_dir(dir, err);
  if (lk < 0) { fprintf(stderr, "campaign: %s\n", err.c_str()); return 2; }
  Cfg c; Problem4 P;
  if (!read_cfg(dir, c, err) || !load_problem(dir, c, P, err)) { fprintf(stderr, "campaign: %s\n", err.c_str()); return 2; }
  char host[256] = "?"; gethostname(host, sizeof host - 1);
  std::string jf = dir + "/journal.jsonl";
  { int nbad; auto L = journal_read(jf, nbad); if (nbad) fprintf(stderr, "campaign: journal: %d torn or corrupt lines ignored\n", nbad); }
  if (c.engine != "cpu") jobs = 1;   /* one breadth-first engine at a time (it uses every core or the GPU) */
  PassState S; S.paths = pass0_paths(c);
  uint32_t ran = 0;
  double T0 = now_();
  for (uint32_t p = 0; p < c.maxPasses; p++) {
    check_pass(dir, P, p, S, false, jobs);
    std::vector<size_t> todo;
    size_t nbad = 0, ndone = 0;
    for (size_t i = 0; i < S.paths.size(); i++) {
      if (S.code[i] == 3) { fprintf(stderr, "campaign: pass %u chunk %zu invalid (%s): moved to bad/\n", p, i, S.info[i].msg.c_str()); move_bad(dir, p, i); nbad++; }
      if (S.code[i] == 0) ndone++;
      else if (i % nsh == sh) todo.push_back(i);
    }
    if (!todo.empty() && ran >= maxRun) { printf("campaign: stopped before pass %u (--passes)\n", p); return 1; }
    if (!todo.empty()) {
      printf("pass %u: %zu chunks, %zu valid already, %zu to run (cap %llu %s)\n", p, S.paths.size(), ndone, todo.size(),
             (unsigned long long)c.cap(p), c.nodeBudget ? "tree nodes" : "boxes");
      fflush(stdout);
      std::atomic<size_t> next{0}; std::atomic<int> fail{0}; std::mutex mu;
      size_t finished = 0;
      auto work = [&]() {
        for (;;) {
          if (fail.load()) return;
          size_t k = next++; if (k >= todo.size()) return;
          size_t i = todo[k];
          ChunkRes R;
          int r = run_chunk(dir, c, P, p, i, S.paths[i], threads, R);
          std::lock_guard<std::mutex> g(mu);
          if (r != 0) { fprintf(stderr, "campaign: pass %u chunk %zu (%s): %s\n", p, i, S.paths[i].c_str(), R.err.c_str()); fail = r; return; }
          char b[1024];
          snprintf(b, sizeof b, "{\"pass\":%u,\"index\":%zu,\"path\":\"%s\",\"sha256\":\"%s\",\"jobs\":%llu,\"open\":%llu,\"boxes\":%llu,\"nodes\":%llu,\"leaves\":%llu,\"secs\":%.3f,\"host\":\"%s\",\"pid\":%d",
                   p, i, S.paths[i].size() < 600 ? S.paths[i].c_str() : "(long)", R.sha.c_str(), (unsigned long long)R.nj, (unsigned long long)R.no,
                   (unsigned long long)R.boxes, (unsigned long long)R.nodes, (unsigned long long)R.leaves, R.secs, host, (int)getpid());
          std::string e2;
          if (!journal_append(jf, journal_line(b), e2)) fprintf(stderr, "campaign: journal: %s\n", e2.c_str());
          finished++;
          if (verbose || finished % 64 == 0 || finished == todo.size())
            fprintf(stderr, "  pass %u: %zu/%zu chunks (%.1f s)\n", p, finished, todo.size(), now_() - T0);
        }
      };
      std::vector<std::thread> th;
      for (int t = 0; t < std::max(1, jobs); t++) th.emplace_back(work);
      for (auto &t : th) t.join();
      if (fail.load()) return fail.load() == 2 ? 2 : 3;
      ran++;
      check_pass(dir, P, p, S, false, jobs);
    }
    uint64_t opens = 0; size_t missing = 0;
    std::vector<std::vector<std::string>> O(S.paths.size());
    for (size_t i = 0; i < S.paths.size(); i++) {
      if (S.code[i] != 0) { missing++; continue; }
      opens += S.info[i].st.open; O[i] = S.info[i].opens;
    }
    if (missing) {
      printf("pass %u: %zu chunks missing (other shards); stop here\n", p, missing);
      return 1;
    }
    printf("pass %u: complete, %zu chunks, %llu open leaves\n", p, S.paths.size(), (unsigned long long)opens);
    if (opens == 0) {
      printf("campaign complete after %u passes (%.1f s this run); run `realfp-grid campaign check %s --replay`\n", p + 1, now_() - T0, dir.c_str());
      return 0;
    }
    S.paths = next_paths(c, O);
  }
  printf("campaign: open leaves remain after max_passes %u\n", c.maxPasses);
  return 1;
}

/* status / check: walk every pass from the files, recompute totals */
static int c_check(int argc, char **argv, bool full) {
  if (argc < 4) cusage();
  std::string dir = argv[3]; bool replay = false; int jobs = hw();
  for (int i = 4; i < argc; i++) {
    std::string a = argv[i];
    if (a == "--replay") replay = true;
    else if (a == "--jobs" && i + 1 < argc) jobs = atoi(argv[++i]);
    else cusage();
  }
  std::string err; Cfg c; Problem4 P;
  if (!read_cfg(dir, c, err) || !load_problem(dir, c, P, err)) { fprintf(stderr, "campaign: %s\n", err.c_str()); return 3; }
  PassState S; S.paths = pass0_paths(c);
  uint64_t TN = 0, TL = 0, TJ = 0, TM = 0, TO = 0; int rc = 0;
  double t0 = now_();
  for (uint32_t p = 0;; p++) {
    if (p >= c.maxPasses) { printf("pass %u: beyond max_passes\n", p); rc = 1; break; }
    check_pass(dir, P, p, S, full && replay, jobs);
    uint64_t N = 0, L = 0, J = 0, M = 0, O = 0; size_t ok = 0, miss = 0, bad = 0;
    std::vector<std::vector<std::string>> OP(S.paths.size());
    for (size_t i = 0; i < S.paths.size(); i++) {
      auto &I = S.info[i];
      if (S.code[i] == 1) { miss++; continue; }
      if (S.code[i] == 3) { bad++; if (full) fprintf(stderr, "pass %u chunk %zu: %s\n", p, i, I.msg.c_str()); continue; }
      ok++;
      N += I.st.topSplits + I.st.splits + I.st.leaves + I.st.mono + I.st.open; L += I.st.leaves; J += I.st.jobs; M += I.st.mono; O += I.st.open;
      OP[i] = I.opens;
    }
    printf("pass %u: %zu chunks: %zu valid, %zu missing, %zu invalid; %llu nodes, %llu leaves, %llu mono, %llu jobs, %llu open\n",
           p, S.paths.size(), ok, miss, bad, (unsigned long long)N, (unsigned long long)L, (unsigned long long)M,
           (unsigned long long)J, (unsigned long long)O);
    TN += N; TL += L; TJ += J; TM += M; TO += O;
    if (miss || bad) { rc = bad ? 3 : 1; break; }
    if (O == 0) break;
    S.paths = next_paths(c, OP);
  }
  printf("total: %llu nodes, %llu leaves, %llu mono, %llu jobs (%.1f s)\n", (unsigned long long)TN, (unsigned long long)TL,
         (unsigned long long)TM, (unsigned long long)TJ, now_() - t0);
  if (!full) return rc;
  if (rc == 0)
    printf("CHAIN OK: the pass-0 chunks tile the problem box, each pass is the re-split of the previous pass's open leaves, "
           "the last pass has none%s\n", replay ? ", and every leaf replays" : " (structure only; add --replay)");
  else printf("CHAIN INCOMPLETE OR INVALID\n");
  return rc;
}

/* manifest: MANIFEST.sha256 (sha256sum -c) and manifest.tsv (pass index path file sha256 jobs open) */
static int c_manifest(int argc, char **argv) {
  if (argc < 4) cusage();
  std::string dir = argv[3], err; Cfg c; Problem4 P;
  int lk = lock_dir(dir, err); if (lk < 0) { fprintf(stderr, "campaign: %s\n", err.c_str()); return 2; }
  if (!read_cfg(dir, c, err) || !load_problem(dir, c, P, err)) { fprintf(stderr, "campaign: %s\n", err.c_str()); return 3; }
  PassState S; S.paths = pass0_paths(c);
  std::string sums, tsv = "# pass\tindex\tpath\tfile\tsha256\tjobs\topen\n";
  for (const char *f : {"campaign.cfg", "problem.problem", "problem.problem.lean.txt"}) {
    std::string t;
    if (!read_file(dir + "/" + f, t)) continue;
    sums += sha256_hex(t.data(), t.size()) + "  " + f + "\n";
  }
  for (uint32_t p = 0; p < c.maxPasses; p++) {
    check_pass(dir, P, p, S, false, hw());
    std::vector<std::vector<std::string>> OP(S.paths.size()); uint64_t O = 0;
    for (size_t i = 0; i < S.paths.size(); i++) {
      if (S.code[i] != 0) { fprintf(stderr, "campaign: pass %u chunk %zu: %s\n", p, i, S.info[i].msg.c_str()); return 3; }
      std::string f = chunk_file(dir, p, i), t; read_file(f, t);
      std::string rel = f.substr(dir.size() + 1), h = sha256_hex(t.data(), t.size());
      sums += h + "  " + rel + "\n";
      tsv += std::to_string(p) + "\t" + std::to_string(i) + "\t" + (S.paths[i].empty() ? "-" : S.paths[i]) + "\t" + rel + "\t" + h + "\t" +
             std::to_string(S.info[i].st.jobs) + "\t" + std::to_string(S.info[i].st.open) + "\n";
      OP[i] = S.info[i].opens; O += S.info[i].st.open;
    }
    if (O == 0) {
      if (!atomic_write(dir + "/manifest.tsv", tsv, err)) { fprintf(stderr, "%s\n", err.c_str()); return 2; }
      std::string t; read_file(dir + "/manifest.tsv", t); sums += sha256_hex(t.data(), t.size()) + "  manifest.tsv\n";
      if (!atomic_write(dir + "/MANIFEST.sha256", sums, err)) { fprintf(stderr, "%s\n", err.c_str()); return 2; }
      printf("wrote %s/MANIFEST.sha256 and manifest.tsv (%u passes)\n", dir.c_str(), p + 1);
      return 0;
    }
    S.paths = next_paths(c, OP);
  }
  fprintf(stderr, "campaign: not complete\n");
  return 1;
}

int campaign_main(int argc, char **argv) {
  if (argc < 3) cusage();
  std::string m = argv[2];
  if (m == "init") return c_init(argc, argv);
  if (m == "run") return c_run(argc, argv);
  if (m == "status") return c_check(argc, argv, false);
  if (m == "check") return c_check(argc, argv, true);
  if (m == "manifest") return c_manifest(argc, argv);
  cusage();
  return 2;
}
