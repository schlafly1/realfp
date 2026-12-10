/* realfp-grid GPU engine (CUDA): level-synchronous bisection, one thread per box, the tape in
   constant memory. fp64 uses CUDA's per-instruction directed rounding (__dadd_rd ...: the same
   results as the checker); fp32 (__fadd_rd ...) gives sound, slightly wider enclosures and is
   faster on GPUs with few fp64 units. Box endpoints and split points are always binary64.
   Build with -fmad=false (no contraction) -prec-div=true -prec-sqrt=true. */
#include <cuda_runtime.h>
#include <cuda.h>
#include <nvrtc.h>
#include <sstream>
#include <cub/cub.cuh>
#include <stdio.h>
#include <string.h>
#include <math.h>
#include <string>
#include <chrono>
#include <unistd.h>
#include <mutex>
#include "gpu_pol.hpp"
#include "grid.hpp"
#include "embed.h"   /* build/embed.h: ops.hpp and gpu_pol.hpp as strings, for NVRTC */

#define RFG_GPU_MAXT 256
#define TPB 128
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  fprintf(stderr, "realfp-grid: CUDA error %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); exit(3); } } while (0)

/* --- device memory of the format-4 leaf batches (Engine::leaf_batch) ---
   One buffer for the whole process, shared by the engines of all disjuncts (one engine per
   disjunct; they run one at a time), allocated once, sized from cudaMemGetInfo, and never grown:
   a batch larger than the buffer is processed in chunks, so the device memory used does not
   depend on the size of a level. A CUDA error in this path is not fatal (no exit(3)):
   leaf_batch returns false and records it in g_gpuErr, and the format-4 search then reports a
   GPU failure (status 3), on which --engine fast continues with the CPU depth-first search.
   Test hook: RFG_GPU_MEM_CAP=<MiB> caps the device memory these buffers may use (a GPU with
   little memory can be imitated on a big one; docs/Flyspeck.md). */
static std::mutex g_lbMu;
static double *g_dlb = nullptr;      /* SoA boxes of one chunk */
static uint8_t *g_dlc = nullptr;     /* their codes */
static uint64_t g_lbBytes = 0;       /* bytes of g_dlb (0: not allocated yet) */
static bool g_lbDead = false;        /* allocation failed once: do not retry */
static std::string g_gpuErr;         /* the first CUDA error of the leaf-batch path */

std::string gpu_leaf_error() { std::lock_guard<std::mutex> lk(g_lbMu); return g_gpuErr; }

/* RFG_GPU_MEM_CAP in bytes, 0 = no cap */
static uint64_t gpu_mem_cap() {
  const char *e = getenv("RFG_GPU_MEM_CAP");
  if (!e || !*e) return 0;
  double mib = atof(e);
  return mib > 0 ? (uint64_t)(mib * 1048576.0) : 1;
}

/* the leaf buffer: about a quarter of the free device memory (within the cap), at most
   2^24 boxes of 6 variables, at least 4096 boxes; halved on allocation failure. Caller holds g_lbMu. */
static bool lb_alloc(uint32_t d) {
  if (g_lbBytes) return true;
  if (g_lbDead) return false;
  uint64_t per = 2ull * d * 8 + 1, minB = 4096ull * per;
  size_t fr = 0, tot = 0;
  cudaError_t e = cudaMemGetInfo(&fr, &tot);
  if (e != cudaSuccess) { g_gpuErr = std::string("cudaMemGetInfo: ") + cudaGetErrorString(e); g_lbDead = true; return false; }
  uint64_t avail = fr, cap = gpu_mem_cap();
  if (cap && cap < avail) avail = cap;
  uint64_t want = avail / 4;
  if (want > (1ull << 24) * 97ull) want = (1ull << 24) * 97ull;
  if (want < minB) {
    char m[160]; snprintf(m, sizeof m, "out of memory: %llu bytes of device memory usable%s, the leaf batch needs %llu",
                          (unsigned long long)avail, cap ? " (RFG_GPU_MEM_CAP)" : "", (unsigned long long)(4 * minB));
    g_gpuErr = m; g_lbDead = true; return false;
  }
  for (;;) {
    uint64_t nb = want / per;
    e = cudaMalloc(&g_dlb, nb * 2 * d * 8);
    if (e == cudaSuccess) {
      e = cudaMalloc(&g_dlc, nb);
      if (e == cudaSuccess) { g_lbBytes = nb * 2 * d * 8; return true; }
      cudaFree(g_dlb); g_dlb = nullptr;
    }
    cudaGetLastError();   /* an allocation failure is not sticky; clear it */
    if (want / 2 < minB) break;
    want /= 2;
  }
  g_gpuErr = std::string("out of memory (cudaMalloc of the leaf batch): ") + cudaGetErrorString(e);
  g_lbDead = true;
  return false;
}

__constant__ uint32_t c_code[3 * RFG_GPU_MAXT];
__constant__ double c_k[2 * RFG_GPU_MAXT];


template <class R>
__device__ __forceinline__ IVT<typename R::T> eval_box(const Par &p, const double *box, uint64_t stride,
                                                        uint64_t i, bool point) {
  typedef typename R::T T;
  IVT<T> X[RFG_GPU_MAXD_STATIC], K[1];
  (void)K;
  IVT<T> Reg[RFG_GPU_MAXT];
  for (uint32_t j = 0; j < p.d; j++) {
    double lo = box[(2 * j) * stride + i], hi = box[(2 * j + 1) * stride + i];
    if (point) { double m = midF(lo, hi); lo = m; hi = m; }
    X[j].lo = R::lo_of(lo); X[j].hi = R::hi_of(hi);
  }
  /* constants: converted per use (lo rounded down, hi up) */
  for (uint32_t k = 0; k < p.n; k++) {
    uint32_t op = c_code[3 * k], a = c_code[3 * k + 1], b = c_code[3 * k + 2];
    switch (op) {
      case 0: { IVT<T> z = {(T)0, (T)0}; Reg[k] = a < p.d ? X[a] : z; break; }
      case 1: Reg[k].lo = R::lo_of(c_k[2 * a]); Reg[k].hi = R::hi_of(c_k[2 * a + 1]); break;
      case 2: Reg[k] = iv_add<R>(Reg[a], Reg[b]); break;
      case 3: Reg[k] = iv_sub<R>(Reg[a], Reg[b]); break;
      case 4: Reg[k] = iv_mul<R>(Reg[a], Reg[b]); break;
      case 5: Reg[k] = iv_neg(Reg[a]); break;
      case 6: Reg[k] = iv_pown<R>(Reg[a], b); break;
      case 7: Reg[k] = iv_mul<R>(Reg[a], iv_inv<R>(Reg[b])); break;
      case 8: Reg[k] = iv_sqrtI<R>(Reg[a]); break;
      case 9: Reg[k] = iv_fn<R>(b, Reg[a]); break;
      case 10: Reg[k] = iv_abs<R>(Reg[a]); break;
      case 11: Reg[k] = iv_inv<R>(Reg[a]); break;
      case 12: Reg[k] = iv_atan2<R>(Reg[a], Reg[b]); break;
      default: Reg[k] = iv_invalid<R>(); break;
    }
  }
  return Reg[p.n - 1];
}

template <class R>
__global__ void __launch_bounds__(TPB) k_eval(Par p, uint64_t n, const double *box, int L, int maxLevel,
                                              uint32_t *fl, uint8_t *flb, unsigned long long *failAt) {
  uint64_t i = blockIdx.x * (uint64_t)blockDim.x + threadIdx.x;
  if (i >= n) return;
  typedef typename R::T T;
  IVT<T> F = eval_box<R>(p, box, n, i, false);
  if (leaf_ok<R>(p, F)) { fl[i] = 0; flb[i] = 0; return; }
  uint32_t vi = L % p.d;
  double m = midF(box[(2 * vi) * n + i], box[(2 * vi + 1) * n + i]);
  if (L >= maxLevel || isn_(m)) atomicMin(failAt, (unsigned long long)i);
  fl[i] = 1; flb[i] = 1;
}

__global__ void k_gather(uint32_t d, uint64_t n, uint64_t h, const double *cur, double *out,
                         const uint32_t *fl, const uint32_t *off) {
  uint64_t i = blockIdx.x * (uint64_t)blockDim.x + threadIdx.x;
  if (i >= n || !fl[i]) return;
  uint64_t o = off[i];
  for (uint32_t j = 0; j < 2 * d; j++) out[j * h + o] = cur[j * n + i];
}

__global__ void k_children(uint32_t d, uint64_t n, uint64_t n2, const double *cur, double *nxt,
                           const uint32_t *fl, const uint32_t *off, uint32_t vi) {
  uint64_t i = blockIdx.x * (uint64_t)blockDim.x + threadIdx.x;
  if (i >= n || !fl[i]) return;
  uint64_t o = 2 * off[i];
  for (uint32_t j = 0; j < 2 * d; j++) { double v = cur[j * n + i]; nxt[j * n2 + o] = v; nxt[j * n2 + o + 1] = v; }
  double m = midF(cur[(2 * vi) * n + i], cur[(2 * vi + 1) * n + i]);
  nxt[(2 * vi + 1) * n2 + o] = m;
  nxt[(2 * vi) * n2 + o + 1] = m;
}

template <class R>
__global__ void k_mm(Par p, uint64_t n, const double *box, double *out) {
  uint64_t i = blockIdx.x * (uint64_t)blockDim.x + threadIdx.x;
  if (i >= n) return;
  IVT<typename R::T> F = eval_box<R>(p, box, n, i, false);
  IVT<typename R::T> G = eval_box<R>(p, box, n, i, true);
  out[i] = (double)F.lo; out[n + i] = (double)F.hi; out[2 * n + i] = (double)G.lo; out[3 * n + i] = (double)G.hi;
}


/* ---- run-time compiled kernels (NVRTC): the tape as straight-line code, values in registers.
   Same operations as the interpreter above (and as the checker), just without the dispatch.
   Disable with RFG_NOJIT=1. */
static std::string hex64(double x) { uint64_t u; memcpy(&u, &x, 8); char b[32]; snprintf(b, sizeof b, "0x%016llxull", (unsigned long long)u); return b; }

static void jit_op(std::ostringstream &s, const Problem &P, uint32_t k, bool fromX) {
  uint32_t op = P.code[3 * k], a = P.code[3 * k + 1], b = P.code[3 * k + 2];
  s << "  IVT<T> r" << k << " = ";
  switch (op) {
    case 0:
      if (a >= P.d) s << "{(T)0, (T)0};";
      else if (fromX) s << "X[" << a << "];";
      else s << "load_var<R>(box, n, i, " << a << ", point);";
      break;
    case 1: s << "{R::lo_of(__longlong_as_double(" << hex64(P.k[2 * a]) << ")), R::hi_of(__longlong_as_double(" << hex64(P.k[2 * a + 1]) << "))};"; break;
    case 2: s << "iv_add<R>(r" << a << ", r" << b << ");"; break;
    case 3: s << "iv_sub<R>(r" << a << ", r" << b << ");"; break;
    case 4: s << "iv_mul<R>(r" << a << ", r" << b << ");"; break;
    case 5: s << "iv_neg(r" << a << ");"; break;
    case 6: s << "iv_pown<R>(r" << a << ", " << b << "u);"; break;
    case 7: s << "iv_mul<R>(r" << a << ", iv_inv<R>(r" << b << "));"; break;
    case 8: s << "iv_sqrtI<R>(r" << a << ");"; break;
    case 9: s << "iv_fn<R>(" << b << "u, r" << a << ");"; break;
    case 10: s << "iv_abs<R>(r" << a << ");"; break;
    case 11: s << "iv_inv<R>(r" << a << ");"; break;
    case 12: s << "iv_atan2<R>(r" << a << ", r" << b << ");"; break;
    default: s << "iv_invalid<R>();"; break;
  }
  s << "\n";
}

static std::string jit_source(const Problem &P, bool fp32) {
  std::ostringstream s;
  s << "#define RFG_MAXD_OPS " << (P.d ? P.d : 1u) << "\n";   /* ops.hpp's stack arrays: exactly d */
  s << "#include \"gpu_pol.hpp\"\n";
  s << "typedef " << (fp32 ? "G32" : "G64") << " R;\ntypedef R::T T;\n";
  s << "__device__ __forceinline__ IVT<T> jit_f(const double *box, uint64_t n, uint64_t i, bool point) {\n";
  for (uint32_t k = 0; k < P.nf(); k++) jit_op(s, P, k, false);
  s << "  return r" << P.outs[0] << ";\n}\n";
  if (P.fmt2) {
    /* format 2: every register the centred form needs, on an explicit box X */
    uint32_t top = 0;
    for (uint32_t j = 0; j <= P.d; j++) top = P.outs[j] > top ? P.outs[j] : top;
    for (uint32_t k = 0; k < P.ncond(); k++) top = P.conds[2 * k + 1] > top ? P.conds[2 * k + 1] : top;
    s << "struct JEv { __device__ __forceinline__ void operator()(const IVT<T> *X, IVT<T> *O) const {\n";
    for (uint32_t k = 0; k <= top; k++) jit_op(s, P, k, true);
    for (uint32_t j = 0; j <= P.d; j++) s << "  O[" << j << "] = r" << P.outs[j] << ";\n";
    for (uint32_t k = 0; k < P.ncond(); k++) s << "  O[" << 1 + P.d + k << "] = r" << P.conds[2 * k + 1] << ";\n";
    s << "} };\n";
    if (P.fmt3) {
      /* format 3: also the Hessian and the side conditions of the partial derivatives */
      uint32_t topQ = top;
      for (uint32_t r : P.outs) topQ = r > topQ ? r : topQ;
      for (uint32_t k = 0; k < P.ncondAll(); k++) topQ = P.conds[2 * k + 1] > topQ ? P.conds[2 * k + 1] : topQ;
      s << "struct JEvQ { __device__ __forceinline__ void operator()(const IVT<T> *X, IVT<T> *O) const {\n";
      for (uint32_t k = 0; k <= topQ; k++) jit_op(s, P, k, true);
      for (uint32_t j = 0; j < P.outs.size(); j++) s << "  O[" << j << "] = r" << P.outs[j] << ";\n";
      for (uint32_t k = 0; k < P.ncondAll(); k++) s << "  O[" << P.outs.size() + k << "] = r" << P.conds[2 * k + 1] << ";\n";
      s << "} };\n";
    }
    s << "__device__ const uint32_t jit_kinds[" << (P.ncondAll() ? P.ncondAll() : 1) << "] = {";
    for (uint32_t k = 0; k < P.ncondAll(); k++) s << (k ? ", " : "") << P.conds[2 * k] << "u";
    if (!P.ncondAll()) s << "0u";
    s << "};\n";
  }
  s << "extern \"C\" __global__ void __launch_bounds__(" << TPB << ") k_eval_jit(Par p, uint64_t n, const double *box, int L, int maxLevel,\n"
       "    uint32_t *fl, uint8_t *flb, unsigned long long *failAt) {\n"
       "  uint64_t i = blockIdx.x * (uint64_t)blockDim.x + threadIdx.x;\n  if (i >= n) return;\n"
       "  IVT<T> F = jit_f(box, n, i, false);\n"
       "  if (leaf_ok<R>(p, F)) { fl[i] = 0; flb[i] = 0; return; }\n";
  if (P.fmt2) {
    s << "  {\n    IVT<T> X[" << P.d << "]; double blo[" << P.d << "], bhi[" << P.d << "];\n"
         "    for (uint32_t j = 0; j < " << P.d << "; j++) { blo[j] = box[(2 * j) * n + i]; bhi[j] = box[(2 * j + 1) * n + i];\n"
         "      X[j].lo = R::lo_of(blo[j]); X[j].hi = R::hi_of(bhi[j]); }\n"
         "    IVT<T> O[" << 1 + P.d + P.ncond() << "]; JEv ev;\n"
         "    IVT<T> G = cen_enc<R>(ev, X, blo, bhi, " << P.d << "u, jit_kinds, " << P.ncond() << "u, O);\n"
         "    if (leaf_ok<R>(p, G)) { fl[i] = 0; flb[i] = 3; return; }\n";
    if (P.fmt3)
      s << "    IVT<T> OQ[" << P.outs.size() + P.ncondAll() << "]; JEvQ evq;\n"
           "    IVT<T> H = q2_enc<R>(evq, X, blo, bhi, " << P.d << "u, jit_kinds, " << P.ncondAll() << "u, "
        << (P.upper ? "true" : "false") << ", OQ);\n"
           "    if (leaf_ok<R>(p, H)) { fl[i] = 0; flb[i] = 4; return; }\n";
    s << "  }\n";
  }
  s << "  uint32_t vi = L % p.d;\n  double m = midF(box[(2 * vi) * n + i], box[(2 * vi + 1) * n + i]);\n"
       "  if (L >= maxLevel || isn_(m)) atomicMin(failAt, (unsigned long long)i);\n  fl[i] = 1; flb[i] = 1;\n}\n";
  /* format 4: the first leaf test that holds (0 none, 1 natural, 2 centred, 3 second order) */
  s << "extern \"C\" __global__ void __launch_bounds__(" << TPB << ") k_leaf_jit(Par p, uint64_t n, const double *box, uint8_t *code) {\n"
       "  uint64_t i = blockIdx.x * (uint64_t)blockDim.x + threadIdx.x;\n  if (i >= n) return;\n"
       "  IVT<T> F = jit_f(box, n, i, false);\n"
       "  if (leaf_ok<R>(p, F)) { code[i] = 1; return; }\n";
  if (P.fmt2) {
    s << "  {\n    IVT<T> X[" << P.d << "]; double blo[" << P.d << "], bhi[" << P.d << "];\n"
         "    for (uint32_t j = 0; j < " << P.d << "; j++) { blo[j] = box[(2 * j) * n + i]; bhi[j] = box[(2 * j + 1) * n + i];\n"
         "      X[j].lo = R::lo_of(blo[j]); X[j].hi = R::hi_of(bhi[j]); }\n"
         "    IVT<T> O[" << 1 + P.d + P.ncond() << "]; JEv ev;\n"
         "    IVT<T> G = cen_enc<R>(ev, X, blo, bhi, " << P.d << "u, jit_kinds, " << P.ncond() << "u, O);\n"
         "    if (leaf_ok<R>(p, G)) { code[i] = 2; return; }\n";
    if (P.fmt3)
      s << "    IVT<T> OQ[" << P.outs.size() + P.ncondAll() << "]; JEvQ evq;\n"
           "    IVT<T> H = q2_enc<R>(evq, X, blo, bhi, " << P.d << "u, jit_kinds, " << P.ncondAll() << "u, "
        << (P.upper ? "true" : "false") << ", OQ);\n"
           "    if (leaf_ok<R>(p, H)) { code[i] = 3; return; }\n";
    s << "  }\n";
  }
  s << "  code[i] = 0;\n}\n";
  s << "extern \"C\" __global__ void k_mm_jit(Par p, uint64_t n, const double *box, double *out) {\n"
       "  uint64_t i = blockIdx.x * (uint64_t)blockDim.x + threadIdx.x;\n  if (i >= n) return;\n"
       "  IVT<T> F = jit_f(box, n, i, false), G = jit_f(box, n, i, true);\n"
       "  out[i] = (double)F.lo; out[n + i] = (double)F.hi; out[2 * n + i] = (double)G.lo; out[3 * n + i] = (double)G.hi;\n}\n";
  return s.str();
}

struct Jit { CUmodule mod = nullptr; CUfunction fEval = nullptr, fMM = nullptr, fLeaf = nullptr; bool ok = false; double secs = 0; };

/* JIT caches: in memory (a module per distinct kernel source, kept for the life of the process,
   so `realfp-grid batch` and the per-atom engines of format 4 compile each tape once) and on disk
   (PTX in $RFG_JIT_CACHE, default $XDG_CACHE_HOME/realfp-grid or ~/.cache/realfp-grid; keyed by
   FNV-1a 64 of the source, the architecture and the NVRTC version; RFG_JIT_CACHE=off disables
   it). A cached PTX is only a compiled form of the same source: nothing here is trusted, the
   certificates are checked by Lean. */
#include <map>
#include <mutex>
#include <sys/stat.h>
static std::map<std::string, Jit> g_jitMem;
static std::mutex g_jitMu;
static uint64_t fnv1a(const std::string &s, uint64_t h = 1469598103934665603ull) {
  for (unsigned char c : s) { h ^= c; h *= 1099511628211ull; }
  return h;
}
static std::string jit_cache_dir() {
  const char *e = getenv("RFG_JIT_CACHE");
  if (e && (!strcmp(e, "off") || !strcmp(e, "0") || !*e)) return "";
  std::string d;
  if (e) d = e;
  else if (const char *x = getenv("XDG_CACHE_HOME")) d = std::string(x) + "/realfp-grid";
  else if (const char *h = getenv("HOME")) d = std::string(h) + "/.cache/realfp-grid";
  else return "";
  /* mkdir -p */
  for (size_t i = 1; i <= d.size(); i++)
    if (i == d.size() || d[i] == '/') mkdir(d.substr(0, i).c_str(), 0755);
  return d;
}
static bool read_file(const std::string &p, std::string &out) {
  FILE *f = fopen(p.c_str(), "rb"); if (!f) return false;
  out.clear(); char buf[65536]; size_t k;
  while ((k = fread(buf, 1, sizeof buf, f)) > 0) out.append(buf, k);
  fclose(f); return !out.empty();
}
static void write_file_atomic(const std::string &p, const std::string &data) {
  std::string tmp = p + ".tmp" + std::to_string((unsigned long long)getpid());
  FILE *f = fopen(tmp.c_str(), "wb"); if (!f) return;
  bool ok = fwrite(data.data(), 1, data.size(), f) == data.size();
  ok = (fclose(f) == 0) && ok;
  if (ok) rename(tmp.c_str(), p.c_str()); else remove(tmp.c_str());
}

static Jit jit_build_uncached(const Problem &P, bool fp32, bool verbose, const std::string &src);

static Jit jit_build(const Problem &P, bool fp32, bool verbose) {
  Jit J;
  if (getenv("RFG_NOJIT")) return J;
  std::string src = jit_source(P, fp32);
  {
    std::lock_guard<std::mutex> lk(g_jitMu);
    auto it = g_jitMem.find(src);
    if (it != g_jitMem.end()) {
      if (verbose) fprintf(stderr, "realfp-grid: compiled tape (%u instructions) reused from this process\n", P.n());
      Jit c = it->second; c.secs = 0; return c;
    }
  }
  /* compile without the lock (NVRTC is thread safe; engines may be built in parallel) */
  J = jit_build_uncached(P, fp32, verbose, src);
  if (J.ok) { std::lock_guard<std::mutex> lk(g_jitMu); g_jitMem.emplace(src, J); }
  return J;
}

static Jit jit_build_uncached(const Problem &P, bool fp32, bool verbose, const std::string &src) {
  Jit J;
  auto t0 = std::chrono::steady_clock::now();
  int dev = 0; cudaDeviceProp pr; CK(cudaGetDevice(&dev)); CK(cudaGetDeviceProperties(&pr, dev));
  std::string arch = "--gpu-architecture=compute_" + std::to_string(pr.major) + std::to_string(pr.minor);
  int nvMaj = 0, nvMin = 0; nvrtcVersion(&nvMaj, &nvMin);
  std::string dir = jit_cache_dir(), cpath;
  if (!dir.empty()) {
    uint64_t h = fnv1a(src);
    h = fnv1a(arch + " nvrtc " + std::to_string(nvMaj) + "." + std::to_string(nvMin) + " " +
              RFG_OPS_HPP + RFG_POL_HPP, h);
    char nm[64]; snprintf(nm, sizeof nm, "/%016llx.ptx", (unsigned long long)h);
    cpath = dir + nm;
    std::string ptx;
    if (read_file(cpath, ptx)) {
      CK(cudaFree(0));
      if (cuModuleLoadData(&J.mod, ptx.c_str()) == CUDA_SUCCESS &&
          cuModuleGetFunction(&J.fEval, J.mod, "k_eval_jit") == CUDA_SUCCESS &&
          cuModuleGetFunction(&J.fMM, J.mod, "k_mm_jit") == CUDA_SUCCESS &&
          cuModuleGetFunction(&J.fLeaf, J.mod, "k_leaf_jit") == CUDA_SUCCESS) {
        J.ok = true;
        J.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (verbose) fprintf(stderr, "realfp-grid: tape (%u instructions) loaded from the JIT cache %s in %.2f s\n", P.n(), cpath.c_str(), J.secs);
        return J;
      }
      J = Jit();   /* unusable cache entry: recompile (and overwrite it) */
    }
  }
  const char *hdrs[2] = {RFG_OPS_HPP, RFG_POL_HPP};
  const char *names[2] = {"ops.hpp", "gpu_pol.hpp"};
  nvrtcProgram prog;
  if (nvrtcCreateProgram(&prog, src.c_str(), "rfg_jit.cu", 2, hdrs, names) != NVRTC_SUCCESS) return J;
  const char *opts[] = {arch.c_str(), "-fmad=false", "-prec-div=true", "-prec-sqrt=true", "-ftz=false", "-std=c++17"};
  nvrtcResult r = nvrtcCompileProgram(prog, 6, opts);
  if (r != NVRTC_SUCCESS) {
    size_t ls = 0; nvrtcGetProgramLogSize(prog, &ls); std::string log(ls, ' '); nvrtcGetProgramLog(prog, &log[0]);
    fprintf(stderr, "realfp-grid: NVRTC failed (%s); using the interpreter\n%s\n", nvrtcGetErrorString(r), log.c_str());
    nvrtcDestroyProgram(&prog); return J;
  }
  size_t n = 0; nvrtcGetPTXSize(prog, &n); std::string ptx(n, ' '); nvrtcGetPTX(prog, &ptx[0]); nvrtcDestroyProgram(&prog);
  CK(cudaFree(0));   /* make sure the primary context exists */
  if (cuModuleLoadData(&J.mod, ptx.c_str()) != CUDA_SUCCESS ||
      cuModuleGetFunction(&J.fEval, J.mod, "k_eval_jit") != CUDA_SUCCESS ||
      cuModuleGetFunction(&J.fMM, J.mod, "k_mm_jit") != CUDA_SUCCESS ||
      cuModuleGetFunction(&J.fLeaf, J.mod, "k_leaf_jit") != CUDA_SUCCESS) {
    fprintf(stderr, "realfp-grid: loading the compiled kernel failed; using the interpreter\n"); return J;
  }
  J.ok = true;
  if (!cpath.empty()) write_file_atomic(cpath, ptx);
  J.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  if (verbose) fprintf(stderr, "realfp-grid: compiled the tape (%u instructions) in %.2f s\n", P.n(), J.secs);
  return J;
}

static float f32_down(double c) { float f = (float)c; if ((double)f > c) f = nextafterf(f, -INFINITY); return f; }
static float f32_up(double c) { float f = (float)c; if ((double)f < c) f = nextafterf(f, INFINITY); return f; }

struct GpuEngine : Engine {
  Problem P; Opts o; bool fp32; Par par; Jit J; bool interp = false;
  double *dcur = nullptr, *dnxt = nullptr; uint32_t *dfl = nullptr; uint32_t *doff = nullptr;
  uint8_t *dflb = nullptr; unsigned long long *dfail = nullptr; void *dtmp = nullptr; size_t tmpBytes = 0;
  uint64_t capBuf = 0;
  GpuEngine(const Problem &p, const Opts &op, bool f32) : P(p), o(op), fp32(f32) {
    /* the interpreter (no centred leaves) needs the registers of f in constant memory */
    interp = P.nf() <= RFG_GPU_MAXT && P.k.size() / 2 <= RFG_GPU_MAXT;
    if (interp) {
      CK(cudaMemcpyToSymbol(c_code, P.code.data(), P.nf() * 3 * 4));
      if (!P.k.empty()) CK(cudaMemcpyToSymbol(c_k, P.k.data(), P.k.size() * 8));
    }
    par.d = P.d; par.n = P.nf(); par.upper = P.upper; par.c = P.c;
    par.c32 = P.upper ? f32_down(P.c) : f32_up(P.c);
    CK(cudaMalloc(&dfail, sizeof(unsigned long long)));
    J = jit_build(P, fp32, o.verbose);
    if (!J.ok && !interp) { fprintf(stderr, "realfp-grid: the tape is too long for the GPU interpreter and NVRTC failed\n"); exit(3); }
    if (!J.ok && P.fmt2) fprintf(stderr, "realfp-grid: GPU interpreter: no centred-form or second-order leaves (NVRTC failed)\n");
  }
  ~GpuEngine() { cudaFree(dcur); cudaFree(dnxt); cudaFree(dfl); cudaFree(doff); cudaFree(dflb); cudaFree(dfail); cudaFree(dtmp); }
  const char *name() const override { return fp32 ? (J.ok ? "gpu-fp32" : "gpu-fp32 (interpreted)") : (J.ok ? "gpu-fp64" : "gpu-fp64 (interpreted)"); }

  uint64_t default_cap() override {
    size_t fr = 0, tot = 0; CK(cudaMemGetInfo(&fr, &tot));
    uint64_t per = 32ull * P.d + 4 + 4 + 1;
    uint64_t c = (uint64_t)(0.5 * (double)fr) / per;
    if (c > (1ull << 28)) c = 1ull << 28;
    return c;
  }
  void ensure(uint64_t cap) {
    if (cap <= capBuf) return;
    cudaFree(dcur); cudaFree(dnxt); cudaFree(dfl); cudaFree(doff); cudaFree(dflb); cudaFree(dtmp);
    CK(cudaMalloc(&dcur, cap * 2 * P.d * 8)); CK(cudaMalloc(&dnxt, cap * 2 * P.d * 8));
    CK(cudaMalloc(&dfl, cap * 4)); CK(cudaMalloc(&doff, cap * 4)); CK(cudaMalloc(&dflb, cap));
    tmpBytes = 0;
    CK(cub::DeviceScan::ExclusiveSum(nullptr, tmpBytes, dfl, doff, (int64_t)cap));
    CK(cudaMalloc(&dtmp, tmpBytes));
    capBuf = cap;
  }

  RunStatus run(const double *roots, uint64_t R, int l0, int maxLevel, uint64_t cap,
                std::vector<std::vector<uint8_t>> &flags, std::vector<double> &holes, Stats &st,
                FailInfo &fi) override {
    if (cap == 0) cap = default_cap();
    if (R > cap) cap = R;
    ensure(cap);
    const uint32_t d = P.d;
    {
      std::vector<double> soa(2 * d * R);
      for (uint64_t r = 0; r < R; r++)
        for (uint32_t j = 0; j < 2 * d; j++) soa[j * R + r] = roots[2 * d * r + j];
      CK(cudaMemcpy(dcur, soa.data(), soa.size() * 8, cudaMemcpyHostToDevice));
    }
    uint64_t n = R;
    flags.clear();
    for (int L = l0;; L++) {
      unsigned long long none = ~0ull;
      CK(cudaMemcpy(dfail, &none, 8, cudaMemcpyHostToDevice));
      uint64_t blocks = (n + TPB - 1) / TPB;
      if (J.ok) {
        uint64_t nn = n; int LL = L, ML = maxLevel;
        void *args[] = {&par, &nn, &dcur, &LL, &ML, &dfl, &dflb, &dfail};
        if (cuLaunchKernel(J.fEval, (unsigned)blocks, 1, 1, TPB, 1, 1, 0, 0, args, nullptr) != CUDA_SUCCESS) {
          fprintf(stderr, "realfp-grid: kernel launch failed\n"); exit(3);
        }
      } else if (fp32) k_eval<G32><<<blocks, TPB>>>(par, n, dcur, L, maxLevel, dfl, dflb, dfail);
      else k_eval<G64><<<blocks, TPB>>>(par, n, dcur, L, maxLevel, dfl, dflb, dfail);
      CK(cudaGetLastError());
      size_t tb = tmpBytes;
      CK(cub::DeviceScan::ExclusiveSum(dtmp, tb, dfl, doff, (int64_t)n));
      std::vector<uint8_t> fl(n);
      CK(cudaMemcpy(fl.data(), dflb, n, cudaMemcpyDeviceToHost));
      unsigned long long fa; CK(cudaMemcpy(&fa, dfail, 8, cudaMemcpyDeviceToHost));
      uint32_t lastOff; CK(cudaMemcpy(&lastOff, doff + n - 1, 4, cudaMemcpyDeviceToHost));
      uint64_t splits = lastOff + (fl[n - 1] == 1);
      if (P.fmt2) for (uint64_t i = 0; i < n; i++) { st.cen += fl[i] == 3; st.q2 += fl[i] == 4; }
      st.boxes += n;
      if (L > st.maxLevel) st.maxLevel = L;
      if (fa != ~0ull) {
        std::vector<double> b(2 * d * n);
        CK(cudaMemcpy(b.data(), dcur, 2 * d * n * 8, cudaMemcpyDeviceToHost));
        fi.level = L;
        for (uint32_t j = 0; j < 2 * d; j++) fi.box[j] = b[j * n + fa];
        Engine *c = make_cpu(P, o);    /* exact fp64 enclosure of the failing box */
        double flo, fhi, plo, phi; c->eval_mm(fi.box, 1, &flo, &fhi, &plo, &phi); delete c;
        fi.flo = flo; fi.fhi = fhi;
        return RUN_FAIL;
      }
      st.leaves += n - splits;
      flags.push_back(std::move(fl));
      if (splits == 0) return RUN_OK;
      if (o.maxBoxes && st.boxes + 2 * splits > o.maxBoxes) { fi.level = -1; return RUN_FAIL; }
      if (2 * splits > cap) {
        k_gather<<<blocks, TPB>>>(d, n, splits, dcur, dnxt, dfl, doff);
        CK(cudaGetLastError());
        std::vector<double> soa(2 * d * splits);
        CK(cudaMemcpy(soa.data(), dnxt, soa.size() * 8, cudaMemcpyDeviceToHost));
        holes.assign(2 * d * splits, 0.0);
        for (uint64_t r = 0; r < splits; r++)
          for (uint32_t j = 0; j < 2 * d; j++) holes[2 * d * r + j] = soa[j * splits + r];
        return RUN_OVERFLOW;
      }
      uint64_t n2 = 2 * splits;
      k_children<<<blocks, TPB>>>(d, n, n2, dcur, dnxt, dfl, doff, L % d);
      CK(cudaGetLastError());
      std::swap(dcur, dnxt); n = n2;
    }
  }

  /* n boxes (SoA, stride n) in chunks of the shared leaf buffer (see g_lbMu above); false on
     a CUDA error (recorded in g_gpuErr) or when the leaf kernel is not available */
  bool leaf_batch(const double *box, uint64_t n, uint8_t *code) override {
    if (!J.ok || fp32) return false;
    if (n == 0) return true;
    std::lock_guard<std::mutex> lk(g_lbMu);
    if (!lb_alloc(P.d)) return false;
    const uint64_t chunk = g_lbBytes / (2ull * P.d * 8);
    auto fail = [&](const char *what, cudaError_t e) {
      if (g_gpuErr.empty()) g_gpuErr = std::string(what) + ": " + cudaGetErrorString(e);
      cudaGetLastError();
      return false;
    };
    for (uint64_t off = 0; off < n; off += chunk) {
      uint64_t len = std::min(chunk, n - off);
      /* rows j = 0 .. 2d-1 of the caller's SoA (stride n) -> rows of the chunk (stride len) */
      cudaError_t e = cudaMemcpy2D(g_dlb, len * 8, box + off, n * 8, len * 8, 2 * P.d, cudaMemcpyHostToDevice);
      if (e != cudaSuccess) return fail("cudaMemcpy2D (leaf batch)", e);
      uint64_t blocks = (len + TPB - 1) / TPB, nn = len;
      double *dlb = g_dlb; uint8_t *dlc = g_dlc;
      void *args[] = {&par, &nn, &dlb, &dlc};
      if (cuLaunchKernel(J.fLeaf, (unsigned)blocks, 1, 1, TPB, 1, 1, 0, 0, args, nullptr) != CUDA_SUCCESS) {
        if (g_gpuErr.empty()) g_gpuErr = "leaf kernel launch failed";
        return false;
      }
      e = cudaGetLastError();
      if (e != cudaSuccess) return fail("leaf kernel", e);
      e = cudaMemcpy(code + off, g_dlc, len, cudaMemcpyDeviceToHost);
      if (e != cudaSuccess) return fail("cudaMemcpy (leaf codes)", e);
    }
    return true;
  }
  void eval_mm(const double *box, uint64_t n, double *flo, double *fhi, double *plo,
               double *phi) override {
    double *db, *dout;
    CK(cudaMalloc(&db, n * 2 * P.d * 8)); CK(cudaMalloc(&dout, n * 4 * 8));
    CK(cudaMemcpy(db, box, n * 2 * P.d * 8, cudaMemcpyHostToDevice));
    uint64_t blocks = (n + TPB - 1) / TPB;
    if (J.ok) {
      uint64_t nn = n; void *args[] = {&par, &nn, &db, &dout};
      if (cuLaunchKernel(J.fMM, (unsigned)blocks, 1, 1, TPB, 1, 1, 0, 0, args, nullptr) != CUDA_SUCCESS) {
        fprintf(stderr, "realfp-grid: kernel launch failed\n"); exit(3);
      }
    } else if (fp32) k_mm<G32><<<blocks, TPB>>>(par, n, db, dout); else k_mm<G64><<<blocks, TPB>>>(par, n, db, dout);
    CK(cudaGetLastError());
    std::vector<double> out(4 * n);
    CK(cudaMemcpy(out.data(), dout, n * 4 * 8, cudaMemcpyDeviceToHost));
    memcpy(flo, out.data(), n * 8); memcpy(fhi, out.data() + n, n * 8);
    memcpy(plo, out.data() + 2 * n, n * 8); memcpy(phi, out.data() + 3 * n, n * 8);
    cudaFree(db); cudaFree(dout);
  }
};

bool gpu_available(std::string &desc) {
  int nd = 0;
  if (cudaGetDeviceCount(&nd) != cudaSuccess || nd == 0) { desc = "no CUDA device"; return false; }
  cudaDeviceProp pr; CK(cudaGetDeviceProperties(&pr, 0));
  desc = std::string(pr.name) + " (" + std::to_string(pr.multiProcessorCount) + " SMs, cc " +
         std::to_string(pr.major) + "." + std::to_string(pr.minor) + ")";
  return true;
}

Engine *make_gpu(const Problem &P, const Opts &o, bool fp32) {
  std::string d;
  if (!gpu_available(d)) return nullptr;
  if (P.n() > RFG_MAXT) return nullptr;
  if (P.d > RFG_GPU_MAXD_STATIC) return nullptr;
  return new GpuEngine(P, o, fp32);
}
