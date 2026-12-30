/* realfp grid: GPU leaf evaluation for the opt-in GPU check `rfg_gpu_check_v` (grid_tape.c,
   `RealFP.Grid.gpuCheckV`, trusted through the axiom `RealFP.Grid.gpu_check_trusted`; see the
   trust model in docs/GPU.md).

   No build-time CUDA dependency: libcuda and libnvrtc are loaded with dlopen at the first call
   and the kernel (grid_gpu_kernel.cu, embedded as grid_gpu_kernel.h) is compiled with NVRTC for
   the device found, with -fmad=false -ftz=false -prec-div=true -prec-sqrt=true (no fast math).
   One module per register-file size (RFG_MAXN = the longest tape, rounded up to a power of 2).
   If anything is missing (no driver, no NVRTC, no device, compile error, RFG_NO_GPU or
   REALFP_NO_GPU set, Windows) rfg_gpu_available() is 0 and the caller uses the CPU.

   GPU slots: rfg_gpu_available() takes one of RFG_GPU_SLOTS (default 4) cross-process slots
   (flock lock files, grid_gpu_slots.h) before it creates the CUDA context, and keeps it while the
   context lives. rfg_gpu_release(), called by the callers at the end of a GPU check / leaf batch,
   frees the job buffers, releases the context and then the slot, so at most RFG_GPU_SLOTS
   processes hold a live CUDA context at any instant and idle processes hold no GPU memory.
   CUDA_ERROR_OUT_OF_MEMORY on context creation or device allocation is retried with backoff
   (RFG_GPU_OOM_RETRIES, default 6). */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "grid_gpu.h"
#include "grid_gpu_slots.h"
#if !defined(_WIN32)
#include <dlfcn.h>
#include <pthread.h>
#endif
#include "grid_gpu_kernel.h"
#define RFG_LOCALMAX 4096   /* as grid_gpu_kernel.cu: longer register files are in global memory */

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef unsigned long long CUdeviceptr;
typedef void *nvrtcProgram;
typedef int nvrtcResult;

#define RFG_NMOD 8
static struct {
  int tried, ok;
  char status[512];
  CUcontext ctx;
  int major, minor;
  CUmodule mod[RFG_NMOD]; CUfunction fn[RFG_NMOD]; uint32_t modN[RFG_NMOD]; int nmod;
  CUdevice dev;
  int slotFd, slotHeld, slot, slots;    /* GPU slot held while the context lives */
  int sessions;                         /* GPU uses in progress in this process */
  int disabled;                         /* RFG_NO_GPU / REALFP_NO_GPU / missing library: final */
  CUdeviceptr scratch; size_t scratchBytes;
  CUdeviceptr regs; size_t regsBytes;     /* register files of tapes over RFG_LOCALMAX */
  CUresult (*cuInit)(unsigned);
  CUresult (*cuDeviceGetCount)(int *);
  CUresult (*cuDeviceGet)(CUdevice *, int);
  CUresult (*cuDeviceGetAttribute)(int *, int, CUdevice);
  CUresult (*cuDeviceGetName)(char *, int, CUdevice);
  CUresult (*cuDevicePrimaryCtxRetain)(CUcontext *, CUdevice);
  CUresult (*cuDevicePrimaryCtxRelease)(CUdevice);
  CUresult (*cuCtxSetCurrent)(CUcontext);
  CUresult (*cuCtxSetLimit)(int, size_t);
  CUresult (*cuModuleLoadData)(CUmodule *, const void *);
  CUresult (*cuModuleGetFunction)(CUfunction *, CUmodule, const char *);
  CUresult (*cuMemAlloc)(CUdeviceptr *, size_t);
  CUresult (*cuMemFree)(CUdeviceptr);
  CUresult (*cuMemcpyHtoD)(CUdeviceptr, const void *, size_t);
  CUresult (*cuMemcpyDtoH)(void *, CUdeviceptr, size_t);
  CUresult (*cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned,
                             unsigned, unsigned, void *, void **, void **);
  CUresult (*cuCtxSynchronize)(void);
  nvrtcResult (*nvrtcCreateProgram)(nvrtcProgram *, const char *, const char *, int,
                                    const char *const *, const char *const *);
  nvrtcResult (*nvrtcCompileProgram)(nvrtcProgram, int, const char *const *);
  nvrtcResult (*nvrtcGetProgramLogSize)(nvrtcProgram, size_t *);
  nvrtcResult (*nvrtcGetProgramLog)(nvrtcProgram, char *);
  nvrtcResult (*nvrtcGetCUBINSize)(nvrtcProgram, size_t *);
  nvrtcResult (*nvrtcGetCUBIN)(nvrtcProgram, char *);
  nvrtcResult (*nvrtcGetPTXSize)(nvrtcProgram, size_t *);
  nvrtcResult (*nvrtcGetPTX)(nvrtcProgram, char *);
  nvrtcResult (*nvrtcDestroyProgram)(nvrtcProgram *);
} G;

struct rfg_gpu_job { CUdeviceptr atoms, pool, kpool; int mod; uint32_t maxn; };

#if defined(_WIN32)
int rfg_gpu_available(void) { snprintf(G.status, sizeof G.status, "cpu: GPU check not built on Windows"); return 0; }
const char *rfg_gpu_status(void) { return G.status; }
void rfg_gpu_release(void) {}
rfg_gpu_job *rfg_gpu_job_new(const rfg_atom_g *a, uint32_t na, const uint32_t *p, size_t np,
                             const double *k, size_t nk, uint32_t m) { (void)a; (void)na; (void)p; (void)np; (void)k; (void)nk; (void)m; return NULL; }
int rfg_gpu_job_run(rfg_gpu_job *J, const double *e, const uint8_t *m, size_t n, uint32_t d, size_t s, uint64_t *f, uint64_t *o) {
  (void)s; (void)J; (void)e; (void)m; (void)n; (void)d; (void)f; (void)o; return 0; }
void rfg_gpu_job_free(rfg_gpu_job *J) { (void)J; }
#else
static pthread_mutex_t g_mu = PTHREAD_MUTEX_INITIALIZER;

static void *g_open(const char *const *names) {
  for (int k = 0; names[k]; k++) {
    if (!names[k][0]) continue;
    void *h = dlopen(names[k], RTLD_NOW | RTLD_LOCAL);
    if (h) return h;
  }
  return NULL;
}
#define G_SYM(h, f, name) do { *(void **)(&G.f) = dlsym(h, name); \
    if (!G.f) { snprintf(G.status, sizeof G.status, "cpu: missing symbol %s", name); return 0; } } while (0)

static int g_libs(void) {
  if (G.tried) return !G.disabled;
  G.tried = 1;
  G.disabled = 1;   /* cleared below once the libraries and a device are found */
  const char *no = getenv("RFG_NO_GPU"), *no2 = getenv("REALFP_NO_GPU");
  if ((no && no[0] && strcmp(no, "0") != 0) || (no2 && no2[0] && strcmp(no2, "0") != 0)) {
    snprintf(G.status, sizeof G.status, "cpu: RFG_NO_GPU / REALFP_NO_GPU set"); return 0;
  }
  const char *cuda_names[] = { "libcuda.so.1", "libcuda.so", NULL };
  void *hc = g_open(cuda_names);
  if (!hc) { snprintf(G.status, sizeof G.status, "cpu: no CUDA driver (libcuda.so.1)"); return 0; }
  const char *env = getenv("REALFP_NVRTC");
  const char *nv_names[] = { env ? env : "", "libnvrtc.so", "libnvrtc.so.13", "libnvrtc.so.12",
                             "/usr/local/cuda/lib64/libnvrtc.so", "/usr/local/cuda/lib64/libnvrtc.so.13",
                             "/usr/local/cuda/lib64/libnvrtc.so.12", NULL };
  void *hn = g_open(nv_names);
  if (!hn) { snprintf(G.status, sizeof G.status, "cpu: no NVRTC (libnvrtc.so; set REALFP_NVRTC)"); return 0; }
  G_SYM(hc, cuInit, "cuInit");
  G_SYM(hc, cuDeviceGetCount, "cuDeviceGetCount");
  G_SYM(hc, cuDeviceGet, "cuDeviceGet");
  G_SYM(hc, cuDeviceGetAttribute, "cuDeviceGetAttribute");
  G_SYM(hc, cuDeviceGetName, "cuDeviceGetName");
  G_SYM(hc, cuDevicePrimaryCtxRetain, "cuDevicePrimaryCtxRetain");
  G_SYM(hc, cuDevicePrimaryCtxRelease, "cuDevicePrimaryCtxRelease_v2");
  G_SYM(hc, cuCtxSetCurrent, "cuCtxSetCurrent");
  G_SYM(hc, cuCtxSetLimit, "cuCtxSetLimit");
  G_SYM(hc, cuModuleLoadData, "cuModuleLoadData");
  G_SYM(hc, cuModuleGetFunction, "cuModuleGetFunction");
  G_SYM(hc, cuMemAlloc, "cuMemAlloc_v2");
  G_SYM(hc, cuMemFree, "cuMemFree_v2");
  G_SYM(hc, cuMemcpyHtoD, "cuMemcpyHtoD_v2");
  G_SYM(hc, cuMemcpyDtoH, "cuMemcpyDtoH_v2");
  G_SYM(hc, cuLaunchKernel, "cuLaunchKernel");
  G_SYM(hc, cuCtxSynchronize, "cuCtxSynchronize");
  G_SYM(hn, nvrtcCreateProgram, "nvrtcCreateProgram");
  G_SYM(hn, nvrtcCompileProgram, "nvrtcCompileProgram");
  G_SYM(hn, nvrtcGetProgramLogSize, "nvrtcGetProgramLogSize");
  G_SYM(hn, nvrtcGetProgramLog, "nvrtcGetProgramLog");
  G_SYM(hn, nvrtcGetCUBINSize, "nvrtcGetCUBINSize");
  G_SYM(hn, nvrtcGetCUBIN, "nvrtcGetCUBIN");
  G_SYM(hn, nvrtcGetPTXSize, "nvrtcGetPTXSize");
  G_SYM(hn, nvrtcGetPTX, "nvrtcGetPTX");
  G_SYM(hn, nvrtcDestroyProgram, "nvrtcDestroyProgram");
  int cnt = 0;
  if (G.cuInit(0) != 0 || G.cuDeviceGetCount(&cnt) != 0 || cnt < 1) {
    snprintf(G.status, sizeof G.status, "cpu: no CUDA device"); return 0;
  }
  G.disabled = 0;
  return 1;
}

/* drop the GPU slot, if held. Lock held. */
static void g_slot_drop(void) {
  if (G.slotHeld) rfg_gpu_slot_release(G.slotFd);
  G.slotFd = -1; G.slotHeld = 0;
}

static int g_keep_ctx(void) {
  const char *e = getenv("RFG_GPU_KEEP_CTX");
  return e && e[0] && strcmp(e, "0") != 0;
}

/* device allocation, retried with backoff on CUDA_ERROR_OUT_OF_MEMORY */
static CUresult g_mem_alloc(CUdeviceptr *p, size_t bytes) {
  int retries = rfg_gpu_oom_retries();
  CUresult r = G.cuMemAlloc(p, bytes);
  for (int k = 0; r == RFG_CUDA_ERROR_OUT_OF_MEMORY && k < retries; k++) {
    long ms = rfg_gpu_oom_delay_ms(k, (unsigned)getpid());
    if (getenv("RFG_GPU_VERBOSE"))
      fprintf(stderr, "rfg gpu: cuMemAlloc(%zu) out of memory (CUDA error %d), retry %d/%d in %ld ms\n",
              bytes, (int)r, k + 1, retries, ms);
    rfg_gpu_sleep_ms(ms);
    r = G.cuMemAlloc(p, bytes);
  }
  if (r == RFG_CUDA_ERROR_OUT_OF_MEMORY)
    snprintf(G.status, sizeof G.status, "cpu: CUDA out of memory (cuMemAlloc %zu bytes, CUDA error %d, after %d retries)",
             bytes, (int)r, retries);
  return r;
}

/* take a GPU slot (if slots are enabled and none is held) and create the context. Lock held. */
static int g_init(void) {
  if (G.ok) return 1;
  if (!g_libs()) return 0;
  G.slots = rfg_gpu_slots_wanted();
  if (G.slots > 0 && !G.slotHeld) {
    int fd = rfg_gpu_slot_acquire(G.slots, &G.slot);
    if (fd == -2) {
      static int noted = 0;
      if (!noted) {
        noted = 1;
        fprintf(stderr, "rfg gpu: cannot open GPU slot lock files in the lock directory"
                        " (RFG_GPU_LOCK_DIR / TMPDIR / /tmp); continuing without the RFG_GPU_SLOTS cap\n");
      }
    } else {
      G.slotFd = fd; G.slotHeld = 1;
    }
  }
  CUdevice dev;
  char name[256] = "?";
  CUresult r = G.cuDeviceGet(&dev, 0);
  if (r == 0) r = G.cuDeviceGetAttribute(&G.major, 75, dev);
  if (r == 0) r = G.cuDeviceGetAttribute(&G.minor, 76, dev);
  int retries = rfg_gpu_oom_retries();
  for (int k = 0; r == 0; k++) {
    r = G.cuDevicePrimaryCtxRetain(&G.ctx, dev);
    if (r == 0) {
      CUresult rc = G.cuCtxSetCurrent(G.ctx);
      if (rc == 0) break;
      G.cuDevicePrimaryCtxRelease(dev);   /* drop the partial context before retrying */
      G.ctx = NULL;
      r = rc;
    }
    if (r != RFG_CUDA_ERROR_OUT_OF_MEMORY || k >= retries) break;
    long ms = rfg_gpu_oom_delay_ms(k, (unsigned)getpid());
    if (getenv("RFG_GPU_VERBOSE"))
      fprintf(stderr, "rfg gpu: CUDA context creation out of memory (CUDA error %d), retry %d/%d in %ld ms\n",
              (int)r, k + 1, retries, ms);
    rfg_gpu_sleep_ms(ms);
    r = 0;
  }
  if (r != 0) {
    G.ctx = NULL;
    if (r == RFG_CUDA_ERROR_OUT_OF_MEMORY)
      snprintf(G.status, sizeof G.status, "cpu: CUDA context creation failed (CUDA error %d: out of memory, after %d retries; RFG_GPU_SLOTS=%d)",
               (int)r, retries, G.slots);
    else
      snprintf(G.status, sizeof G.status, "cpu: CUDA context creation failed (CUDA error %d)", (int)r);
    g_slot_drop();
    return 0;
  }
  G.dev = dev;
  G.cuDeviceGetName(name, sizeof name, dev);
  snprintf(G.status, sizeof G.status, "gpu: %s (sm_%d%d)", name, G.major, G.minor);
  G.ok = 1;
  return 1;
}

/* the module for register files of size maxn (a power of 2); -1 on failure. Lock held. */
static int g_module(uint32_t maxn) {
  for (int m = 0; m < G.nmod; m++) if (G.modN[m] == maxn) return m;
  if (G.nmod == RFG_NMOD) return -1;
  char arch[64], defn[64];
  snprintf(defn, sizeof defn, "-DRFG_MAXN=%u", maxn);
  for (int pass = 0; pass < 2; pass++) {
    snprintf(arch, sizeof arch, "--gpu-architecture=%s_%d%d", pass ? "compute" : "sm", G.major, G.minor);
    const char *opts[] = { arch, defn, "-fmad=false", "-ftz=false", "-prec-div=true", "-prec-sqrt=true",
                           "-std=c++17" };
    nvrtcProgram prog;
    if (G.nvrtcCreateProgram(&prog, rfg_gpu_kernel_src, "grid_gpu_kernel.cu", 0, NULL, NULL) != 0) return -1;
    nvrtcResult rc = G.nvrtcCompileProgram(prog, 7, opts);
    if (rc != 0) {
      size_t ls = 0;
      G.nvrtcGetProgramLogSize(prog, &ls);
      char *log = (char *)malloc(ls + 1);
      if (log) {
        G.nvrtcGetProgramLog(prog, log); log[ls] = 0;
        if (getenv("RFG_GPU_VERBOSE")) fprintf(stderr, "rfg gpu: NVRTC log (%s):\n%s\n", arch, log);
        snprintf(G.status, sizeof G.status, "cpu: NVRTC compile failed (%s): %.300s", arch, log);
        free(log);
      }
      G.nvrtcDestroyProgram(&prog);
      continue;
    }
    size_t sz = 0; char *img = NULL;
    if (pass == 0) { if (G.nvrtcGetCUBINSize(prog, &sz) == 0 && (img = (char *)malloc(sz)) != NULL) G.nvrtcGetCUBIN(prog, img); }
    else { if (G.nvrtcGetPTXSize(prog, &sz) == 0 && (img = (char *)malloc(sz)) != NULL) G.nvrtcGetPTX(prog, img); }
    G.nvrtcDestroyProgram(&prog);
    if (!img) continue;
    CUmodule mod; CUfunction fn;
    CUresult lr = G.cuModuleLoadData(&mod, img);
    free(img);
    if (lr != 0) continue;
    if (G.cuModuleGetFunction(&fn, mod, "rfg_leaves") != 0) continue;
    G.mod[G.nmod] = mod; G.fn[G.nmod] = fn; G.modN[G.nmod] = maxn;
    return G.nmod++;
  }
  return -1;
}

int rfg_gpu_available(void) {
  pthread_mutex_lock(&g_mu);
  int ok = g_init();
  if (ok) G.sessions++;   /* ended by rfg_gpu_release() */
  pthread_mutex_unlock(&g_mu);
  return ok;
}
const char *rfg_gpu_status(void) { return G.status; }

/* end one GPU use started by a successful rfg_gpu_available(). When the last one ends (and
   RFG_GPU_KEEP_CTX is not set), free the scratch buffers, release the CUDA context (which also
   unloads its modules) and then the GPU slot. Lock held. */
static void g_release_locked(void) {
  if (G.sessions == 0) return;   /* no session open (e.g. a failed rfg_gpu_available()) */
  G.sessions--;
  if (G.sessions > 0 || g_keep_ctx()) return;
  if (G.ok) {
    if (G.cuCtxSetCurrent(G.ctx) == 0) {
      if (G.scratch) G.cuMemFree(G.scratch);
      if (G.regs) G.cuMemFree(G.regs);
    }
    G.cuDevicePrimaryCtxRelease(G.dev);
  }
  G.scratch = 0; G.scratchBytes = 0;
  G.regs = 0; G.regsBytes = 0;
  G.nmod = 0;
  G.ctx = NULL;
  G.ok = 0;
  g_slot_drop();
}

void rfg_gpu_release(void) {
  pthread_mutex_lock(&g_mu);
  g_release_locked();
  pthread_mutex_unlock(&g_mu);
}

static CUdeviceptr g_up(const void *src, size_t bytes, int *bad) {
  CUdeviceptr d = 0;
  if (*bad) return 0;
  if (g_mem_alloc(&d, bytes ? bytes : 8) != 0) { *bad = 1; return 0; }
  if (bytes && G.cuMemcpyHtoD(d, src, bytes) != 0) { *bad = 1; }
  return d;
}

rfg_gpu_job *rfg_gpu_job_new(const rfg_atom_g *atoms, uint32_t na, const uint32_t *pool, size_t npool,
                             const double *kpool, size_t nk, uint32_t maxn) {
  pthread_mutex_lock(&g_mu);
  rfg_gpu_job *J = NULL;
  if (!G.ok || G.cuCtxSetCurrent(G.ctx) != 0) goto out;   /* needs a session: rfg_gpu_available() */
  uint32_t m = 64; while (m < maxn) m *= 2;
  int mod = g_module(m);
  if (mod < 0) goto out;
  J = (rfg_gpu_job *)calloc(1, sizeof *J);
  if (!J) goto out;
  int bad = 0;
  J->mod = mod; J->maxn = m;
  J->atoms = g_up(atoms, sizeof(rfg_atom_g) * na, &bad);
  J->pool = g_up(pool, sizeof(uint32_t) * npool, &bad);
  J->kpool = g_up(kpool, sizeof(double) * nk, &bad);
  if (bad) {
    if (J->atoms) G.cuMemFree(J->atoms);
    if (J->pool) G.cuMemFree(J->pool);
    if (J->kpool) G.cuMemFree(J->kpool);
    free(J); J = NULL;
  }
out:
  pthread_mutex_unlock(&g_mu);
  return J;
}

void rfg_gpu_job_free(rfg_gpu_job *J) {
  if (!J) return;
  pthread_mutex_lock(&g_mu);
  if (G.ok) {
    G.cuCtxSetCurrent(G.ctx);
    G.cuMemFree(J->atoms); G.cuMemFree(J->pool); G.cuMemFree(J->kpool);
  }
  pthread_mutex_unlock(&g_mu);
  free(J);
}

int rfg_gpu_job_run(rfg_gpu_job *J, const double *env, const uint8_t *meta, size_t n, uint32_t d,
                    size_t stride, uint64_t *fail, uint64_t *out) {
  if (n == 0) { *fail = 0; return 1; }
  size_t envB = sizeof(double) * 2 * d * n, metaB = (n + 7) & ~(size_t)7, outB = out ? 32 * n : 0;
  size_t need = 8 + envB + metaB + outB;
  int ok = 0;
  pthread_mutex_lock(&g_mu);
  if (!G.ok || G.cuCtxSetCurrent(G.ctx) != 0) goto out;
  if (G.scratchBytes < need) {
    if (G.scratch) G.cuMemFree(G.scratch);
    G.scratch = 0; G.scratchBytes = 0;
    size_t sz = need + need / 4;
    if (g_mem_alloc(&G.scratch, sz) != 0) { G.scratch = 0; goto out; }
    G.scratchBytes = sz;
  }
  {
    CUdeviceptr dFail = G.scratch, dEnv = G.scratch + 8, dMeta = dEnv + envB, dOut = out ? dMeta + metaB : 0;
    uint64_t init = (uint64_t)n;
    if (G.cuMemcpyHtoD(dFail, &init, 8) != 0 || G.cuMemcpyHtoD(dMeta, meta, n) != 0) goto out;
    for (uint32_t c = 0; c < 2 * d; c++)
      if (G.cuMemcpyHtoD(dEnv + (CUdeviceptr)(c * n * sizeof(double)), env + c * stride, n * sizeof(double)) != 0) goto out;
    unsigned long long nn = n; unsigned dd = d;
    static unsigned bs0 = 0;
    if (!bs0) { const char *e = getenv("RFG_GPU_BLOCK"); unsigned v = e ? (unsigned)atoi(e) : 0;
                bs0 = (v >= 32 && v <= 1024 && (v & 31) == 0) ? v : 128; }
    unsigned bs = bs0;
    unsigned long long gsl = (n + bs - 1) / bs;
    CUdeviceptr dRegs = 0;
    if (J->maxn > RFG_LOCALMAX) {
      /* global register files, one per launched thread: at most RFG_GPU_REGS_MB (default 2048)
         MiB in all, so at most that many threads (the kernel loops over the leaves) */
      static size_t budget = 0;
      if (!budget) { const char *e = getenv("RFG_GPU_REGS_MB"); long v = e ? atol(e) : 0;
                     budget = (size_t)(v > 0 ? v : 2048) << 20; }
      size_t per = (size_t)J->maxn * 16;
      unsigned long long maxBlocks = budget / (per * bs);
      if (maxBlocks == 0) maxBlocks = 1;
      if (gsl > maxBlocks) gsl = maxBlocks;
      size_t want = (size_t)gsl * bs * per;
      if (G.regsBytes < want) {
        if (G.regs) G.cuMemFree(G.regs);
        G.regs = 0; G.regsBytes = 0;
        if (g_mem_alloc(&G.regs, want) != 0) { G.regs = 0; goto out; }
        G.regsBytes = want;
      }
      dRegs = G.regs;
    }
    if (gsl > 0x7fffffffull) gsl = 0x7fffffffull;
    unsigned gs = (unsigned)gsl;
    void *args[] = { &J->atoms, &J->pool, &J->kpool, &dEnv, &dMeta, &nn, &dd, &dFail, &dOut, &dRegs };
    if (G.cuLaunchKernel(G.fn[J->mod], gs, 1, 1, bs, 1, 1, 0, NULL, args, NULL) != 0) goto out;
    if (G.cuCtxSynchronize() != 0) goto out;
    if (G.cuMemcpyDtoH(fail, dFail, 8) != 0) goto out;
    if (out && G.cuMemcpyDtoH(out, dOut, outB) != 0) goto out;
    ok = 1;
  }
out:
  pthread_mutex_unlock(&g_mu);
  return ok;
}
#endif
