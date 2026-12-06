/* realfp grid: GPU leaf evaluation for `rfg_gpu_check_v` (grid_gpu.c). */
#ifndef RFG_GPU_H
#define RFG_GPU_H
#include <stddef.h>
#include <stdint.h>
#define RFG_GPU_MAXD 16
/* one atom as the kernel sees it (layout shared with grid_gpu_kernel.cu: struct AtomG) */
typedef struct {
  uint32_t codeOff, n, kOff, outsOff, condsOff, ncond, upper, ord;
  uint64_t c;
  uint32_t lstOff[RFG_GPU_MAXD], lstN[RFG_GPU_MAXD];
} rfg_atom_g;
typedef struct rfg_gpu_job rfg_gpu_job;
/* 1 if a CUDA device and NVRTC are usable (initialises once; thread safe) */
int rfg_gpu_available(void);
const char *rfg_gpu_status(void);
/* upload the atoms (pool: u32 words, kpool: doubles); NULL on any error */
rfg_gpu_job *rfg_gpu_job_new(const rfg_atom_g *atoms, uint32_t na, const uint32_t *pool, size_t npool,
                             const double *kpool, size_t nk, uint32_t maxn);
/* evaluate n leaves (env: 2d columns of n doubles, column c at env + c stride, meta: 2 atom + kind); *fail = index of the first
   failing leaf, or n if every leaf passes; out (may be NULL): 4 words per leaf (eval ok, F.lo
   bits, F.hi bits, goal ok). Returns 0 on a CUDA error (then nothing is known). */
int rfg_gpu_job_run(rfg_gpu_job *J, const double *env, const uint8_t *meta, size_t n, uint32_t d,
                    size_t stride, uint64_t *fail, uint64_t *out);
void rfg_gpu_job_free(rfg_gpu_job *J);
#endif
