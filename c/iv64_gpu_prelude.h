/* Prelude for compiling interval128.h / iv64_matrix.h as CUDA device code with NVRTC
   (c/iv64_gpu.c compiles with -default-device, so every function is __device__).
   Only the macros and types those headers take from the C library. */
#ifndef IV64_GPU_PRELUDE_H
#define IV64_GPU_PRELUDE_H
typedef unsigned long long uint64_t;
typedef long long int64_t;
typedef unsigned int uint32_t;
#define NAN (__longlong_as_double(0x7ff8000000000000LL))
#define INFINITY (__longlong_as_double(0x7ff0000000000000LL))
/* Classification by integer tests on the bits (the IEEE definitions, so the same results as
   the C library's isnan / isinf / isfinite), keeping the fp64 pipe for arithmetic. */
static __device__ __forceinline__ int ivg_isnan(double x) {
  return (unsigned long long)(__double_as_longlong(x) & 0x7fffffffffffffffLL) > 0x7ff0000000000000ULL;
}
static __device__ __forceinline__ int ivg_isinf(double x) {
  return (unsigned long long)(__double_as_longlong(x) & 0x7fffffffffffffffLL) == 0x7ff0000000000000ULL;
}
static __device__ __forceinline__ int ivg_isfinite(double x) {
  return (unsigned long long)(__double_as_longlong(x) & 0x7fffffffffffffffLL) < 0x7ff0000000000000ULL;
}
#define isnan(x) ivg_isnan(x)
#define isinf(x) ivg_isinf(x)
#define isfinite(x) ivg_isfinite(x)
#endif
