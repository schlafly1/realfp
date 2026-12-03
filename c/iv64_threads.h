/* Minimal fork-join layer for the trusted matrix kernels (host only, not used by NVRTC).

   iv64t_run(items, grain, nthr, fn, ctx) calls fn(ctx, lo, hi, tid) on disjoint ranges
   [lo, hi) covering [0, items), from nthr threads (the caller is thread 0). Ranges are handed
   out in blocks of `grain` items by an atomic counter. The kernels compute each output row by
   the same operations in the same order whatever range or thread it falls in, so the result
   does not depend on the scheduling: it is bit-identical to the single-thread kernel.

   Threads: pthreads on POSIX systems. Without them (native Windows, or -DIV64_NO_THREADS)
   everything runs on the calling thread. Thread count (iv64t_threads_for):
     IV64_THREADS=k  use at most k threads (1 disables threading);
     default         the number of physical cores available to the process, capped at
                     IV64_THREADS_CAP (32);
   and threads are used only when the kernel does at least IV64_MT_MIN_WORK (default 2^19)
   interval multiply-adds (about 2 ms of single-thread work on AVX-512), overridable with the
   IV64_MT_MIN_WORK environment variable. */
#ifndef IV64_THREADS_H
#define IV64_THREADS_H

#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

#if !defined(IV64_NO_THREADS) && !defined(_WIN32) && (defined(__unix__) || defined(__APPLE__))
#define IV64_HAVE_THREADS 1
#include <pthread.h>
#include <unistd.h>
#if defined(__linux__)
#include <sched.h>
#endif
#else
#define IV64_HAVE_THREADS 0
#endif

#ifndef IV64_THREADS_CAP
#define IV64_THREADS_CAP 32
#endif
#ifndef IV64_MT_MIN_WORK
#define IV64_MT_MIN_WORK ((double)(1u << 19))
#endif

typedef void (*iv64t_fn)(void *ctx, size_t lo, size_t hi, unsigned tid);

/* Test hook: when > 0, overrides IV64_THREADS (and the size threshold, which is then 0). */
static int iv64t_force = 0;

/* Decimal parsing by hand: glibc >= 2.38 headers redirect strtol / fscanf to __isoc23_*
   symbols, which the older glibc that Lean links executables against does not have. */
static long iv64t_parse(const char *v, long dflt) {
  if (!v) return dflt;
  while (*v == ' ' || *v == '\t') v++;
  if (*v < '0' || *v > '9') return dflt;
  long x = 0;
  while (*v >= '0' && *v <= '9') { if (x < 100000000000L) x = 10 * x + (*v - '0'); v++; }
  return x;
}
static long iv64t_env_long(const char *name, long dflt) {
  const char *v = getenv(name);
  if (!v || !*v) return dflt;
  return iv64t_parse(v, dflt);
}

#if IV64_HAVE_THREADS
#if defined(__linux__)
/* Physical cores among the CPUs this process may run on: distinct
   (physical_package_id, core_id) pairs in sysfs; 0 if sysfs is unreadable. */
static unsigned iv64t_linux_cores(void) {
  cpu_set_t set;
  if (sched_getaffinity(0, sizeof set, &set) != 0) return 0;
  enum { MAXC = 1024 };
  static long seen[MAXC];
  unsigned nseen = 0;
  for (int c = 0; c < CPU_SETSIZE && c < MAXC; c++) {
    if (!CPU_ISSET(c, &set)) continue;
    char path[128];
    long pkg = 0, core = -1;
    snprintf(path, sizeof path, "/sys/devices/system/cpu/cpu%d/topology/core_id", c);
    char buf[32];
    FILE *f = fopen(path, "r");
    if (!f) return 0;
    core = fgets(buf, sizeof buf, f) ? iv64t_parse(buf, -1) : -1;
    fclose(f);
    if (core < 0) return 0;
    snprintf(path, sizeof path, "/sys/devices/system/cpu/cpu%d/topology/physical_package_id", c);
    f = fopen(path, "r");
    if (f) { pkg = fgets(buf, sizeof buf, f) ? iv64t_parse(buf, 0) : 0; fclose(f); }
    long key = pkg * 65536 + core;
    int dup = 0;
    for (unsigned k = 0; k < nseen; k++) if (seen[k] == key) { dup = 1; break; }
    if (!dup && nseen < MAXC) seen[nseen++] = key;
  }
  return nseen;
}
#endif

static unsigned iv64t_hw;          /* cached default thread count */
static long iv64t_env_threads;     /* IV64_THREADS, or 0 */
static double iv64t_min_work;
static pthread_once_t iv64t_once = PTHREAD_ONCE_INIT;
static void iv64t_init(void) {
  unsigned hw = 0;
#if defined(__linux__)
  hw = iv64t_linux_cores();
#endif
  if (hw == 0) {
    long c = sysconf(_SC_NPROCESSORS_ONLN);
    hw = c > 0 ? (unsigned)c : 1;
  }
  if (hw > IV64_THREADS_CAP) hw = IV64_THREADS_CAP;
  iv64t_hw = hw;
  iv64t_env_threads = iv64t_env_long("IV64_THREADS", 0);
  if (iv64t_env_threads > 1024) iv64t_env_threads = 1024;
  long mw = iv64t_env_long("IV64_MT_MIN_WORK", -1);
  iv64t_min_work = mw >= 0 ? (double)mw : IV64_MT_MIN_WORK;
}

/* Threads to use for a kernel doing `work` interval multiply-adds over `items` rows. */
static unsigned iv64t_threads_for(double work, size_t items) {
  pthread_once(&iv64t_once, iv64t_init);
  unsigned t;
  if (iv64t_force > 0) t = (unsigned)iv64t_force;
  else {
    if (work < iv64t_min_work) return 1;
    t = iv64t_env_threads > 0 ? (unsigned)iv64t_env_threads : iv64t_hw;
  }
  if (t > items) t = items ? (unsigned)items : 1;
  return t ? t : 1;
}

typedef struct {
  iv64t_fn fn; void *ctx; size_t items, grain;
  size_t next;               /* atomic block counter */
} iv64t_job;
typedef struct { iv64t_job *job; unsigned tid; } iv64t_arg;

static void iv64t_work(iv64t_job *j, unsigned tid) {
  for (;;) {
    size_t lo = __atomic_fetch_add(&j->next, j->grain, __ATOMIC_RELAXED);
    if (lo >= j->items) break;
    size_t hi = lo + j->grain < j->items ? lo + j->grain : j->items;
    j->fn(j->ctx, lo, hi, tid);
  }
}
static void *iv64t_main(void *p) {
  iv64t_arg *a = (iv64t_arg *)p;
  iv64t_work(a->job, a->tid);
  return NULL;
}

static void iv64t_run(size_t items, size_t grain, unsigned nthr, iv64t_fn fn, void *ctx) {
  if (grain == 0) grain = 1;
  if (nthr <= 1 || items <= grain) { if (items) fn(ctx, 0, items, 0); return; }
  iv64t_job job = { fn, ctx, items, grain, 0 };
  pthread_t th[256];
  iv64t_arg args[256];
  int started[256];
  if (nthr > 256) nthr = 256;
  for (unsigned t = 1; t < nthr; t++) {
    args[t].job = &job; args[t].tid = t;
    started[t] = pthread_create(&th[t], NULL, iv64t_main, &args[t]) == 0;
  }
  iv64t_work(&job, 0);   /* threads that failed to start just leave more blocks to the others */
  for (unsigned t = 1; t < nthr; t++) if (started[t]) pthread_join(th[t], NULL);
}
#else
static unsigned iv64t_threads_for(double work, size_t items) {
  (void)work; (void)items; (void)iv64t_force; (void)iv64t_env_long; return 1;
}
static void iv64t_run(size_t items, size_t grain, unsigned nthr, iv64t_fn fn, void *ctx) {
  (void)grain; (void)nthr;
  if (items) fn(ctx, 0, items, 0);
}
#endif

/* Block size: about 4 blocks per thread, at least 1 row. */
static inline size_t iv64t_grain(size_t items, unsigned nthr) {
  size_t g = items / (4 * (size_t)(nthr ? nthr : 1));
  return g ? g : 1;
}

#endif
