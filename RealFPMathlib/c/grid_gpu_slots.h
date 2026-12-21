/*
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* realfp grid: cross-process GPU-slot cap and CUDA out-of-memory backoff for the Lean-side GPU
   checks (grid_gpu.c, used by `rfg_gpu_check_v` and by `rfg_iv_tape_batch_gpu`).

   RFG_GPU_SLOTS   most processes that may hold a live CUDA context at once (default 4;
                   <= 0 disables the cap; values above 256 count as 256).
   RFG_GPU_LOCK_DIR  directory of the slot lock files (default $TMPDIR, else /tmp).
   RFG_GPU_OOM_RETRIES  retries of a CUDA call that fails with CUDA_ERROR_OUT_OF_MEMORY
                   (default 6; 0 disables retries).

   A slot is one lock file <dir>/realfp-gpu-slot-<uid>-<k>.lock held with flock(LOCK_EX); the
   kernel drops the lock when the holder exits or is killed. Not available on Windows, where
   grid_gpu.c is a CPU-only stub anyway. */
#ifndef RFG_GPU_SLOTS_H
#define RFG_GPU_SLOTS_H

#define RFG_GPU_SLOTS_DEFAULT 4
#define RFG_GPU_SLOTS_MAX 256
#define RFG_GPU_OOM_RETRIES_DEFAULT 6
#define RFG_CUDA_ERROR_OUT_OF_MEMORY 2

#if defined(__GNUC__)
#define RFG_UNUSED __attribute__((unused))
#else
#define RFG_UNUSED
#endif
#include <errno.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>

static RFG_UNUSED void rfg_gpu_sleep_ms(long ms) {
  struct timespec ts;
  ts.tv_sec = ms / 1000;
  ts.tv_nsec = (ms % 1000) * 1000000L;
  while (nanosleep(&ts, &ts) != 0 && errno == EINTR) {}
}

/* parse an integer environment variable; def when unset or not a number */
static RFG_UNUSED long rfg_gpu_env_long(const char *name, long def) {
  const char *e = getenv(name);
  if (!e || !e[0]) return def;
  char *end = NULL;
  errno = 0;
  long v = strtol(e, &end, 10);
  if (errno || end == e) return def;
  return v;
}

/* number of slots: 0 = no cap */
static RFG_UNUSED int rfg_gpu_slots_wanted(void) {
  long v = rfg_gpu_env_long("RFG_GPU_SLOTS", RFG_GPU_SLOTS_DEFAULT);
  if (v <= 0) return 0;
  if (v > RFG_GPU_SLOTS_MAX) v = RFG_GPU_SLOTS_MAX;
  return (int)v;
}

static RFG_UNUSED int rfg_gpu_oom_retries(void) {
  long v = rfg_gpu_env_long("RFG_GPU_OOM_RETRIES", RFG_GPU_OOM_RETRIES_DEFAULT);
  if (v < 0) return 0;
  if (v > 100) v = 100;
  return (int)v;
}

/* delay before retry k (k = 0, 1, ...): 100, 200, 400, 800, 1600, 2000, 2000, ... ms, plus a
   jitter of 0..49 ms that differs between processes so that waiters do not retry in step */
static RFG_UNUSED long rfg_gpu_oom_delay_ms(int k, unsigned seed) {
  long base = 100L << (k < 5 ? k : 5);
  if (base > 2000) base = 2000;
  unsigned j = (seed * 2654435761u + (unsigned)k * 40503u) >> 16;
  return base + (long)(j % 50u);
}

#if !defined(_WIN32)
#include <fcntl.h>
#include <stdio.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

static RFG_UNUSED void rfg_gpu_lock_path(char *buf, size_t n, int slot) {
  const char *dir = getenv("RFG_GPU_LOCK_DIR");
  if (!dir || !dir[0]) dir = getenv("TMPDIR");
  if (!dir || !dir[0]) dir = "/tmp";
  size_t len = strlen(dir);
  while (len > 1 && dir[len - 1] == '/') len--;
  snprintf(buf, n, "%.*s/realfp-gpu-slot-%lu-%d.lock", (int)len, dir, (unsigned long)getuid(), slot);
}

/* Try to take any free slot 0..slots-1 without blocking, starting at `start` (round robin).
   Returns the open, locked fd and sets *slot; -1 if every slot is busy; -2 if no lock file
   could be opened at all. */
static RFG_UNUSED int rfg_gpu_slot_try(int slots, unsigned start, int *slot) {
  int opened = 0;
  for (int k = 0; k < slots; k++) {
    int s = (int)((start + (unsigned)k) % (unsigned)slots);
    char path[4096];
    rfg_gpu_lock_path(path, sizeof path, s);
    int fd = open(path, O_RDWR | O_CREAT | O_CLOEXEC, 0600);
    if (fd < 0) continue;
    opened = 1;
    (void)fchmod(fd, 0600);
    int rc;
    do { rc = flock(fd, LOCK_EX | LOCK_NB); } while (rc != 0 && errno == EINTR);
    if (rc == 0) { *slot = s; return fd; }
    close(fd);
  }
  return opened ? -1 : -2;
}

/* Block until a slot is held; returns the fd (>= 0), or -2 if the lock files are unusable. */
static RFG_UNUSED int rfg_gpu_slot_acquire(int slots, int *slot) {
  unsigned start = (unsigned)getpid();
  for (;;) {
    int fd = rfg_gpu_slot_try(slots, start, slot);
    if (fd != -1) return fd;
    rfg_gpu_sleep_ms(15);
    start++;
  }
}

static RFG_UNUSED void rfg_gpu_slot_release(int fd) {
  if (fd >= 0) close(fd);   /* releases the flock */
}
#endif /* !_WIN32 */
#endif
