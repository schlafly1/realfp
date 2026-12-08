/* realfp-grid: crash-safe files (docs/Campaign.md).

   * atomic_write: write PATH.tmp.<pid>, fsync, rename over PATH, fsync the directory. A reader
     sees the old file or the complete new one, never a torn file.
   * Sealed certificate files: the text is followed by one trailer line
       # sha256 <64 hex digits>
     the SHA-256 of every byte before that line. It is a comment, so every reader that takes the
     first line not starting with '#' (Lean's `grid_hex%` and `readCert`, grid/gen_lean.py) reads
     sealed and old (unsealed) files alike. The sidecar PATH.sha256 holds the digest of the whole
     file in `sha256sum` format ("<hex>  <name>"), so `sha256sum -c PATH.sha256` checks it.
   * Lock: an exclusive flock(2) on DIR/LOCK held by one writer process (campaigns).
   * Journal lines: JSON objects ending with ,"crc":"<crc32 hex>"} where the CRC-32 covers the
     line up to (not including) ',"crc"'. A torn last line fails its CRC and is ignored.
   Nothing here is trusted by the proofs: Lean re-checks every certificate. */
#pragma once
#include <stdint.h>
#include <string>
#include <vector>

std::string sha256_hex(const void *data, size_t n);
struct Sha256 {
  uint32_t h[8]; uint64_t len = 0; uint8_t buf[64]; size_t bl = 0;
  Sha256();
  void update(const void *data, size_t n);
  std::string hex();   /* finalises */
};
uint32_t crc32_of(const void *data, size_t n);

bool read_file(const std::string &path, std::string &out);
bool file_exists(const std::string &path);
/* atomic replace of PATH by DATA (tmp + fsync + rename + fsync dir) */
bool atomic_write(const std::string &path, const std::string &data, std::string &err);
/* DATA + trailer line; writes PATH (atomically) and PATH.sha256 (atomically, after PATH) */
std::string seal_text(const std::string &body);
bool write_sealed(const std::string &path, const std::string &body, std::string &err);

enum SealStatus { SEAL_OK = 0, SEAL_LEGACY = 1, SEAL_BAD = 2, SEAL_MISSING = 3 };
/* Check a sealed file: the trailer digest, and the sidecar if present (or if needSidecar).
   SEAL_LEGACY: no trailer (an old file; readable, not checked). msg says what failed. */
SealStatus check_sealed(const std::string &path, bool needSidecar, std::string &msg, std::string *body = nullptr);

/* Exclusive single-writer lock on DIR/LOCK (flock). Returns an fd >= 0, or -1 with err. The
   lock is released when the process exits (also when it is killed). */
int lock_dir(const std::string &dir, std::string &err);

/* journal: append one CRC'd JSON line (and fsync); read the valid lines */
std::string journal_line(const std::string &jsonBodyWithoutClosingBrace);
bool journal_append(const std::string &path, const std::string &line, std::string &err);
/* returns the valid lines (without crc check failures); nbad gets the number of rejected lines */
std::vector<std::string> journal_read(const std::string &path, int &nbad);
/* tiny JSON field readers for our own flat lines */
bool json_str(const std::string &line, const std::string &key, std::string &v);
bool json_u64(const std::string &line, const std::string &key, uint64_t &v);
bool make_dirs(const std::string &dir);
