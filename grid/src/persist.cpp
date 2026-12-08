/* realfp-grid: crash-safe files (persist.hpp, docs/Campaign.md). POSIX. */
#include "persist.hpp"
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <algorithm>

/* ---- SHA-256 (FIPS 180-4) ---- */
static const uint32_t K256[64] = {
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
static inline uint32_t ror(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static void sha_block(uint32_t *h, const uint8_t *p) {
  uint32_t w[64];
  for (int i = 0; i < 16; i++) w[i] = (uint32_t)p[4 * i] << 24 | (uint32_t)p[4 * i + 1] << 16 | (uint32_t)p[4 * i + 2] << 8 | p[4 * i + 3];
  for (int i = 16; i < 64; i++) {
    uint32_t s0 = ror(w[i - 15], 7) ^ ror(w[i - 15], 18) ^ (w[i - 15] >> 3);
    uint32_t s1 = ror(w[i - 2], 17) ^ ror(w[i - 2], 19) ^ (w[i - 2] >> 10);
    w[i] = w[i - 16] + s0 + w[i - 7] + s1;
  }
  uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], k = h[7];
  for (int i = 0; i < 64; i++) {
    uint32_t S1 = ror(e, 6) ^ ror(e, 11) ^ ror(e, 25), ch = (e & f) ^ (~e & g);
    uint32_t t1 = k + S1 + ch + K256[i] + w[i];
    uint32_t S0 = ror(a, 2) ^ ror(a, 13) ^ ror(a, 22), mj = (a & b) ^ (a & c) ^ (b & c);
    uint32_t t2 = S0 + mj;
    k = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
  }
  h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += k;
}
Sha256::Sha256() {
  static const uint32_t H0[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
  memcpy(h, H0, sizeof h);
}
void Sha256::update(const void *data, size_t n) {
  const uint8_t *p = (const uint8_t *)data;
  len += n;
  while (n) {
    size_t t = std::min(n, 64 - bl);
    memcpy(buf + bl, p, t); bl += t; p += t; n -= t;
    if (bl == 64) { sha_block(h, buf); bl = 0; }
  }
}
std::string Sha256::hex() {
  uint64_t bits = len * 8;
  uint8_t pad = 0x80; update(&pad, 1);
  uint8_t z = 0; while (bl != 56) update(&z, 1);
  uint8_t L[8]; for (int i = 0; i < 8; i++) L[i] = (uint8_t)(bits >> (56 - 8 * i));
  update(L, 8);
  char out[65];
  for (int i = 0; i < 8; i++) snprintf(out + 8 * i, 9, "%08x", h[i]);
  return std::string(out, 64);
}
std::string sha256_hex(const void *data, size_t n) { Sha256 s; s.update(data, n); return s.hex(); }

uint32_t crc32_of(const void *data, size_t n) {
  static uint32_t T[256]; static bool init = false;
  if (!init) {
    for (uint32_t i = 0; i < 256; i++) { uint32_t c = i; for (int k = 0; k < 8; k++) c = c & 1 ? 0xedb88320u ^ (c >> 1) : c >> 1; T[i] = c; }
    init = true;
  }
  uint32_t c = 0xffffffffu; const uint8_t *p = (const uint8_t *)data;
  for (size_t i = 0; i < n; i++) c = T[(c ^ p[i]) & 0xff] ^ (c >> 8);
  return c ^ 0xffffffffu;
}

/* ---- files ---- */
bool read_file(const std::string &path, std::string &out) {
  FILE *f = fopen(path.c_str(), "rb"); if (!f) return false;
  out.clear(); char buf[1 << 16]; size_t n;
  while ((n = fread(buf, 1, sizeof buf, f)) > 0) out.append(buf, n);
  bool ok = !ferror(f); fclose(f); return ok;
}
bool file_exists(const std::string &path) { struct stat st; return stat(path.c_str(), &st) == 0; }
static std::string dir_of(const std::string &p) {
  size_t k = p.find_last_of('/');
  return k == std::string::npos ? "." : k == 0 ? "/" : p.substr(0, k);
}
static std::string base_of(const std::string &p) {
  size_t k = p.find_last_of('/'); return k == std::string::npos ? p : p.substr(k + 1);
}
static bool fsync_dir(const std::string &d) {
  int fd = open(d.c_str(), O_RDONLY | O_DIRECTORY);
  if (fd < 0) return false;
  int r = fsync(fd); close(fd); return r == 0;
}
bool atomic_write(const std::string &path, const std::string &data, std::string &err) {
  std::string tmp = path + ".tmp." + std::to_string((long)getpid());
  int fd = open(tmp.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (fd < 0) { err = "cannot create " + tmp + ": " + strerror(errno); return false; }
  size_t off = 0;
  while (off < data.size()) {
    ssize_t w = write(fd, data.data() + off, data.size() - off);
    if (w < 0) { if (errno == EINTR) continue; err = "write " + tmp + ": " + strerror(errno); close(fd); unlink(tmp.c_str()); return false; }
    off += (size_t)w;
  }
  if (fsync(fd) != 0) { err = "fsync " + tmp + ": " + strerror(errno); close(fd); unlink(tmp.c_str()); return false; }
  close(fd);
  if (rename(tmp.c_str(), path.c_str()) != 0) { err = "rename " + tmp + ": " + strerror(errno); unlink(tmp.c_str()); return false; }
  fsync_dir(dir_of(path));   /* best effort (some file systems refuse) */
  return true;
}
std::string seal_text(const std::string &body) {
  std::string b = body;
  if (b.empty() || b.back() != '\n') b.push_back('\n');
  return b + "# sha256 " + sha256_hex(b.data(), b.size()) + "\n";
}
bool write_sealed(const std::string &path, const std::string &body, std::string &err) {
  std::string t = seal_text(body);
  if (!atomic_write(path, t, err)) return false;
  return atomic_write(path + ".sha256", sha256_hex(t.data(), t.size()) + "  " + base_of(path) + "\n", err);
}
static bool is_hex64(const std::string &s) {
  if (s.size() != 64) return false;
  for (char c : s) if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return false;
  return true;
}
SealStatus check_sealed(const std::string &path, bool needSidecar, std::string &msg, std::string *body) {
  /* streaming (constant memory): the last line is found from the file's tail, then one pass
     hashes the bytes before it (trailer digest) and the whole file (sidecar digest) */
  FILE *f = fopen(path.c_str(), "rb");
  if (!f) { msg = "cannot read " + path; return SEAL_MISSING; }
  if (fseeko(f, 0, SEEK_END) != 0) { fclose(f); msg = "cannot seek " + path; return SEAL_BAD; }
  off_t size = ftello(f);
  off_t t0 = size > 256 ? size - 256 : 0;
  std::string tail((size_t)(size - t0), '\0');
  fseeko(f, t0, SEEK_SET);
  if (fread(&tail[0], 1, tail.size(), f) != tail.size()) { fclose(f); msg = "read error " + path; return SEAL_BAD; }
  size_t e = tail.size();
  bool term = e && tail[e - 1] == '\n';
  if (term) e--;
  size_t k = e ? tail.rfind('\n', e - 1) : std::string::npos;
  off_t s = (k == std::string::npos) ? t0 : t0 + (off_t)k + 1;
  if (k == std::string::npos && t0 > 0) s = size;   /* no newline in the tail: not a trailer */
  std::string last = s < size ? tail.substr((size_t)(s - t0), e - (size_t)(s - t0)) : "";
  bool sealed = last.compare(0, 9, "# sha256 ") == 0;
  std::string side = path + ".sha256";
  bool hasSide = file_exists(side);
  Sha256 hb, hw;
  {
    fseeko(f, 0, SEEK_SET);
    std::vector<char> buf(1 << 16); off_t pos = 0;
    if (body) body->clear();
    for (;;) {
      size_t n = fread(buf.data(), 1, buf.size(), f);
      if (!n) break;
      hw.update(buf.data(), n);
      off_t upto = std::min<off_t>(pos + (off_t)n, sealed ? s : size);
      if (upto > pos) { hb.update(buf.data(), (size_t)(upto - pos)); if (body) body->append(buf.data(), (size_t)(upto - pos)); }
      pos += (off_t)n;
    }
  }
  fclose(f);
  if (!sealed) {
    if (needSidecar || hasSide) { msg = "no sha256 trailer (truncated or not sealed)"; return SEAL_BAD; }
    msg = "not sealed (an old certificate file: no sha256 trailer)"; return SEAL_LEGACY;
  }
  std::string want = last.substr(9);
  while (!want.empty() && (want.back() == ' ' || want.back() == '\r')) want.pop_back();
  if (!is_hex64(want)) { msg = "malformed sha256 trailer"; return SEAL_BAD; }
  if (!term) { msg = "trailer line not terminated (truncated)"; return SEAL_BAD; }
  std::string got = hb.hex();
  if (got != want) { msg = "sha256 trailer mismatch (file " + got + ", trailer " + want + ")"; return SEAL_BAD; }
  if (hasSide) {
    std::string sd;
    if (!read_file(side, sd)) { msg = "cannot read " + side; return SEAL_BAD; }
    std::string h = sd.substr(0, std::min<size_t>(64, sd.size()));
    std::string whole = hw.hex();
    if (h != whole) { msg = "sidecar " + side + " mismatch (file " + whole + ", sidecar " + h + ")"; return SEAL_BAD; }
  } else if (needSidecar) { msg = "missing sidecar " + side; return SEAL_BAD; }
  msg = "sealed, sha256 " + want + (hasSide ? ", sidecar ok" : ", no sidecar");
  return SEAL_OK;
}

int lock_dir(const std::string &dir, std::string &err) {
  std::string p = dir + "/LOCK";
  int fd = open(p.c_str(), O_RDWR | O_CREAT, 0644);
  if (fd < 0) { err = "cannot open " + p + ": " + strerror(errno); return -1; }
  if (flock(fd, LOCK_EX | LOCK_NB) != 0) {
    char buf[256] = {0}; ssize_t n = pread(fd, buf, sizeof buf - 1, 0); (void)n;
    err = "another process holds " + p + " (" + std::string(buf) + "); one writer per campaign";
    close(fd); return -1;
  }
  char host[128] = "?"; gethostname(host, sizeof host - 1);
  std::string who = "pid " + std::to_string((long)getpid()) + " on " + host + "\n";
  if (ftruncate(fd, 0) == 0) { ssize_t w = pwrite(fd, who.data(), who.size(), 0); (void)w; }
  return fd;
}

std::string journal_line(const std::string &b) {
  char c[16]; snprintf(c, sizeof c, "%08x", crc32_of(b.data(), b.size()));
  return b + ",\"crc\":\"" + c + "\"}";
}
bool journal_append(const std::string &path, const std::string &line, std::string &err) {
  int fd = open(path.c_str(), O_WRONLY | O_CREAT | O_APPEND, 0644);
  if (fd < 0) { err = "cannot open " + path + ": " + strerror(errno); return false; }
  std::string l = line + "\n";
  ssize_t w = write(fd, l.data(), l.size());
  bool ok = w == (ssize_t)l.size() && fsync(fd) == 0;
  if (!ok) err = "append " + path + ": " + strerror(errno);
  close(fd);
  return ok;
}
std::vector<std::string> journal_read(const std::string &path, int &nbad) {
  std::vector<std::string> out; nbad = 0;
  std::string t; if (!read_file(path, t)) return out;
  size_t s = 0;
  while (s < t.size()) {
    size_t e = t.find('\n', s);
    bool term = e != std::string::npos;
    if (!term) e = t.size();
    std::string l = t.substr(s, e - s); s = e + 1;
    if (l.empty()) continue;
    size_t k = l.rfind(",\"crc\":\"");
    bool ok = term && k != std::string::npos && l.size() == k + 8 + 8 + 2 && l.compare(l.size() - 2, 2, "\"}") == 0;
    if (ok) {
      char c[16]; snprintf(c, sizeof c, "%08x", crc32_of(l.data(), k));
      ok = l.compare(k + 8, 8, c) == 0;
    }
    if (ok) out.push_back(l); else nbad++;
  }
  return out;
}
bool json_str(const std::string &line, const std::string &key, std::string &v) {
  std::string k = "\"" + key + "\":\"";
  size_t p = line.find(k); if (p == std::string::npos) return false;
  p += k.size(); size_t q = line.find('"', p); if (q == std::string::npos) return false;
  v = line.substr(p, q - p); return true;
}
bool json_u64(const std::string &line, const std::string &key, uint64_t &v) {
  std::string k = "\"" + key + "\":";
  size_t p = line.find(k); if (p == std::string::npos) return false;
  p += k.size(); char *e = nullptr; v = strtoull(line.c_str() + p, &e, 10);
  return e != line.c_str() + p;
}
bool make_dirs(const std::string &dir) {
  std::string cur;
  for (size_t i = 0; i <= dir.size(); i++) {
    if (i == dir.size() || dir[i] == '/') {
      if (!cur.empty()) { if (mkdir(cur.c_str(), 0755) != 0 && errno != EEXIST) return false; }
    }
    if (i < dir.size()) cur.push_back(dir[i]);
  }
  return true;
}
