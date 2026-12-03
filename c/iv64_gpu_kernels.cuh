/* CUDA kernels for the interval matrix products of the verified linear solver and the
   eigenvalue check (c/iv64_gpu.c compiles this with NVRTC at first use).

   Bit-identical to the CPU kernels in iv64_matrix.h (iv64m_lin, iv64m_mul_xp,
   iv64m_lin128, iv64m_mul_xp128), and so to the Lean specifications: one thread per
   output entry, the same Interval64 / Interval128 operations from the same headers
   (interval128.h's CUDA backend is CUDA's IEEE directed rounding, __dadd_rd ...),
   the same left-to-right summation order over k. Only the loops over entries run
   in parallel; no reduction is reordered. Compiled without contraction (-fmad=false).
   (Shared-memory tiling was tried and gave no gain on the GB10: the kernels are bound by
   fp64 throughput, not memory.) */
#include "iv64_gpu_prelude.h"
#include "iv64_matrix.h"

typedef unsigned long long u64;

static inline u64 gtid(void) { return (u64)blockIdx.x * blockDim.x + threadIdx.x; }

/* ---------------- binary64 (Interval64.Lin.linSpec / mulXPSpec) ---------------- */

/* C i j = δ_ij - Σ_k R i k * A k j (n² threads) */
extern "C" __global__ void g64_cmat(u64 n, const double *r, const double *alo,
                                    const double *ahi, iv64m_t *C) {
  u64 p = gtid();
  if (p >= n * n) return;
  u64 i = p / n, j = p % n;
  iv64m_t acc = { 0.0, 0.0 };
  for (u64 k = 0; k < n; k++)
    acc = ivm_add(acc, ivm_pmul(r[i * n + k], (iv64m_t){ alo[k * n + j], ahi[k * n + j] }));
  iv64m_t e = (i == j) ? (iv64m_t){ 1.0, 1.0 } : (iv64m_t){ 0.0, 0.0 };
  C[p] = ivm_sub(e, acc);
}

/* ρ i = Σ_j |C i j| (n threads) */
extern "C" __global__ void g64_rho(u64 n, const iv64m_t *C, iv64m_t *RHO) {
  u64 i = gtid();
  if (i >= n) return;
  iv64m_t s = { 0.0, 0.0 };
  for (u64 j = 0; j < n; j++) s = ivm_add(s, ivm_abs(C[i * n + j]));
  RHO[i] = s;
}

/* res k l = B k l - Σ_j A k j * Xt j l (nm threads) */
extern "C" __global__ void g64_res(u64 n, u64 m, const double *alo, const double *ahi,
                                   const double *blo, const double *bhi, const double *xt,
                                   iv64m_t *RES) {
  u64 p = gtid();
  if (p >= n * m) return;
  u64 k = p / m, l = p % m;
  iv64m_t acc = { 0.0, 0.0 };
  for (u64 j = 0; j < n; j++)
    acc = ivm_add(acc, ivm_mulp((iv64m_t){ alo[k * n + j], ahi[k * n + j] }, xt[j * m + l]));
  RES[p] = ivm_sub((iv64m_t){ blo[p], bhi[p] }, acc);
}

/* Z, t, E (nm threads); out[3p..3p+2] = t.hi, E.lo, E.hi; out[3nm + i] = ρ i.hi */
extern "C" __global__ void g64_fin(u64 n, u64 m, const double *r, const iv64m_t *RES,
                                   const iv64m_t *C, const iv64m_t *RHO, const double *xt,
                                   const double *d, double *out) {
  u64 p = gtid();
  if (p < n) out[3 * n * m + p] = RHO[p].hi;
  if (p >= n * m) return;
  u64 i = p / m, l = p % m;
  iv64m_t z = { 0.0, 0.0 };
  for (u64 k = 0; k < n; k++) z = ivm_add(z, ivm_pmul(r[i * n + k], RES[k * m + l]));
  double dl = d[l];
  iv64m_t t = ivm_add(ivm_abs(z), ivm_mulp(RHO[i], dl));
  iv64m_t acc = { 0.0, 0.0 };
  iv64m_t di = { -dl, dl };
  for (u64 j = 0; j < n; j++) acc = ivm_add(acc, ivm_mul(C[i * n + j], di));
  iv64m_t xv = { xt[p], xt[p] };
  iv64m_t e = ivm_add(xv, ivm_add(z, acc));
  out[3 * p] = t.hi;
  out[3 * p + 1] = e.lo;
  out[3 * p + 2] = e.hi;
}

/* (A X) i l = Σ_k A i k * X k l (n² threads); out[2p], out[2p+1] = lo, hi */
extern "C" __global__ void g64_mulxp(u64 n, const double *alo, const double *ahi,
                                     const double *x, double *out) {
  u64 p = gtid();
  if (p >= n * n) return;
  u64 i = p / n, l = p % n;
  iv64m_t acc = { 0.0, 0.0 };
  for (u64 k = 0; k < n; k++)
    acc = ivm_add(acc, ivm_mulp((iv64m_t){ alo[i * n + k], ahi[i * n + k] }, x[k * n + l]));
  out[2 * p] = acc.lo;
  out[2 * p + 1] = acc.hi;
}

/* ---------------- double-double (Interval64.Lin.linSpec128 / mulXPSpec128) ---------------- */
/* Interval128 entries of A, B: four arrays lh, ll, uh, ul. R, Xt, X: hi, lo. */

extern "C" __global__ void g128_cmat(u64 n, const double *Rhi, const double *Rlo,
                                     const double *Alh, const double *All,
                                     const double *Auh, const double *Aul, i128_t *C) {
  u64 p = gtid();
  if (p >= n * n) return;
  u64 i = p / n, j = p % n;
  i128_t acc = i128z();
  for (u64 k = 0; k < n; k++)
    acc = i128k_add(acc, i128k_mul(i128dd(Rhi, Rlo, i * n + k), i128at4(Alh, All, Auh, Aul, k * n + j)));
  i128_t e = (i == j) ? i128pt(1.0) : i128z();
  C[p] = i128k_sub(e, acc);
}

extern "C" __global__ void g128_rho(u64 n, const i128_t *C, i128_t *RHO) {
  u64 i = gtid();
  if (i >= n) return;
  i128_t s = i128z();
  for (u64 j = 0; j < n; j++) s = i128k_add(s, i128k_abs(C[i * n + j]));
  RHO[i] = s;
}

extern "C" __global__ void g128_res(u64 n, u64 m,
                                    const double *Alh, const double *All,
                                    const double *Auh, const double *Aul,
                                    const double *Blh, const double *Bll,
                                    const double *Buh, const double *Bul,
                                    const double *Xthi, const double *Xtlo, i128_t *RES) {
  u64 p = gtid();
  if (p >= n * m) return;
  u64 k = p / m, l = p % m;
  i128_t acc = i128z();
  for (u64 j = 0; j < n; j++)
    acc = i128k_add(acc, i128k_mul(i128at4(Alh, All, Auh, Aul, k * n + j), i128dd(Xthi, Xtlo, j * m + l)));
  RES[p] = i128k_sub(i128at4(Blh, Bll, Buh, Bul, p), acc);
}

extern "C" __global__ void g128_fin(u64 n, u64 m, const double *Rhi, const double *Rlo,
                                    const i128_t *RES, const i128_t *C, const i128_t *RHO,
                                    const double *Xthi, const double *Xtlo,
                                    const double *d, double *out) {
  u64 p = gtid();
  if (p < n) out[3 * n * m + p] = iv_hull(RHO[p]).hi;
  if (p >= n * m) return;
  u64 i = p / m, l = p % m;
  i128_t z = i128z();
  for (u64 k = 0; k < n; k++) z = i128k_add(z, i128k_mul(i128dd(Rhi, Rlo, i * n + k), RES[k * m + l]));
  double dl = d[l];
  i128_t t = i128k_add(i128k_abs(z), i128k_mul(RHO[i], i128pt(dl)));
  i128_t acc = i128z();
  i128_t di = (i128_t){ -dl, 0.0, dl, 0.0 };
  for (u64 j = 0; j < n; j++) acc = i128k_add(acc, i128k_mul(C[i * n + j], di));
  i128_t e = i128k_add(i128dd(Xthi, Xtlo, p), i128k_add(z, acc));
  i128_iv64 th = iv_hull(t), eh = iv_hull(e);
  out[3 * p] = th.hi;
  out[3 * p + 1] = eh.lo;
  out[3 * p + 2] = eh.hi;
}

extern "C" __global__ void g128_mulxp(u64 n, const double *Alh, const double *All,
                                      const double *Auh, const double *Aul,
                                      const double *Xhi, const double *Xlo, double *out) {
  u64 p = gtid();
  if (p >= n * n) return;
  u64 i = p / n, l = p % n;
  i128_t acc = i128z();
  for (u64 k = 0; k < n; k++)
    acc = i128k_add(acc, i128k_mul(i128at4(Alh, All, Auh, Aul, i * n + k), i128dd(Xhi, Xlo, k * n + l)));
  out[4 * p] = acc.lh;
  out[4 * p + 1] = acc.ll;
  out[4 * p + 2] = acc.uh;
  out[4 * p + 3] = acc.ul;
}

/* ---------------- untrusted round-to-nearest helpers (certificate search) ---------------- */
/* out = R b (n×n times n×m), left-to-right sums from 0 (Interval64.Lin.mulF). */
extern "C" __global__ void grn_mul(u64 n, u64 m, const double *R, const double *b, double *out) {
  u64 p = gtid();
  if (p >= n * m) return;
  u64 i = p / m, l = p % m;
  double s = 0.0;
  for (u64 k = 0; k < n; k++) s = s + R[i * n + k] * b[k * m + l];
  out[p] = s;
}
/* r = b - a Xt (Interval64.Lin.refineF's residual). */
extern "C" __global__ void grn_resid(u64 n, u64 m, const double *a, const double *b,
                                     const double *xt, double *r) {
  u64 p = gtid();
  if (p >= n * m) return;
  u64 k = p / m, l = p % m;
  double s = b[p];
  for (u64 j = 0; j < n; j++) s = s - a[k * n + j] * xt[j * m + l];
  r[p] = s;
}
/* out = xt + R r */
extern "C" __global__ void grn_upd(u64 n, u64 m, const double *R, const double *r,
                                   const double *xt, double *out) {
  u64 p = gtid();
  if (p >= n * m) return;
  u64 i = p / m, l = p % m;
  double s = 0.0;
  for (u64 k = 0; k < n; k++) s = s + R[i * n + k] * r[k * m + l];
  out[p] = xt[p] + s;
}

/* ---------------- eigenvalue counting rows (Interval64.Lin.countRowsSpec) ----------------
   One thread per (row i, query t), t fastest (threads of a warp share row i of M and G).
   Dt is D transposed (Dt[j * Q + t] = D[t * n + j]); the same iv64m_count_row as the CPU. */
extern "C" __global__ void g64_count(u64 n, u64 Q, const double *mlo, const double *mhi,
                                     const double *glo, const double *ghi, const double *qlo,
                                     const double *qhi, const double *Dt, double *out) {
  u64 g = gtid();
  if (g >= n * Q) return;
  u64 i = g / Q, t = g % Q;
  iv64m_t q = { qlo[t], qhi[t] };
  iv64m_count_row(n, i, mlo, mhi, glo, ghi, q, Dt + t, Q, out + 3 * (t * n + i));
}

/* ---------------- Gram matrix (Interval64.Lin.gramSpec) ----------------
   A m × n row-major (not transposed); (Aᵀ A) i j = Σ_k A k i * A k j, k left to right,
   the same ivm_mul(a, b) / ivm_add as iv64m_gram_rows. n² threads. */
extern "C" __global__ void g64_gram(u64 m, u64 n, const double *alo, const double *ahi,
                                    double *out) {
  u64 p = gtid();
  if (p >= n * n) return;
  u64 i = p / n, j = p % n;
  iv64m_t acc = { 0.0, 0.0 };
  for (u64 k = 0; k < m; k++) {
    iv64m_t a = { alo[k * n + i], ahi[k * n + i] };
    iv64m_t b = { alo[k * n + j], ahi[k * n + j] };
    acc = ivm_add(acc, ivm_mul(a, b));
  }
  out[2 * p] = acc.lo;
  out[2 * p + 1] = acc.hi;
}

/* ---------------- untrusted tightScale data (Interval64.Lin.tightDataSpec) ----------------
   One thread per (target k, row j), the same iv64m_tight_one as the CPU. */
extern "C" __global__ void g64_tight(u64 n, const double *mlo, const double *mhi,
                                     const double *glo, const double *ghi, const double *qlo,
                                     const double *qhi, double *out) {
  u64 p = gtid();
  if (p >= n * n) return;
  u64 k = p / n, j = p % n;
  iv64m_t q = { qlo[k], qhi[k] };
  iv64m_tight_one(n, k, j, mlo, mhi, glo, ghi, q, out + 2 * p);
}
