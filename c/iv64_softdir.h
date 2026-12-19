/* iv64_softdir.h: software directed rounding for binary64 multiplication and
   division, by exact integer arithmetic.  Used for the tiny mul/div slow path of
   the RN + exact-error kernels (c/iv64_rnerr.h) on targets without directed
   rounding modes, i.e. WebAssembly (__wasm__), where fesetround cannot change
   the rounding mode.  Not used by native builds.

   Representation: a finite nonzero binary64 is +-(m * 2^e) with an integer
   significand m < 2^53.  Products are exact in 128 bits (m1 * m2 < 2^106).
   Quotients are computed as q = floor((m1 << 64) / m2) with a sticky remainder.
   The exact value +-(sig * 2^e2 + sticky remainder) is then rounded to binary64
   in the requested direction, including subnormals, underflow to zero and
   overflow (to +-inf or +-DBL_MAX as IEEE 754 directed rounding does).

   Uses unsigned __int128 and __builtin_clzll (GCC / Clang).
   Copyright Roger Schlafly.  Apache-2.0. */
#ifndef IV64_SOFTDIR_H
#define IV64_SOFTDIR_H

#include <stdint.h>
#include <string.h>
#include <math.h>

typedef unsigned __int128 iv64s_u128;

static inline uint64_t iv64s_bits(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline double iv64s_from(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }

/* Decompose a finite nonzero x: |x| = m * 2^e, 0 < m < 2^53. */
static inline void iv64s_unpack(double x, uint64_t *m, int *e) {
  uint64_t u = iv64s_bits(x);
  uint64_t ex = (u >> 52) & 0x7ffu, f = u & 0xfffffffffffffull;
  if (ex == 0) {                       /* subnormal */
    int s = __builtin_clzll(f) - 11;   /* shift so the top bit reaches bit 52 */
    *m = f << s;
    *e = -1074 - s;
  } else {
    *m = f | (1ull << 52);
    *e = (int)ex - 1075;
  }
}

static inline int iv64s_width(iv64s_u128 x) {
  if (x >> 64) return 128 - __builtin_clzll((uint64_t)(x >> 64));
  return 64 - __builtin_clzll((uint64_t)x);
}

/* Round +-(sig * 2^e2) [+ a positive remainder < 2^e2 if sticky] to binary64.
   sig > 0. */
static inline double iv64s_round(int sign, int e2, iv64s_u128 sig, int sticky, int up) {
  int w = iv64s_width(sig);
  int k = e2 + w - 1;                  /* floor(log2(|x|)) = k */
  uint64_t mant;                       /* significand on the target grid */
  int inexact = sticky;
  int sub = (k < -1022);
  if (!sub) {
    /* normal: 53-bit significand, unit 2^(k-52) */
    int sh = w - 53;                   /* > 0: drop bits; < 0: extend */
    if (sh > 0) {
      iv64s_u128 mask = ((iv64s_u128)1 << sh) - 1;
      if (sig & mask) inexact = 1;
      mant = (uint64_t)(sig >> sh);
    } else {
      mant = (uint64_t)(sig << (-sh));
    }
  } else {
    /* subnormal: unit 2^-1074, mant = floor(|x| / 2^-1074) */
    int sh = e2 + 1074;
    if (sh >= 0) {
      mant = (uint64_t)(sig << sh);                    /* sh <= 51 here */
    } else if (-sh >= 128) {
      mant = 0;
      inexact = 1;
    } else {
      iv64s_u128 mask = ((iv64s_u128)1 << (-sh)) - 1;
      if (sig & mask) inexact = 1;
      mant = (uint64_t)(sig >> (-sh));
    }
  }
  int away = inexact && (up ? !sign : sign);
  if (away) mant++;
  uint64_t sb = (uint64_t)sign << 63;
  if (sub) {
    if (mant >= (1ull << 52))          /* rounded up to the smallest normal */
      return iv64s_from(sb | (1ull << 52));
    return iv64s_from(sb | mant);      /* subnormal, or signed zero */
  }
  int ex = k;
  if (mant == (1ull << 53)) { mant >>= 1; ex++; }
  if (ex > 1023) {                     /* overflow */
    int to_inf = up ? !sign : sign;
    return iv64s_from(sb | (to_inf ? 0x7ff0000000000000ull : 0x7fefffffffffffffull));
  }
  return iv64s_from(sb | ((uint64_t)(ex + 1023) << 52) | (mant & 0xfffffffffffffull));
}

/* Directed a * b for finite a, b (the slow-path inputs). */
static inline double iv64s_mul(double a, double b, int up) {
  int sign = (int)((iv64s_bits(a) ^ iv64s_bits(b)) >> 63);
  if (a == 0.0 || b == 0.0) return iv64s_from((uint64_t)sign << 63);
  uint64_t ma, mb; int ea, eb;
  iv64s_unpack(a, &ma, &ea);
  iv64s_unpack(b, &mb, &eb);
  return iv64s_round(sign, ea + eb, (iv64s_u128)ma * mb, 0, up);
}

/* Directed a / b for finite a and finite nonzero b (the slow-path inputs). */
static inline double iv64s_div(double a, double b, int up) {
  int sign = (int)((iv64s_bits(a) ^ iv64s_bits(b)) >> 63);
  if (a == 0.0) return iv64s_from((uint64_t)sign << 63);
  uint64_t ma, mb; int ea, eb;
  iv64s_unpack(a, &ma, &ea);
  iv64s_unpack(b, &mb, &eb);
  iv64s_u128 num = (iv64s_u128)ma << 64;
  iv64s_u128 q = num / mb;
  int sticky = (num % mb) != 0;
  return iv64s_round(sign, ea - eb - 64, q, sticky, up);
}

#endif
