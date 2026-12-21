/* realfp grid: GPU leaf kernel for the format-4 GPU check (`rfg_gpu_check_v`, grid_gpu.c) and the
   `iv-gpu` flat-tape leaf batches (`rfg_iv_tape_batch_gpu`, iv_tape_batch.c).
   Compiled at run time by NVRTC (no fast math, -fmad=false, no FTZ). It is a port of the C
   checker's leaf code (grid_tape.c: iv_* , eval_tape, leaf_nat_ok, leaf_cen_ok, goal_ok) with
   every directed operation written as the CUDA intrinsic with the same IEEE rounding
   (__dadd_rd = iv64_dir_add_down, ...), and atan as an operation-by-operation port of
   CORE-MATH's cr_atan / cr_acos (coremath/atan.c, acos.c) with every floating-point operation in
   the directed mode, i.e. exactly what the CPU computes when iv64_dir_atan_down / _up run cr_atan under
   that rounding mode (likewise acos: Interval64.acos with iv64_dir_acos_down / _up). TRUSTED (under RealFP.Grid.gpu_check_trusted), together with the GPU.
   The atan tables (placeholder line below) are pasted from coremath/atan.c by gen_gpu_kernel.py. */
typedef unsigned long long u64;
typedef long long i64;
typedef unsigned int u32;
#ifndef RFG_MAXN
#define RFG_MAXN 4096
#endif
/* variables of a box: the checker's limit `RFG_MAXD` = 32 (`gridMaxD`). Sizes the per-atom
   centred-form lists (`lstOff` / `lstN`) and the per-thread arrays `E`, `save`, `Ds`, `Xs`, `Ms`
   (5 arrays of `iv` = 5 * 16 * RFG_MAXD bytes of local memory per thread). Must equal
   `RFG_GPU_ATOMD` in grid_gpu.h (the host struct `rfg_atom_g` has the same layout as `AtomG`). */
#ifndef RFG_MAXD
#define RFG_MAXD 32
#endif
struct iv { double lo, hi; };
struct AtomG {
  u32 codeOff, n, kOff, outsOff, condsOff, ncond, upper, ord;
  u64 c;
  u32 lstOff[RFG_MAXD], lstN[RFG_MAXD];
};

__device__ __forceinline__ u64 B(double x) { return (u64)__double_as_longlong(x); }
__device__ __forceinline__ double D(u64 u) { return __longlong_as_double((long long)u); }
__device__ __forceinline__ int isn(double x) { return (B(x) & 0x7FFFFFFFFFFFFFFFull) > 0x7FF0000000000000ull; }
__device__ __forceinline__ int isi(double x) { return (B(x) & 0x7FFFFFFFFFFFFFFFull) == 0x7FF0000000000000ull; }
#define PINF D(0x7FF0000000000000ull)
#define NINF D(0xFFF0000000000000ull)
#define QNAN D(0x7FF8000000000000ull)

__device__ __forceinline__ iv mk(double a, double b) { iv r; r.lo = a; r.hi = b; return r; }
__device__ __forceinline__ int anynan(iv a, iv b) { return isn(a.lo) || isn(a.hi) || isn(b.lo) || isn(b.hi); }
__device__ __forceinline__ iv iv_add(iv a, iv b) {
  if (anynan(a, b)) return mk(QNAN, QNAN);
  return mk(__dadd_rd(a.lo, b.lo), __dadd_ru(a.hi, b.hi));
}
__device__ __forceinline__ iv iv_sub(iv a, iv b) {
  if (anynan(a, b)) return mk(QNAN, QNAN);
  return mk(__dsub_rd(a.lo, b.hi), __dsub_ru(a.hi, b.lo));
}
__device__ __forceinline__ void acc_corner(double x, double y, double *lo, double *hi, int *got) {
  if ((x == 0 && isi(y)) || (y == 0 && isi(x))) return;
  double d = __dmul_rd(x, y), u = __dmul_ru(x, y);
  if (isn(d) || isn(u)) return;
  if (!*got) { *lo = d; *hi = u; *got = 1; return; }
  *lo = (d < *lo) ? d : *lo;
  *hi = (u > *hi) ? u : *hi;
}
__device__ __forceinline__ iv iv_mul(iv a, iv b) {
  if (anynan(a, b)) return mk(QNAN, QNAN);
  double lo = 0, hi = 0; int got = 0;
  acc_corner(a.lo, b.lo, &lo, &hi, &got);
  acc_corner(a.lo, b.hi, &lo, &hi, &got);
  acc_corner(a.hi, b.lo, &lo, &hi, &got);
  acc_corner(a.hi, b.hi, &lo, &hi, &got);
  if (!got) return mk(NINF, PINF);
  return mk(lo, hi);
}
__device__ __forceinline__ iv iv_neg(iv a) { return mk(-a.hi, -a.lo); }
__device__ __forceinline__ double fmax_l(double x, double y) { return (x > y) ? x : y; }
__device__ __forceinline__ double fmin_l(double x, double y) { return (x < y) ? x : y; }
__device__ __forceinline__ iv iv_abs(iv a) {
  if (isn(a.lo) || isn(a.hi)) return mk(QNAN, QNAN);
  if (0 <= a.lo) return a;
  if (a.hi <= 0) return mk(-a.hi, -a.lo);
  return mk(0.0, fmax_l(-a.lo, a.hi));
}
__device__ __forceinline__ iv iv_square(iv a) {
  if (isn(a.lo) || isn(a.hi)) return mk(QNAN, QNAN);
  if (0 <= a.lo) return mk(__dmul_rd(a.lo, a.lo), __dmul_ru(a.hi, a.hi));
  if (a.hi <= 0) return mk(__dmul_rd(a.hi, a.hi), __dmul_ru(a.lo, a.lo));
  return mk(0.0, fmax_l(__dmul_ru(a.lo, a.lo), __dmul_ru(a.hi, a.hi)));
}
__device__ iv iv_ipow(iv b, u32 e) {
  iv acc = mk(1.0, 1.0);
  for (int fuel = 64; fuel > 0; fuel--) {
    if (e == 0) return acc;
    iv nb = iv_square(b);
    if (e % 2 == 1) acc = iv_mul(acc, b);
    b = nb; e /= 2;
  }
  if (e == 0) return acc;
  return mk(NINF, PINF);
}
__device__ __forceinline__ double pow_lo(double f, u32 n) { if (isi(f)) return f; return iv_ipow(mk(f, f), n).lo; }
__device__ __forceinline__ double pow_hi(double f, u32 n) { if (isi(f)) return f; return iv_ipow(mk(f, f), n).hi; }
__device__ __forceinline__ iv iv_pown(iv a, u32 n) {
  if (isn(a.lo) || isn(a.hi)) return mk(QNAN, QNAN);
  if (n == 0) return mk(1.0, 1.0);
  if (n % 2 == 1) return mk(pow_lo(a.lo, n), pow_hi(a.hi, n));
  iv b = iv_abs(a);
  return mk(pow_lo(b.lo, n), pow_hi(b.hi, n));
}
__device__ __forceinline__ int contains_zero(iv a) { return !(isn(a.lo) || isn(a.hi)) && a.lo <= 0 && 0 <= a.hi; }
__device__ __forceinline__ iv iv_inv(iv a) {
  if (isn(a.lo) || isn(a.hi)) return mk(QNAN, QNAN);
  if (contains_zero(a)) return mk(NINF, PINF);
  return mk(__ddiv_rd(1.0, a.hi), __ddiv_ru(1.0, a.lo));
}
__device__ __forceinline__ iv iv_sqrt(iv a) {
  if (isn(a.lo) || isn(a.hi)) return mk(QNAN, QNAN);
  if (a.hi < 0) return mk(QNAN, QNAN);
  double l = (a.lo < 0) ? 0.0 : a.lo;
  return mk(__dsqrt_rd(l), __dsqrt_ru(a.hi));
}
__device__ __forceinline__ iv iv_hull(iv a, iv b) {
  if (isn(a.lo) || isn(a.hi)) return b;
  if (isn(b.lo) || isn(b.hi)) return a;
  return mk(fmin_l(a.lo, b.lo), fmax_l(a.hi, b.hi));
}
__device__ __forceinline__ iv iv_sqrtI(iv a) {
  if (a.lo < 0) return iv_hull(mk(0.0, 0.0), iv_sqrt(a));
  return iv_sqrt(a);
}

/* ---- cr_atan (CORE-MATH, coremath/atan.c) in a fixed directed mode U (1 up, 0 down) ---- */
@ATAN_TABLES@
template <int U> struct M {
  static __device__ __forceinline__ double add(double a, double b) { return U ? __dadd_ru(a, b) : __dadd_rd(a, b); }
  static __device__ __forceinline__ double sub(double a, double b) { return U ? __dsub_ru(a, b) : __dsub_rd(a, b); }
  static __device__ __forceinline__ double mul(double a, double b) { return U ? __dmul_ru(a, b) : __dmul_rd(a, b); }
  static __device__ __forceinline__ double div(double a, double b) { return U ? __ddiv_ru(a, b) : __ddiv_rd(a, b); }
  static __device__ __forceinline__ double fma(double a, double b, double c) { return U ? __fma_ru(a, b, c) : __fma_rd(a, b, c); }
  /* fasttwosum: s = x + y, z = s - x, e = y - z */
  static __device__ __forceinline__ double fasttwosum(double x, double y, double *e) {
    double s = add(x, y), z = sub(s, x);
    *e = sub(y, z);
    return s;
  }
  /* adddd: s = xh + ch, d = s - xh, l = ((ch - d) + (xh + (d - s))) + (xl + cl) */
  static __device__ __forceinline__ double adddd(double xh, double xl, double ch, double cl, double *l) {
    double s = add(xh, ch), d = sub(s, xh);
    *l = add(add(sub(ch, d), add(xh, sub(d, s))), add(xl, cl));
    return s;
  }
  /* muldd_acc */
  static __device__ __forceinline__ double muldd_acc(double xh, double xl, double ch, double cl, double *l) {
    double ahlh = mul(ch, xl), alhh = mul(cl, xh), ahhh = mul(ch, xh), ahhl = fma(ch, xh, -ahhh);
    ahhl = add(ahhl, add(alhh, ahlh));
    return fasttwosum(ahhh, ahhl, l);
  }
  /* polydd (n = 3, c = ref_ch) */
  static __device__ double polydd(double xh, double xl, int n, const double c[][2], double *l) {
    int i = n - 1;
    double ch = add(c[i][0], *l), cl = add(add(sub(c[i][0], ch), *l), c[i][1]);
    while (--i >= 0) {
      ch = muldd_acc(xh, xl, ch, cl, &cl);
      double th = add(ch, c[i][0]), tl = add(sub(c[i][0], th), ch);
      ch = th;
      cl = add(cl, add(tl, c[i][1]));
    }
    *l = cl;
    return ch;
  }
  static __device__ __noinline__ double refine2(double x, double a) {
    double phif = add(mul(fabs(a), 0x1.45f306dc9c883p6), 256.5);
    u64 phiu = B(phif);
    i64 i = (phiu >> (52 - 8)) & 0xff;
    double h, hl;
    if (i == 128) {
      h = div(-1.0, x);
      hl = mul(fma(h, x, 1), h);
    } else {
      double ta = copysign(atan_A[i][0], x);
      double zta = mul(x, ta), ztal = fma(x, ta, -zta), zmta = sub(x, ta);
      double v = add(1, zta), d = sub(1, v), ev = add(sub(add(d, zta), sub(add(d, v), 1)), ztal);
      double r = div(1.0, v), rl = mul(sub(fma(r, -v, 1.0), mul(ev, r)), r);
      h = mul(r, zmta);
      hl = add(fma(r, zmta, -h), mul(rl, zmta));
    }
    double h2l, h2 = muldd_acc(h, hl, h, hl, &h2l), h4 = mul(h2, h2);
    double h3l, h3 = muldd_acc(h, hl, h2, h2l, &h3l);
    double fl = mul(h2, add(add(atan_rcl[0], mul(h2, atan_rcl[1])), mul(h4, add(atan_rcl[2], mul(h2, atan_rcl[3])))));
    double f = polydd(h2, h2l, 3, atan_rch, &fl);
    f = muldd_acc(h3, h3l, f, fl, &fl);
    double ah, al, at;
    if (i == 0) {
      ah = h; al = f; at = fl;
    } else {
      double df = 0;
      if (i < 128) df = mul(copysign(1.0, x), atan_A[i][1]);
      double id = copysign((double)i, x);
      ah = mul(0x1.921fb54442dp-7, id); al = mul(0x1.8469898cc518p-55, id); at = mul(-0x1.fc8f8cbb5bf8p-104, id);
      al = adddd(al, at, df, 0, &at);
      al = adddd(al, at, h, hl, &at);
      al = adddd(al, at, f, fl, &at);
    }
    double v2, v0 = fasttwosum(ah, al, &v2), v1 = fasttwosum(v2, at, &v2);
    double ax = fabs(x);
    u64 t0 = B(v0), t1 = B(v1);
    if (((t1 + 1) & (~(u64)0 >> 12)) <= 2 || ((t0 >> 52) & 0x7ff) - ((t1 >> 52) & 0x7ff) > 103) {
      for (unsigned j = 0; j < 12; j++)
        if (ax == atan_db[j][0]) return add(copysign(atan_db[j][1], x), mul(copysign(1.0, x), atan_db[j][2]));
      if (!(t1 & (~(u64)0 >> 12))) {
        u64 w = B(v2);
        if ((w ^ t1) >> 63) t1--; else t1++;
        v1 = D(t1);
      }
    }
    return add(v1, v0);
  }
  static __device__ double atan(double x) {
    u64 tu = B(x);
    u64 at = tu & (~(u64)0 >> 1);
    i64 i = (i64)(at >> 51) - 2030l;
    if (at < 0x3f7b21c475e6362aull) {
      if (at == 0) return x;
      if (at < (u64)0x3e40000000000000ull) return fma(-0x1p-54, x, x);
      double x2 = mul(x, x), x3 = mul(x, x2), x4 = mul(x2, x2);
      double f = mul(x3, add(add(atan_ch2[0], mul(x2, atan_ch2[1])), mul(x4, add(atan_ch2[2], mul(x2, atan_ch2[3])))));
      double epsp = mul(f, 0x1.6p-50), epsm = mul(f, 0x1.6p-51);
      double ub = add(add(f, epsp), x), lb = add(sub(f, epsm), x);
      if (ub == lb) return ub;
      return refine2(x, ub);
    }
    double h, ah, al;
    if (at > 0x4062ded8e34a9035ull) {
      ah = copysign(0x1.921fb54442d18p+0, x);
      al = copysign(0x1.1a62633145c07p-54, x);
      if (at >= 0x434d02967c31cdb5ull) {
        if (at > ((u64)0x7ff << 52)) return add(x, x);
        return add(ah, al);
      }
      h = div(-1.0, x);
    } else {
      u64 u = tu & (~(u64)0 >> 13);
      u64 ut = u >> (51 - 16), ut2 = ut * ut >> 16;
      i = ((((u64)atan_c[i][0] << 16) + ut * atan_c[i][1] - ut2 * atan_c[i][2]) >> (16 + 9));
      double ta = mul(copysign(1.0, x), atan_A[i][0]), id = mul(copysign(1.0, x), (double)i);
      al = add(mul(copysign(1.0, x), atan_A[i][1]), mul(0x1.8469898cc517p-55, id));
      h = div(sub(x, ta), add(1, mul(x, ta)));
      ah = mul(0x1.921fb54442dp-7, id);
    }
    double h2 = mul(h, h), h4 = mul(h2, h2);
    double f = add(add(atan_ch[0], mul(h2, atan_ch[1])), mul(h4, add(atan_ch[2], mul(h2, atan_ch[3]))));
    al = fma(h, f, al);
    double e = mul(h, 0x3.fp-52);
    double ub = add(add(al, e), ah), lb = add(sub(al, e), ah);
    if (ub == lb) return ub;
    return refine2(x, ub);
  }
};
/* ---- cr_acos (CORE-MATH, coremath/acos.c) in a fixed directed mode U ---- */
template <int U> struct MA {
  typedef M<U> m;
  static __device__ __forceinline__ double sqrt_(double a) { return U ? __dsqrt_ru(a) : __dsqrt_rd(a); }
  static __device__ __forceinline__ double roundeven_finite(double x) { return rint(x); }  /* ties to even, mode-free */
  static __device__ __forceinline__ double twosum(double a, double b, double *t) {
    double s = m::add(a, b), a_prime = m::sub(s, b), b_prime = m::sub(s, a_prime);
    double delta_a = m::sub(a, a_prime), delta_b = m::sub(b, b_prime);
    *t = m::add(delta_a, delta_b);
    return s;
  }
  static __device__ __forceinline__ double fastsum(double xh, double xl, double yh, double yl, double *e) {
    double sl, sh = m::fasttwosum(xh, yh, &sl);
    *e = m::add(m::add(xl, yl), sl);
    return sh;
  }
  static __device__ __forceinline__ double sum(double xh, double xl, double ch, double cl, double *l) {
    double sl, sh = twosum(xh, ch, &sl);
    *l = m::add(m::add(xl, cl), sl);
    return sh;
  }
  static __device__ __forceinline__ double muldd(double xh, double xl, double ch, double cl, double *l) {
    double ahhh = m::mul(xh, ch);
    *l = m::add(m::add(m::mul(xh, cl), m::mul(xl, ch)), m::fma(xh, ch, -ahhh));
    return ahhh;
  }
  static __device__ double polydd(double xh, double xl, int n, const double c[][2], double *l) {
    int i = n - 1;
    double ch = m::fasttwosum(c[i][0], *l, l), cl = m::add(c[i][1], *l);
    while (--i >= 0) {
      ch = muldd(xh, xl, ch, cl, &cl);
      ch = fastsum(c[i][0], c[i][1], ch, cl, &cl);
    }
    *l = cl;
    return ch;
  }
  static __device__ __noinline__ double refine(double x, double phi) {
    double s2 = m::mul(x, x), dx2 = m::fma(x, x, -s2);
    double c2l, c2h = m::fasttwosum(1.0, -s2, &c2l);
    c2l = m::sub(c2l, dx2);
    c2h = m::fasttwosum(c2h, c2l, &c2l);
    double ch = sqrt_(c2h);
    double cl = m::mul(m::sub(c2l, m::fma(ch, ch, -c2h)), m::div(0.5, ch));
    int jf = (int)roundeven_finite(m::mul(fabs(m::sub(phi, 0x1.921fb54442d18p+0)), 0x1.45f306dc9c883p+4));
    double Ch = acos_s[32 - jf][1], Cl = acos_s[32 - jf][0], Sh = acos_s[jf][1], Sl = acos_s[jf][0];
    double ax = fabs(x);
    double dsh = m::sub(ax, Sh), dsl = -Sl;
    double dch = m::sub(ch, Ch), dcl = m::sub(cl, Cl);
    double Sc = m::sub(m::fma(Sh, dch, 0x1.8p-4), 0x1.8p-4);
    double dSc = m::fma(Sh, dch, -Sc);
    double Cs = m::sub(m::fma(Ch, dsh, 0x1.8p-4), 0x1.8p-4);
    double dCs = m::fma(Ch, dsh, -Cs);
    double v = m::sub(Cs, Sc);
    double dv = m::sub(m::sub(m::add(m::mul(Ch, dsl), m::mul(Cl, dsh)), m::add(m::mul(Sh, dcl), m::mul(Sl, dch))), m::sub(dSc, dCs));
    v = m::fasttwosum(v, dv, &dv);
    double sgn = copysign(1.0, x), jt = m::sub(32, m::mul((double)jf, sgn));
    double dv2, v2 = muldd(v, dv, v, dv, &dv2);
    v = m::mul(v, -sgn);
    dv = m::mul(dv, -sgn);
    double fl = m::mul(v2, m::add(acos_ct[0], m::mul(v2, m::add(acos_ct[1], m::mul(v2, acos_ct[2])))));
    double fh = polydd(v2, dv2, 5, acos_c, &fl);
    fh = muldd(v, dv, fh, fl, &fl);
    double ph = m::mul(jt, 0x1.921fb54442dp-5), pl = m::mul(0x1.8469898cc518p-53, jt), ps = m::mul(-0x1.fc8f8cbb5bf6cp-102, jt);
    pl = sum(fh, fl, pl, ps, &ps);
    ph = m::fasttwosum(ph, pl, &pl);
    pl = m::fasttwosum(pl, ps, &ps);
    ph = m::fasttwosum(ph, pl, &pl);
    pl = m::fasttwosum(pl, ps, &ps);
    u64 tu = B(pl);
    i64 e = (i64)((tu >> 52) & 0x7ff) - 1023;
    e = 52 - (107 + e);
    e = e < 0 ? 0 : e;
    e = e > 52 ? 52 : e;
    u64 mm = ((u64)1 << 52) - ((u64)1 << e);
    e = (e == 0) ? 64 : e;
    if (!((tu + ((u64)1 << (e - 1))) & mm)) {
      if (x == 0x1.ffffffffffdc0p-1) return m::add(0x1.8000000000024p-22, 0x1p-76);
      if (x == 0x1.53ea6c7255e88p-4) return m::add(0x1.7cdacb6bbe707p+0, 0x1p-54);
      if (x == 0x1.fd737be914578p-11) return m::add(0x1.91e006d41d8d8p+0, 0x1.8p-53);
      if (x == 0x1.fffffffffff70p-1) return m::add(0x1.8000000000009p-23, 0x1p-77);
      if (x == 0x1.390e6939cd1a6p-5) return m::sub(0x1.8856a5d3296a4p+0, 0x1p-109);
      u64 w = B(ps);
      if ((w ^ tu) >> 63) tu--; else tu++;
      pl = D(tu);
    }
    return m::add(ph, pl);
  }
  static __device__ double acos(double x) {
    u64 ixu = B(x);
    u64 ax = ixu << 1;
    double t, z, zl, jd, f0h, f0l, eps;
    if (ax > 0x7fc0000000000000ull) {
      i64 k = (i64)(ixu >> 63);
      f0h = k ? 0x1.921fb54442d18p+1 : 0.0;
      f0l = k ? 0x1.1a62633145c07p-53 : 0.0;
      if (ax >= 0x7fe0000000000000ull) {
        if (ax == 0x7fe0000000000000ull) return m::add(f0h, f0l);
        if (ax > 0xffe0000000000000ull) return m::add(x, x);
        return QNAN;
      }
      t = m::sub(2, m::mul(2, fabs(x)));
      jd = roundeven_finite(m::mul(t, 0x1p5));
      z = copysign(sqrt_(t), x);
      zl = m::mul(m::fma(z, z, -t), m::mul(m::div(-0.5, t), z));
      t = m::sub(m::mul(0.25, t), m::mul(jd, 0x1p-7));
      eps = m::add(m::mul(fabs(m::mul(z, t)), 0x1.8cp-52), 0x1p-105);
    } else {
      f0h = 0x1.921fb54442d18p+0;
      f0l = 0x1.1a62633145c07p-54;
      if (ax <= 0x7e00000000000000ull) {
        double v = (ax <= 0x791967670d2e8fe8ull) ? 0 : m::mul(m::mul(x, x), m::mul(-0x1.5555555555555p-3, x));
        double h, w;
        h = m::fasttwosum(f0h, -x, &w);
        double l = m::add(v, m::add(w, f0l));
        double lb = m::add(h, m::sub(l, 0x1.34p-79)), ub = m::add(h, m::add(l, 0x1.34p-79));
        if (lb != ub) return refine(x, lb);
        return lb;
      }
      t = m::mul(x, x);
      jd = roundeven_finite(m::mul(t, 0x1p7));
      t = m::fma(x, x, m::mul(-0x1p-7, jd));
      z = -x;
      zl = 0;
      eps = m::mul(m::mul(z, t), 0x1.81p-52);
    }
    i64 j = (i64)jd;
    const double *c = acos_cc[j];
    double t2 = m::mul(t, t);
    double d = m::mul(t, m::add(m::add(c[2], m::mul(t, c[3])), m::mul(t2, m::add(m::add(c[4], m::mul(t, c[5])), m::mul(t2, m::add(c[6], m::mul(t, c[7])))))));
    double fh = c[0], fl = m::add(c[1], d);
    fh = muldd(z, zl, fh, fl, &fl);
    fh = fastsum(f0h, f0l, fh, fl, &fl);
    double lb = m::add(fh, m::sub(fl, eps)), ub = m::add(fh, m::add(fl, eps));
    if (lb != ub) return refine(x, lb);
    return lb;
  }
};
/* Interval64.acos: invalid on a NaN endpoint, else [acosLo hi, acosHi lo] with the clamps
   (x < -1: pi.lo / pi.hi; 1 < x: 0) of Interval64/Asin.lean; pi = [0x400921FB54442D18, ...19] */
__device__ __forceinline__ iv iv_acos(iv a) {
  if (isn(a.lo) || isn(a.hi)) return mk(QNAN, QNAN);
  double lo = (a.hi < -1) ? D(0x400921FB54442D18ull) : (1 < a.hi) ? 0.0 : MA<0>::acos(a.hi);
  double hi = (a.lo < -1) ? D(0x400921FB54442D19ull) : (1 < a.lo) ? 0.0 : MA<1>::acos(a.lo);
  return mk(lo, hi);
}
__device__ __forceinline__ iv iv_atan(iv a) {
  if (isn(a.lo) || isn(a.hi)) return mk(QNAN, QNAN);
  return mk(M<0>::atan(a.lo), M<1>::atan(a.hi));
}
/* Sound outward ULP widening for CUDA double sin/cos (documented <= 2 ULP; widen by 4 ULPs). */
__device__ __forceinline__ double ulp_down(double x, u64 k) {
  if (isn(x) || isi(x)) return x;
  if (x == 0.0) return -D(k);
  u64 u = B(x);
  if (x > 0.0) return (u > k) ? D(u - k) : -D(k - u);
  return D(u + k);
}
__device__ __forceinline__ double ulp_up(double x, u64 k) {
  if (isn(x) || isi(x)) return x;
  if (x == 0.0) return D(k);
  u64 u = B(x);
  if (x > 0.0) return D(u + k);
  u64 mag = u & 0x7FFFFFFFFFFFFFFFull;
  return (mag > k) ? D(u - k) : D(k - mag);
}
__device__ __forceinline__ double clamp_m1_1(double x) {
  return (x < -1.0) ? -1.0 : (x > 1.0) ? 1.0 : x;
}
#define RFG_TWO_OVER_PI 0x1.45f306dc9c883p-1
#define RFG_DELTA 0x1p-20
__device__ __forceinline__ int avoids_fast(double x, double y, int c, int *res) {
  double u1 = __dmul_rn(__dsub_rn(__dmul_rn(x, RFG_TWO_OVER_PI), (double)c), 0.25);
  double u2 = __dmul_rn(__dsub_rn(__dmul_rn(y, RFG_TWO_OVER_PI), (double)c), 0.25);
  double n = floor(u1), f = __dsub_rn(u1, n);
  if (!(f >= RFG_DELTA && f <= 1.0 - RFG_DELTA)) return 0;
  if (u2 <= n + 1.0 - RFG_DELTA) { *res = 1; return 1; }
  if (u2 >= n + 1.0 + RFG_DELTA) { *res = 0; return 1; }
  return 0;
}
__device__ __forceinline__ iv iv_trig(int cosine, iv a) {
  if (isn(a.lo) || isn(a.hi)) return mk(QNAN, QNAN);
  if (isi(a.lo) || isi(a.hi)) return mk(-1.0, 1.0);
  int okl = 0, oku = 0;
  if (fabs(a.lo) <= 0x1p20 && fabs(a.hi) <= 0x1p20) {
    if (!avoids_fast(a.lo, a.hi, cosine ? 2 : 3, &okl)) okl = 0;
    if (!avoids_fast(a.lo, a.hi, cosine ? 0 : 1, &oku)) oku = 0;
  }
  double lo = -1.0, hi = 1.0;
  if (okl || oku) {
    double v1 = cosine ? cos(a.lo) : sin(a.lo);
    double v2 = cosine ? cos(a.hi) : sin(a.hi);
    if (okl) lo = clamp_m1_1(ulp_down(fmin_l(v1, v2), 4));
    if (oku) hi = clamp_m1_1(ulp_up(fmax_l(v1, v2), 4));
  }
  return mk(lo, hi);
}


/* ---- KF comparisons on bit patterns (grid_tape.c) ---- */
__device__ __forceinline__ u64 magB(u64 n) { return n & 0x7FFFFFFFFFFFFFFFull; }
__device__ __forceinline__ int kf_isnan(u64 n) { return magB(n) > 0x7FF0000000000000ull; }
__device__ __forceinline__ int kf_isinf(u64 n) { return magB(n) == 0x7FF0000000000000ull; }
__device__ __forceinline__ int kf_iszero(u64 n) { return magB(n) == 0; }
__device__ __forceinline__ u64 kf_sgn(u64 n) { return n >> 63; }
__device__ __forceinline__ u64 kf_ex(u64 n) { return magB(n) >> 52; }
__device__ __forceinline__ u64 kf_fr(u64 n) { return n & 0xFFFFFFFFFFFFFull; }
__device__ __forceinline__ u64 kf_mant(u64 n) { return kf_ex(n) == 0 ? kf_fr(n) : kf_fr(n) + 0x10000000000000ull; }
__device__ __forceinline__ u64 kf_qexp(u64 n) { return kf_ex(n) == 0 ? 1 : kf_ex(n); }
__device__ __forceinline__ int kf_cmpmag(u64 a, u64 b) {
  if (kf_qexp(a) < kf_qexp(b)) return 0;
  if (kf_qexp(b) < kf_qexp(a)) return 2;
  if (kf_mant(a) < kf_mant(b)) return 0;
  if (kf_mant(b) < kf_mant(a)) return 2;
  return 1;
}
__device__ int kf_cmp(u64 a, u64 b) {
  if (kf_isnan(a) || kf_isnan(b)) return 3;
  if (kf_isinf(a)) {
    if (kf_isinf(b)) return kf_sgn(a) == kf_sgn(b) ? 1 : (kf_sgn(a) == 1 ? 0 : 2);
    return kf_sgn(a) == 0 ? 2 : 0;
  }
  if (kf_isinf(b)) return kf_sgn(b) == 0 ? 0 : 2;
  if (kf_iszero(a)) return kf_iszero(b) ? 1 : (kf_sgn(b) == 0 ? 0 : 2);
  if (kf_iszero(b)) return kf_sgn(a) == 0 ? 2 : 0;
  if (kf_sgn(a) == 1) return kf_sgn(b) == 1 ? 2 - kf_cmpmag(a, b) : 0;
  if (kf_sgn(b) == 1) return 2;
  return kf_cmpmag(a, b);
}
__device__ __forceinline__ int kf_le(u64 a, u64 b) { return kf_cmp(a, b) < 2; }
__device__ __forceinline__ int kf_lt(u64 a, u64 b) { return kf_cmp(a, b) == 0; }
__device__ __forceinline__ int posK_iv(iv X) { u64 lo = B(X.lo), hi = B(X.hi); return !kf_isnan(lo) && !kf_isnan(hi) && kf_lt(0, lo); }
__device__ __forceinline__ int nzK_iv(iv X) { u64 lo = B(X.lo), hi = B(X.hi); return !kf_isnan(lo) && !kf_isnan(hi) && (kf_lt(0, lo) || kf_lt(hi, 0)); }
__device__ __forceinline__ int goal_ok(const AtomG &A, iv F) {
  u64 lo = B(F.lo), hi = B(F.hi);
  if (kf_isnan(lo) || kf_isnan(hi) || kf_isnan(A.c)) return 0;
  return A.upper ? kf_le(hi, A.c) : kf_le(A.c, lo);
}
__device__ __forceinline__ double midF(double lo, double hi) { return __dadd_rn(__dmul_rn(lo, 0.5), __dmul_rn(hi, 0.5)); }

/* register k (eval_tape); 0 on an operation this kernel does not implement (the host only sends
   atoms whose tapes have ops 0-8, 10, 11 and fn 4 = atan, 12 = acos) */
__device__ __forceinline__ int eval_reg(const u32 *code, const double *K, const iv *E, u32 d, iv *R, u32 k) {
  u32 op = code[3 * k], a = code[3 * k + 1], b = code[3 * k + 2];
  switch (op) {
    case 0: R[k] = a < d ? E[a] : mk(0.0, 0.0); break;
    case 1: R[k] = mk(K[2 * a], K[2 * a + 1]); break;
    case 2: R[k] = iv_add(R[a], R[b]); break;
    case 3: R[k] = iv_sub(R[a], R[b]); break;
    case 4: R[k] = iv_mul(R[a], R[b]); break;
    case 5: R[k] = iv_neg(R[a]); break;
    case 6: R[k] = iv_pown(R[a], b); break;
    case 7: R[k] = iv_mul(R[a], iv_inv(R[b])); break;
    case 8: R[k] = iv_sqrtI(R[a]); break;
    case 9: if (b == 2) { R[k] = iv_trig(0, R[a]); break; } if (b == 3) { R[k] = iv_trig(1, R[a]); break; } if (b == 4) { R[k] = iv_atan(R[a]); break; } if (b == 12) { R[k] = iv_acos(R[a]); break; } return 0;
    case 10: R[k] = iv_abs(R[a]); break;
    case 11: R[k] = iv_inv(R[a]); break;
    default: return 0;
  }
  return 1;
}

/* one leaf: kind 0 natural (leaf_nat_ok), 1 centred (leaf_cen_ok); F gets the enclosure */
__device__ int leaf(const AtomG &A, const u32 *pool, const double *kpool, iv *E, u32 d, int kind, iv *R, iv *Fout) {
  const u32 *code = pool + A.codeOff, *outs = pool + A.outsOff, *conds = pool + A.condsOff;
  const double *K = kpool + A.kOff;
  if (kind == 0) {
    for (u32 k = 0; k <= outs[0]; k++) if (!eval_reg(code, K, E, d, R, k)) return 0;
    *Fout = R[outs[0]];
    return 1;
  }
  iv save[RFG_MAXD], Ds[RFG_MAXD], Xs[RFG_MAXD], Ms[RFG_MAXD];
  for (u32 j = 0; j < d; j++) save[j] = E[j];
  int nlev = 0, ok = 1;
  iv base;
  u32 i = 0;
  for (;;) {
    while (i < d && !(save[i].lo < save[i].hi)) i++;
    if (i == d) {
      for (u32 k = 0; k <= outs[0]; k++) if (!eval_reg(code, K, E, d, R, k)) { ok = 0; break; }
      if (ok) base = R[outs[0]];
      break;
    }
    double m = midF(save[i].lo, save[i].hi);
    u64 mb = B(m);
    const u32 *L = pool + A.lstOff[i];
    for (u32 t = 0; t < A.lstN[i]; t++) if (!eval_reg(code, K, E, d, R, L[t])) { ok = 0; break; }
    if (!ok) break;
    int c = 1;
    for (u32 j = 0; j < A.ncond && c; j++) {
      u32 kind2 = conds[2 * j];
      iv X = R[conds[2 * j + 1]];
      c = kind2 == 0 ? posK_iv(X) : kind2 == 1 ? nzK_iv(X) : 0;
    }
    iv X = E[i];
    u64 xl = B(X.lo), xh = B(X.hi);
    c = c && !kf_isnan(mb) && !kf_isinf(mb) && !kf_isnan(xl) && !kf_isnan(xh) && kf_le(xl, mb) && kf_le(mb, xh);
    if (!c) { base = R[outs[0]]; break; }
    Ds[nlev] = R[outs[1 + i]];
    Xs[nlev] = X;
    Ms[nlev] = mk(m, m);
    nlev++;
    E[i] = Ms[nlev - 1];
    i++;
  }
  for (u32 j = 0; j < d; j++) E[j] = save[j];
  if (!ok) return 0;
  for (int k = nlev - 1; k >= 0; k--) base = iv_add(base, iv_mul(Ds[k], iv_sub(Xs[k], Ms[k])));
  *Fout = base;
  return 1;
}

/* n leaves: env SoA (env[(2j) n + t] = lo of variable j), meta[t] = 2 atom + kind.
   fail: atomicMin of the first failing leaf index. out (verify mode, may be NULL): per leaf
   eval-ok flag, F.lo, F.hi bits, goal flag. Grid-stride loop over the leaves. Register files up
   to RFG_LOCALMAX registers live in local memory; longer tapes (second-order tapes of large
   expressions) use scr, RFG_MAXN registers per launched thread in global memory (the host caps
   the number of threads so that scr fits its memory budget). */
#define RFG_LOCALMAX 4096
extern "C" __global__ void rfg_leaves(const AtomG *atoms, const u32 *pool, const double *kpool,
    const double *env, const unsigned char *meta, u64 n, u32 d, u64 *fail, u64 *out, iv *scr) {
  u64 t0 = blockIdx.x * (u64)blockDim.x + threadIdx.x, st = gridDim.x * (u64)blockDim.x;
#if RFG_MAXN > RFG_LOCALMAX
  iv *R = scr + t0 * (u64)RFG_MAXN;
#else
  iv R[RFG_MAXN];
#endif
  for (u64 t = t0; t < n; t += st) {
    iv E[RFG_MAXD];
    for (u32 j = 0; j < d; j++) E[j] = mk(env[(2 * j) * n + t], env[(2 * j + 1) * n + t]);
    unsigned char mt = meta[t];
    const AtomG &A = atoms[mt >> 1];
    iv F = mk(0.0, 0.0);
    int ok = leaf(A, pool, kpool, E, d, mt & 1, R, &F);
    int g = ok && goal_ok(A, F);
    if (out) { out[4 * t] = ok; out[4 * t + 1] = B(F.lo); out[4 * t + 2] = B(F.hi); out[4 * t + 3] = g; }
    if (!g) atomicMin(fail, t);
  }
}
