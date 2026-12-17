#!/usr/bin/env python3
"""Reference implementations for N=6 producers (DRAFT; N6-draft.md, sphere-packing; realfp history 5caf049). Pure Python, binary64.

split_var_w      sr = 2 split variable (section 3.2), bit-exact with Lean splitVarWt and C rfx_split_var_w
mid_f            the split point midF
cell_box         canonical cell box of the pair table (section 4.2), exact directed products
index_range      the cells an axis query meets (section 3.4.2), exact
argmod2_chart    which chart argMod2 uses (section 3.4.1); the enclosure itself is computed by realfp
bits / unbits    binary64 <-> 16 hex digits
"""
import math, struct
from fractions import Fraction as F

def bits(x): return struct.pack('>d', x).hex()
def unbits(h): return struct.unpack('>d', bytes.fromhex(h))[0]

PI = unbits('400921fb54442d18')

def m_sin(lo, hi):
    if hi >= 1.0 and lo <= PI - 1.0: return 1.0
    return min(max(min(lo, PI - lo), min(hi, PI - hi)), 1.0)

def weight(ws, box, i):
    w = ws[i] if i < len(ws) else ('c', 1.0)
    if w[0] == 'c': return w[1]
    g = w[1]; lo, hi = box[g] if g < len(box) else (0.0, 0.0)
    return w[2] * m_sin(lo, hi)

def split_var_w(box, l, ws):
    """box: list of (lo, hi) floats; ws[i] = ('c', w) or ('sinmax', g, w)."""
    d = len(box); i0 = l % d; best = None; bs = None
    for t in range(d):
        i = (i0 + t) % d; lo, hi = box[i]
        if not lo < hi: continue
        s = (hi - lo) * weight(ws, box, i)
        if best is None or bs < s: best, bs = i, s
    return i0 if best is None else best

def mid_f(lo, hi): return lo * 0.5 + hi * 0.5

def rd(q):
    """Largest binary64 <= the rational q."""
    x = float(q)
    while F(x) > q: x = math.nextafter(x, -math.inf)
    while F(math.nextafter(x, math.inf)) <= q: x = math.nextafter(x, math.inf)
    return x

def ru(q): return -rd(-q)

def cell_box(i, j, hlo0, hhi0, hlo1, hhi1, zlo, L):
    return [(rd(F(i) * F(hlo0)), ru(F(i + 1) * F(hhi0))),
            (rd(F(j) * F(hlo1)), ru(F(j + 1) * F(hhi1))), (zlo, L)]

def index_range(ulo, uhi, n, hlo, hhi):
    """None = whole axis, else the list of cell indices (wrapping)."""
    if any(map(math.isnan, (ulo, uhi))) or any(map(math.isinf, (ulo, uhi))): return None
    qlo = rd(F(ulo) / F(hhi if ulo >= 0 else hlo)); qhi = ru(F(uhi) / F(hlo if uhi >= 0 else hhi))
    if abs(qlo) > 2.0 ** 50 or abs(qhi) > 2.0 ** 50: return None
    kmin, kmax = math.floor(qlo), math.floor(qhi)
    if kmax - kmin + 1 >= n: return None
    return [k % n for k in range(kmin, kmax + 1)]

def argmod2_chart(ylo, yhi, xlo, xhi):
    if 0.0 < xlo: return 1
    if xhi < 0.0: return 2
    if 0.0 < ylo: return 3
    if yhi < 0.0: return 4
    return 0   # full
