"""Phase 3 tests: triangle-triangle intersection, 2D segment-segment intersection,
3D segment-segment distance squared, and 2x2 / 3x3 interval linear solves.

Covers C vs pure-Python bit-identical parity (scalar and batch) and randomized
Monte Carlo soundness against exact Fraction oracles."""
from __future__ import annotations

import math
import random
import struct
from fractions import Fraction

import numpy as np
import pytest

from realfp import (
    DISJOINT, INDETERMINATE, INTERSECTS, Interval64, IntervalArray,
    batch_segment_segment_dist2, batch_segment_segment_intersect_2d,
    batch_solve2x2, batch_solve3x3, batch_triangle_triangle_intersect,
    errstate, segment_segment_dist2, segment_segment_intersect_2d,
    solve2x2, solve3x3, triangle_triangle_intersect,
)
from realfp import interval as ivmod

BACKENDS = ivmod.available_backends()
F = Fraction


def bits(x: float) -> int:
    return struct.unpack("<q", struct.pack("<d", x))[0]


def same(a, b) -> bool:
    return bits(a.lo) == bits(b.lo) and bits(a.hi) == bits(b.hi)


def I(v, w=0.0):
    return Interval64(v, v + w) if w else Interval64(v)


# ------------------------------------------------------------------ exact oracles (Fraction)

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def mul(a, s): return tuple(x * s for x in a)
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
def cross2(a, b): return a[0] * b[1] - a[1] * b[0]
def n2(a): return dot(a, a)
def fr(p): return tuple(F(float(x)) for x in p)


def pt_in_tri(p, a, b, c):
    """Closed point-in-triangle, exact; works for degenerate triangles (segment / point)."""
    n = cross(sub(b, a), sub(c, a))
    if dot(n, sub(p, a)) != 0:
        return False
    if n2(n) != 0:
        # barycentric via areas in the dominant plane
        k = max(range(3), key=lambda i: abs(n[i]))
        idx = [i for i in range(3) if i != k]
        def c2(u, v): return u[idx[0]] * v[idx[1]] - u[idx[1]] * v[idx[0]]
        d0 = c2(sub(b, a), sub(p, a))
        d1 = c2(sub(c, b), sub(p, b))
        d2 = c2(sub(a, c), sub(p, c))
        return (d0 >= 0 and d1 >= 0 and d2 >= 0) or (d0 <= 0 and d1 <= 0 and d2 <= 0)
    return pt_on_seg(p, a, b) or pt_on_seg(p, b, c) or pt_on_seg(p, c, a)


def pt_on_seg(p, a, b):
    d = sub(b, a)
    if n2(d) == 0:
        return p == a
    if n2(cross(sub(p, a), d)) != 0:
        return False
    t = F(dot(sub(p, a), d), dot(d, d))
    return 0 <= t <= 1


def seg_tri(p, q, a, b, c):
    """Closed segment [p,q] meets closed triangle abc (exact)."""
    if pt_in_tri(p, a, b, c) or pt_in_tri(q, a, b, c):
        return True
    n = cross(sub(b, a), sub(c, a))
    d = sub(q, p)
    if n2(n) != 0:
        den = dot(n, d)
        if den != 0:
            t = F(dot(n, sub(a, p)), den)
            if 0 <= t <= 1 and pt_in_tri(add(p, mul(d, t)), a, b, c):
                return True
        elif dot(n, sub(p, a)) != 0:
            return False
        # coplanar (or parallel in plane): fall through to edge checks
    for e0, e1 in ((a, b), (b, c), (c, a)):
        if seg_seg_3d(p, q, e0, e1):
            return True
    return False


def seg_seg_3d(p0, p1, q0, q1):
    """Closed 3D segments intersect (exact), including degenerate ones."""
    u, v, w = sub(p1, p0), sub(q1, q0), sub(p0, q0)
    if n2(u) == 0 and n2(v) == 0:
        return p0 == q0
    if n2(u) == 0:
        return pt_on_seg(p0, q0, q1)
    if n2(v) == 0:
        return pt_on_seg(q0, p0, p1)
    if n2(cross(u, v)) == 0:
        if n2(cross(w, u)) != 0:
            return False
        # collinear
        return (pt_on_seg(p0, q0, q1) or pt_on_seg(p1, q0, q1) or
                pt_on_seg(q0, p0, p1) or pt_on_seg(q1, p0, p1))
    if dot(cross(u, v), w) != 0:
        return False
    # coplanar non-parallel: solve
    a, b, c = dot(u, u), dot(u, v), dot(v, v)
    d, e = dot(u, w), dot(v, w)
    den = a * c - b * b
    s = (b * e - c * d) / den
    t = (a * e - b * d) / den
    return 0 <= s <= 1 and 0 <= t <= 1


def tri_tri(A, B):
    """Closed triangles intersect (exact), degenerate-safe."""
    for (p, q) in ((A[0], A[1]), (A[1], A[2]), (A[2], A[0])):
        if seg_tri(p, q, *B):
            return True
    for (p, q) in ((B[0], B[1]), (B[1], B[2]), (B[2], B[0])):
        if seg_tri(p, q, *A):
            return True
    # coplanar containment: a vertex of A inside B (A's edges inside B => vertex inside) --
    # covered above unless A is a point; check vertices for degenerate cases.
    return any(pt_in_tri(p, *B) for p in A) or any(pt_in_tri(p, *A) for p in B)


def seg_seg_2d_params(a0, a1, b0, b1):
    """Exact: returns ('cross', t, u) for proper line intersection with params, else status."""
    r, s, q = sub(a1, a0), sub(b1, b0), sub(b0, a0)
    d = cross2(r, s)
    if d != 0:
        t = F(cross2(q, s), d)
        u = F(cross2(q, r), d)
        return ("param", t, u, 0 <= t <= 1 and 0 <= u <= 1)
    # parallel
    if cross2(q, r) != 0 or (n2(r) == 0 and cross2(q, s) != 0):
        return ("none",)
    hit = (pt_on_seg(a0 + (0,), b0 + (0,), b1 + (0,)) or pt_on_seg(a1 + (0,), b0 + (0,), b1 + (0,)) or
           pt_on_seg(b0 + (0,), a0 + (0,), a1 + (0,)) or pt_on_seg(b1 + (0,), a0 + (0,), a1 + (0,)))
    if n2(r) == 0 and n2(s) == 0:
        hit = a0 == b0
    return ("touch",) if hit else ("none",)


def pt_seg_d2(p, a, b):
    ab = sub(b, a)
    L = n2(ab)
    if L == 0:
        return n2(sub(p, a))
    t = F(dot(sub(p, a), ab), L)
    t = max(F(0), min(F(1), t))
    return n2(sub(sub(p, a), mul(ab, t)))


def seg_seg_d2(a0, a1, b0, b1):
    best = min(pt_seg_d2(a0, b0, b1), pt_seg_d2(a1, b0, b1), pt_seg_d2(b0, a0, a1), pt_seg_d2(b1, a0, a1))
    u, v, w = sub(a1, a0), sub(b1, b0), sub(a0, b0)
    a, b, c = dot(u, u), dot(u, v), dot(v, v)
    det = a * c - b * b
    if det > 0:
        e, f = dot(u, w), dot(v, w)
        s = (b * f - c * e) / det
        t = (a * f - b * e) / det
        if 0 <= s <= 1 and 0 <= t <= 1:
            best = min(best, n2(sub(add(w, mul(u, s)), mul(v, t))))
    return best


def solve_exact(A, b):
    n = len(b)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


# ------------------------------------------------------------------ sampling helpers

def widen(rng, x, w):
    if w == 0:
        return (x, x)
    lo = x - w * rng.random()
    return (lo, lo + w)


def sample(rng, iv, k=3):
    lo, hi = iv
    if lo == hi:
        return [lo]
    return [lo, hi] + [lo + (hi - lo) * rng.random() for _ in range(k)]


def flat_bufs(cases):
    """cases: list of lists of (lo, hi) intervals -> flat list of numpy buffers."""
    arr = np.array(cases, dtype=np.float64)  # (n, m, 2)
    out = []
    for j in range(arr.shape[1]):
        out.append(np.ascontiguousarray(arr[:, j, 0]))
        out.append(np.ascontiguousarray(arr[:, j, 1]))
    return out


def pts_flat(pts):
    return [c for p in pts for c in p]


# ------------------------------------------------------------------ generators

def rand_pt(rng, dim, scale=4.0, grid=False):
    if grid:
        return tuple(float(rng.randint(-scale, scale)) for _ in range(dim))
    return tuple(rng.uniform(-scale, scale) for _ in range(dim))


def tri_pair(rng):
    kind = rng.choice(["rand", "grid", "pierce", "coplanar", "shared_edge", "touch_vertex",
                       "degenerate", "parallel_planes", "near"])
    if kind == "rand":
        A = [rand_pt(rng, 3) for _ in range(3)]
        B = [rand_pt(rng, 3) for _ in range(3)]
    elif kind == "grid":
        A = [rand_pt(rng, 3, 2, True) for _ in range(3)]
        B = [rand_pt(rng, 3, 2, True) for _ in range(3)]
    elif kind == "pierce":
        A = [(0.0, 0.0, 0.0), (4.0, 0.0, 0.0), (0.0, 4.0, 0.0)]
        cx, cy = rng.uniform(0.2, 1.5), rng.uniform(0.2, 1.5)
        B = [(cx, cy, -1.0), (cx, cy, 1.0), (cx + rng.uniform(0.3, 2), cy + rng.uniform(-1, 1), rng.uniform(-1, 1))]
    elif kind == "coplanar":
        A = [(0.0, 0.0, 0.0), (3.0, 0.0, 0.0), (0.0, 3.0, 0.0)]
        B = [rand_pt(rng, 2, 3, rng.random() < 0.5) + (0.0,) for _ in range(3)]
    elif kind == "shared_edge":
        A = [(0.0, 0.0, 0.0), (2.0, 0.0, 0.0), (0.0, 2.0, 0.0)]
        B = [(0.0, 0.0, 0.0), (2.0, 0.0, 0.0), (1.0, rng.choice([-1.0, 1.0]), rng.uniform(-1, 1))]
    elif kind == "touch_vertex":
        A = [(0.0, 0.0, 0.0), (2.0, 0.0, 0.0), (0.0, 2.0, 0.0)]
        B = [(0.5, 0.5, 0.0), (0.5, 0.5, 1.0), (1.5, 0.5, 1.0)]
    elif kind == "degenerate":
        A = [rand_pt(rng, 3, 2, True) for _ in range(3)]
        B = [rand_pt(rng, 3, 2, True) for _ in range(2)]
        B.append(B[rng.randint(0, 1)])
    elif kind == "parallel_planes":
        A = [(0.0, 0.0, 0.0), (2.0, 0.0, 0.0), (0.0, 2.0, 0.0)]
        z = rng.choice([0.0, 0.5, 1.0])
        B = [rand_pt(rng, 2, 2) + (z,) for _ in range(3)]
    else:  # near
        A = [rand_pt(rng, 3, 2) for _ in range(3)]
        B = [tuple(x + rng.uniform(-0.3, 0.3) for x in p) for p in A]
        B = [B[0], B[2], B[1]]
    w = rng.choice([0.0, 0.0, 0.0, 1e-9, 1e-3, 0.05, 0.3])
    Ai = [tuple(widen(rng, x, w) for x in p) for p in A]
    Bi = [tuple(widen(rng, x, w) for x in p) for p in B]
    return Ai, Bi, w


def seg2d_pair(rng):
    kind = rng.choice(["rand", "grid", "cross", "parallel", "collinear", "endpoint", "degenerate"])
    if kind == "rand":
        P = [rand_pt(rng, 2) for _ in range(4)]
    elif kind == "grid":
        P = [rand_pt(rng, 2, 2, True) for _ in range(4)]
    elif kind == "cross":
        P = [(-1.0, -1.0), (1.0, 1.0), (-1.0, 1.0), (1.0, -1.0)]
        P = [tuple(x + rng.uniform(-0.2, 0.2) for x in p) for p in P]
    elif kind == "parallel":
        y = rng.choice([0.0, 1.0])
        P = [(0.0, 0.0), (2.0, 0.0), (0.5, y), (1.5, y)]
    elif kind == "collinear":
        P = [(0.0, 0.0), (2.0, 0.0), (rng.choice([1.0, 2.0, 3.0]), 0.0), (rng.choice([1.5, 4.0]), 0.0)]
    elif kind == "endpoint":
        P = [(0.0, 0.0), (1.0, 0.0), (1.0, 0.0), (2.0, rng.choice([0.0, 1.0]))]
    else:
        P = [(0.0, 0.0), (1.0, 1.0), (0.5, 0.5), (0.5, 0.5)]
    w = rng.choice([0.0, 0.0, 0.0, 1e-9, 1e-3, 0.05, 0.3])
    return [tuple(widen(rng, x, w) for x in p) for p in P], w


def seg3d_pair(rng):
    kind = rng.choice(["rand", "grid", "skew", "cross", "parallel", "near_parallel", "zero", "collinear"])
    if kind == "rand":
        P = [rand_pt(rng, 3) for _ in range(4)]
    elif kind == "grid":
        P = [rand_pt(rng, 3, 2, True) for _ in range(4)]
    elif kind == "skew":
        P = [(0.0, 0.0, 0.0), (2.0, 0.0, 0.0), (1.0, -1.0, 1.0), (1.0, 1.0, 1.0)]
    elif kind == "cross":
        P = [(0.0, 0.0, 0.0), (2.0, 2.0, 0.0), (0.0, 2.0, 0.0), (2.0, 0.0, 0.0)]
    elif kind == "parallel":
        P = [(0.0, 0.0, 0.0), (2.0, 0.0, 0.0), (0.5, 1.0, 0.0), (1.5, 1.0, 0.0)]
    elif kind == "near_parallel":
        e = rng.choice([1e-9, 1e-4, 1e-2])
        P = [(0.0, 0.0, 0.0), (2.0, 0.0, 0.0), (0.5, 1.0, 0.0), (1.5, 1.0 + e, e)]
    elif kind == "zero":
        P = [rand_pt(rng, 3, 2) for _ in range(3)]
        P.append(P[2])
    else:
        P = [(0.0, 0.0, 0.0), (1.0, 0.0, 0.0), (2.0, 0.0, 0.0), (3.0, 0.0, 0.0)]
    w = rng.choice([0.0, 0.0, 1e-9, 1e-3, 0.05, 0.3])
    if kind == "near_parallel":
        w = rng.choice([0.0, 1e-3, 0.05])
    return [tuple(widen(rng, x, w) for x in p) for p in P], w, kind


def solve_case(rng, n):
    kind = rng.choice(["well", "ill", "singular", "rand"])
    if kind == "rand":
        A = [[rng.uniform(-3, 3) for _ in range(n)] for _ in range(n)]
    elif kind == "well":
        A = [[rng.uniform(-1, 1) + (n + 1 if i == j else 0) for j in range(n)] for i in range(n)]
    elif kind == "ill":
        A = [[rng.uniform(-1, 1) for _ in range(n)] for _ in range(n)]
        A[1] = [x + rng.uniform(-1e-6, 1e-6) for x in A[0]]
    else:
        A = [[rng.uniform(-2, 2) for _ in range(n)] for _ in range(n)]
        A[n - 1] = list(A[0])
    b = [rng.uniform(-3, 3) for _ in range(n)]
    w = rng.choice([0.0, 0.0, 1e-9, 1e-4, 1e-2, 0.1])
    Ai = [[widen(rng, x, w) for x in row] for row in A]
    bi = [widen(rng, x, w) for x in b]
    return Ai, bi, w


# ------------------------------------------------------------------ scalar API: basic cases

class TestBasic:
    def test_triangle_triangle_basic(self):
        A = [(0, 0, 0), (2, 0, 0), (0, 2, 0)]
        assert triangle_triangle_intersect(*A, (0.5, 0.5, -1), (0.5, 0.5, 1), (1.5, 1.5, 1)) == INTERSECTS
        assert triangle_triangle_intersect(*A, (5, 5, 5), (6, 5, 5), (5, 6, 5)) == DISJOINT
        assert triangle_triangle_intersect(*A, (0, 0, 1), (2, 0, 1), (0, 2, 1)) == DISJOINT  # parallel plane
        assert triangle_triangle_intersect(*A, (1.5, 1.5, 0), (3, 1.5, 0), (1.5, 3, 0)) == INDETERMINATE  # coplanar overlap
        assert triangle_triangle_intersect(*A, (3, 3, 0), (4, 3, 0), (3, 4, 0)) == DISJOINT  # coplanar apart
        assert triangle_triangle_intersect(*A, (0, 0, 0), (2, 0, 0), (1, -1, 0)) == INDETERMINATE  # shared edge
        assert triangle_triangle_intersect(*A, (0.5, 0.5, 0), (0.5, 0.5, 1), (1.5, 0.5, 1)) == INDETERMINATE  # vertex touch
        assert triangle_triangle_intersect(*A, (3, 0, -1), (3, 0, 1), (3, 0, 1)) == DISJOINT
        # non-coplanar crossing without edge piercing: two triangles whose crossing segments overlap
        T1 = [(-1, -1, 0), (1, -1, 0), (0, 1, 0)]
        T2 = [(0, -0.5, -1), (0, -0.5, 1), (0, 0.5, 1)]
        assert triangle_triangle_intersect(*T1, *T2) == INTERSECTS

    def test_segment_segment_2d_basic(self):
        st, t, u = segment_segment_intersect_2d((0, 0), (2, 2), (0, 2), (2, 0), return_params=True)
        assert st == INTERSECTS and 0.5 in t and 0.5 in u
        assert segment_segment_intersect_2d((0, 0), (1, 0), (0, 1), (1, 1)) == DISJOINT
        assert segment_segment_intersect_2d((0, 0), (1, 0), (2, -1), (2, 1)) == DISJOINT
        assert segment_segment_intersect_2d((0, 0), (1, 0), (1, 0), (2, 1)) == INDETERMINATE  # endpoint touch
        assert segment_segment_intersect_2d((0, 0), (2, 0), (1, 0), (3, 0)) == INDETERMINATE  # collinear overlap
        assert segment_segment_intersect_2d((0, 0), (1, 0), (2, 0), (3, 0)) == DISJOINT  # collinear apart
        assert segment_segment_intersect_2d((0, 0), (2, 0), (0, 1), (2, 1)) == DISJOINT  # parallel
        r = segment_segment_intersect_2d((5, 5), (6, 6), (0, 1), (1, 0), return_params=True)
        assert r == (DISJOINT, None, None)

    def test_segment_segment_dist2_basic(self):
        d = segment_segment_dist2((0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0))
        assert d.lo <= 1.0 <= d.hi and d.lo >= 0.0
        d = segment_segment_dist2((0, 0, 0), (2, 2, 0), (0, 2, 0), (2, 0, 0))
        assert d.lo == 0.0 and d.hi == 0.0
        d = segment_segment_dist2((0, 0, 0), (2, 0, 0), (1, -1, 1), (1, 1, 1))
        assert d.lo <= 1.0 <= d.hi
        # zero-length
        d = segment_segment_dist2((0, 0, 0), (0, 0, 0), (3, 4, 0), (3, 4, 0))
        assert d.lo <= 25.0 <= d.hi and not math.isnan(d.lo)
        d = segment_segment_dist2((0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
        assert d.lo == 0.0 and d.hi == 0.0

    def test_solve_basic(self):
        x = solve2x2(((2, 0), (0, 4)), (2, 8))
        assert x[0].lo <= 1 <= x[0].hi and x[1].lo <= 2 <= x[1].hi
        assert solve2x2(((1, 2), (2, 4)), (1, 1)) is None
        assert solve2x2(((Interval64(0.9, 1.1), 0), (0, Interval64(-0.1, 0.1))), (1, 1)) is None
        assert solve2x2(((math.nan, 0), (0, 1)), (1, 1)) is None
        assert solve2x2(((math.inf, 0), (0, 1)), (1, 1)) is None
        x = solve3x3(((2, 0, 0), (0, 3, 0), (0, 0, 4)), (2, 6, 12))
        assert all(xi.lo <= v <= xi.hi for xi, v in zip(x, (1, 2, 3)))
        assert solve3x3(((1, 0, 0), (0, 1, 0), (1, 1, 0)), (1, 1, 2)) is None
        with pytest.raises(ValueError):
            solve2x2(((1, 0, 0), (0, 1, 0)), (1, 1))
        with pytest.raises(ValueError):
            solve3x3(((1, 0), (0, 1)), (1, 1))
        # integer / tuple inputs accepted
        assert solve2x2([[2, 0], [0, 4]], [(2, 2), 8]) is not None


# ------------------------------------------------------------------ parity C vs pure Python

def collect_cases(seed=5, ntri=700, nss=700, nd=600, ns=400):
    rng = random.Random(seed)
    tri = [tri_pair(rng)[:2] for _ in range(ntri)]
    ss = [seg2d_pair(rng)[0] for _ in range(nss)]
    dd = [seg3d_pair(rng)[0] for _ in range(nd)]
    s2 = [solve_case(rng, 2)[:2] for _ in range(ns)]
    s3 = [solve_case(rng, 3)[:2] for _ in range(ns)]
    # invalid inputs
    nan = (math.nan, math.nan)
    tri.append(([((math.nan, math.nan), (0.0, 0.0), (0.0, 0.0))] + [[(0.0, 0.0)] * 3] * 2, [[(1.0, 1.0)] * 3] * 3))
    ss.append([((0.0, 0.0), (0.0, 0.0)), ((1.0, 1.0), (1.0, 1.0)), ((math.nan, math.nan), (0.0, 0.0)), ((2.0, 2.0), (2.0, 2.0))])
    dd.append([[(0.0, 0.0)] * 3, [(1.0, 1.0)] * 3, [(math.nan, math.nan), (0.0, 0.0), (0.0, 0.0)], [(2.0, 2.0)] * 3])
    s2.append(([[nan, (0, 0)], [(0, 0), (1, 1)]], [(1, 1), (1, 1)]))
    s3.append(([[(math.inf, math.inf), (0, 0), (0, 0)], [(0, 0), (1, 1), (0, 0)], [(0, 0), (0, 0), (1, 1)]], [(1, 1)] * 3))
    return tri, ss, dd, s2, s3


def ivs_of(impl, pts):
    return [impl.Interval64(lo, hi) for p in pts for (lo, hi) in p]


class TestParity:
    def test_scalar_parity(self):
        if "c" not in BACKENDS:
            pytest.skip("C backend unavailable")
        C, P = ivmod.load_backend("c"), ivmod.load_backend("python")
        tri, ss, dd, s2, s3 = collect_cases()
        for Ai, Bi in tri:
            assert C._triangle_triangle_intersect(*ivs_of(C, Ai + Bi)) == P._triangle_triangle_intersect(*ivs_of(P, Ai + Bi))
        for S in ss:
            rc, rp = C._segment_segment_intersect_2d(*ivs_of(C, S)), P._segment_segment_intersect_2d(*ivs_of(P, S))
            assert rc[0] == rp[0]
            for a, b in zip(rc[1:], rp[1:]):
                assert (a is None and b is None) or (a is not None and b is not None and same(a, b))
        for S in dd:
            assert same(C._segment_segment_dist2(*ivs_of(C, S)), P._segment_segment_dist2(*ivs_of(P, S)))
        for fn, cases, n in (("_solve2x2", s2, 2), ("_solve3x3", s3, 3)):
            for Ai, bi in cases:
                flat = [c for row in Ai for c in row] + list(bi)
                rc = getattr(C, fn)(*[C.Interval64(*x) for x in flat])
                rp = getattr(P, fn)(*[P.Interval64(*x) for x in flat])
                assert (rc is None) == (rp is None)
                if rc is not None:
                    assert all(same(a, b) for a, b in zip(rc, rp))

    def test_batch_parity_and_scalar_agreement(self):
        if "c" not in BACKENDS:
            pytest.skip("C backend unavailable")
        C, P = ivmod.load_backend("c"), ivmod.load_backend("python")
        tri, ss, dd, s2, s3 = collect_cases(seed=9)
        # triangle-triangle
        bufs = flat_bufs([pts_flat(a + b) for a, b in tri])
        n = len(tri)
        labs = []
        for impl in (C, P):
            lab = np.zeros(n, dtype=np.int8)
            impl._batch_triangle_triangle_intersect(*bufs, lab)
            labs.append(lab)
        assert np.array_equal(labs[0], labs[1])
        for i, (a, b) in enumerate(tri):
            assert labs[0][i] == triangle_triangle_intersect(
                *[[Interval64(*c) for c in p] for p in a], *[[Interval64(*c) for c in p] for p in b])
        # 2D segment-segment
        bufs = flat_bufs([pts_flat(s) for s in ss])
        n = len(ss)
        res = []
        for impl in (C, P):
            lab = np.zeros(n, dtype=np.int8)
            outs = [np.zeros(n) for _ in range(4)]
            impl._batch_segment_segment_intersect_2d(*bufs, lab, *outs)
            res.append([lab] + outs)
        for a, b in zip(res[0], res[1]):
            if a.dtype == np.int8:
                assert np.array_equal(a.astype(np.int64), b.astype(np.int64))
            else:
                assert np.array_equal(a.view(np.uint64), b.view(np.uint64))
        for i, s in enumerate(ss):
            st, t, u = segment_segment_intersect_2d(*[[Interval64(*c) for c in p] for p in s], return_params=True)
            assert res[0][0][i] == st
            if st != DISJOINT:
                assert bits(res[0][1][i]) == bits(t.lo) and bits(res[0][2][i]) == bits(t.hi)
                assert bits(res[0][3][i]) == bits(u.lo) and bits(res[0][4][i]) == bits(u.hi)
            else:
                assert math.isnan(res[0][1][i])
        # dist2
        bufs = flat_bufs([pts_flat(s) for s in dd])
        n = len(dd)
        res = []
        for impl in (C, P):
            o = [np.zeros(n), np.zeros(n)]
            impl._batch_segment_segment_dist2(*bufs, *o)
            res.append(o)
        for a, b in zip(res[0], res[1]):
            assert np.array_equal(a.view(np.uint64), b.view(np.uint64))
        for i, s in enumerate(dd):
            with errstate(invalid="ignore"):
                d = segment_segment_dist2(*[[Interval64(*c) for c in p] for p in s])
            assert bits(res[0][0][i]) == bits(d.lo) and bits(res[0][1][i]) == bits(d.hi)
        # solves
        for dim, cases, fn in ((2, s2, "_batch_solve2x2"), (3, s3, "_batch_solve3x3")):
            bufs = flat_bufs([[c for row in A for c in row] + list(b) for A, b in cases])
            n = len(cases)
            res = []
            bads = []
            for impl in (C, P):
                o = [np.zeros(n) for _ in range(2 * dim)]
                bads.append(getattr(impl, fn)(*bufs, *o))
                res.append(o)
            assert bads[0] == bads[1]
            for a, b in zip(res[0], res[1]):
                assert np.array_equal(a.view(np.uint64), b.view(np.uint64))
            for i, (A, b) in enumerate(cases):
                with errstate(invalid="ignore"):
                    x = (solve2x2 if dim == 2 else solve3x3)(A, b)
                for j in range(dim):
                    if x is None:
                        assert math.isnan(res[0][2 * j][i])
                    else:
                        assert bits(res[0][2 * j][i]) == bits(x[j].lo) and bits(res[0][2 * j + 1][i]) == bits(x[j].hi)

    def test_public_batch_api(self):
        rng = random.Random(3)
        tri = [tri_pair(rng)[:2] for _ in range(300)]
        lab = batch_triangle_triangle_intersect(*flat_bufs([pts_flat(a + b) for a, b in tri]))
        assert lab.dtype == np.int8 and len(lab) == 300
        ss = [seg2d_pair(rng)[0] for _ in range(300)]
        bufs = flat_bufs([pts_flat(s) for s in ss])
        lab2 = batch_segment_segment_intersect_2d(*bufs)
        lab3, tl, th, ul, uh = batch_segment_segment_intersect_2d(*bufs, return_params=True)
        assert np.array_equal(lab2, lab3)
        dd = [seg3d_pair(rng)[0] for _ in range(300)]
        lo, hi = batch_segment_segment_dist2(*flat_bufs([pts_flat(s) for s in dd]))
        assert np.all(lo >= 0) and np.all(lo <= hi)
        A = IntervalArray(np.zeros(4), np.ones(4))
        with pytest.raises(TypeError):
            batch_triangle_triangle_intersect(A.lo)


# ------------------------------------------------------------------ Monte Carlo soundness

def iv_pts(pts):
    return [tuple(Interval64(lo, hi) for (lo, hi) in p) for p in pts]


class TestSoundness:
    def test_triangle_triangle_monte_carlo(self):
        rng = random.Random(11)
        counts = {-1: 0, 0: 0, 1: 0}
        for _ in range(3000):
            Ai, Bi, w = tri_pair(rng)
            st = triangle_triangle_intersect(*iv_pts(Ai), *iv_pts(Bi))
            counts[st] += 1
            if st == INDETERMINATE:
                continue
            k = 4 if w else 1
            for _s in range(k):
                A = [tuple(rng.choice(sample(rng, c, 1)) if w else c[0] for c in p) for p in Ai]
                B = [tuple(rng.choice(sample(rng, c, 1)) if w else c[0] for c in p) for p in Bi]
                hit = tri_tri([fr(p) for p in A], [fr(p) for p in B])
                if st == DISJOINT:
                    assert not hit, ("false DISJOINT", Ai, Bi, A, B)
                else:
                    assert hit, ("false INTERSECTS", Ai, Bi, A, B)
        assert counts[DISJOINT] > 100 and counts[INTERSECTS] > 50, counts

    def test_segment_segment_2d_monte_carlo(self):
        rng = random.Random(12)
        counts = {-1: 0, 0: 0, 1: 0}
        checked_params = 0
        for _ in range(4000):
            S, w = seg2d_pair(rng)
            st, t, u = segment_segment_intersect_2d(*iv_pts(S), return_params=True)
            counts[st] += 1
            if st != DISJOINT:
                assert t is not None and 0.0 <= t.lo <= t.hi <= 1.0 and 0.0 <= u.lo <= u.hi <= 1.0
            k = 4 if w else 1
            for _s in range(k):
                R = [tuple(rng.choice(sample(rng, c, 1)) if w else c[0] for c in p) for p in S]
                a0, a1, b0, b1 = [fr(p) for p in R]
                info = seg_seg_2d_params(a0, a1, b0, b1)
                if info[0] == "param":
                    hit = info[3]
                    if hit and st != DISJOINT:
                        tt, uu = info[1], info[2]
                        assert F(t.lo) <= tt <= F(t.hi), ("t enclosure", S, R, t, tt)
                        assert F(u.lo) <= uu <= F(u.hi), ("u enclosure", S, R, u, uu)
                        checked_params += 1
                else:
                    hit = info[0] == "touch"
                if st == DISJOINT:
                    assert not hit, ("false DISJOINT", S, R)
                elif st == INTERSECTS:
                    assert hit, ("false INTERSECTS", S, R)
        assert counts[DISJOINT] > 100 and counts[INTERSECTS] > 50 and checked_params > 50, (counts, checked_params)

    def test_segment_segment_dist2_monte_carlo(self):
        rng = random.Random(13)
        kinds_seen = set()
        near_par_zero_in_det = 0
        for _ in range(4000):
            S, w, kind = seg3d_pair(rng)
            kinds_seen.add(kind)
            d = segment_segment_dist2(*iv_pts(S))
            assert d.lo >= 0.0 and not math.isnan(d.lo) and not math.isnan(d.hi)
            k = 4 if w else 1
            for _s in range(k):
                R = [tuple(rng.choice(sample(rng, c, 1)) if w else c[0] for c in p) for p in S]
                a0, a1, b0, b1 = [fr(p) for p in R]
                true = seg_seg_d2(a0, a1, b0, b1)
                assert F(d.lo) <= true <= F(d.hi), ("dist2 unsound", kind, S, R, d, true)
        assert kinds_seen >= {"skew", "cross", "parallel", "near_parallel", "zero", "collinear"}

    def test_solve_monte_carlo(self):
        rng = random.Random(14)
        solved = {2: 0, 3: 0}
        singular = {2: 0, 3: 0}
        for n, fn in ((2, solve2x2), (3, solve3x3)):
            for _ in range(2500):
                Ai, bi, w = solve_case(rng, n)
                x = fn(Ai, bi)
                if x is None:
                    singular[n] += 1
                    continue
                solved[n] += 1
                k = 5 if w else 1
                for _s in range(k):
                    A = [[F(rng.choice(sample(rng, c, 1)) if w else c[0]) for c in row] for row in Ai]
                    b = [F(rng.choice(sample(rng, c, 1)) if w else c[0]) for c in bi]
                    xs = solve_exact(A, b)
                    if xs is None:
                        continue  # det enclosure excludes 0, so this cannot happen
                    for j in range(n):
                        assert F(x[j].lo) <= xs[j] <= F(x[j].hi), ("solve unsound", n, Ai, bi, x, xs)
        assert all(v > 100 for v in solved.values()) and all(v > 10 for v in singular.values()), (solved, singular)

    def test_solve_residual_tightening(self):
        rng = random.Random(15)
        improved = 0
        for n, fn in ((2, solve2x2), (3, solve3x3)):
            for _ in range(200):
                A = [[rng.uniform(-1, 1) + (n + 1 if i == j else 0) for j in range(n)] for i in range(n)]
                b = [rng.uniform(-3, 3) for _ in range(n)]
                w = 0.05
                Ai = [[(x - w, x + w) for x in row] for row in A]
                bi = [(x - w, x + w) for x in b]
                x = fn(Ai, bi)
                assert x is not None
                # raw Cramer enclosure, evaluated exactly as the kernels do
                Af = [[Interval64(*c) for c in row] for row in Ai]
                bf = [Interval64(*c) for c in bi]
                if n == 2:
                    det = Af[0][0] * Af[1][1] - Af[0][1] * Af[1][0]
                    cr = [(Af[1][1] * bf[0] - Af[0][1] * bf[1]) / det, (Af[0][0] * bf[1] - Af[1][0] * bf[0]) / det]
                else:
                    a = [v for row in Af for v in row]
                    J = [a[4] * a[8] - a[5] * a[7], a[2] * a[7] - a[1] * a[8], a[1] * a[5] - a[2] * a[4],
                         a[5] * a[6] - a[3] * a[8], a[0] * a[8] - a[2] * a[6], a[2] * a[3] - a[0] * a[5],
                         a[3] * a[7] - a[4] * a[6], a[1] * a[6] - a[0] * a[7], a[0] * a[4] - a[1] * a[3]]
                    det = a[0] * J[0] + a[1] * J[3] + a[2] * J[6]
                    cr = [(J[3 * i] * bf[0] + J[3 * i + 1] * bf[1] + J[3 * i + 2] * bf[2]) / det for i in range(3)]
                for j in range(n):
                    assert x[j].lo >= cr[j].lo and x[j].hi <= cr[j].hi
                    if x[j].width() < 0.9 * cr[j].width():
                        improved += 1
        assert improved > 200, improved


class TestBatchSolveErrstate:
    def test_singular_batch_invalid(self):
        bufs = [np.array([1.0]), np.array([1.0]), np.array([2.0]), np.array([2.0]),
                np.array([2.0]), np.array([2.0]), np.array([4.0]), np.array([4.0]),
                np.array([1.0]), np.array([1.0]), np.array([1.0]), np.array([1.0])]
        with errstate(invalid="ignore"):
            out = batch_solve2x2(*bufs)
        assert len(out) == 4 and all(math.isnan(o[0]) for o in out)
        with errstate(invalid="raise"):
            with pytest.raises(FloatingPointError):
                batch_solve2x2(*bufs)
