#!/usr/bin/env python3
"""Overlap atoms for spherical triangles as realfp format-4 disjuncts (docs/N6Prep.md, item 6).

Every atom is one inequality `δ ≤ e` (min of several terms written with |·|, so a conjunction is
one atom), and each atom implies that the interiors of the two triangles intersect:

  vin(P, Q, m)   vertex m of P is strictly inside Q: det(q_k, q_k+1, p_m) > 0 for the 3 edges of Q
  cin(P, Q)      the centre of P is strictly inside Q (needed when the triangles nearly coincide)
  cross(P,i,Q,j) edge i of P and edge j of Q cross: the endpoints of each lie strictly on opposite
                 sides of the other's great circle, and (p_i + p_i+1)·(q_j + q_j+1) > 0 (same
                 hemisphere, which rules out the antipodal intersection of the two great circles)

Triangles are equilateral with circumradius ρ (an angle), vertices counter-clockwise seen from
outside; triangle k has the frame F_k = Rz(φ_k) Ry(θ_k) Rz(ψ_k) (centre F_k e₃). The separating
great-circle form (the converse direction: two triangles are disjoint) is
`δ ≤ min_m det(p_i, p_i+1, q_m)` reversed in sign, one atom per edge of either triangle; it is not
needed for an overlap (impossibility) proof and is only printed with --separate.

usage:
  gen_sphtri.py pair [--rho R] [--thmax T] [--kernel]  Lean example: triangle A fixed at the
      north pole (spin 0), triangle B with θ ∈ [0, T], φ, ψ ∈ [0, 2π/3]; proves that some
      overlap atom holds (A and B overlap whenever their centres are closer than T)
  gen_sphtri.py count N      atoms of the all-pairs overlap disjunction for N triangles
  gen_sphtri.py check        numpy check of the atoms (sampled; independent overlap test)
  options: --witness (add the atom "midpoint of the centres inside both"), --no-hemi (drop the
      hemisphere term of the crossing atoms: only when the caller proves it separately, e.g.
      all vertices within π/2 of each other)
Output of `pair` on stdout. Exact constants: cos(2π/3) = -1/2, sin(2π/3) = √3/2."""
import sys, math

# ---------- a tiny expression type: renders as Lean (ℝ) and evaluates with floats ----------
class E:
    def __init__(s, lean, ev): s.lean, s.ev = lean, ev
    def __add__(a, b): b = lift(b); return E(f'({a.lean} + {b.lean})', lambda v: a.ev(v) + b.ev(v))
    def __sub__(a, b): b = lift(b); return E(f'({a.lean} - {b.lean})', lambda v: a.ev(v) - b.ev(v))
    def __mul__(a, b): b = lift(b); return E(f'({a.lean} * {b.lean})', lambda v: a.ev(v) * b.ev(v))
    def __neg__(a): return E(f'(-{a.lean})', lambda v: -a.ev(v))
def lift(x): return x if isinstance(x, E) else num(x)
def num(q):
    from fractions import Fraction
    q = Fraction(q)
    if q.denominator == 1: return E(f'({q.numerator} : ℝ)', lambda v, q=q: float(q))
    return E(f'(({q.numerator} : ℝ) / {q.denominator})', lambda v, q=q: float(q))
def var(n): return E(n, lambda v, n=n: v[n])
def sin(a): return E(f'Real.sin {a.lean}', lambda v: math.sin(a.ev(v)))
def cos(a): return E(f'Real.cos {a.lean}', lambda v: math.cos(a.ev(v)))
def absE(a): return E(f'|{a.lean}|', lambda v: abs(a.ev(v)))
SQ3H = E('(Real.sqrt 3 / 2)', lambda v: math.sqrt(3) / 2)
def min2(a, b): return (a + b - absE(a - b)) * num('1/2')
def minl(xs):
    r = xs[0]
    for x in xs[1:]: r = min2(r, x)
    return r
ZERO, ONE = num(0), num(1)
def simp_mul(a, b):
    if a is ZERO or b is ZERO: return ZERO
    if a is ONE: return b
    if b is ONE: return a
    return a * b
def simp_add(*xs):
    xs = [x for x in xs if x is not ZERO]
    if not xs: return ZERO
    r = xs[0]
    for x in xs[1:]: r = r + x
    return r

def Rz(a): return [[cos(a), -sin(a), ZERO], [sin(a), cos(a), ZERO], [ZERO, ZERO, ONE]]
def Ry(a): return [[cos(a), ZERO, sin(a)], [ZERO, ONE, ZERO], [-sin(a), ZERO, cos(a)]]
def mm(A, B): return [[simp_add(*[simp_mul(A[i][k], B[k][j]) for k in range(3)]) for j in range(3)] for i in range(3)]
def app(M, x): return [simp_add(*[simp_mul(M[i][k], x[k]) for k in range(3)]) for i in range(3)]
def dot(a, b): return simp_add(*[simp_mul(a[i], b[i]) for i in range(3)])
def cross(a, b): return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
def det(a, b, c): return dot(cross(a, b), c)
def vadd(a, b): return [a[i] + b[i] for i in range(3)]

def local_vertices(rho):
    s, c = sin(rho), cos(rho)
    h = num('-1/2')
    return [[s, ZERO, c], [s * h, s * SQ3H, c], [s * h, -(s * SQ3H), c]]

class Tri:
    def __init__(s, name, frame, rho):
        s.name = name
        s.V = [app(frame, v) for v in local_vertices(rho)]
        s.C = [frame[i][2] for i in range(3)]

def inside(Q, p):
    return [det(Q.V[k], Q.V[(k + 1) % 3], p) for k in range(3)]

HEMI = True       # --no-hemi: drop the hemisphere term of the crossing atoms (when it is known)
WITNESS = False   # --witness: also the fixed witness point "midpoint of the centres in both"

def overlap_atoms(P, Q):
    """(name, e): atom δ ≤ e; e > 0 implies the interiors of P and Q intersect."""
    out = []
    if WITNESS:
        m = vadd(P.C, Q.C)   # the sign of det(·,·,m) does not need |m| = 1
        out.append((f'mid_{P.name}_{Q.name}', minl(inside(P, m) + inside(Q, m))))
    for m in range(3): out.append((f'vin_{P.name}{m}_{Q.name}', minl(inside(Q, P.V[m]))))
    for m in range(3): out.append((f'vin_{Q.name}{m}_{P.name}', minl(inside(P, Q.V[m]))))
    out.append((f'cin_{P.name}_{Q.name}', minl(inside(Q, P.C))))
    out.append((f'cin_{Q.name}_{P.name}', minl(inside(P, Q.C))))
    for i in range(3):
        p1, p2 = P.V[i], P.V[(i + 1) % 3]
        for j in range(3):
            q1, q2 = Q.V[j], Q.V[(j + 1) % 3]
            s1 = det(p1, p2, q1) * det(p1, p2, q2)
            s2 = det(q1, q2, p1) * det(q1, q2, p2)
            hemi = dot(vadd(p1, p2), vadd(q1, q2))
            out.append((f'cross_{P.name}{i}_{Q.name}{j}', minl([-s1, -s2] + ([hemi] if HEMI else []))))
    return out

def separation_atoms(P, Q):
    """the converse: e > 0 implies P and Q are separated by the great circle of one edge"""
    out = []
    for X, Y in ((P, Q), (Q, P)):
        for i in range(3):
            a, b = X.V[i], X.V[(i + 1) % 3]
            out.append((f'sep_{X.name}{i}', minl([-det(a, b, q) for q in Y.V])))
    return out

RHO = '1/5'; THMAX = '3/20'; PHMAX = '20944/10000'   # 2π/3 = 2.09439...
DELTA = '(1 / 2 ^ 40 : ℝ)'

def pair_problem(rho, thmax):
    r = num(rho)
    A = Tri('A', [[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE]], r)
    B = Tri('B', mm(mm(Rz(var('φ')), Ry(var('θ'))), Rz(var('ψ'))), r)
    return A, B, overlap_atoms(A, B)

def lean_pair(rho, thmax, kernel):
    A, B, atoms = pair_problem(rho, thmax)
    from fractions import Fraction
    def q(x): x = Fraction(x); return f'({x.numerator} / {x.denominator} : ℝ)'
    body = ' ∨\n    '.join(f'{DELTA} ≤ {e.lean}' for _, e in atoms)
    names = ', '.join(n for n, _ in atoms)
    opts = '(split := widest) (mono := true)' + (' (kernel := true)' if kernel else '')
    return f'''import RealFPGrid
/-! Two spherical triangles (circumradius {rho}): A at the north pole with spin 0, B with centre
angle θ ∈ [0, {thmax}] from A's, azimuth φ and spin ψ in [0, 2π/3] (A's symmetry). Some overlap
atom holds everywhere: {len(atoms)} atoms ({names}). Generated by gen_sphtri.py; see
docs/N6Prep.md. -/
-- the goal is large: the tactic's final simp needs a deeper recursion limit
set_option maxRecDepth 100000 in
theorem sphtri_pair_overlap : ∀ θ ∈ Set.Icc (0 : ℝ) {q(thmax)}, ∀ φ ∈ Set.Icc (0 : ℝ) {q(PHMAX)},
    ∀ ψ ∈ Set.Icc (0 : ℝ) {q(PHMAX)},
    {body} := by
  interval_grid {opts}
'''

# ---------- independent numpy check ----------
def np_check(rho=RHO, thmax=THMAX, n=20000, seed=1):
    import numpy as np
    from fractions import Fraction
    rng = np.random.default_rng(seed)
    A, B, atoms = pair_problem(rho, thmax)
    r = float(Fraction(rho))
    def Rzn(a): c, s = np.cos(a), np.sin(a); return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])
    def Ryn(a): c, s = np.cos(a), np.sin(a); return np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])
    loc = np.array([[np.sin(r) * np.cos(2 * np.pi * m / 3), np.sin(r) * np.sin(2 * np.pi * m / 3), np.cos(r)] for m in range(3)])
    def inside_pts(V, X):   # X: k×3 points; V: 3 vertices (ccw)
        return np.all([np.einsum('ij,j->i', X, np.cross(V[k], V[(k + 1) % 3])) > 0 for k in range(3)], axis=0)
    def sample_tri(V, k):
        w = rng.dirichlet([1, 1, 1], size=k); X = w @ V
        return X / np.linalg.norm(X, axis=1)[:, None]
    bad_impl = miss = 0; worst = 1e9
    th_hi = float(Fraction(thmax)); ph_hi = float(Fraction(PHMAX))
    for t in range(n):
        v = {'θ': rng.uniform(0, th_hi), 'φ': rng.uniform(0, ph_hi), 'ψ': rng.uniform(0, ph_hi)}
        F = Rzn(v['φ']) @ Ryn(v['θ']) @ Rzn(v['ψ'])
        VA, VB = loc, loc @ F.T
        vals = [e.ev(v) for _, e in atoms]
        # independent overlap test: points of B's interior inside A, or of A's inside B
        ov = inside_pts(VA, sample_tri(VB, 400)).any() or inside_pts(VB, sample_tri(VA, 400)).any()
        if max(vals) > 1e-12 and not ov: bad_impl += 1
        if max(vals) <= 0: miss += 1
        worst = min(worst, max(vals))
    print(f'{n} samples: atom>0 but no sampled overlap: {bad_impl}; no atom > 0: {miss}; '
          f'min over samples of the largest atom: {worst:.3e}')
    return bad_impl == 0 and miss == 0

if __name__ == '__main__':
    a = sys.argv[1:]
    def opt(k, d):
        return a[a.index(k) + 1] if k in a else d
    HEMI = '--no-hemi' not in a
    WITNESS = '--witness' in a
    if not a or a[0] == 'pair':
        print(lean_pair(opt('--rho', RHO), opt('--thmax', THMAX), '--kernel' in a), end='')
    elif a[0] == 'count':
        N = int(a[1]); per = len(overlap_atoms(Tri('A', Rz(var('x')), num(RHO)), Tri('B', Rz(var('y')), num(RHO))))
        pairs = N * (N - 1) // 2
        print(f'{N} triangles: {pairs} pairs × {per} overlap atoms = {pairs * per} atoms '
              f'(C checker limit gridMaxAtoms = 256; GPU check 64)')
    elif a[0] == 'check':
        sys.exit(0 if np_check() else 1)
    else:
        print(__doc__); sys.exit(2)
