#!/usr/bin/env python3
"""Overlap atoms for spherical triangles as realfp format-4 disjuncts (docs/N6Prep.md, item 6).

Every atom is one inequality `δ ≤ e` (min of several terms written with |·|, so a conjunction is
one atom), and each atom implies that the interiors of the two triangles intersect:

  vin(P, Q, m)   vertex m of P is strictly inside Q: det(q_k, q_k+1, p_m) > 0 for the 3 edges of Q
  cin(P, Q)      the centre of P is strictly inside Q (needed when the triangles nearly coincide)
  cross(P,i,Q,j) edge i of P and edge j of Q cross: the endpoints of each lie strictly on opposite
                 sides of the other's great circle, and (X·(p_i + p_i+1))·(X·(q_j + q_j+1)) > 0 with
                 X = (p_i × p_i+1) × (q_j × q_j+1), the crossing point of the two great circles: X or
                 −X then lies on both arcs, so the edges cross (arc test, sound for edges < 180°).
                 The earlier term (p_i + p_i+1)·(q_j + q_j+1) > 0 (same hemisphere) is sound only for
                 edges ≤ 90°; it is kept only for comparison (--old-hemi).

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
  gen_sphtri.py check [--edges 60,90,95.4,110] [--n 20000] [--old-hemi]   soundness + coverage
      against an independent separating-axis overlap test, random pairs per edge length
  options: --witness (add the atom "midpoint of the centres inside both"), --no-hemi (drop the
      antipodal term of the crossing atoms: only when the caller proves it separately, e.g.
      all vertices within π/2 of each other), --old-hemi (the old hemisphere term, unsound for
      edges > 90°; for comparison only)
check exits nonzero if any false overlap claim is found.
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

def simp_sub(a, b):
    if b is ZERO: return a
    if a is ZERO: return -b
    return a - b

def Rz(a): return [[cos(a), -sin(a), ZERO], [sin(a), cos(a), ZERO], [ZERO, ZERO, ONE]]
def Ry(a): return [[cos(a), ZERO, sin(a)], [ZERO, ONE, ZERO], [-sin(a), ZERO, cos(a)]]
def mm(A, B): return [[simp_add(*[simp_mul(A[i][k], B[k][j]) for k in range(3)]) for j in range(3)] for i in range(3)]
def app(M, x): return [simp_add(*[simp_mul(M[i][k], x[k]) for k in range(3)]) for i in range(3)]
def dot(a, b): return simp_add(*[simp_mul(a[i], b[i]) for i in range(3)])
def cross(a, b): return [simp_sub(simp_mul(a[1], b[2]), simp_mul(a[2], b[1])), simp_sub(simp_mul(a[2], b[0]), simp_mul(a[0], b[2])), simp_sub(simp_mul(a[0], b[1]), simp_mul(a[1], b[0]))]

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

HEMI = True       # arc test (default); False: --no-hemi (drop the term); 'old': --old-hemi (unsound > 90°)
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
            if HEMI == 'old':
                # old term (p_i + p_i+1)·(q_j + q_j+1): sound only for edges ≤ 90° (see README)
                h = dot(vadd(p1, p2), vadd(q1, q2))
            else:
                # arc test: X = (p_i × p_i+1) × (q_j × q_j+1) is a crossing point of the two great
                # circles; (X·(p_i + p_i+1))·(X·(q_j + q_j+1)) > 0 iff X or −X lies on both arcs
                # X·m = det(p_i, p_i+1, q_j+1)·(q_j·m) − det(p_i, p_i+1, q_j)·(q_j+1·m)
                #     = det(q_j, q_j+1, p_i)·(p_i+1·m) − det(q_j, q_j+1, p_i+1)·(p_i·m)
                # (both equal det(p_i × p_i+1, q_j × q_j+1, m)); the second form for P's midpoint,
                # the first for Q's, so that the constant vertices of a fixed triangle simplify
                mp, mq = vadd(p1, p2), vadd(q1, q2)
                xp = simp_sub(det(q1, q2, p1) * dot(p2, mp), det(q1, q2, p2) * dot(p1, mp))
                xq = simp_sub(det(p1, p2, q2) * dot(q1, mq), det(p1, p2, q1) * dot(q2, mq))
                h = xp * xq
            out.append((f'cross_{P.name}{i}_{Q.name}{j}', minl([-s1, -s2] + ([h] if HEMI else []))))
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
-- the goal is large: the tactic's final simp needs a deeper recursion limit, and with the
-- arc-test crossing atoms (about 640 kB of goal) elaboration needs more heartbeats
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sphtri_pair_overlap : ∀ θ ∈ Set.Icc (0 : ℝ) {q(thmax)}, ∀ φ ∈ Set.Icc (0 : ℝ) {q(PHMAX)},
    ∀ ψ ∈ Set.Icc (0 : ℝ) {q(PHMAX)},
    {body} := by
  interval_grid {opts}
'''

# ---------- independent numpy check ----------
def pair_check(rho=RHO, thmax=THMAX, n=20000, seed=1):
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
    print(f'pair example (ρ {rho}, θ ≤ {thmax}): {n} samples: atom > 0 but no sampled overlap: {bad_impl}; '
          f'no atom > 0: {miss}; min over samples of the largest atom: {worst:.3e}')
    return bad_impl == 0 and miss == 0


def rho_for_edge(edge_deg):
    """circumradius ρ (rad) of the equilateral spherical triangle with edge `edge_deg` (deg):
    cos(edge) = cos²ρ − sin²ρ/2, so cos²ρ = (2 cos(edge) + 1)/3 (edges < 120°)."""
    c2 = (2 * math.cos(math.radians(edge_deg)) + 1) / 3
    if c2 <= 0: raise ValueError(f'edge {edge_deg}°: no equilateral spherical triangle (edge < 120°)')
    return math.acos(math.sqrt(c2))

def random_rotations(rng, n):
    """n uniformly random rotation matrices (normalised quaternions)."""
    import numpy as np
    q = rng.normal(size=(n, 4)); q /= np.linalg.norm(q, axis=1)[:, None]
    w, x, y, z = q.T
    return np.stack([np.stack([1 - 2 * (y * y + z * z), 2 * (x * y - z * w), 2 * (x * z + y * w)], -1),
                     np.stack([2 * (x * y + z * w), 1 - 2 * (x * x + z * z), 2 * (y * z - x * w)], -1),
                     np.stack([2 * (x * z - y * w), 2 * (y * z + x * w), 1 - 2 * (x * x + y * y)], -1)], -2)

def sat_overlap(VA, VB, tol=1e-9):
    """Independent overlap test (separating axis for the two convex cones; cf. spheretri.py
    `overlaps`): the open triangles intersect iff no plane through the origin weakly separates
    them. Candidate planes: the 3 + 3 edge planes and the 9 planes spanned by a vertex of each.
    VA, VB: n×3×3 (sample, vertex, xyz). Returns a boolean array."""
    import numpy as np
    def enorm(X): return X / np.maximum(np.linalg.norm(X, axis=-1, keepdims=True), 1e-300)
    def inward(V):
        N = np.cross(V, np.roll(V, -1, axis=1))
        s = np.sign(np.einsum('nki,ni->nk', N, V.sum(1))); s[s == 0] = 1
        return enorm(N) * s[..., None]
    NA, NB = inward(VA), inward(VB)
    sep = np.zeros(len(VA), bool)
    def separates(nrm):
        a = np.einsum('nvi,ni->nv', VA, nrm); b = np.einsum('nvi,ni->nv', VB, nrm)
        return ((a.min(1) >= -tol) & (b.max(1) <= tol)) | ((a.max(1) <= tol) & (b.min(1) >= -tol))
    for k in range(3):
        sep |= separates(NA[:, k]) | separates(NB[:, k])
    for i in range(3):
        for j in range(3):
            n = np.cross(VA[:, i], VB[:, j])
            ok = np.linalg.norm(n, axis=1) > 1e-14
            sep |= ok & separates(enorm(n))
    return ~sep

def atom_arrays(atoms, V):
    """values of the atoms (list of E) with the variable dict V mapping names to n-arrays"""
    import numpy as np
    return np.stack([np.broadcast_to(np.asarray(e.ev(V), float), (len(next(iter(V.values()))),)) for _, e in atoms])

def edge_check(edges=(60, 90, 95.4, 110), n=20000, seed=1, tol=1e-9, near_deg=20, antip_frac=0.25):
    """Soundness and coverage of the overlap atoms for random pairs of equilateral spherical
    triangles, per edge length (B placed by a random rotation), plus near-crossing samples
    (a point of an edge of B within `near_deg` of a point of an edge of A, random spins) and
    antipodal samples (B's centre within `near_deg` of the antipode of A's centre).
    Reports: false claims (an atom > tol but no overlap), coverage (overlaps with no atom > tol;
    overlaps with no atom > 0)."""
    import numpy as np
    from fractions import Fraction
    ok = True
    for e_deg in edges:
        rho = rho_for_edge(e_deg)
        rq = Fraction(rho).limit_denominator(10 ** 12)
        A = Tri('A', [[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE]], num(rq))
        B = Tri('B', [[var(f'r{i}{j}') for j in range(3)] for i in range(3)], num(rq))
        atoms = overlap_atoms(A, B)
        r = float(rq)
        loc = np.array([[math.sin(r) * math.cos(2 * np.pi * m / 3), math.sin(r) * math.sin(2 * np.pi * m / 3), math.cos(r)] for m in range(3)])
        rng = np.random.default_rng(seed)
        # (1) uniform random placements
        R1 = random_rotations(rng, n)
        # (2) near-crossing: edge point of B near an edge point of A
        m2 = n // 2
        def edge_point(V, rng, k):   # random point on a random edge of each triangle (V: k×3×3)
            i = rng.integers(0, 3, k); t = rng.uniform(0.05, 0.95, k)
            p = V[np.arange(k), i]; q = V[np.arange(k), (i + 1) % 3]
            X = (1 - t)[:, None] * p + t[:, None] * q
            return X / np.linalg.norm(X, axis=1)[:, None]
        def frame_to(c, rng, k):   # rotation taking e3 to c (k×3), random spin
            c = c / np.linalg.norm(c, axis=1)[:, None]
            a = np.where(np.abs(c[:, 2:3]) < 0.9, np.array([0., 0., 1.]), np.array([1., 0., 0.]))
            u = np.cross(a, c); u /= np.linalg.norm(u, axis=1)[:, None]
            w = np.cross(c, u)
            psi = rng.uniform(0, 2 * np.pi, k)
            col0 = np.cos(psi)[:, None] * u + np.sin(psi)[:, None] * w
            col1 = -np.sin(psi)[:, None] * u + np.cos(psi)[:, None] * w
            return np.stack([col0, col1, c], -1)
        PA = edge_point(np.broadcast_to(loc, (m2, 3, 3)), rng, m2)
        # direction near PA
        d = rng.normal(size=(m2, 3)); ang = np.radians(near_deg) * np.sqrt(rng.uniform(0, 1, m2))
        d -= np.einsum('ni,ni->n', d, PA)[:, None] * PA; d /= np.linalg.norm(d, axis=1)[:, None]
        PB = np.cos(ang)[:, None] * PA + np.sin(ang)[:, None] * d
        # B = F loc with a point of an edge of B at PB: build F = G H where H puts the local edge
        # point on e3 and G puts e3 on PB
        t = rng.uniform(0.05, 0.95, m2); i = rng.integers(0, 3, m2)
        LB = (1 - t)[:, None] * loc[i] + t[:, None] * loc[(i + 1) % 3]
        H = frame_to(LB, rng, m2)            # H e3 = local edge point
        Gm = frame_to(PB, rng, m2)           # G e3 = PB
        R2 = np.einsum('nij,nkj->nik', Gm, H)  # G H^T
        # (3) antipodal: B's centre near -A's centre
        m3 = int(n * antip_frac)
        d = rng.normal(size=(m3, 3)); ang = np.radians(near_deg) * np.sqrt(rng.uniform(0, 1, m3))
        z = np.array([0., 0., -1.])
        d -= d[:, 2:3] * z; d /= np.maximum(np.linalg.norm(d, axis=1)[:, None], 1e-300)
        CB = np.cos(ang)[:, None] * z + np.sin(ang)[:, None] * d
        R3 = frame_to(CB, rng, m3)
        for label, R in (('random', R1), ('near-crossing', R2), ('antipodal', R3)):
            V = {f'r{i}{j}': R[:, i, j] for i in range(3) for j in range(3)}
            vals = atom_arrays(atoms, V)
            amax = vals.max(0)
            VB = np.einsum('vj,nkj->nvk', loc, R)  # loc @ R^T
            VA = np.broadcast_to(loc, VB.shape)
            ov = sat_overlap(VA, VB, tol=1e-12)
            false = int(((amax > tol) & ~ov).sum())
            n_ov = int(ov.sum())
            miss = int((ov & (amax <= tol)).sum())
            miss0 = int((ov & (amax <= 0)).sum())
            ok &= false == 0
            print(f'edge {e_deg:6.1f}° (ρ {math.degrees(r):6.2f}°) {label:13s} {len(R):6d} pairs: '
                  f'overlaps {n_ov:6d}; false claims {false}; overlaps with no atom > {tol:g}: {miss}; '
                  f'no atom > 0: {miss0}')
    return ok

if __name__ == '__main__':
    a = sys.argv[1:]
    def opt(k, d):
        return a[a.index(k) + 1] if k in a else d
    HEMI = 'old' if '--old-hemi' in a else ('--no-hemi' not in a)
    WITNESS = '--witness' in a
    if not a or a[0] == 'pair':
        print(lean_pair(opt('--rho', RHO), opt('--thmax', THMAX), '--kernel' in a), end='')
    elif a[0] == 'count':
        N = int(a[1]); per = len(overlap_atoms(Tri('A', Rz(var('x')), num(RHO)), Tri('B', Rz(var('y')), num(RHO))))
        pairs = N * (N - 1) // 2
        print(f'{N} triangles: {pairs} pairs × {per} overlap atoms = {pairs * per} atoms '
              f'(C checker limit gridMaxAtoms = 256; GPU check 64)')
    elif a[0] == 'check':
        edges = [float(x) for x in opt('--edges', '60,90,95.4,110').split(',')]
        n = int(opt('--n', '20000'))
        ok = pair_check(n=n)
        ok = edge_check(edges, n, int(opt('--seed', '1'))) and ok
        sys.exit(0 if ok else 1)
    else:
        print(__doc__); sys.exit(2)
