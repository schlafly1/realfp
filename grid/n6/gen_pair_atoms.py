#!/usr/bin/env python3
"""gen_pair_atoms.py OUT.lean [--exact] [--ord N] [--ns NAME]  (DRAFT, N=6 minimal build)

The 15 pair-table witness atoms (6 vin + 9 cross with the arc test) as a realfp List GAtom in the
variables (a, b, z) = (var 0, var 1, var 2), conventions of rig/ptrig.py:
A = Rz(a) T at the pole, B = Ry(z) Rz(b + pi) T, T the equilateral triangle of circumradius
R(theta_t) with vertices (sin R cos 2 pi m/3, sin R sin 2 pi m/3, cos R), theta_t = binary64 1.6755200602185005.
Atom: 2^-40 <= e.
  vin: e = min over the 3 edges of N.V (N = rotated inward edge normal = cross of the edge's vertices);
  cross (edge i of A, edge j of B): e = min(-s1, -s2, h), s1 = (NA_i.q1)(NA_i.q2), s2 = (NB_j.p1)(NB_j.p2),
    h = (NB_j.(p1 - p2))(NA_i.(q2 - q1)) (gen_sphtri's arc test up to the positive factor (1+p1.p2)(1+q1.q2)).
  min(x, y) = (x + y - |x - y|)/2.
Constants: default = the binary64 values of sin R, cos R, sqrt(3)/2 as exact rationals (needs the margin
argument of the N=6 review, obligation A). --exact: exact IExpr constants (sin/cos of
R = acos(1/(tan(pi/3) tan(theta_t/2))), sqrt 3 / 2), enclosed by the checker at every leaf.
Shared subexpressions are emitted as separate defs (rotated vertices and normals), so the file is small;
the IExpr values are the same as without sharing."""
import sys, math
from fractions import Fraction as F
args = sys.argv[1:]; out = args[0]
EXACT = '--exact' in args
ORD = int(args[args.index('--ord') + 1]) if '--ord' in args else 1
NS = args[args.index('--ns') + 1] if '--ns' in args else 'RealFP.N6.PairTab'
TH = 1.6755200602185005
R = math.acos(1 / math.tan(math.pi / 3) / math.tan(TH / 2))
class X:
    def __init__(s, t=None, c=None): s.t, s.c = t, c
    def L(s):
        if s.c is not None: return '(.rat (%d / %d))' % (s.c.numerator, s.c.denominator)
        return s.t
def K(x): return X(c=F(x))
def var(i): return X('(.var %d)' % i)
def add(a, b):
    if a.c is not None and b.c is not None: return K(a.c + b.c)
    if a.c == 0: return b
    if b.c == 0: return a
    return X('(.add %s %s)' % (a.L(), b.L()))
def neg(a): return K(-a.c) if a.c is not None else X('(.neg %s)' % a.L())
def sub(a, b):
    if a.c is not None and b.c is not None: return K(a.c - b.c)
    if b.c == 0: return a
    if a.c == 0: return neg(b)
    return X('(.sub %s %s)' % (a.L(), b.L()))
def mul(a, b):
    if a.c is not None and b.c is not None: return K(a.c * b.c)
    if a.c == 0 or b.c == 0: return K(0)
    if a.c == 1: return b
    if b.c == 1: return a
    if a.c == -1: return neg(b)
    if b.c == -1: return neg(a)
    return X('(.mul %s %s)' % (a.L(), b.L()))
def un(f, a): return X('(.%s %s)' % (f, a.L()))
def min2(a, b): return mul(sub(add(a, b), un('abs', sub(a, b))), K(F(1, 2)))
def minl(xs):
    r = xs[0]
    for x in xs[1:]: r = min2(r, x)
    return r
def dot(u, v): return add(add(mul(u[0], v[0]), mul(u[1], v[1])), mul(u[2], v[2]))
def vsub(u, v): return [sub(u[i], v[i]) for i in range(3)]
def crs(u, v): return [sub(mul(u[1], v[2]), mul(u[2], v[1])), sub(mul(u[2], v[0]), mul(u[0], v[2])), sub(mul(u[0], v[1]), mul(u[1], v[0]))]
defs = []
def name(n, x):
    if x.c is not None: return x
    defs.append((n, x.L())); return X(n)
if EXACT:
    th = K(F(TH)); pi = X('.pi')
    Rx = un('acos', X('(.inv %s)' % mul(un('tan', mul(pi, K(F(1, 3)))), un('tan', mul(th, K(F(1, 2))))).L()))
    sR = name('sR', un('sin', Rx)); cR = name('cR', un('cos', Rx)); s3 = name('s3', mul(un('sqrt', K(3)), K(F(1, 2))))
else:
    sR, cR, s3 = K(math.sin(R)), K(math.cos(R)), K(math.sqrt(3) / 2)
cs = [(K(1), K(0)), (K(F(-1, 2)), s3), (K(F(-1, 2)), neg(s3))]
loc = [[mul(sR, c), mul(sR, s), cR] for c, s in cs]
nl = [crs(loc[m], loc[(m + 1) % 3]) for m in range(3)]
if EXACT: nl = [[name('nl%d%s' % (m, 'xyz'[k]), nl[m][k]) for k in range(3)] for m in range(3)]
a, b, z = var(0), var(1), var(2)
ca, sa, cb, sb, cz, sz = un('cos', a), un('sin', a), un('cos', b), un('sin', b), un('cos', z), un('sin', z)
def rotA(v):
    x, y, w = v
    return [sub(mul(ca, x), mul(sa, y)), add(mul(sa, x), mul(ca, y)), w]
def rotB(v):
    x, y, w = v
    X1 = add(neg(mul(cb, x)), mul(sb, y)); Y1 = sub(neg(mul(sb, x)), mul(cb, y))
    return [add(mul(cz, X1), mul(sz, w)), Y1, sub(mul(cz, w), mul(sz, X1))]
def named(p, vs): return [[name('%s%d%s' % (p, m, 'xyz'[k]), v[k]) for k in range(3)] for m, v in enumerate(vs)]
VA = named('vA', [rotA(v) for v in loc]); NA = named('nA', [rotA(n) for n in nl])
VB = named('vB', [rotB(v) for v in loc]); NB = named('nB', [rotB(n) for n in nl])
atoms = []
for q in range(3): atoms.append(('vinB%dA' % q, minl([dot(NA[m], VB[q]) for m in range(3)])))
for q in range(3): atoms.append(('vinA%dB' % q, minl([dot(NB[m], VA[q]) for m in range(3)])))
for i in range(3):
    p1, p2 = VA[i], VA[(i + 1) % 3]
    for j in range(3):
        q1, q2 = VB[j], VB[(j + 1) % 3]
        s1 = mul(dot(NA[i], q1), dot(NA[i], q2)); s2 = mul(dot(NB[j], p1), dot(NB[j], p2))
        h = mul(dot(NB[j], vsub(p1, p2)), dot(NA[i], vsub(q2, q1)))
        atoms.append(('crossA%dB%d' % (i, j), minl([neg(s1), neg(s2), h])))
with open(out, 'w') as f:
    f.write('import RealFPGridNative\n\n/-! Generated by grid/n6/gen_pair_atoms.py%s (DRAFT): the 15 pair-table witness atoms\n(%s) in (a, b, z) = vars 0, 1, 2. -/\n\nopen Interval64 Interval64.KF RealFP.Grid\n\nnamespace %s\n\n' % (' --exact' if EXACT else '', ', '.join(n for n, _ in atoms), NS))
    for n, t in defs: f.write('def %s : IExpr := %s\n' % (n, t))
    for n, e in atoms: f.write('def %s : IExpr := %s\n' % (n, e.L()))
    f.write('\n/-- The witness atoms qs: 2^-40 <= e, ord %d. -/\ndef qs : List GAtom := [%s]\n\nend %s\n' % (ORD, ', '.join('{ e := %s, upper := false, c := 1 / 2 ^ 40, ord := %d }' % (n, ORD) for n, _ in atoms), NS))
print(len(atoms), 'atoms,', len(defs), 'shared defs; R =', R)
