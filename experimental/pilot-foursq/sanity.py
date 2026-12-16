# compare the generated atom expressions with an independent numpy computation of the geometry
import re, numpy as np, importlib.util, io, contextlib, sys
src = open(__import__('os').path.join(__import__('os').path.dirname(__file__) or '.', 'FourSq.lean')).read()
body = src[src.index('\n    ', src.index('example')) :src.index(':= by')]
atoms = [a.strip() for a in body.split(' ∨\n')]
RT = 4834344090189339 / 4503599627370496
def tr(a):
    a = a.replace('(4834344090189339 / 4503599627370496 : ℝ)', repr(RT)).replace('(1 / 2 ^ 40 : ℝ)', '0.0')
    a = re.sub(r'Real\.(sin|cos) ([0-9.]+|\w+)', r'np.\1(\2)', a)
    # |x| -> abs(x): replace balanced | ... |
    out = ''; st = []
    i = 0
    while i < len(a):
        if a[i] == '|':
            # opening if previous non-space char is '(' or operator or start
            prev = out.rstrip()[-1:] if out.rstrip() else '('
            if prev in '(+-*' : out += 'abs('
            else: out += ')'
        else: out += a[i]
        i += 1
    l, r = out.split(' ≤ ', 1)
    return f'({r}) - ({l})'
fs = [eval('lambda t1,p0,p1,t2,f2,p2,t3,f3,p3: ' + tr(a)) for a in atoms]
def Rz(a): c, s = np.cos(a), np.sin(a); return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])
def Ry(a): c, s = np.cos(a), np.sin(a); return np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])
def frames(x):
    t1,p0,p1,t2,f2,p2,t3,f3,p3 = x
    return [Rz(p0), Ry(t1)@Rz(p1), Rz(f2)@Ry(t2)@Rz(p2), Rz(f3)@Ry(t3)@Rz(p3)]
sR, cR = np.sin(RT), np.cos(RT)
V = [np.array([sR*np.cos(m*np.pi/2), sR*np.sin(m*np.pi/2), cR]) for m in range(4)]
def inside(F, p):   # strictly inside the spherical square: p . N_e > 0 for its 4 inward edge normals
    W = [F@v for v in V]
    return min(np.dot(p, np.cross(W[m], W[(m+1)%4])) for m in range(4))
rng = np.random.default_rng(1)
lo = np.array([1.8320749, 0, 0, 1.8320749, 0, 0, 1.8320749, 0, 0]); hi = np.array([1.9106332, np.pi/2, np.pi/2, np.pi, np.pi, np.pi/2, np.pi, 2*np.pi, np.pi/2])
bad = 0
for _ in range(2000):
    x = lo + (hi - lo) * rng.random(9)
    F = frames(x); c = [f[:, 2] for f in F]
    ref = []
    for (i, j) in [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]: ref.append(np.dot(c[i], c[j]) - np.cos(x[0]))
    for i in range(4):
        for j in range(i+1, 4):
            p = c[i] + c[j]; ref.append(min(inside(F[i], p), inside(F[j], p)))
    for i in range(4):
        for j in range(4):
            if i == j: continue
            for m in range(4): ref.append(inside(F[j], F[i]@V[m]))
    got = [f(*x) for f in fs]
    for k, (g, r) in enumerate(zip(got, ref)):
        if (g > 1e-12) != (r > 1e-12) and min(abs(g), abs(r)) > 1e-9: bad += 1; print('sign mismatch atom', k, g, r)
print('atoms', len(fs), 'sign mismatches', bad)
# fraction of random points where some atom holds (should be ~1 if the claim is right)
