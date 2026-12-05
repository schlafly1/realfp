# Sampled trajectories (mpmath Taylor series, 30 digits) from a box of initial conditions, for
# checking wide-box enclosures (docs/ODE.md, Taylor models). Prints the hull of the end points and
# whether every end point lies in a box given as exact rationals.
# usage: sample_reference.py sys w T nrand [box-file ...]
#   end points are cached in ./samples_<sys>_<w>_<T>_<nrand>.json (delete it to recompute).
#   sys in lorenz/vdp/ho; centre (15,15,36) / (2,0) / (1,0); box of side w; 2^n corners + nrand
#   random points (seed 1). box-file: a diag "BOX [(lo, hi), ...]" line (first one is used).
import mpmath as mp, sys, random, itertools, re, json, os
from fractions import Fraction as Fr
mp.mp.dps = 30
def coeffs(sys_, st, N):
    if sys_ == 'lorenz':
        s, r, b = mp.mpf(10), mp.mpf(28), mp.mpf(8) / 3
        X, Y, Z = [st[0]], [st[1]], [st[2]]
        for k in range(N):
            xy = mp.fsum(X[i] * Y[k - i] for i in range(k + 1))
            xz = mp.fsum(X[i] * Z[k - i] for i in range(k + 1))
            X.append(s * (Y[k] - X[k]) / (k + 1)); Y.append((r * X[k] - xz - Y[k]) / (k + 1))
            Z.append((xy - b * Z[k]) / (k + 1))
        return [X, Y, Z]
    if sys_ == 'vdp':
        X, Y = [st[0]], [st[1]]
        for k in range(N):
            xx = [mp.fsum(X[i] * X[j - i] for i in range(j + 1)) for j in range(k + 1)]
            xxy = mp.fsum(xx[i] * Y[k - i] for i in range(k + 1))
            X.append(Y[k] / (k + 1)); Y.append((Y[k] - xxy - X[k]) / (k + 1))
        return [X, Y]
    X, Y = [st[0]], [st[1]]
    for k in range(N):
        X.append(Y[k] / (k + 1)); Y.append(-X[k] / (k + 1))
    return [X, Y]
def flow(sys_, st, T, M=200, N=24):
    h = mp.mpf(1) / M
    for _ in range(int(T * M)):
        st = [mp.fsum(c * h**k for k, c in enumerate(C)) for C in coeffs(sys_, st, N)]
    return st
sys_, w, T, nr = sys.argv[1], Fr(sys.argv[2]), Fr(sys.argv[3]), int(sys.argv[4])
c = {'lorenz': [15, 15, 36], 'vdp': [2, 0], 'ho': [1, 0]}[sys_]
pts = [[ci + s * w / 2 for ci, s in zip(c, sg)] for sg in itertools.product([-1, 1], repeat=len(c))]
random.seed(1)
pts += [[ci + (Fr(random.random()) - Fr(1, 2)) * w for ci in c] for _ in range(nr)]
cache = f"samples_{sys_}_{str(w).replace('/', '_')}_{str(T).replace('/', '_')}_{nr}.json"
if os.path.exists(cache):
    ends = [[mp.mpf(v) for v in e] for e in json.load(open(cache))]
else:
    ends = [flow(sys_, [mp.mpf(p.numerator) / p.denominator for p in P], T) for P in pts]
    json.dump([[mp.nstr(v, 30) for v in e] for e in ends], open(cache, 'w'))
hull = [(min(e[i] for e in ends), max(e[i] for e in ends)) for i in range(len(c))]
print(f"{sys_} w={w} T={T} samples={len(pts)} hull widths", [mp.nstr(b - a, 6) for a, b in hull])
for bf in sys.argv[5:]:
    line = next(l for l in open(bf) if l.startswith('BOX'))
    box = [(Fr(a), Fr(b)) for a, b in re.findall(r"\((-?\d+(?:/\d+)?), (-?\d+(?:/\d+)?)\)", line)]
    tomp = lambda q: mp.mpf(q.numerator) / q.denominator
    ok = all(tomp(lo) <= e[i] <= tomp(hi) for e in ends for i, (lo, hi) in enumerate(box))
    print(bf, "all samples inside box" if ok else "SAMPLE OUTSIDE BOX", "box widths",
          [float(hi - lo) for lo, hi in box])
