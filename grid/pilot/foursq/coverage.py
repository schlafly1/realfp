# Search for gauge points where none of the 59 witness-free atoms holds (max atom < 0).
# Such a point is either a packing (impossible: R_opt(4) < RT) or an overlap the fixed test
# points (vertices, centre midpoints) miss; near it the format-4 disjunction cannot be closed.
import numpy as np, io, contextlib, sys, os, importlib.util
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 7
with contextlib.redirect_stdout(io.StringIO()):
    spec = importlib.util.spec_from_file_location('san', os.path.join(os.path.dirname(__file__) or '.', 'sanity.py'))
    san = importlib.util.module_from_spec(spec); spec.loader.exec_module(san)
fs, lo, hi = san.fs, san.lo, san.hi
def worst(X):   # X: (9, n) -> max over atoms
    return np.max(np.stack([np.broadcast_to(f(*X), X.shape[1:]) for f in fs]), axis=0)
rng = np.random.default_rng(seed)
N = 200000
best = []
for it in range(10):
    X = lo[:, None] + (hi - lo)[:, None] * rng.random((9, N))
    w = worst(X); k = np.argsort(w)[:20]; best += [(w[i], X[:, i]) for i in k]
best.sort(key=lambda t: t[0])
print('random min of max-atom:', best[0][0], ' points with max-atom<0 among 2e6:', sum(1 for b in best if b[0] < 0))
res = []
for w0, x in best[:20]:
    s = (hi - lo) * 0.05
    for _ in range(300):
        Y = np.clip(x[:, None] + s[:, None] * rng.standard_normal((9, 400)), lo[:, None], hi[:, None])
        wy = worst(Y); j = np.argmin(wy)
        if wy[j] < w0: w0, x = wy[j], Y[:, j]
        else: s *= 0.9
    res.append((w0, x))
res.sort(key=lambda t: t[0])
for w0, x in res[:5]: print('%.6f' % w0, np.array2string(x, precision=5))
