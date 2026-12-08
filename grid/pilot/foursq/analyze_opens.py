# Widths and sampled true margins of pass-2 root boxes (input: "pass index open secs depth <18 hex>" per line, from the chunk files).
import numpy as np, struct, sys, io, contextlib, importlib.util, collections
spec = importlib.util.spec_from_file_location('san', __import__('os').path.join(__import__('os').path.dirname(__file__) or '.', 'sanity.py'))
with contextlib.redirect_stdout(io.StringIO()):
    san = importlib.util.module_from_spec(spec); spec.loader.exec_module(san)
fs = san.fs
b2f = lambda h: struct.unpack('<d', struct.pack('<Q', int(h, 16)))[0]
# problem var order v0..v8 = t2,t1,t3,f2,f3,p0,p1,p2,p3 ; fs takes t1,p0,p1,t2,f2,p2,t3,f3,p3
perm = [1, 5, 6, 0, 3, 7, 2, 4, 8]
def worst(X): return np.max(np.stack([np.broadcast_to(f(*X), X.shape[1:]) for f in fs]), axis=0)
rng = np.random.default_rng(0)
rows = [l.split() for l in open(sys.argv[1] if len(sys.argv) > 1 else 'roots12.tsv')]
P2 = [r for r in rows if r[0] == '2']
opn = [r for r in P2 if int(r[2]) > 0]; cl = [r for r in P2 if int(r[2]) == 0]
def stats(rs, tag):
    W, M = [], []
    for r in rs[:300]:
        h = r[5:]; lo = np.array([b2f(h[2*k]) for k in range(9)]); hi = np.array([b2f(h[2*k+1]) for k in range(9)])
        W.append(hi - lo)
        X = lo[:, None] + (hi - lo)[:, None] * rng.random((9, 2000))
        M.append(worst(X[perm]).min())
    W = np.array(W); M = np.array(M)
    print(tag, len(rs), 'median widths', np.array2string(np.median(W, 0), precision=4), 'depth', collections.Counter(int(r[4]) for r in rs).most_common(3))
    print('   sampled min max-atom in box: min %.4f median %.4f' % (M.min(), np.median(M)))
    return lo
stats(opn, 'pass2 roots with opens'); stats(cl, 'pass2 roots closed   ')
lo = np.array([1.8320749, 0, 0, 1.8320749, 0, 0, 1.8320749, 0, 0])
c = collections.Counter()
for r in opn:
    h = r[5:]; m = [(b2f(h[2*k]) + b2f(h[2*k+1]))/2 for k in range(9)]
    c[tuple(round(x, 1) for x in m[:3])] += 1
print('open-root centres (t2,t1,t3) top:', c.most_common(8))
