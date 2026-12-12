#!/usr/bin/env python3
"""gen_split_vectors.py OUT.txt: test vectors for the sr = 2 split rule (DRAFT).
Each vector: d = 15 N=6-like box (t, psi, sigma per triangle, random sub-boxes, some degenerate, some
equal widths, some NaN weights), depth l, and split_var_w's answer. The weights are the N=6
suggestion (t, sigma: c 1; psi_k: sinmax t_k 1) plus random constant weights in half the vectors."""
import sys, random, math
sys.path.insert(0, __import__('os').path.dirname(__file__))
from n6ref import split_var_w, bits
rnd = random.Random(20261212)
def ws_n6():
    ws = []
    for k in range(5): ws += [('c', 1.0), ('sinmax', 3 * k, 1.0), ('c', 1.0)]
    return ws
vecs = []
for n in range(200):
    box = []
    for k in range(5):
        for (a, b) in [(0.5, math.pi), (0.0, 2 * math.pi), (0.0, 2 * math.pi / 3)]:
            lo = rnd.uniform(a, b); w = rnd.choice([0.0, 2 ** -rnd.randint(1, 30), rnd.uniform(0, b - a)])
            box.append((lo, lo + w))
    if n % 7 == 0:   # ties
        for i in range(15): box[i] = (box[i][0], box[i][0] + 0.125)
    ws = ws_n6()
    if n % 2 == 1:
        ws = [('c', rnd.choice([1.0, 0.5, 3.0, 2 ** -20, float('nan')])) if rnd.random() < 0.5 else w for w in ws]
    l = rnd.randint(0, 300)
    vecs.append((box, ws, l, split_var_w(box, l, ws)))
with open(sys.argv[1], 'w') as f:
    for box, ws, l, e in vecs:
        f.write('%d %d %s %s\n' % (l, e, ' '.join('%s %s' % (bits(lo), bits(hi)) for lo, hi in box), ' '.join(('c %s' % bits(w[1])) if w[0] == 'c' else ('s %d %s' % (w[1], bits(w[2]))) for w in ws)))
print(len(vecs), 'vectors; answer histogram', sorted(__import__('collections').Counter(v[3] for v in vecs).items()))
