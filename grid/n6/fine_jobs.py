#!/usr/bin/env python3
"""fine_jobs.py REFINE --qs QS.problem --recs K0:K1 -o JOBS [--bin realfp-grid] [--threads K] [--work DIR]   (DRAFT, wip-n6-fine)

Per-fine-cell format-4c jobs for a realfp-grid-refine 1 file: record k (line 'C i j e0..e15', a-major) has fine cells
(sub*i + a, sub*j + b), entry e[a*sub + b]; the job box is cellI(fine ax0, sub*i+a) x cellI(fine ax1, sub*j+b) x [zlo, e]
(realfp-grid batch, sr = 1, on the qs witness problem). Vacuous cells (e <= zlo) get '-'.
Output: realfp-grid-finejobs 1 / draft 1 / refine <body sha> / qs <fnv> / sr 1 / recs K0 K1, then 'c k j0 .. j(sub^2-1)'."""
import argparse, hashlib, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from n6ref import bits, unbits, cell_box
from tab import fnv64, qs_template

def read_refine(path):
    raw = open(path, 'rb').read(); k = raw.rindex(b'# sha256 ')
    body = raw[:k]; dig = hashlib.sha256(body).hexdigest()
    if raw[k:].decode().split()[2] != dig: raise SystemExit(path + ': sha256 mismatch')
    R = {'sha': dig, 'axes': [], 'recs': []}
    for s in body.decode().split('\n'):
        w = s.split()
        if not w: continue
        if w[0] == 'C': R['recs'].append((int(w[1]), int(w[2]), w[3]))
        elif w[0] == 'axis': R['axes'].append((int(w[1]), unbits(w[2]), unbits(w[3])))
        elif w[0] in ('sub', 'cells'): R[w[0]] = int(w[1])
        elif w[0] in ('zlo', 'qs', 'base'): R[w[0]] = w[1]
    assert len(R['recs']) == R['cells']
    return R

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('refine'); ap.add_argument('--qs', required=True); ap.add_argument('--recs', required=True)
    ap.add_argument('-o', required=True); ap.add_argument('--bin', default='realfp-grid'); ap.add_argument('--threads', type=int, default=1)
    ap.add_argument('--work'); ap.add_argument('--chunk', type=int, default=4000)
    a = ap.parse_args()
    R = read_refine(a.refine); sub = R['sub']; zlo = unbits(R['zlo'])
    qraw = open(a.qs, 'rb').read()
    if fnv64(qraw) != R['qs']: raise SystemExit('qs fnv mismatch')
    tmpl, bi = qs_template(a.qs)
    (_, hlo0, hhi0), (_, hlo1, hhi1) = R['axes']
    k0, k1 = map(int, a.recs.split(':')); k1 = min(k1, len(R['recs']))
    work = a.work or tempfile.mkdtemp(prefix='finejobs_'); os.makedirs(work, exist_ok=True)
    todo = []
    for k in range(k0, k1):
        i, j, e = R['recs'][k]
        for t in range(sub * sub):
            L = unbits(e[16 * t:16 * t + 16])
            if zlo < L: todo.append((k, t, sub * i + t // sub, sub * j + t % sub, L))
    K = max(1, a.threads); job = {}; fails = []
    for c0 in range(0, len(todo), a.chunk):
        cells = []
        for (k, t, I, J, L) in todo[c0:c0 + a.chunk]:
            box = cell_box(I, J, hlo0, hhi0, hlo1, hhi1, zlo, L)
            U = list(tmpl)
            for q in range(3): U[bi[q]] = 'box %s %s' % (bits(box[q][0]), bits(box[q][1]))
            pf = os.path.join(work, 'f_%d_%d.prob' % (k, t))
            open(pf, 'w').write('\n'.join(U)); cells.append((k, t, pf, pf[:-5] + '.cert'))
        procs = []
        for s_ in range(K):
            lst = os.path.join(work, 'list%d.txt' % s_)
            with open(lst, 'w') as f:
                for (_, _, pf, c) in cells[s_::K]: f.write('%s %s\n' % (pf, c))
            procs.append(subprocess.Popen([a.bin, 'batch', lst, '--threads', '1'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL))
        for pr in procs: pr.wait()
        for (k, t, pf, c) in cells:
            try: job[(k, t)] = [x for x in open(c).read().split('\n') if x and not x.startswith('#')][0]
            except Exception: fails.append((k, t))
            for f in (pf, c, c + '.sha256'):
                if os.path.exists(f): os.remove(f)
    for s_ in range(K):
        lst = os.path.join(work, 'list%d.txt' % s_)
        if os.path.exists(lst): os.remove(lst)
    if fails:
        print('FAILED cells:', ' '.join('%d/%d' % f for f in fails[:50]), file=sys.stderr); raise SystemExit(1)
    out = ['realfp-grid-finejobs 1', 'draft 1', 'refine ' + R['sha'], 'qs ' + R['qs'], 'sr 1', 'recs %d %d' % (k0, k1)]
    for k in range(k0, k1): out.append('c %d ' % k + ' '.join(job.get((k, t), '-') for t in range(sub * sub)))
    body = ('\n'.join(out) + '\n').encode()
    open(a.o, 'wb').write(body + ('# sha256 %s\n' % hashlib.sha256(body).hexdigest()).encode())
    print('%s: recs %d..%d, %d jobs, %d vacuous' % (a.o, k0, k1, len(job), (k1 - k0) * sub * sub - len(job)))

if __name__ == '__main__': main()
