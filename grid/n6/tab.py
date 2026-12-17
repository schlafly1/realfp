#!/usr/bin/env python3
"""Pair-table tools for the N=6 minimal build (DRAFT; N6-draft.md, sphere-packing; realfp history 5caf049, sections 4 and 5).

  tab.py header N [--num 2 --den 3]                     tightest hlo, hhi for N cells of p = pi*num/den
  tab.py make-table NPZ -o TABLE --qs QS.problem [--block B] [--key lower] [--zlo BITS | --zlo-pad 1e-12]
        test fixture: an N x N table from a numpy table (block minima for --block B > 1)
  tab.py check TABLE                                    header check (as TabHdr.ok) and sha256
  tab.py jobs TABLE --qs QS.problem --rows I0:I1 -o JOBS [--bin realfp-grid] [--threads K] [--work DIR]
        per-cell format-4c jobs (realfp-grid batch on the canonical cell boxes, sr = 1)
  tab.py lean TABLE [JOBS...] --module-prefix NAME --qs-def NAME -o DIR [--rows-per-module R]
        Lean modules: NAME/Data.lean (header + L literal), NAME/Rows<i0>.lean (checkTabRows, native_decide)
"""
import argparse, hashlib, math, os, struct, subprocess, sys, tempfile
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from n6ref import bits, unbits, rd, ru, cell_box

PILO = F(unbits('400921fb54442d18')); PIHI = F(unbits('400921fb54442d19'))

def period(num, den):
    return rd(F(rd(PILO * num)) / den), ru(F(ru(PIHI * num)) / den)

def header_vals(n, num, den):
    plo, phi = period(num, den)
    hlo = rd(F(plo) / n)
    while ru(F(hlo) * n) > plo: hlo = math.nextafter(hlo, 0.0)
    while ru(F(math.nextafter(hlo, math.inf)) * n) <= plo: hlo = math.nextafter(hlo, math.inf)
    hhi = ru(F(phi) / n)
    while rd(F(hhi) * n) < phi: hhi = math.nextafter(hhi, math.inf)
    while rd(F(math.nextafter(hhi, 0.0)) * n) >= phi: hhi = math.nextafter(hhi, 0.0)
    return hlo, hhi

def fnv64(data):
    h = 0xcbf29ce484222325
    for b in data: h = ((h ^ b) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    return '%016x' % h

def finite(x): return not (math.isnan(x) or math.isinf(x))

class Table:
    pass

def read_table(path):
    raw = open(path, 'rb').read()
    k = raw.rindex(b'# sha256 ')
    body, trailer = raw[:k], raw[k:].decode().split()
    dig = hashlib.sha256(body).hexdigest()
    if trailer[2] != dig: raise SystemExit('%s: sha256 mismatch' % path)
    T = Table(); T.sha = dig; T.axes = []; T.rows = []
    lines = body.decode().split('\n')
    if lines[0] != 'realfp-grid-table 1' or lines[1] != 'draft 1': raise SystemExit('not a draft-1 table')
    for s in lines[2:]:
        w = s.split()
        if not w: continue
        if w[0] == 'axes': assert w[1] == '2'
        elif w[0] == 'period': T.num, T.den = int(w[1]), int(w[2])
        elif w[0] == 'axis': T.axes.append((int(w[1]), unbits(w[2]), unbits(w[3]), w[2], w[3]))
        elif w[0] == 'zlo': T.zlo = unbits(w[1]); T.zlo_bits = w[1]
        elif w[0] == 'qs': T.qs = w[1]
        elif w[0] == 'cells': T.cells = int(w[1])
        elif w[0] == 'L': T.rows.append(w[1])
        else: raise SystemExit('unknown line ' + w[0])
    (n0, *_), (n1, *_) = T.axes
    assert T.cells == n0 * n1 and len(T.rows) == n0 and all(len(r) == 16 * n1 for r in T.rows)
    T.n0, T.n1 = n0, n1
    return T

def entry(T, i, j): return unbits(T.rows[i][16 * j:16 * j + 16])

def header_ok(T):
    plo, phi = period(T.num, T.den)
    ok = T.num > 0 and T.den > 0 and (2 * T.den) % T.num == 0 and finite(T.zlo)
    for n, hlo, hhi, _, _ in T.axes:
        ok = ok and n > 0 and hlo > 0 and finite(hlo) and finite(hhi)
        ok = ok and ru(F(hlo) * n) <= plo and phi <= rd(F(hhi) * n)
    return ok

def cmd_header(a):
    hlo, hhi = header_vals(a.n, a.num, a.den)
    print('axis %d %s %s' % (a.n, bits(hlo), bits(hhi)))

def cmd_make_table(a):
    import numpy as np
    Z = np.load(a.npz); L = np.asarray(Z[a.key], dtype=np.float64)
    B = a.block
    if B > 1:
        m = L.shape[0] // B
        L = L[:m * B, :m * B].reshape(m, B, m, B).min(axis=(1, 3))
    n = L.shape[0]
    hlo, hhi = header_vals(n, 2, 3)
    if a.zlo: zlo = unbits(a.zlo)
    else: zlo = float(2 * float(Z['r']) - a.zlo_pad)
    qs = fnv64(open(a.qs, 'rb').read())
    out = ['realfp-grid-table 1', 'draft 1', 'axes 2', 'period 2 3',
           'axis %d %s %s' % (n, bits(hlo), bits(hhi)), 'axis %d %s %s' % (n, bits(hlo), bits(hhi)),
           'zlo ' + bits(zlo), 'qs ' + qs, 'cells %d' % (n * n)]
    for i in range(n): out.append('L ' + ''.join(bits(float(x)) for x in L[i]))
    body = ('\n'.join(out) + '\n').encode()
    open(a.o, 'wb').write(body + ('# sha256 %s\n' % hashlib.sha256(body).hexdigest()).encode())
    nv = int((L <= zlo).sum())
    print('%s: %d x %d, zlo %s, %d vacuous cells' % (a.o, n, n, bits(zlo), nv))

def cmd_check(a):
    T = read_table(a.table)
    print('sha256 %s  header %s  n0 %d n1 %d' % (T.sha, 'ok' if header_ok(T) else 'BAD', T.n0, T.n1))

def qs_template(path):
    L = open(path).read().split('\n')
    bi = [k for k, s in enumerate(L) if s.startswith('box ')]
    assert len(bi) == 3, 'qs problem must have 3 box lines'
    return L, bi

def cmd_jobs(a):
    T = read_table(a.table)
    if not header_ok(T): raise SystemExit('header check failed')
    qraw = open(a.qs, 'rb').read()
    if fnv64(qraw) != T.qs: raise SystemExit('qs fnv %s does not match the table (%s)' % (fnv64(qraw), T.qs))
    tmpl, bi = qs_template(a.qs)
    i0, i1 = map(int, a.rows.split(':'))
    (_, hlo0, hhi0, _, _), (_, hlo1, hhi1, _, _) = T.axes
    work = a.work or tempfile.mkdtemp(prefix='tabjobs_')
    os.makedirs(work, exist_ok=True)
    todo = [(i, j) for i in range(i0, i1) for j in range(T.n1) if T.zlo < entry(T, i, j)]
    K = max(1, a.threads); job = {}; fails = []
    for c0 in range(0, len(todo), a.chunk):          # problem files are ~47 KB: write, run, delete per chunk
        cells = []
        for (i, j) in todo[c0:c0 + a.chunk]:
            box = cell_box(i, j, hlo0, hhi0, hlo1, hhi1, T.zlo, entry(T, i, j))
            U = list(tmpl)
            for k in range(3): U[bi[k]] = 'box %s %s' % (bits(box[k][0]), bits(box[k][1]))
            pf = os.path.join(work, 'c_%d_%d.prob' % (i, j))
            open(pf, 'w').write('\n'.join(U)); cells.append((i, j, pf, pf[:-5] + '.cert'))
        procs = []
        for s_ in range(K):
            lst = os.path.join(work, 'list%d.txt' % s_)
            with open(lst, 'w') as f:
                for (_, _, pf, c) in cells[s_::K]: f.write('%s %s\n' % (pf, c))
            procs.append(subprocess.Popen([a.bin, 'batch', lst, '--threads', '1'], stdout=subprocess.DEVNULL,
                                          stderr=subprocess.DEVNULL))
        for pr in procs: pr.wait()
        for (i, j, pf, c) in cells:
            try:
                hx = [t for t in open(c).read().split('\n') if t and not t.startswith('#')]
                job[(i, j)] = hx[0]
            except Exception:
                fails.append((i, j))
            for f in (pf, c, c + '.sha256'):
                if os.path.exists(f): os.remove(f)
    for s_ in range(K):
        lst = os.path.join(work, 'list%d.txt' % s_)
        if os.path.exists(lst): os.remove(lst)
    if not a.work: os.rmdir(work)
    if fails:
        print('FAILED cells (lower L and retry):', ' '.join('%d,%d' % f for f in fails[:50]), file=sys.stderr)
        raise SystemExit(1)
    out = ['realfp-grid-tabjobs 1', 'draft 1', 'table ' + T.sha, 'qs ' + T.qs, 'sr 1', 'rows %d %d' % (i0, i1)]
    for i in range(i0, i1):
        out.append('r %d ' % i + ' '.join(job.get((i, j), '-') for j in range(T.n1)))
    body = ('\n'.join(out) + '\n').encode()
    open(a.o, 'wb').write(body + ('# sha256 %s\n' % hashlib.sha256(body).hexdigest()).encode())
    tot = sum(len(v) for v in job.values())
    print('%s: rows %d..%d, %d jobs, %d hex digits (%.1f per job)' % (a.o, i0, i1, len(job), tot, tot / max(1, len(job))))

def read_jobs(path, T):
    raw = open(path, 'rb').read(); k = raw.rindex(b'# sha256 ')
    if raw[k:].decode().split()[2] != hashlib.sha256(raw[:k]).hexdigest(): raise SystemExit(path + ': sha256 mismatch')
    lines = raw[:k].decode().split('\n')
    assert lines[0] == 'realfp-grid-tabjobs 1' and lines[1] == 'draft 1'
    hd = dict(s.split(' ', 1) for s in lines[2:6])
    if hd['table'] != T.sha: raise SystemExit(path + ': made for another table')
    rows = {}
    for s in lines[6:]:
        w = s.split()
        if w and w[0] == 'r': rows[int(w[1])] = w[2:]
    return rows

def cmd_lean(a):
    T = read_table(a.table)
    P = a.module_prefix; os.makedirs(os.path.join(a.o, P), exist_ok=True)
    (n0, _, _, b0lo, b0hi), (n1, _, _, b1lo, b1hi) = T.axes
    ns = P.replace('/', '.')
    data = ['import RealFPGridX.Tab', '', '/-! Generated by grid/n6/tab.py (DRAFT): table %s. -/' % T.sha, '',
            'namespace %s' % ns, 'open RealFP.Grid', '',
            'def Th : TabHdr :=',
            '  { num := %d, den := %d, ax0 := { n := %d, hlo := 0x%s, hhi := 0x%s }, ax1 := { n := %d, hlo := 0x%s, hhi := 0x%s }, zlo := 0x%s }'
            % (T.num, T.den, n0, b0lo, b0hi, n1, b1lo, b1hi, T.zlo_bits), '',
            'def tabL : String := "%s"' % ''.join(T.rows), '', 'end %s' % ns, '']
    open(os.path.join(a.o, P, 'Data.lean'), 'w').write('\n'.join(data))
    rows = {}
    for jf in a.jobs: rows.update(read_jobs(jf, T))
    ks = sorted(rows); R = a.rows_per_module; mods = []
    k = 0
    while k < len(ks):
        grp = [ks[k]]
        while len(grp) < R and k + len(grp) < len(ks) and ks[k + len(grp)] == grp[-1] + 1: grp.append(ks[k + len(grp)])
        k += len(grp); i0 = grp[0]; name = 'Rows%d' % i0; mods.append((name, i0, len(grp)))
        body = ['import %s.Data' % ns, 'import %s' % a.qs_module, '', 'namespace %s' % ns, 'open RealFP.Grid', '',
                'def rows%d : List String := [' % i0]
        body.append(',\n'.join('  "%s"' % ' '.join(rows[i]) for i in grp) + ']')
        if getattr(a, 'pure', False):   # pure-Lean table check (RealFPGridX/VPureTab.lean); A: the --qs-module's tapes
            body += ['', 'theorem ok%d : RealFP.Grid.VPure.checkTabRowsP %s A Th tabL %d rows%d = true := by native_decide' % (i0, a.qs_def, i0, i0), '',
                     'end %s' % ns, '']
        else:
            body += ['', 'theorem ok%d : checkTabRows %s Th tabL %d rows%d = true := by native_decide' % (i0, a.qs_def, i0, i0), '',
                 'end %s' % ns, '']
        open(os.path.join(a.o, P, name + '.lean'), 'w').write('\n'.join(body))
    print('wrote %s/Data.lean and %d row modules: %s' % (P, len(mods), ' '.join('%s(%d)' % (m[0], m[2]) for m in mods)))

def main():
    ap = argparse.ArgumentParser(); sp = ap.add_subparsers(dest='cmd', required=True)
    p = sp.add_parser('header'); p.add_argument('n', type=int); p.add_argument('--num', type=int, default=2); p.add_argument('--den', type=int, default=3)
    p = sp.add_parser('make-table'); p.add_argument('npz'); p.add_argument('-o', required=True); p.add_argument('--qs', required=True)
    p.add_argument('--block', type=int, default=1); p.add_argument('--key', default='lower'); p.add_argument('--zlo'); p.add_argument('--zlo-pad', type=float, default=1e-12)
    p = sp.add_parser('check'); p.add_argument('table')
    p = sp.add_parser('jobs'); p.add_argument('table'); p.add_argument('--qs', required=True); p.add_argument('--rows', required=True)
    p.add_argument('-o', required=True); p.add_argument('--bin', default='realfp-grid'); p.add_argument('--threads', type=int, default=1); p.add_argument('--work')
    p.add_argument('--chunk', type=int, default=4000)
    p = sp.add_parser('lean'); p.add_argument('table'); p.add_argument('jobs', nargs='*'); p.add_argument('--module-prefix', required=True)
    p.add_argument('--qs-module', required=True); p.add_argument('--qs-def', required=True); p.add_argument('-o', required=True)
    p.add_argument('--rows-per-module', type=int, default=4)
    p.add_argument('--pure', action='store_true', help='row modules use checkTabRowsP QS_DEF A (A from --qs-module, in the module-prefix namespace)')
    a = ap.parse_args()
    {'header': cmd_header, 'make-table': cmd_make_table, 'check': cmd_check, 'jobs': cmd_jobs, 'lean': cmd_lean}[a.cmd](a)

if __name__ == '__main__': main()
