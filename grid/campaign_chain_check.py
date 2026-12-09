#!/usr/bin/env python3
"""Independent cover check of a realfp-grid campaign (docs/Campaign.md), by box geometry.

General-purpose, for any campaign directory. It shares no code with
the tool (grid/src/campaign.cpp) or the Lean generator (grid/campaign_lean.py): it reads the chunk
files, walks each chunk's top tree with the checker's split rule from the recorded root box, and
checks the chain by *box geometry* instead of paths:

  1. config and problem: campaign.cfg's SHA-256 of problem.problem; every chunk's fingerprint;
     every chunk file's trailer (SHA-256 of the body) and sidecar;
  2. pass 0: indices 0..2^depth0-1 once each; the root boxes tile the problem box exactly
     (merging face-adjacent boxes gives exactly the problem box; no duplicates);
  3. each open leaf box of pass p is exactly tiled by pass-(p+1) root boxes, and every pass-(p+1)
     root lies in exactly one open box of pass p;
  4. the last pass has no open leaves;
  5. the journal (informational, never trusted): its last record per chunk agrees with the file's
     SHA-256 and counts.

usage: campaign_chain_check.py DIR [--out chain.json]       exit 0 iff no problems
Needs numpy for passes with many chunks (falls back to plain Python)."""
import glob, hashlib, json, os, struct, sys, zlib

def b2f(n): return struct.unpack('<d', struct.pack('<Q', n))[0]
def f2b(x): return struct.unpack('<Q', struct.pack('<d', x))[0]
def midF(lo, hi): return lo * 0.5 + hi * 0.5


def split_var(d, l, env, sr=0):
    """the checker's split variable on a float box (sr = 1, format 4c: the widest, ties to the
    first in the rotation from l mod d)"""
    i0 = l % d
    if sr == 1:
        best, bw = None, 0.0
        for t in range(d):
            q = (i0 + t) % d
            if env[q][0] < env[q][1]:
                w = env[q][1] - env[q][0]
                if best is None: best, bw = q, w
                elif bw < w: best, bw = q, w
        return i0 if best is None else best
    for t in range(d):
        q = (i0 + t) % d
        if env[q][0] < env[q][1]: return q
    return i0


def problem_head(toks):
    """d, split rule (0 rotate, 1 widest: format 4c, a `splitrule widest` line) and the index of
    the first `box` token of a version-4 problem (no `split` line: campaigns split every variable)"""
    d = int(toks[3]); i = 4; sr = 0
    if toks[i] == 'splitrule':
        if toks[i + 1] not in ('rotate', 'widest'): raise ValueError('bad splitrule')
        sr = 1 if toks[i + 1] == 'widest' else 0; i += 2
    return d, sr, i


def read_sealed(p, problems):
    raw = open(p, 'rb').read()
    i = raw.rfind(b'\n# sha256 ', 0, len(raw) - 1)
    if i < 0:
        problems.append(f'{p}: not sealed'); return raw.decode()
    body, tr = raw[:i + 1], raw[i + 1:].decode().split()
    if len(tr) != 3 or hashlib.sha256(body).hexdigest() != tr[2]:
        problems.append(f'{p}: trailer digest mismatch')
    sc = p + '.sha256'
    if not os.path.exists(sc) or open(sc).read().split()[0] != hashlib.sha256(raw).hexdigest():
        problems.append(f'{p}: sidecar missing or mismatch')
    return raw.decode()


def merge_all(boxes, d):
    cur = list(boxes)
    if len(set(cur)) != len(cur): return cur, 'duplicate boxes'
    for b in cur:
        if any(not (b[2 * k] < b[2 * k + 1]) for k in range(d)): return cur, 'degenerate box'
    changed = True
    while changed and len(cur) > 1:
        changed = False
        for k in range(d):
            groups = {}
            for b in cur: groups.setdefault(b[:2 * k] + b[2 * k + 2:], []).append(b)
            new = []
            for g in groups.values():
                g.sort(key=lambda b: b[2 * k])
                out = [g[0]]
                for b in g[1:]:
                    last = out[-1]
                    if last[2 * k + 1] == b[2 * k]:
                        out[-1] = last[:2 * k + 1] + (b[2 * k + 1],) + last[2 * k + 2:]; changed = True
                    else: out.append(b)
                new.extend(out)
            cur = new
    return cur, None


def main():
    a = sys.argv[1:]
    if not a: print(__doc__); sys.exit(2)
    cdir = a[0]; out = a[a.index('--out') + 1] if '--out' in a else None
    problems, info = [], {}
    cfg = {}
    for l in read_sealed(os.path.join(cdir, 'campaign.cfg'), problems).splitlines():
        if l.startswith('#') or not l.strip(): continue
        k, _, v = l.partition(' '); cfg[k] = v
    ptext = open(os.path.join(cdir, 'problem.problem'), 'rb').read()
    if hashlib.sha256(ptext).hexdigest() != cfg.get('problem_sha256'): problems.append('problem.problem: SHA-256 differs from campaign.cfg')
    toks = [t for l in ptext.decode().splitlines() if not l.startswith('#') for t in l.split()]
    d, sr, b0 = problem_head(toks)
    dom = tuple(b2f(int(toks[b0 + 1 + 3 * j + q], 16)) for j in range(d) for q in (0, 1))
    K = int(cfg['depth0'])

    def walk(top, recs, l, env):
        """open leaf boxes of a chunk (env: list of [lo, hi] floats)"""
        bits = ''.join(f"{int(c, 16):04b}" for c in top)
        pos = [0]; ri = [0]; opens = []; njobs = [0]
        def go(l, env):
            b = bits[pos[0]] if pos[0] < len(bits) else None; pos[0] += 1
            if b is None: raise ValueError('top tree runs past its hex')
            if b == '1':
                i = split_var(d, l, env, sr)
                m = midF(env[i][0], env[i][1])
                if m != m: raise ValueError('NaN split')
                L = [list(x) for x in env]; L[i][1] = m
                R = [list(x) for x in env]; R[i][0] = m
                go(l + 1, L); go(l + 1, R); return
            r = recs[ri[0]]; ri[0] += 1
            if r[1] != l: raise ValueError('record depth mismatch')
            if r[0] == 'open': opens.append(tuple(x for p in env for x in p))
            else: njobs[0] += 1
        go(l, env)
        if ri[0] != len(recs): raise ValueError('records left over')
        return opens, njobs[0]

    passes = sorted(int(os.path.basename(p)[4:]) for p in glob.glob(os.path.join(cdir, 'pass*')))
    if passes != list(range(len(passes))): problems.append(f'pass directories not 0..n-1: {passes}')
    per = {}
    fnv = cfg.get('problem_fnv')
    for p in passes:
        rows = []
        for f in sorted(glob.glob(os.path.join(cdir, f'pass{p}', '*.chunk'))):
            txt = read_sealed(f, problems)
            root = box = top = None; recs = []; endc = None; hfnv = None; idx = int(os.path.basename(f)[:-6])
            for l in txt.splitlines():
                if l.startswith('# problem fnv '): hfnv = l[14:].strip()
                if l.startswith('#') or not l.strip(): continue
                t = l.split()
                if t[0] == 'root': root = t[1]
                elif t[0] == 'box': box = [[b2f(int(t[1 + 2 * j], 16)), b2f(int(t[2 + 2 * j], 16))] for j in range(d)]
                elif t[0] == 'top': top = t[1]
                elif t[0] in ('job', 'open'): recs.append((t[0], int(t[1])))
                elif t[0] == 'end': endc = (int(t[1]), int(t[2]))
            if hfnv != fnv: problems.append(f'{f}: problem fingerprint {hfnv} differs from campaign.cfg {fnv}')
            try:
                l0 = 0 if root == '-' else len(root)
                opens, nj = walk(top, recs, l0, box)
            except Exception as e:
                problems.append(f'{f}: {e}'); continue
            if endc != (nj, len(opens)): problems.append(f'{f}: end record {endc} differs from ({nj}, {len(opens)})')
            rows.append(dict(index=idx, file=f, root=tuple(x for q in box for x in q), opens=opens, jobs=nj,
                             sha=hashlib.sha256(open(f, 'rb').read()).hexdigest()))
        per[p] = rows
    info['chunks_per_pass'] = {p: len(r) for p, r in per.items()}
    info['open_per_pass'] = {p: sum(len(x['opens']) for x in r) for p, r in per.items()}
    info['jobs_per_pass'] = {p: sum(x['jobs'] for x in r) for p, r in per.items()}
    p0 = per.get(0, [])
    if sorted(x['index'] for x in p0) != list(range(2 ** K)): problems.append(f'pass 0: chunk indices are not exactly 0..{2 ** K - 1}')
    merged, err = merge_all([x['root'] for x in p0], d)
    if err or len(merged) != 1 or merged[0] != dom: problems.append(f'pass 0 roots do not tile the problem box ({len(merged)} pieces, {err})')
    else: info['pass0_union_equals_box'] = True
    try:
        import numpy as np
    except ImportError:
        np = None
    for p in passes[:-1]:
        par = [o for x in sorted(per[p], key=lambda x: x['index']) for o in x['opens']]
        roots = [x['root'] for x in per[p + 1]]
        if len(set(par)) != len(par): problems.append(f'pass {p}: duplicate open boxes')
        owner = []
        if np is not None and par:
            A = np.array(par)
            for r in roots:
                R = np.array(r)
                c = np.all(A[:, 0::2] <= R[0::2], axis=1) & np.all(R[1::2] <= A[:, 1::2], axis=1)
                owner.append(list(np.nonzero(c)[0]))
        else:
            for r in roots:
                owner.append([k for k, q in enumerate(par) if all(q[2 * j] <= r[2 * j] and r[2 * j + 1] <= q[2 * j + 1] for j in range(d))])
        bad = sum(1 for o in owner if len(o) != 1)
        if bad: problems.append(f'pass {p}->{p + 1}: {bad} roots not in exactly one open box')
        subs = {}
        for r, o in zip(roots, owner):
            if len(o) == 1: subs.setdefault(int(o[0]), []).append(r)
        nt = 0
        for k, q in enumerate(par):
            m, e = merge_all(subs.get(k, []), d) if subs.get(k) else ([], 'no roots inside')
            if e or len(m) != 1 or m[0] != q: nt += 1
        if nt: problems.append(f'pass {p}->{p + 1}: {nt} open boxes not exactly tiled by the next roots')
        info[f'pass{p}->pass{p + 1}'] = dict(open=len(par), roots=len(roots))
    if passes and info['open_per_pass'].get(passes[-1], 0):
        problems.append(f"last pass {passes[-1]} has {info['open_per_pass'][passes[-1]]} open leaves")
    # journal (informational)
    jp = os.path.join(cdir, 'journal.jsonl'); last = {}; torn = 0
    if os.path.exists(jp):
        for l in open(jp, 'rb').read().decode(errors='replace').splitlines():
            i = l.rfind(',"crc":"')
            if i < 0 or zlib.crc32(l[:i].encode()) != int(l[i + 8:i + 16] or '0', 16): torn += 1; continue
            try: j = json.loads(l)
            except ValueError: torn += 1; continue
            last[(j['pass'], j['index'])] = j
    agree = sum(1 for p, r in per.items() for x in r if last.get((p, x['index']), {}).get('sha256') == x['sha'])
    info['journal'] = dict(records=len(last), torn_lines=torn, agree_with_files=agree,
                           files=sum(len(r) for r in per.values()))
    res = dict(ok=not problems, problems=problems, info=info)
    print(json.dumps(res, indent=1, default=str))
    if out: json.dump(res, open(out, 'w'), indent=1, default=str)
    return 0 if not problems else 1


if __name__ == '__main__':
    sys.exit(main())
