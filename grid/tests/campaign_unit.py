#!/usr/bin/env python3
"""Seed unit tests for campaign files (docs/Campaign.md), after four squares' test_unit.py
(test_cert_roundtrip, test_tiny_search_replay): a tiny campaign is run with the tool and its
files are read back independently.

usage: campaign_unit.py [realfp-grid]     (default ../build/realfp-grid)"""
import hashlib, os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
T = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(HERE, '..', 'build', 'realfp-grid')
fails = []


def check(c, what):
    print(('ok   ' if c else 'FAIL ') + what)
    if not c: fails.append(what)


def b2f(n): return struct.unpack('<d', struct.pack('<Q', n))[0]
def f2b(x): return struct.unpack('<Q', struct.pack('<d', x))[0]


def path_box(box, d, path):
    """the box of a chunk path under the checker's split rule, in Python floats"""
    env = [list(x) for x in box]
    for l, ch in enumerate(path):
        i0 = l % d; i = i0
        for t in range(d):
            q = (i0 + t) % d
            if env[q][0] < env[q][1]: i = q; break
        m = env[i][0] * 0.5 + env[i][1] * 0.5
        env[i][1 if ch == '0' else 0] = m
    return env


def test_midpoint_rule():
    # binary64 midpoint lo*0.5 + hi*0.5 (no FMA): exact on dyadic ends, no overflow at the extremes
    check(0.5 * -2.0 + 0.5 * 2.0 == 0.0, 'midF(-2, 2) = 0')
    big = 1.7976931348623157e308
    check(0.5 * -big + 0.5 * big == 0.0, 'midF(-max, max) = 0 (no overflow)')
    check(0.5 * 1.0 + 0.5 * 2.0 == 1.5, 'midF(1, 2) = 1.5')


def test_chunk_roundtrip_and_replay():
    prob = os.path.join(HERE, 'data', 'rosen.problem')
    toks = [t for l in open(prob) if not l.startswith('#') for t in l.split()]
    d = int(toks[3])
    box = [(b2f(int(toks[5 + 3 * j], 16)), b2f(int(toks[6 + 3 * j], 16))) for j in range(d)]
    with tempfile.TemporaryDirectory() as td:
        c = os.path.join(td, 'c')
        r = subprocess.run([T, 'campaign', 'init', c, prob, '--depth0', '2', '--resplit', '1', '--caps', '3,6,8,20', '--par', '1'], capture_output=True)
        check(r.returncode == 0, 'campaign init')
        r = subprocess.run([T, 'campaign', 'run', c, '--jobs', '1'], capture_output=True)
        check(r.returncode == 0, 'campaign run')
        nopen = 0
        for p in sorted(os.listdir(c)):
            if not p.startswith('pass'): continue
            for f in sorted(os.listdir(os.path.join(c, p))):
                if not f.endswith('.chunk'): continue
                fp = os.path.join(c, p, f)
                raw = open(fp, 'rb').read()
                i = raw.rfind(b'\n# sha256 ')
                body, tr = raw[:i + 1], raw[i + 1:].split()
                ok_hash = hashlib.sha256(body).hexdigest() == tr[2].decode()
                ok_side = open(fp + '.sha256').read().split()[0] == hashlib.sha256(raw).hexdigest()
                lines = [l for l in raw.decode().splitlines() if not l.startswith('#')]
                root = lines[0].split()[1]; root = '' if root == '-' else root
                bx = lines[1].split()[1:]
                want = path_box(box, d, root)
                ok_root = all(f2b(want[j][q]) == int(bx[2 * j + q], 16) for j in range(d) for q in (0, 1))
                recs = [l.split()[0] for l in lines[3:-1]]
                end = lines[-1].split()
                ok_end = end[0] == 'end' and int(end[1]) == recs.count('job') and int(end[2]) == recs.count('open')
                nopen += recs.count('open') if p == 'pass0' else 0
                if not (ok_hash and ok_side and ok_root and ok_end):
                    check(False, f'{p}/{f}: hash {ok_hash} sidecar {ok_side} root {ok_root} end {ok_end}')
                # replay of the chunk by the tool: exit 1 iff it has open leaves
                v = subprocess.run([T, 'verify', fp, '--problem', prob, '--replay', '--sealed'], capture_output=True)
                if v.returncode != (1 if 'open' in recs else 0):
                    check(False, f'{p}/{f}: verify --replay exit {v.returncode}')
        check(not fails, 'every chunk: embedded sha256, sidecar, root bits = box of its path, end counts, replay')
        n1 = len([f for f in os.listdir(os.path.join(c, 'pass1')) if f.endswith('.chunk')])
        check(n1 == 2 * nopen, f'pass 1 has 2^resplit chunks per pass-0 open leaf ({n1} = 2 x {nopen})')


if __name__ == '__main__':
    test_midpoint_rule()
    test_chunk_roundtrip_and_replay()
    print('ALL OK' if not fails else f'FAILED {len(fails)}: {fails}')
    sys.exit(0 if not fails else 1)
