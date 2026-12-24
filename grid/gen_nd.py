#!/usr/bin/env python3
"""gen_nd.py  (wip-generic; docs/generic-grid.md)

Generic generator of the gitignored Lean modules that turn the chunk files of a format-5 campaign into
native_decide theorems (the check is RealFPGridND/Check.lean, the soundness RealFPGridNDSound/ND.lean).
It knows nothing about a particular problem: the layout is a Python dict (see sphere-packing/n6/realfp/n6_nd_config.py for the
N=6 one, which this generator reproduces byte for byte):

  prefix       module prefix and namespace of the generated modules (e.g. RealFPGridN6NDGen)
  tool         the script name written in the headers of the generated files
  imports      {'check': <Mathlib-free check module>, 'sound': <soundness module>}
  opens        namespaces opened in the check modules (generic ones), assemble_opens for the Assemble modules
  common       function (prefix) -> {module name: text}: the problem / table definitions (Mathlib-free)
  roots        the root lists: {'roots': {path, sha, fnv}, 'stage2': {path, sha, fnv}}, header line 'd N' (root_d)
  kinds        per group kind: Lean names (D, P, T), the common module, the open-box check and the soundness
               theorem (templates with %(Pn)s %(Tn)s %(Dn)s %(n)d %(hyp)s)
  stages       the ordered data sources; type 'single' (one chunk), 'shards' (shard manifests, with overrides),
               'chains' (per-root multi-pass chains)
  link, final  functions (prefix, groups) -> text: the link check and the composition modules
  defaults     default command-line values (bulk dir, sizes)
  ndq          optional name prefix of the D-dependent drivers in the generated text (ndRange, ndLeafRange,
               ndRange_trans, ndLeafRange_trans, ndRange_of_leaves); default '' (RealFPGridND/Check.lean). 'XP.ND.':
               the pure-Lean drivers (RealFPGridND/CheckPure.lean, RealFPGridNDSound/NDPure.lean), see
               sphere-packing/n6/realfp/n6_nd_config.py make_config(pure=True)

Per group G: G/Roots (rootsTxt), G/D<j> (blob parts), G/Blob, G/C<a> (ndRange over consecutive small roots),
G/L<i>_<a> (ndLeafRange over the closed leaves of a big root i), G/Opens (open-box check and leaf counts),
G/Assemble (cert; no native_decide). Everything is sha256-checked before it is written.

Usage (from a config module): gen_nd.main(CONFIG)  or  python3 grid/gen_nd.py --config sphere-packing/n6/realfp/n6_nd_config.py [options]
Options: --bulk DIR --out DIR --part-mb --bulk-mb --big-mb --z0-mb --fine-mb --only G1,G2"""
import argparse, hashlib, json, os, sys, importlib.util

def sha(b): return hashlib.sha256(b).hexdigest()
def die(m): raise SystemExit('gen_nd: ' + m)

def lit(s):
    for c in ('"', '\\', '\r'):
        if c in s: die('unexpected character %r in literal data' % c)
    if not s.isascii(): die('non-ASCII literal data')
    return '"' + s + '"'

def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if os.path.exists(path) and open(path).read() == text: return   # keep mtime: no rebuild
    open(path, 'w').write(text)

def rd(path, h=None):
    b = open(path, 'rb').read()
    if h and sha(b) != h: die('%s: sha256 %s != %s' % (path, sha(b), h))
    return b

def rootlines(b, root_d):
    """(problem fnv line, root lines) of a root list file (realfp-grid-roots 1, draft 2)."""
    ls = [l for l in b.decode().splitlines() if l and not l.startswith('#')]
    if ls[:2] != ['realfp-grid-roots 1', 'draft 2'] or ls[3] != root_d: die('root list header')
    n = int(ls[4].split()[1])
    if len(ls) - 5 != n: die('root list count')
    return ls[2], ls[5:]

def chunk_info(t, where):
    L = t.split('\n')
    if L[0] != '# realfp-grid chunk v5' or t.count('# realfp-grid chunk v5') != 1: die('%s: chunk magic' % where)
    jobs = [len(x) + 1 for x in L if x.startswith('job ')]
    nopen = sum(1 for x in L if x.startswith('open '))
    box = [x[4:] for x in L if x.startswith('box ')]
    return L, jobs, nopen, (box[0] if box else None)

class Gen:
    def __init__(self, cfg, a):
        self.cfg, self.a = cfg, a
        self.P = cfg['prefix']
        self.D = os.path.join(a.out, self.P)
        self.only = set(x for x in a.only.split(',') if x)
        self.groups = []     # (name, kind)
        self.total = 0

    # ---- one group: Roots, D*, Blob, C*/L*, Opens, Assemble
    def emit(self, name, kind, rlines, chains):
        cfg, a, P = self.cfg, self.a, self.P
        self.groups.append((name, kind))
        if self.only and name not in self.only: return
        K = cfg['kinds'][kind]; tool = cfg['tool']
        ns = '%s.%s' % (P, name); gd = os.path.join(self.D, name)
        Dn, Pn, Tn, common = K['D'], K['P'], K['T'], K['common']
        q = cfg.get('ndq', '')   # name prefix of the D-dependent drivers
        bq = cfg.get('batch_ndq', '')   # optional batched checker prefix (iv-tape / iv-gpu)
        DnA = (Dn + '.base') if bq else Dn
        blob = ''.join(''.join(c) for c in chains)
        write(os.path.join(gd, 'Roots.lean'), '\n'.join(['/-! Generated by %s (DRAFT): %s, %d roots. -/' % (tool, name, len(rlines)), '',
            'namespace %s' % ns, '', 'def rootsTxt : String := ' + lit('\n'.join(rlines)), '', 'end %s' % ns, '']))
        PART = int(a.part_mb * 1e6); parts = [blob[i:i + PART] for i in range(0, len(blob), PART)] or ['']
        for j, pt in enumerate(parts):
            write(os.path.join(gd, 'D%d.lean' % j), '\n'.join(['/-! Generated by %s (DRAFT): %s, chunk data part %d of %d. -/' % (tool, name, j + 1, len(parts)), '',
                'namespace %s' % ns, '', 'def part%d : String := ' % j + lit(pt), '', 'end %s' % ns, '']))
        write(os.path.join(gd, 'Blob.lean'), '\n'.join(['import %s.D%d' % (ns, j) for j in range(len(parts))] + ['',
            '/-! Generated by %s (DRAFT): %s, the chunk files of its roots (%d bytes). -/' % (tool, name, len(blob)), '',
            'namespace %s' % ns, '', 'def blob : String := ' + ' ++ '.join('part%d' % j for j in range(len(parts))), '', 'end %s' % ns, '']))
        hdr = ['import %s.%s' % (P, common), 'import %s.Roots' % ns, 'import %s.Blob' % ns, 'import %s' % cfg['imports']['check']]
        opn = ['namespace %s' % ns, 'open %s %s' % (cfg['opens'], P), '']
        sizes = [sum(len(t) for t in c) for c in chains]
        big = set(i for i, z in enumerate(sizes) if kind != 'bulk' or z > a.big_mb * 1e6)
        units = []   # (a, b, theorem) ndRange facts, in root order
        mods = []; asm = []; cnts = []
        i = 0; n = len(chains)
        tgt = a.bulk_mb * 1e6
        while i < n:
            if i in big:
                jobs = [z for t in chains[i] for z in chunk_info(t, name)[1]]
                N = len(jobs); lim = (a.z0_mb if kind == 'z0' else a.fine_mb if kind == 'fine' else a.bulk_mb) * 1e6
                rngs = []; s0 = 0; acc = 0
                for k, z in enumerate(jobs):
                    acc += z
                    if acc >= lim: rngs.append((s0, k + 1)); s0 = k + 1; acc = 0
                if s0 < N or not rngs: rngs.append((s0, N))
                for (x, y) in rngs:
                    m = 'L%d_%d' % (i, x); mods.append(m)
                    lr_lines = [
                        'theorem lr%d_%d_raw : %sndLeafRange %s rootsTxt blob %d %d %d = true := by native_decide' % (i, x, bq, Dn, i, x, y),
                        'theorem lr%d_%d : %sndLeafRange %s rootsTxt blob %d %d %d = true := %sndLeafRange_sound %s rootsTxt blob %d %d %d lr%d_%d_raw' % (i, x, q, DnA, i, x, y, bq, Dn, i, x, y, i, x)
                    ] if bq else ['theorem lr%d_%d : %sndLeafRange %s rootsTxt blob %d %d %d = true := by native_decide' % (i, x, q, Dn, i, x, y)]
                    write(os.path.join(gd, m + '.lean'), '\n'.join(hdr + ['', '/-! Generated by %s (DRAFT): %s root %d, closed leaves %d..%d. -/' % (tool, name, i, x, y - 1), ''] + opn + lr_lines + ['', 'end %s' % ns, '']))
                prev = None
                for (x, y) in rngs:
                    asm.append('theorem lu%d_%d : %sndLeafRange %s rootsTxt blob %d 0 %d = true :=' % (i, y, q, DnA, i, y))
                    asm.append('  lr%d_%d' % (i, x) if prev is None else '  %sndLeafRange_trans %s rootsTxt blob %d (by decide) (by decide) lu%d_%d lr%d_%d' % (q, DnA, i, i, prev, i, x))
                    prev = y
                cnts.append((i, N))
                asm.append('theorem rr%d : %sndRange %s rootsTxt blob %d %d = true := %sndRange_of_leaves %s rootsTxt blob %d %d cnt%d lu%d_%d' % (i, q, DnA, i, i + 1, q, DnA, i, N, i, i, N))
                units.append((i, i + 1, 'rr%d' % i)); i += 1
            else:
                s0 = i; acc = 0
                while i < n and i not in big and (acc == 0 or acc + sizes[i] <= tgt):
                    acc += sizes[i]; i += 1
                m = 'C%d' % s0; mods.append(m)
                ok_lines = [
                    'theorem ok%d_raw : %sndRange %s rootsTxt blob %d %d = true := by native_decide' % (s0, bq, Dn, s0, i),
                    'theorem ok%d : %sndRange %s rootsTxt blob %d %d = true := %sndRange_sound %s rootsTxt blob %d %d ok%d_raw' % (s0, q, DnA, s0, i, bq, Dn, s0, i, s0)
                ] if bq else ['theorem ok%d : %sndRange %s rootsTxt blob %d %d = true := by native_decide' % (s0, q, Dn, s0, i)]
                write(os.path.join(gd, m + '.lean'), '\n'.join(hdr + ['', '/-! Generated by %s (DRAFT): %s roots %d..%d (%d bytes). -/' % (tool, name, s0, i - 1, acc), ''] + opn + ok_lines + ['', 'end %s' % ns, '']))
                units.append((s0, i, 'ok%d' % s0))
        fmt = dict(Pn=Pn, Tn=Tn, Dn=DnA, n=n)
        ochk = K['opens_check'] % fmt
        write(os.path.join(gd, 'Opens.lean'), '\n'.join(hdr + ['import %s.Roots' % P, '', '/-! Generated by %s (DRAFT): %s, root count, open boxes, leaf counts of the big roots. -/' % (tool, name), ''] + opn +
            ['theorem opens_ok : %s = true := by native_decide' % ochk] +
            ['theorem cnt%d : ndLeafCount %s %s rootsTxt blob %d %d = true := by native_decide' % (i, Pn, Tn, i, N) for (i, N) in cnts] + ['', 'end %s' % ns, '']))
        A = ['import %s' % cfg['imports']['sound'], 'import %s.Opens' % ns] + ['import %s.%s' % (ns, m) for m in mods]
        A += ['', '/-! Generated by %s (DRAFT): %s, %d check modules. No native_decide here. -/' % (tool, name, len(mods)), '', 'set_option maxRecDepth 100000', ''] + opn[:1] + ['open %s %s' % (cfg['assemble_opens'], P), ''] + asm
        prev = None
        for (x, y, t) in units:
            A.append('theorem upto%d : %sndRange %s rootsTxt blob 0 %d = true :=' % (y, q, DnA, y))
            A.append('  %s' % t if prev is None else '  %sndRange_trans %s rootsTxt blob (by decide) (by decide) upto%d %s' % (q, DnA, prev, t))
            prev = y
        fmt['hyp'] = '(hT : ∀ T ∈ %s, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ %s, RefCertO T)' % (Tn, Tn)
        A += [l % fmt for l in K['cert']]
        A += ['', 'end %s' % ns, '']
        write(os.path.join(gd, 'Assemble.lean'), '\n'.join(A))
        print('%s: %d roots, %d bytes, %d parts, %d check modules, big roots %s' % (name, n, len(blob), len(parts), len(mods), sorted(big)[:8]), flush=True)
        return len(blob)

# ---- stage loaders (the campaign directory layout produced by the realfp-grid driver)
def stage_single(g, st):
    """One pass-0 chunk on box0; its open leaves must be the root list."""
    a = g.a; B = a.bulk
    t0 = rd(os.path.join(B, st['chunk']), st['sha']).decode()
    L0, j0, o0, bx0 = chunk_info(t0, st['chunk'])
    if L0[2] != '# problem fnv ' + st['fnv'] or L0[3] != '# campaign pass 0 index 0': die('pass-0 header')
    if bx0 != st['box_hex']: die('pass-0 box != box0')
    if o0 != len(g.roots): die('pass-0 open records %d != roots %d' % (o0, len(g.roots)))
    g.total += g.emit(st['name'], st['kind'], [st['root_prefix'] + st['box_hex']], [[t0]]) or len(t0)

def stage_shards(g, st):
    """Shards (MANIFESTS.txt, manifest.json / manifest.txt per shard), pass-1 chunk per root, with an override manifest."""
    a = g.a; B = a.bulk; roots = g.roots; fnv = st['fnv']
    man = {}
    for l in open(os.path.join(B, st['manifests'])):
        w = l.split()
        if len(w) == 2: man[w[0]] = w[1]
    ovr = {}
    for l in rd(os.path.join(B, st['overrides']), st['overrides_sha']).decode().splitlines():
        w = l.split()
        if w: ovr[int(w[0])] = (os.path.join(B, os.path.dirname(st['overrides']), w[1]), w[2])
    covered = []
    for mj in sorted(man):
        J = json.loads(rd(os.path.join(B, mj), man[mj]))
        if J['problem_fnv'] != fnv: die('%s problem_fnv' % mj)
        sd = os.path.dirname(os.path.join(B, mj)); shard = os.path.basename(sd)
        mt = rd(os.path.join(sd, 'manifest.txt'), J['manifest_txt_sha256']).decode()
        r0, r1 = J['roots']
        ents = {}
        for l in mt.splitlines():
            w = l.split()
            if w: ents[int(w[0])] = (os.path.join(sd, w[1]), w[2])
        if sorted(ents) != list(range(r0, r1)): die('%s keys' % mj)
        covered += list(range(r0, r1))
        name = st['group_name'](shard)
        if g.only and name not in g.only:
            g.groups.append((name, st['kind'])); continue
        chains = []
        for k in range(r0, r1):
            path, h = ovr.get(k, ents[k])
            t = rd(path, h).decode('ascii')
            L, jobs, nopen, bx = chunk_info(t, '%s/%d' % (shard, k))
            if L[2] != '# problem fnv ' + fnv or L[3] != '# campaign pass 1 index %d' % k or ('\nroot #%d\n' % k) not in t: die('chunk %d header/root' % k)
            if bx != ' '.join(roots[k].split()[1:]): die('chunk %d box' % k)
            chains.append([t])
        g.total += g.emit(name, st['kind'], roots[r0:r1], chains)
    if covered != list(range(len(roots))): die('bulk shards do not cover the root list in order')

def stage_chains(g, st):
    """Per-root multi-pass chains (base manifest + override manifest of deeper entries), one group per key."""
    a = g.a; B = a.bulk; roots = g.roots
    ents = {}
    def addm(path, h, dirn, override):
        rep = 0
        for l in rd(path, h).decode().splitlines():
            w = l.split()
            if not w: continue
            p, idx, ref = int(w[0]), int(w[1]), w[2]
            if ref in ents:
                if not override: die('duplicate ref %s' % ref)
                rep += 1
            ents[ref] = (p, idx, os.path.join(dirn, w[3]), w[4])
        return rep
    N = os.path.join(B, st['dir'])
    addm(os.path.join(N, st['base']), st['base_sha'], N, False)
    rep = addm(os.path.join(N, st['override']), st['override_sha'], N, True)
    print('fine: %d chain entries, %d replaced by the override' % (len(ents), rep))
    for k, rl in zip(st['keys'], g.st2):
        name = st['group_name'](k)
        if g.only and name not in g.only:
            g.groups.append((name, st['kind'])); continue
        if ' '.join(rl.split()[1:]) != ' '.join(roots[k].split()[1:]): die('stage2 root %d box != root list box' % k)
        cur = [ents['#%d' % k]]; chain = []; p = 1
        while cur:
            nxt = []; nopen_tot = 0
            for (pp, idx, path, h) in cur:
                if pp != p: die('%d: pass %d entry in pass %d' % (k, pp, p))
                t = rd(path, h).decode('ascii'); chain.append(t)
                L, jobs, nopen, bx = chunk_info(t, path)
                nopen_tot += nopen
                for q in range(nopen):
                    e = ents.get('@%d:%d/%d' % (p, idx, q))
                    if e: nxt.append(e)
            if nxt and len(nxt) != nopen_tot: die('%d: pass %d: %d chunks for %d open leaves' % (k, p + 1, len(nxt), nopen_tot))
            if not nxt and nopen_tot: die('%d: %d open leaves left at pass %d' % (k, nopen_tot, p))
            cur = nxt; p += 1
        g.total += g.emit(name, st['kind'], [rl], [chain])

STAGES = {'single': stage_single, 'shards': stage_shards, 'chains': stage_chains}

def run(cfg, a):
    g = Gen(cfg, a)
    P, D = g.P, g.D
    for name, text in cfg['common'](P).items():
        write(os.path.join(D, name + '.lean'), text)
    R = cfg['roots']
    fnv, g.roots = rootlines(rd(os.path.join(a.bulk, R['roots']['path']), R['roots']['sha']), cfg['root_d'])
    if fnv != 'problem fnv ' + R['roots']['fnv']: die('root list fnv')
    fnv2, g.st2 = rootlines(rd(os.path.join(a.bulk, R['stage2']['path']), R['stage2']['sha']), cfg['root_d'])
    if fnv2 != 'problem fnv ' + R['stage2']['fnv']: die('stage2 fnv')
    write(os.path.join(D, 'Roots.lean'), '\n'.join([
        '/-! Generated by %s (DRAFT): the root list %s (%d roots) and the stage-2 root list. -/' % (cfg['tool'], R['roots']['path'], len(g.roots)), '',
        'namespace %s.Roots' % P, '', 'def rootsAll : String := ' + lit('\n'.join(g.roots)), '',
        'def stage2Txt : String := ' + lit('\n'.join(g.st2)), '', 'end %s.Roots' % P, '']))
    for st in cfg['stages']:
        STAGES[st['type']](g, st)
    write(os.path.join(D, 'Link.lean'), cfg['link'](P, g.groups))
    write(os.path.join(D, 'Final.lean'), cfg['final'](P, g.groups))
    bulk = [n for n, kd in g.groups if kd == 'bulk']; fine = [n for n, kd in g.groups if kd == 'fine']
    print('groups: %d bulk, %d fine; total chunk bytes %d' % (len(bulk), len(fine), g.total))

def parse_args(cfg, argv=None):
    d = cfg.get('defaults', {})
    ap = argparse.ArgumentParser()
    ap.add_argument('--bulk', default=d.get('bulk'))
    ap.add_argument('--out', default=d.get('out', 'RealFPMathlib'))
    ap.add_argument('--part-mb', type=float, default=40.0)
    ap.add_argument('--bulk-mb', type=float, default=8.0, help='bulk: chunk bytes per check module')
    ap.add_argument('--big-mb', type=float, default=16.0, help='bulk: roots above this are split by leaves')
    ap.add_argument('--z0-mb', type=float, default=4.0)
    ap.add_argument('--fine-mb', type=float, default=12.0)
    ap.add_argument('--only', default='')
    return ap.parse_args(argv)

def main(cfg, argv=None):
    run(cfg, parse_args(cfg, argv))

if __name__ == '__main__':
    ap = argparse.ArgumentParser(add_help=False); ap.add_argument('--config', required=True)
    ns, rest = ap.parse_known_args()
    spec = importlib.util.spec_from_file_location('nd_config', ns.config); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    main(m.CONFIG, rest)
