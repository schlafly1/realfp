#!/usr/bin/env python3
"""Generate Lean files for a finished realfp-grid campaign (docs/Campaign.md).

usage: campaign_lean.py CAMPAIGN_DIR OUTDIR MODULE [--group-jobs N] [--inline-hex N] [--pure] [--check c|iv|lean]

  CAMPAIGN_DIR  a complete campaign: `realfp-grid campaign check DIR` passes and
                `realfp-grid campaign manifest DIR` wrote DIR/manifest.tsv; DIR/problem.problem.lean.txt
                (written by `interval_grid (export := "P.problem")` for a format-4 goal and copied
                by `campaign init`) gives `as`, `bs`, `d`
  OUTDIR        directory for the generated modules, inside a Lean library's source tree
  MODULE        the module name of OUTDIR, e.g. RealFPGridShowcase.Camp
  --group-jobs N  about N job leaves per group file (default 2000); a group never spans two passes
  --inline-hex N  job certificates up to N hex digits are string literals in the group file,
                  longer ones go to OUTDIR/hex/ and are read by `grid_hex%` (default 4096)
  --pure          use the pure-Lean format-4/4c checker (`RealFP.Grid.VPure.leafOKRP` /
                  `proveCampaignRP`, no C grid checker `rfg_check_v` in the trust base)
  --check c|iv|lean
                  checker / trust tier (docs/PURE_LEAN.md): `c` = C grid checker (default, as
                  without --pure); `iv` = pure-Lean checker (same as --pure); `lean` = pure-Lean
                  checker plus OUTDIR/Guard.lean (imported by Problem.lean), which fails the build
                  unless the interval backend is pure Lean (IV64_BACKEND=pure), so that `lean`
                  never silently runs the C interval kernels

A format-4c problem (`splitrule widest`, `interval_grid (split := widest)`) gives the same files
with the widest split rule for the trees, `leafOKR as d 1` and `proveCampaignR as bs d 1`
(or `leafOKRP` / `proveCampaignRP` with `--pure`).

Manifest-driven: every chunk file listed in manifest.tsv is checked against its SHA-256 (and
manifest.tsv against MANIFEST.sha256) before it is read. Generated (nothing here is trusted; Lean
checks everything):
  OUTDIR/Problem.lean  as, bs, d, the box bits env0 (Mathlib-free); env0_eq by decide +kernel
  OUTDIR/Gnnnnn.lean   a run of chunks of one pass: `trees` (their chunk trees; open leaves are
                       re-split as the next pass expects), `ls` (their closed leaves with boxes),
                       `ok : ls.all (leafOK as d) = true` by native_decide (the C checker)
  OUTDIR/Main.lean     `passes` (the pre-split tree, then each pass's trees),
                       `chain : campaignLeaves passes env0 = some ls` by rfl (the kernel replays the
                       splits on bit patterns; no Float arithmetic), and
                       `theorem holds (xs) (hxs : InBoxes xs bs) : AnyHolds as xs` (proveCampaign)
The groups are independent modules: `lake build` checks them in parallel."""
import hashlib, os, struct, sys


def b2f(n): return struct.unpack('<d', struct.pack('<Q', n))[0]
def f2b(x): return struct.unpack('<Q', struct.pack('<d', x))[0]
def midF(lo, hi): return lo * 0.5 + hi * 0.5          # binary64 round-to-nearest, as the checker


def die(m):
    sys.exit("campaign_lean.py: " + m)


def split_var(d, l, env, sr=0):
    """the checker's split variable (`splitVar`; sr = 1, format 4c: `splitVarW`, the largest
    binary64 width hi - lo among lo < hi, ties to the first in the rotation from l mod d)"""
    i0 = l % d
    if sr == 1:
        best, bw = None, 0.0
        for t in range(d):
            q = (i0 + t) % d
            lo, hi = b2f(env[q][0]), b2f(env[q][1])
            if lo < hi:
                w = hi - lo
                if best is None: best, bw = q, w
                elif bw < w: best, bw = q, w
        return i0 if best is None else best
    for t in range(d):
        q = (i0 + t) % d
        if b2f(env[q][0]) < b2f(env[q][1]):
            return q
    return i0


def problem_head(toks):
    """(n, d, sr, i): total variables n, search variables d (from optional `split <d>`),
    split rule sr (0 rotate, 1 widest: format 4c), and the index of the first `box` token."""
    n = int(toks[3]); i = 4; d = n; sr = 0
    while i < len(toks) and toks[i] in ('split', 'splitrule'):
        if toks[i] == 'split':
            d = int(toks[i + 1]); i += 2
        elif toks[i] == 'splitrule':
            if toks[i + 1] not in ('rotate', 'widest'): raise ValueError('bad splitrule')
            sr = 1 if toks[i + 1] == 'widest' else 0; i += 2
    return n, d, sr, i


def child(env, i, m, upper):
    e = list(env)
    e[i] = (m, env[i][1]) if upper else (env[i][0], m)
    return e


def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 20), b''):
            h.update(blk)
    return h.hexdigest()


def main():
    a = sys.argv[1:]
    if len(a) < 3:
        print(__doc__); sys.exit(2)
    cdir, outdir, module = a[:3]
    gjobs = int(a[a.index('--group-jobs') + 1]) if '--group-jobs' in a else 2000
    inline = int(a[a.index('--inline-hex') + 1]) if '--inline-hex' in a else 4096
    pure = '--pure' in a
    guard = False
    if '--check' in a:
        i = a.index('--check')
        if i + 1 >= len(a) or a[i + 1] not in ('c', 'iv', 'lean'):
            die('--check needs c, iv or lean')
        chk = a[i + 1]
        if pure and chk == 'c': die('--pure and --check c contradict each other')
        pure = pure or chk in ('iv', 'lean')
        guard = chk == 'lean'
    # config
    cfg = {}
    for l in open(os.path.join(cdir, 'campaign.cfg')):
        if l.startswith('#'): continue
        k, _, v = l.strip().partition(' ')
        cfg[k] = v
    depth0, M = int(cfg['depth0']), int(cfg['resplit'])
    # problem box
    toks = []
    for l in open(os.path.join(cdir, 'problem.problem')):
        if not l.startswith('#'): toks += l.split()
    if toks[:2] != ['realfp-grid-problem', '4']: die("not a version-4 problem")
    if hashlib.sha256(open(os.path.join(cdir, 'problem.problem'), 'rb').read()).hexdigest() != cfg['problem_sha256']:
        die("problem.problem does not match campaign.cfg")
    n, d, sr, b0 = problem_head(toks); box = []
    for j in range(n):
        assert toks[b0 + 3 * j] == 'box'
        box.append((int(toks[b0 + 1 + 3 * j], 16), int(toks[b0 + 2 + 3 * j], 16)))
    srcp = os.path.join(cdir, 'problem.problem.lean.txt')
    if not os.path.exists(srcp): die(f"{srcp} missing (export the goal with interval_grid (export := ...))")
    src = {}
    for l in open(srcp):
        if l.startswith('--'): continue
        k, _, v = l.partition(' : ')
        src[k.strip()] = v.strip()
    if int(src['d']) != d: die("problem.problem.lean.txt: d differs from the problem file")
    # manifest
    sums = {}
    for l in open(os.path.join(cdir, 'MANIFEST.sha256')):
        h, _, name = l.rstrip('\n').partition('  ')
        sums[name] = h
    if sums.get('manifest.tsv') != sha_file(os.path.join(cdir, 'manifest.tsv')): die("manifest.tsv: SHA-256 mismatch")
    for f in ('campaign.cfg', 'problem.problem', 'problem.problem.lean.txt'):
        if sums.get(f) != sha_file(os.path.join(cdir, f)): die(f"{f}: SHA-256 differs from MANIFEST.sha256")
    chunks = []          # (pass, index, path, file)
    for l in open(os.path.join(cdir, 'manifest.tsv')):
        if l.startswith('#'): continue
        p, i, path, f, h, nj, no = l.rstrip('\n').split('\t')
        if sums.get(f) != h or sha_file(os.path.join(cdir, f)) != h: die(f"{f}: SHA-256 mismatch")
        chunks.append((int(p), int(i), '' if path == '-' else path, f))
    npass = max(c[0] for c in chunks) + 1

    # parse chunks into trees: ('S', i, m, L, R) / ('J', l0, hex, env) / ('O', l, env)
    def parse_chunk(f):
        root = None; cbox = None; top = None; recs = []
        for l in open(os.path.join(cdir, f)):
            if l.startswith('#') or not l.strip(): continue
            t = l.split()
            if t[0] == 'root': root = '' if t[1] == '-' else t[1]
            elif t[0] == 'box': cbox = [(int(t[1 + 2 * j], 16), int(t[2 + 2 * j], 16)) for j in range(n)]
            elif t[0] == 'top': top = t[1]
            elif t[0] == 'job': recs.append(('J', int(t[1]), t[2]))
            elif t[0] == 'open': recs.append(('O', int(t[1])))
            elif t[0] == 'end': pass
            else: die(f"{f}: unexpected record {t[0]}")
        return root, cbox, top, recs

    def path_env(path):
        env = list(box); l = 0
        for ch in path:
            i = split_var(d, l, env, sr); m = f2b(midF(b2f(env[i][0]), b2f(env[i][1])))
            env = child(env, i, m, ch == '1'); l += 1
        return env, l

    def build(top, recs, l0, env):
        bits = ''.join(f"{int(ch, 16):04b}" for ch in top)
        pos = [0]; ri = [0]
        def go(l, env):
            b = bits[pos[0]] if pos[0] < len(bits) else '0'; pos[0] += 1
            if b == '1':
                i = split_var(d, l, env, sr); m = f2b(midF(b2f(env[i][0]), b2f(env[i][1])))
                return ('S', i, m, go(l + 1, child(env, i, m, False)), go(l + 1, child(env, i, m, True)))
            r = recs[ri[0]]; ri[0] += 1
            if r[1] != l: die("record depth mismatch")
            return ('J', l, r[2], env) if r[0] == 'J' else ('O', l, env)
        t = go(l0, env)
        if ri[0] != len(recs): die("records left over")
        return t

    def resplit(l, env, k):
        if k == 0: return ('O', l, env)
        i = split_var(d, l, env, sr); m = f2b(midF(b2f(env[i][0]), b2f(env[i][1])))
        return ('S', i, m, resplit(l + 1, child(env, i, m, False), k - 1), resplit(l + 1, child(env, i, m, True), k - 1))

    def attach(t, last):
        if t[0] == 'S': return ('S', t[1], t[2], attach(t[3], last), attach(t[4], last))
        if t[0] == 'O':
            if last: die("open leaf in the last pass")
            return resplit(t[1], t[2], M)
        return t

    def opens(t, acc):
        if t[0] == 'S': opens(t[3], acc); opens(t[4], acc)
        elif t[0] == 'O': acc.append(t[2])
        return acc

    def jobs(t, acc):
        if t[0] == 'S': jobs(t[3], acc); jobs(t[4], acc)
        elif t[0] == 'J': acc.append(t)
        return acc

    # pass -1: the depth0 pre-split tree
    t0 = resplit(0, box, depth0)
    expect = opens(t0, [])
    passes = []
    for p in range(npass):
        cs = sorted([c for c in chunks if c[0] == p], key=lambda c: c[1])
        if len(cs) != len(expect): die(f"pass {p}: {len(cs)} chunks, expected {len(expect)}")
        trees = []
        nxt = []
        for k, c in enumerate(cs):
            root, cbox, top, recs = parse_chunk(c[3])
            env, l0 = path_env(root)
            if cbox != env or env != expect[k]: die(f"{c[3]}: root box differs from the chain")
            t = attach(build(top, recs, l0, env), p == npass - 1)
            trees.append(t)
            opens(t, nxt)
        passes.append(trees)
        expect = nxt
    if expect: die("open leaves after the last pass")

    # format 4c (sr = 1): the job sub-certificates are read with the widest rule (leafOKR, proveCampaignR)
    # --pure: pure-Lean checker (VPure.leafOKRP, VPure.proveCampaignRP; no C grid checker)
    if pure:
        leafok = f'VPure.leafOKRP bs.length as A d {sr}'
        prove = f'VPure.proveCampaignRP as bs.length A ws valid bs d {sr}'
    else:
        leafok = 'leafOK as d' if sr == 0 else f'leafOKR as d {sr}'
        prove = 'proveCampaign as bs d' if sr == 0 else f'proveCampaignR as bs d {sr}'
    os.makedirs(os.path.join(outdir, 'hex'), exist_ok=True)
    gp = os.path.join(outdir, 'Guard.lean')
    if guard:
        with open(gp, 'w') as f:
            f.write("import Interval64\n\n/-! Generated by grid/campaign_lean.py --check lean: fails unless the interval backend is "
                    "pure Lean (trust tier lean; build with IV64_BACKEND=pure). -/\n\n"
                    "#eval show IO Unit from do\n"
                    "  if (← Interval64.Directed.backendId ()) != 2 then\n"
                    "    throw (IO.userError s!\"campaign_lean.py --check lean: interval backend "
                    "{← Interval64.Directed.backendName} is not pure Lean (set IV64_BACKEND=pure, or use --check iv)\")\n")
    elif os.path.exists(gp):
        os.remove(gp)   # a stale guard from an earlier --check lean run
    ns = module
    kenv = lambda env: '[' + ', '.join(f'⟨{lo}, {hi}⟩' for lo, hi in env) + ']'
    with open(os.path.join(outdir, 'Problem.lean'), 'w') as f:
        imp = "RealFPGridX.VPure" if pure else "RealFPGridNative"
        if guard:
            f.write(f"import {module}.Guard\n")
        f.write(f"import {imp}\n\n/-! Generated by grid/campaign_lean.py from the campaign {os.path.basename(os.path.abspath(cdir))}. -/\n\n")
        f.write(f"open Interval64 Interval64.KF RealFP.Grid\n\nnamespace {ns}\n\n")
        f.write(f"def as : List GAtom := {src['as']}\n\ndef bs : List (Rat × Rat) := {src['bs']}\n\ndef d : Nat := {d}\n\n")
        f.write(f"def env0 : List KI := {kenv(box)}\n\ntheorem env0_eq : boxes bs = env0 := by decide +kernel\n\n")
        if pure:
            f.write("def A : Array WPure.AT := VPure.buildATs as bs.length\n\n")
            f.write("def ws : Array WV.TWit := VPure.genWitsV as bs.length A\n\n")
            f.write("theorem valid : VPure.validV as bs.length A ws = true := by\n  native_decide\n\n")
        f.write(f"end {ns}\n")
    # groups: runs of chunks of one pass with about gjobs jobs
    groups = []          # (pass, [trees])
    for p, trees in enumerate(passes):
        cur = []; nj = 0
        for t in trees:
            cur.append(t); nj += len(jobs(t, []))
            if nj >= gjobs: groups.append((p, cur)); cur = []; nj = 0
        if cur: groups.append((p, cur))
    width = 5 if len(groups) > 999 else 3
    gname = [f"G{k:0{width}d}" for k in range(len(groups))]
    hexn = [0]
    for gi, (p, trees) in enumerate(groups):
        G = gname[gi]
        consts = []      # (name, hex)
        def term(t):
            if t[0] == 'S': return f'(.split {t[1]} {t[2]} {term(t[3])} {term(t[4])})'
            if t[0] == 'O': return '(.leaf .opn)'
            k = len(consts); consts.append(t[2]); return f'(.leaf (.job {t[1]} h{k}))'
        tt = [term(t) for t in trees]
        js = [j for t in trees for j in jobs(t, [])]
        with open(os.path.join(outdir, f'{G}.lean'), 'w') as f:
            f.write(f"import {module}.Problem\n\n/-! Generated by grid/campaign_lean.py: pass {p}, {len(trees)} chunks, {len(js)} jobs. -/\n\n")
            f.write(f"open Interval64 Interval64.KF RealFP.Grid\nset_option maxRecDepth 100000\n\nnamespace {ns}.{G}\n\n")
            for k, h in enumerate(consts):
                if len(h) <= inline:
                    f.write(f'def h{k} : String := "{h}"\n')
                else:
                    fn = f'{G}_{k}.hex'
                    with open(os.path.join(outdir, 'hex', fn), 'w') as hf: hf.write(h + '\n')
                    f.write(f'def h{k} : String := grid_hex% "hex/{fn}"\n')
            f.write("\ndef trees : List PTree := [\n  " + ',\n  '.join(tt) + "]\n\n")
            items = ',\n  '.join(f'({kenv(j[3])}, .job {j[1]} h{k})' for k, j in enumerate(js))
            f.write(f"def ls : List (List KI × CLeaf) := [\n  {items}]\n\n")
            f.write(f"theorem ok : ls.all ({leafok}) = true := by\n  native_decide\n\n")
            f.write(f"end {ns}.{G}\n")
    def t0term(t):
        if t[0] == 'S': return f'(.split {t[1]} {t[2]} {t0term(t[3])} {t0term(t[4])})'
        return '(.leaf .opn)'
    with open(os.path.join(outdir, 'Main.lean'), 'w') as f:
        f.write("import RealFPGridXSound.VPure\n" if pure else "import RealFPGrid\n")
        for G in gname: f.write(f"import {module}.{G}\n")
        njobs = sum(len(jobs(t, [])) for ts in passes for t in ts)
        f.write(f"\n/-! Generated by grid/campaign_lean.py: {npass} passes, {sum(map(len, passes))} chunks, {njobs} jobs in {len(groups)} files. -/\n\n")
        f.write(f"open Interval64 Interval64.KF RealFP.Grid\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace {ns}\n\n")
        f.write(f"def t0 : PTree := {t0term(t0)}\n\n")
        ps = []
        for p in range(npass):
            gs = [gname[gi] + '.trees' for gi, g in enumerate(groups) if g[0] == p]
            ps.append(' ++ '.join(gs))
        f.write("def passes : List (List PTree) := [[t0],\n  " + ',\n  '.join(ps) + "]\n\n")
        lsx = f'{gname[-1]}.ls'
        for G in reversed(gname[:-1]):
            lsx = f'{G}.ls ++ ({lsx})' if lsx.count('++') else f'{G}.ls ++ {lsx}'
        f.write("def ls : List (List KI × CLeaf) :=\n  " + lsx + "\n\n")
        f.write("theorem chain : campaignLeaves passes env0 = some ls := rfl\n\n")
        ok = f'{gname[-1]}.ok'
        for G in reversed(gname[:-1]):
            ok = f'(all_append_of _ _ _ {G}.ok {ok})'
        f.write(f"theorem ok : ls.all ({leafok}) = true :=\n  {ok}\n\n")
        f.write(f"/-- The goal on the whole box, from a {npass}-pass campaign ({njobs} sub-certificates). -/\n")
        f.write("theorem holds (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs :=\n")
        f.write(f"  {prove} passes ls (by rw [env0_eq]; exact chain) ok xs hxs\n\n")
        f.write(f"end {ns}\n")
    print(f"{npass} passes, {sum(map(len, passes))} chunks, {njobs} jobs in {len(groups)} group files; wrote {outdir}")


main()
