# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Unit tests of the --pure generator options (Phase 3b, docs/PURE_LEAN.md): grid/gen_nd.py with
sphere-packing/n6/realfp/n6_nd_config.py (default and pure), sphere-packing/n6/realfp/pure_lean.py, sphere-packing/n6/realfp/tab.py lean --pure, and (when the N=6 table
data is present, REALFP_N6_TABLES, default /var/tmp/repl/camp2/tables) gen_tabcert.py / gen_finecert.py --pure.

usage: python3 -m pytest grid/tests/test_gen_pure.py"""
import os, re, subprocess, sys, types
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
GRID = os.path.join(HERE, '..')
sys.path.insert(0, GRID)
import gen_nd  # noqa: E402

# The N=6 generators and layout (formerly in grid/n6 of this repository) moved to schlafly1/sphere-packing, n6/realfp/.
# SPHERE_PACKING_DIR = a sphere-packing checkout (default: a sibling ../sphere-packing of this repository).
SP = os.environ.get('SPHERE_PACKING_DIR', os.path.join(GRID, '..', '..', 'sphere-packing'))
N6 = os.path.join(SP, 'n6', 'realfp')
if not os.path.isfile(os.path.join(N6, 'n6_nd_config.py')):
    pytest.skip('sphere-packing checkout with n6/realfp/ not found (set SPHERE_PACKING_DIR)', allow_module_level=True)
sys.path.insert(0, N6)
import n6_nd_config, pure_lean  # noqa: E402

# modules whose native_decide runs a C grid checker (or that import one): never imported by --pure output
C_MODULES = {'RealFPGridN6Tests.Tapes', 'RealFPGridND.Check', 'RealFPGridNDSound.ND', 'RealFPGridN6ND.Check',
             'RealFPGridN6NDSound.ND', 'RealFPGridN6Tests.X', 'RealFPGridXSound.Tab'}
C_PREFIXES = ('RealFPGridN6TabGen.', 'RealFPGridN6FineGen.', 'RealFPGridN6NDGen.')


def imports(text):
    return [l.split()[1] for l in text.split('\n') if l.startswith('import ')]


def assert_pure_imports(text, where):
    for m in imports(text):
        assert m not in C_MODULES and not m.startswith(C_PREFIXES), '%s imports %s' % (where, m)


def chunk(k, nrec):
    return ''.join(['# realfp-grid chunk v5\n# draft 2\n# problem fnv 7f22e4c5bf7fbd96\n# campaign pass 1 index %d\n' % k,
                    'root #%d\nbox %s\ntop 0\n' % (k, ' '.join(['0000000000000000'] * 30))] +
                   ['job 1 %x\n' % (j + 1) for j in range(nrec)] + ['end %d 0\n' % nrec])


def args(out, **kw):
    a = types.SimpleNamespace(bulk=None, out=str(out), part_mb=40.0, bulk_mb=8.0, big_mb=16.0, z0_mb=4.0,
                              fine_mb=12.0, only='')
    a.__dict__.update(kw)
    return a


def emit(cfg, out, kind, n, **kw):
    g = gen_nd.Gen(cfg, args(out, **kw))
    rl = ['1 ' + ' '.join(['0000000000000000'] * 30)] * n
    g.emit('G0', kind, rl, [[chunk(k, 3)] for k in range(n)])
    d = os.path.join(str(out), cfg['prefix'], 'G0')
    return {f: open(os.path.join(d, f)).read() for f in os.listdir(d)}


def test_default_config_unchanged_shape():
    for generic in (False, True):
        c = n6_nd_config.make_config(generic)
        assert c['prefix'] == 'RealFPGridN6NDGen' and c.get('ndq', '') == ''
        com = c['common']('RealFPGridN6NDGen')
        assert 'XData.build Pb [tabD2]' in com['Common'] and 'XP.' not in com['Common'] + com['CommonFine']
        for K in c['kinds'].values():
            assert re.match(r'  nd_sound_(opens|sub|closed) ', K['cert'][-1])


def test_pure_config():
    c = n6_nd_config.make_config(pure=True)
    assert c['prefix'] == 'RealFPGridN6NDGenPure' and c['ndq'] == 'XP.ND.'
    assert c['imports'] == {'check': 'RealFPGridND.CheckPure', 'sound': 'RealFPGridNDSound.NDPure'}
    com = c['common'](c['prefix'])
    assert 'def Db : XP.XPData Pb [tabD2] := XP.XPData.build Pb [tabD2]' in com['Common']
    assert 'def Df : XP.XPData Pf [tabD2f] := XP.XPData.build Pf [tabD2f]' in com['CommonFine']
    assert 'RealFPGridN6TabGenPure.tabL' in com['Common'] and 'RealFPGridN6FineGenPure.Rf' in com['CommonFine']
    for t in com.values(): assert_pure_imports(t, 'Common')
    assert 'import RealFPGridN6TabGenPure.Guard' not in com['Common']
    g = n6_nd_config.make_config(pure=True, backend_guard=True)['common']('P')
    assert 'import RealFPGridN6TabGenPure.Guard' in g['Common']
    for K in c['kinds'].values():
        assert K['cert'][-1].startswith('  XP.ND.nd_sound_')
    groups = [('B000', 'bulk'), ('F1', 'fine')]
    for t in (c['link'](c['prefix'], groups), c['final'](c['prefix'], groups)): assert_pure_imports(t, 'Link/Final')
    with pytest.raises(SystemExit):
        n6_nd_config.make_config(backend_guard=True)


@pytest.mark.parametrize('kind', ['bulk', 'fine'])
def test_emit_default_vs_pure(tmp_path, kind):
    fd = emit(n6_nd_config.make_config(True), tmp_path / 'd', kind, 3)
    fp = emit(n6_nd_config.make_config(pure=True), tmp_path / 'p', kind, 3)
    assert sorted(fd) == sorted(fp)
    for f in fd:   # the pure text = the default text with the pure modules / names
        exp = fd[f].replace('RealFPGridN6NDGen', 'RealFPGridN6NDGenPure').replace('RealFPGridND.Check', 'RealFPGridND.CheckPure') \
            .replace('RealFPGridNDSound.ND', 'RealFPGridNDSound.NDPure')
        exp = re.sub(r'(?<![\w.])(ndRange|ndLeafRange|ndRange_trans|ndLeafRange_trans|ndRange_of_leaves|nd_sound_sub|nd_sound_closed)(?=\s)',
                     r'XP.ND.\1', exp)
        assert fp[f] == exp, f
        assert_pure_imports(fp[f], f)
        assert not re.search(r'(?<![\w.])ndRange ', fp[f])
    if kind == 'fine':
        assert any(f.startswith('L0_') for f in fp) and 'XP.ND.ndRange_of_leaves' in fp['Assemble.lean']
    else:
        assert 'C0.lean' in fp and 'XP.ND.ndRange Db rootsTxt blob 0 3 = true := by native_decide' in fp['C0.lean']


def test_pure_lean_texts():
    w = pure_lean.witness_text('PFX', 'tool', guard=True)
    assert_pure_imports(w, 'Witness')
    assert 'import PFX.Guard' in w and w.count('by native_decide') == 1
    assert 'theorem A_valid : validV RealFP.N6.PairTab.qs 3 A Ws = true := by native_decide' in w
    assert 'import PFX.Guard' not in pure_lean.witness_text('PFX', 'tool')
    gtxt = pure_lean.guard_text('PFX', 'tool')
    assert 'backendId ()) != 2' in gtxt and 'theorem' not in gtxt


def test_tab_lean_pure(tmp_path, monkeypatch):
    import tab
    T = types.SimpleNamespace(axes=[(4, 0, 0, '0' * 16, '0' * 16), (4, 0, 0, '0' * 16, '0' * 16)], num=2, den=3,
                              zlo_bits='0' * 16, rows=['0' * 16 * 4] * 4, sha='ab' * 32, n0=4, n1=4)
    monkeypatch.setattr(tab, 'read_table', lambda p: T)
    monkeypatch.setattr(tab, 'read_jobs', lambda jf, T: {i: ['0'] * 4 for i in range(4)})
    out = {}
    for pure in (False, True):
        a = types.SimpleNamespace(table='t', jobs=['j'], module_prefix='PFX', qs_module='Q', qs_def='QS',
                                  o=str(tmp_path / str(pure)), rows_per_module=2, pure=pure)
        tab.cmd_lean(a)
        out[pure] = open(tmp_path / str(pure) / 'PFX' / 'Rows2.lean').read()
    assert 'theorem ok2 : checkTabRows QS Th tabL 2 rows2 = true := by native_decide' in out[False]
    assert 'theorem ok2 : RealFP.Grid.VPure.checkTabRowsP QS A Th tabL 2 rows2 = true := by native_decide' in out[True]
    a = types.SimpleNamespace(table='t', jobs=['j'], module_prefix='PFX', qs_module='Q', qs_def='QS',
                              o=str(tmp_path / 'nopure'), rows_per_module=2)   # no 'pure' attribute: default
    tab.cmd_lean(a)
    assert open(tmp_path / 'nopure' / 'PFX' / 'Rows2.lean').read() == out[False]


TABLES = os.environ.get('REALFP_N6_TABLES', '/var/tmp/repl/camp2/tables')


@pytest.mark.skipif(not os.path.exists(os.path.join(TABLES, 'tab_d2.table')), reason='N=6 table data not present')
def test_gen_tabcert_finecert_pure(tmp_path):
    n6 = N6
    for script, src, jobs, P, ok in [('gen_tabcert.py', 'tab_d2.table', 'tabjobs', 'RealFPGridN6TabGenPure', 'Rows0.lean'),
                                     ('gen_finecert.py', 'tab_fine_v2.refine', 'finejobs', 'RealFPGridN6FineGenPure', 'Recs0.lean')]:
        subprocess.run([sys.executable, os.path.join(n6, script), os.path.join(TABLES, src), os.path.join(TABLES, jobs),
                        str(tmp_path), '--pure', '--backend-guard'], check=True, stdout=subprocess.DEVNULL)
        d = tmp_path / P
        for f in os.listdir(d):
            assert_pure_imports(open(d / f).read(), f)
        assert 'import %s.Guard' % P in open(d / 'Witness.lean').read()
        assert 'A_valid' in open(d / 'Assemble.lean').read() and 'A ' in open(d / ok).read()
        with pytest.raises(subprocess.CalledProcessError):
            subprocess.run([sys.executable, os.path.join(n6, script), os.path.join(TABLES, src), os.path.join(TABLES, jobs),
                            str(tmp_path / 'x'), '--backend-guard'], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
