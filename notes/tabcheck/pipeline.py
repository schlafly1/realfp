#!/usr/bin/env python3
"""Full N=6 table-cell check pipeline (one instance): tab.py jobs per block (8 threads), Lean checkTabRows per block
(overlapped, one Lean process at a time). Logs in this directory."""
import os, sys, time, json, subprocess, resource, fcntl, re
D = '/workspace/realfp-notes/n6mvs/tabcheck'
REPO = '/workspace/realfp-n6mvs'
T = '/workspace/n6proto/producer/data/tab_d2.table'
QS = '/workspace/n6proto/producer/data/qs.problem'
BLK = 24
lock = open(D + '/pipeline.lock', 'w')
try: fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
except OSError: print('another instance is running'); sys.exit(3)
open(D + '/pipeline.pid', 'w').write(str(os.getpid()))
log = open(D + '/pipeline.log', 'a')
def L(*a):
    s = time.strftime('%H:%M:%S ') + ' '.join(str(x) for x in a); log.write(s + '\n'); log.flush()
t0 = time.time(); L('START wall', time.strftime('%Y-%m-%d %H:%M:%S %Z'))
out = subprocess.run(['python3', REPO + '/grid/n6/tab.py', 'check', T], capture_output=True, text=True); L('tab.py check:', out.stdout.strip(), out.stderr.strip())
L('git', subprocess.run(['git', '-C', REPO, 'rev-parse', '--short', 'HEAD'], capture_output=True, text=True).stdout.strip())
lean = None; lean_meta = None
results = {}      # i0 -> dict
def finish_lean():
    global lean, lean_meta
    if lean is None: return
    rc = lean.wait(); i0, lf = lean_meta
    txt = open(lf).read()
    m = re.search(r'BLOCK rows (\d+) fail (\d+) failcells (\d+) cells_checked (\d+) vacuous (\d+) check_ms ([\d.]+)', txt)
    results[i0]['lean_rc'] = rc
    if m: results[i0].update(rows=int(m[1]), fail=int(m[2]), failcells=int(m[3]), cells=int(m[4]), vac=int(m[5]), check_ms=float(m[6]))
    else: results[i0]['lean_error'] = True
    L('lean block', i0, 'rc', rc, results[i0])
    lean = None
for i0 in range(0, 1200, BLK):
    i1 = min(1200, i0 + BLK); jf = '%s/jobs/rows_%d.jobs' % (D, i0)
    results[i0] = {'rows': 0}
    ts = time.time()
    p = subprocess.run(['python3', REPO + '/grid/n6/tab.py', 'jobs', T, '--qs', QS, '--rows', '%d:%d' % (i0, i1), '-o', jf,
                        '--bin', REPO + '/grid/build/realfp-grid', '--threads', '8', '--work', D + '/work'], capture_output=True, text=True)
    results[i0]['gen_s'] = round(time.time() - ts, 1); results[i0]['gen_rc'] = p.returncode
    L('jobs rows %d:%d rc %d %.1fs' % (i0, i1, p.returncode, time.time() - ts), p.stdout.strip(), p.stderr.strip()[:2000])
    finish_lean()
    if p.returncode != 0: results[i0]['gen_failed'] = p.stderr.strip(); continue
    lf = '%s/lean_%d.log' % (D, i0)
    lean = subprocess.Popen('cd %s/RealFPMathlib && TAB=%s JOBS=%s lake lean ../grid/n6/TabRun.lean' % (REPO, T, jf), shell=True,
                            stdout=open(lf, 'w'), stderr=subprocess.STDOUT)
    lean_meta = (i0, lf)
finish_lean()
ru = resource.getrusage(resource.RUSAGE_CHILDREN)
tot = dict(wall_s=round(time.time() - t0, 1), cpu_user_s=round(ru.ru_utime, 1), cpu_sys_s=round(ru.ru_stime, 1),
           rows=sum(r.get('rows', 0) for r in results.values()), cells=sum(r.get('cells', 0) for r in results.values()),
           vacuous=sum(r.get('vac', 0) for r in results.values()), failed_rows=sum(r.get('fail', 0) for r in results.values()),
           failcells=sum(r.get('failcells', 0) for r in results.values()),
           gen_failed_blocks=[i for i, r in results.items() if 'gen_failed' in r], lean_error_blocks=[i for i, r in results.items() if r.get('lean_error')],
           gen_s=round(sum(r.get('gen_s', 0) for r in results.values()), 1), lean_check_s=round(sum(r.get('check_ms', 0) for r in results.values()) / 1000, 1))
json.dump({'total': tot, 'blocks': results}, open(D + '/summary.json', 'w'), indent=1)
L('DONE', tot)
