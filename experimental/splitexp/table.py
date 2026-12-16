#!/usr/bin/env python3
"""Compile STATS lines (run.sh output files) into a table and geometric-mean ratios vs rotate.
usage: table.py res1.txt [res2.txt ...]   metric: tree nodes (boxes also shown)."""
import sys, re, math, collections
rows = collections.OrderedDict()
for f in sys.argv[1:]:
    for l in open(f):
        if 'STATS' not in l: continue
        n = l.split()[0]
        kv = dict(re.findall(r'(\w+)=(\S+)', l[l.index('STATS'):]))
        nodebudget = '--budget nodes' in l
        bud = re.search(r'budget=(\d+)', l).group(1)
        if not nodebudget and 'rule=rotate' not in l and False: pass
        key = (n, nodebudget)
        rows.setdefault(key, {})[kv['rule']] = dict(closed=int(kv.get('closed', 0)), nodes=int(kv.get('nodes', 0)),
            boxes=int(kv.get('boxes', 0)), leaves=int(kv.get('leaves', 0)), secs=float(kv.get('secs', 0)),
            maxd=int(kv.get('maxdepth', 0)), budget=int(bud), to=int(kv.get('timeout', 0)))
rules = ['rotate', 'widest', 'sens', 'hybrid', 'widestrel', 'trial']
print('| record | budget | ' + ' | '.join(rules) + ' |'); print('|---|---|' + '---|' * len(rules))
ratios = collections.defaultdict(list)
for (n, nb), r in rows.items():
    if nb is False and any('--budget' in x for x in ()): pass
    cells = []
    for ru in rules:
        c = r.get(ru)
        if not c: cells.append('-'); continue
        if c['to']: cells.append('timeout'); continue
        s = '%.3gM nodes / %.3gM boxes / %.0fs' % (c['nodes'] / 1e6, c['boxes'] / 1e6, c['secs'])
        s += '' if c['closed'] else ' OPEN'
        cells.append(s)
    b = next(iter(r.values()))['budget']
    print('| %s%s | %s | %s |' % (n, '' if nb else ' (box budget)', '%.0e' % b, ' | '.join(cells)))
    rot = r.get('rotate')
    if rot and rot['closed']:
        for ru in rules[1:]:
            c = r.get(ru)
            if c and c['closed'] and not c['to']:
                ratios[ru].append((n, rot['nodes'] / c['nodes'], rot['secs'] / max(c['secs'], 0.01)))
print()
for ru, v in ratios.items():
    g = math.exp(sum(math.log(x[1]) for x in v) / len(v)); gt = math.exp(sum(math.log(x[2]) for x in v) / len(v))
    print('%-10s n=%d  geomean node ratio rotate/%s = %.2fx  (time %.2fx)  min %.2f max %.2f' % (ru, len(v), ru, g, gt, min(x[1] for x in v), max(x[1] for x in v)))
