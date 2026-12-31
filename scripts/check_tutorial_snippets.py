#!/usr/bin/env python3
"""Check that every line of every ```lean block in TUTORIAL.md (except the lakefile example)
occurs in RealFPMathlib/RealFPMathlib/Examples/Tutorial.lean (or, for the "Adding a function"
section, RealFPMathlib/Extensions/*.lean, the Examples of the same name where there is one, and
Examples/MultiArgExt.lean), which the default build compiles.
Trailing `-- comments` and comment-only lines are ignored. Run from the repository root.
Looks for docs/TUTORIAL.md, then TUTORIAL.md at the repo root.
Also checks that each Lean example in README.md occurs in the compiled file linked
just before it.
"""
import glob, os, re, sys
md_path = next((p for p in ('docs/TUTORIAL.md', 'TUTORIAL.md') if os.path.exists(p)), None)
if md_path is None:
    print('TUTORIAL.md not found (tried docs/TUTORIAL.md and TUTORIAL.md)')
    sys.exit(1)
md = open(md_path).read()
ext = sorted(glob.glob('RealFPMathlib/RealFPMathlib/Extensions/*.lean'))  # "Adding a function"
examples = 'RealFPMathlib/RealFPMathlib/Examples/'
# Not every extension has an example file of its own (Logb is covered by MultiArgExt).
ext_examples = [p for p in (examples + os.path.basename(e) for e in ext) if os.path.exists(p)]
lean = '\n'.join(open(p).read() for p in
    [examples + 'Tutorial.lean'] + ext + ext_examples + [examples + 'MultiArgExt.lean'])
strip = lambda l: re.sub(r'\s+--.*$', '', l).strip()
have = {strip(l) for l in lean.splitlines()}
missing = [t for b in re.findall(r'```lean\n(.*?)```', md, re.S) if 'import Lake' not in b
           for t in map(strip, b.splitlines()) if t and not t.startswith('--') and t not in have]
for t in missing: print('not in Tutorial.lean:', t)
readme_missing = []
if os.path.exists('README.md'):
    readme = open('README.md').read()
    for m in re.finditer(r'^```lean\n(.*?)^```', readme, re.S | re.M):
        block = m.group(1)
        if 'import Lake' in block or re.search(r'^require ', block, re.M):
            continue  # lakefile dependency snippets
        before = readme[:m.start()].rstrip().split('\n\n')[-1]
        links = re.findall(r'\]\(([^)#]+\.lean)\)', before)
        if len(links) != 1 or not os.path.isfile(links[0]):
            readme_missing.append('README block has no single compiled source: ' + before)
            continue
        source_lines = [strip(l) for l in open(links[0]).read().splitlines()]
        lines = [strip(l) for l in block.splitlines()]
        lines = [l for l in lines if l and not l.startswith('--')]
        imports = [l for l in lines if l.startswith('import ')]
        body = [l for l in lines if not l.startswith('import ')]
        nonempty = [l for l in source_lines if l and not l.startswith('--')]
        found = bool(body) and any(nonempty[i:i + len(body)] == body
                                   for i in range(len(nonempty) - len(body) + 1))
        if not found or any(l not in nonempty for l in imports):
            readme_missing.append('not in ' + links[0] + ':\n' + block.rstrip())
for t in readme_missing:
    print(t)
missing += readme_missing
print('ok' if not missing else f'{len(missing)} missing line(s) ({md_path})')
sys.exit(1 if missing else 0)
