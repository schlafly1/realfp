#!/usr/bin/env python3
"""Check that `RealFPGrid/Pilot/FourSqCover.lean` (`def FourSqCover`) states exactly the statement
of `FourSqWidest.lean` (the `example`), by comparing the SHA-256 of both statement texts (from the
first `∀` to the last atom, surrounding whitespace removed). Expected:
9bb944e578e3c855298a0ec92702046b1aa1ae52305aa9beb9a88e45cc5c0604."""
import hashlib, os, sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, '..', '..', '..'))
WANT = '9bb944e578e3c855298a0ec92702046b1aa1ae52305aa9beb9a88e45cc5c0604'


def digest(text):
    return hashlib.sha256(text.strip().encode('utf-8')).hexdigest()


src = open(os.path.join(here, 'FourSqWidest.lean'), encoding='utf-8').read()
i = src.index('example :') + len('example :')
j = src.index(':= by', i)
a = digest(src[i:j])

mod = open(os.path.join(root, 'RealFPMathlib', 'RealFPGrid', 'Pilot', 'FourSqCover.lean'), encoding='utf-8').read()
k = mod.index('def FourSqCover : Prop :=') + len('def FourSqCover : Prop :=')
e = mod.index('end RealFP.Grid.Pilot', k)
b = digest(mod[k:e])

print(f"FourSqWidest.lean statement: {a}")
print(f"FourSqCover def:             {b}")
ok = a == b == WANT
print("OK" if ok else "MISMATCH")
sys.exit(0 if ok else 1)
