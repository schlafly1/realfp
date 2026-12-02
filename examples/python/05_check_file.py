"""Judge an existing Lean file: every top-level theorem/example must compile and depend only on
the standard axioms (or the native_decide axiom, if you allow it)."""
import sys

from _common import project

proj = project()
path = sys.argv[1] if len(sys.argv) > 1 else None
if path is None:
    import tempfile, pathlib
    path = pathlib.Path(tempfile.mkdtemp()) / "Demo.lean"
    path.write_text("theorem add_comm' (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
                    "example : (2 : Nat) + 2 = 4 := by decide\n")
r = proj.check_file(path, allow_native=False)
print(r)
sys.exit(0 if r.proved else 1)
