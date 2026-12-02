"""realfp: Python front end for the realfp Lean 4 interval library.

Python is **untrusted**: it searches for certificates (approximate inverses, eigenvectors,
Gram matrices, ...) and writes Lean files; Lean's proved checkers decide.  ``Result.proved``
is True only when Lean accepted the file and ``#print axioms`` shows standard axioms only
(plus the ``native_decide`` axiom, reported as ``Result.trust == "native"``).
"""
from ._version import LEAN_TOOLCHAIN, REALFP_REV, REALFP_URL, __version__
from .project import Job, Project, RealfpError, Session, find_lake, find_theorems, init
from .result import Message, Result

__all__ = ["Project", "Session", "Result", "Message", "Job", "RealfpError", "init", "find_lake",
           "find_theorems", "__version__", "LEAN_TOOLCHAIN", "REALFP_REV", "REALFP_URL"]
