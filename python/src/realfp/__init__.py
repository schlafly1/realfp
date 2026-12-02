"""realfp: Python front end for the realfp Lean 4 interval library.

Python is **untrusted**: it searches for certificates (approximate inverses, eigenvectors,
Gram matrices, ...) and writes Lean files; Lean's proved checkers decide.  ``Result.proved``
is True only when Lean accepted the file and ``#print axioms`` shows standard axioms only
(plus the ``native_decide`` axiom, reported as ``Result.trust == "native"``).

Quick tour (needs a Lean project that depends on realfp: ``realfp.init(dir)`` makes one)::

    import realfp
    realfp.set_default_project(realfp.Project("path/to/project"))
    r = realfp.bound("exp(x)", hi="1 + x + x**2", domain={"x": (0, 1)})
    r.proved, r.trust, r.axioms
    realfp.eigenvalues(A, pd=True)       # symmetric rational matrix A
    realfp.solve(A, b)                   # invertibility + enclosure of the solution
    realfp.prove_sos("2*x*y <= x**2 + y**2")
    realfp.finite_sum("1/i**2", "i", 1, 100, lo="pi**2/6 - 1/100")
    realfp.eventually("n**3 <= 2**n", cutoff=10)
"""
from ._version import LEAN_TOOLCHAIN, REALFP_REV, REALFP_URL, __version__
from .bounds import (Cutoff, Extremum, bound, eventually, finite_sum, integral, least_cutoff,
                     maximize, minimize, prove)
from .emit import LeanFile, default_project, set_default_project
from .expr import TranslationError, translate
from .linalg import (eigenvalues, least_squares, pos_def, singular_values, solve, stability)
from .precheck import (Precheck, precheck_bound, precheck_integral, precheck_linear,
                       precheck_posdef, precheck_sum)
from .project import Job, Project, RealfpError, Session, find_lake, find_theorems, init
from .result import Message, Result
from .sos import sos as prove_sos

__all__ = [
    "Project", "Session", "Result", "Message", "Job", "RealfpError", "LeanFile", "init",
    "find_lake", "find_theorems", "set_default_project", "default_project",
    "bound", "prove", "minimize", "maximize", "Extremum", "integral", "finite_sum",
    "eventually", "least_cutoff", "Cutoff",
    "solve", "eigenvalues", "pos_def", "singular_values", "least_squares", "stability",
    "prove_sos", "translate", "TranslationError",
    "Precheck", "precheck_bound", "precheck_sum", "precheck_integral", "precheck_linear",
    "precheck_posdef",
    "__version__", "LEAN_TOOLCHAIN", "REALFP_REV", "REALFP_URL",
]
