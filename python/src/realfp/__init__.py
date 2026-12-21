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
    realfp.LP(c, A_ub, b_ub, bounds=(0, 10)).prove()      # float duals, Lean checks (docs/LP.md)
    realfp.SDP.maxcut(5, edges).prove()                   # SDP weak-duality bound (docs/SDP.md)
    realfp.prove_linear("3*x + 5*y <= 36", ["x <= 4", "2*y <= 12", "3*x + 2*y <= 18"])
    realfp.finite_sum("1/i**2", "i", 1, 100, lo="pi**2/6 - 1/100")
    realfp.eventually("n**3 <= 2**n", cutoff=10)
    realfp.root("cos(x) == x", (0, 1), digits=19)     # exactly one root, 19 digits (128-bit path)
    realfp.root_system(["x**2 + y == 2", "x + y**2 == 2"], {"x": (0.9, 1.1), "y": (0.9, 1.1)})

Binary64 interval arithmetic in Python (no Lean needed; same kernels as Lean's backend)::

    from realfp import Interval64 as I
    (I("0.1") + I(1.0, 2.0)) / I(0.0, 4.0)      # see realfp.interval and docs/PYTHON_INTERVAL64.md
    realfp.batch_mul(a_lo, a_hi, b_lo, b_hi)    # float64 buffers (numpy, array.array, memoryview)
    realfp.backend()                            # "avx512", "rn+err", "ctypes:...", or "python"
"""
from ._version import LEAN_TOOLCHAIN, REALFP_REV, REALFP_URL, __version__
from .bounds import (Cutoff, Extremum, bound, eventually, finite_sum, integral, least_cutoff,
                     maximize, minimize, prove)
from .emit import LeanFile, default_project, set_default_project
from .expr import TranslationError, translate
from .lp import LP, LPCertificate, LPPointCertificate, LPSolution, lp_solve, prove_linear
from .milp import MILP, MILPCertificate
from .qp import QP, QPCertificate
from .nlopt import Enclosure, enclose_max, enclose_min
from .lyapunov import lyapunov
from .sdp import SDP, SDPCertificate, BlockSDP
from .linalg import (eigenvalues, expm, least_squares, pos_def, singular_values, solve,
                     sparse_solve, stability)
from .precheck import (Precheck, precheck_bound, precheck_integral, precheck_linear,
                       precheck_posdef, precheck_sum)
from .project import Job, Project, RealfpError, Session, find_lake, find_theorems, init
from .result import Message, Result
from .roots import find_root, find_root_system, no_root, root, root_system
from .sos import sos as prove_sos
from .sos import SOS, lower_bound as sos_lower_bound
from .interval import (DISJOINT, INDETERMINATE, INTERSECTS, Interval64, IntervalArray,
                       PLANE_IN, PLANE_OUT, PLANE_UNCERTAIN, acos, atan2, backend, batch,
                       batch_abs, batch_acos, batch_add, batch_atan2, batch_cos, batch_cross3,
                       batch_det3x3, batch_div, batch_div_whole, batch_dot3, batch_hull,
                       batch_hypot, batch_hypot3, batch_intersect, batch_mul, batch_neg,
                       batch_norm2, batch_plane, batch_plane_classify,
                       batch_point_segment_dist2, batch_point_triangle_dist2,
                       batch_ray_triangle_intersect, batch_segment_triangle_intersect,
                       batch_sin, batch_sqr, batch_sqrt, batch_sub, batch_sum,
                       batch_triangle_area, batch_triangle_volume, batch_triple_product,
                       batch_centered_form, batch_mean_value_form, centered_form, mean_value_form,
                       triangle_triangle_intersect, batch_triangle_triangle_intersect, segment_segment_intersect_2d, batch_segment_segment_intersect_2d, segment_segment_dist2, batch_segment_segment_dist2, solve2x2, solve3x3, batch_solve2x2, batch_solve3x3,
                       check_rounding, cos, errstate, get_invalid_policy, hypot,
                       point_segment_dist2, point_triangle_dist2, ray_triangle_intersect,
                       segment_triangle_intersect, set_invalid_policy, sin)
from . import certify, predicates

__all__ = [
    "Project", "Session", "Result", "Message", "Job", "RealfpError", "LeanFile", "init",
    "find_lake", "find_theorems", "set_default_project", "default_project",
    "bound", "prove", "minimize", "maximize", "Extremum", "enclose_min", "enclose_max", "Enclosure", "lyapunov", "integral", "finite_sum",
    "eventually", "least_cutoff", "Cutoff",
    "root", "root_system", "no_root", "find_root", "find_root_system",
    "solve", "eigenvalues", "pos_def", "singular_values", "least_squares", "stability", "expm",
    "sparse_solve",
    "prove_sos", "SOS", "sos_lower_bound", "LP", "LPCertificate", "LPPointCertificate", "LPSolution", "lp_solve", "prove_linear", "MILP", "MILPCertificate", "QP", "QPCertificate", "SDP", "SDPCertificate", "BlockSDP",
    "translate", "TranslationError",
    "Precheck", "precheck_bound", "precheck_sum", "precheck_integral", "precheck_linear",
    "precheck_posdef",
    "Interval64", "backend", "check_rounding", "errstate", "get_invalid_policy", "set_invalid_policy",
    "batch_add", "batch_sub", "batch_mul", "batch_div", "batch_div_whole", "batch_sqrt", "batch_sqr",
    "batch_neg", "batch_abs", "batch_hull", "batch_intersect", "batch_dot3", "batch_cross3", "batch_plane",
    "batch_plane_classify", "batch_triangle_volume", "batch_triangle_area",
    "PLANE_IN", "PLANE_OUT", "PLANE_UNCERTAIN",
    "DISJOINT", "INDETERMINATE", "INTERSECTS",
    "sin", "cos", "acos", "atan2", "hypot",
    "batch_sin", "batch_cos", "batch_acos", "batch_atan2", "batch_hypot",
    "batch_norm2", "batch_hypot3", "batch_det3x3", "batch_triple_product", "batch_sum",
    "point_segment_dist2", "batch_point_segment_dist2",
    "point_triangle_dist2", "batch_point_triangle_dist2",
    "segment_triangle_intersect", "batch_segment_triangle_intersect",
    "ray_triangle_intersect", "batch_ray_triangle_intersect",
    "centered_form", "mean_value_form", "batch_centered_form", "batch_mean_value_form",
    "triangle_triangle_intersect", "batch_triangle_triangle_intersect", "segment_segment_intersect_2d", "batch_segment_segment_intersect_2d", "segment_segment_dist2", "batch_segment_segment_dist2", "solve2x2", "solve3x3", "batch_solve2x2", "batch_solve3x3",
    "batch", "IntervalArray", "certify", "predicates",
    "__version__", "LEAN_TOOLCHAIN", "REALFP_REV", "REALFP_URL",
]
