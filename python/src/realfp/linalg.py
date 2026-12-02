"""Certificate emitters for realfp's verified linear algebra (``docs/LINALG.md``).

Search (untrusted, numpy): an approximate inverse ``R``, an approximate solution ``Xt`` and a
radius ``D`` (linear systems), or approximate eigenvectors ``X`` (symmetric eigenvalues).
Check (trusted, Lean): ``linCheck`` / ``eigCheck`` evaluate ``I - R A`` etc. in interval
arithmetic with directed rounding, and the theorems ``linCheck_sound`` / ``eigCheck_sound``
turn a passing check into a statement about the *exact real matrix* written in the file.

Matrices go into the Lean statement as exact rationals (a Python ``float`` is converted with its
exact binary value, a ``Fraction`` / ``int`` / decimal string stays exact).  The certificate goes
in as raw IEEE bit patterns.  If Python's numbers are wrong, Lean's check simply fails.
"""
from __future__ import annotations

import math
import re
from fractions import Fraction
from typing import List, Optional, Sequence, Tuple

import numpy as np

from .emit import LeanFile, default_project, need_mathlib
from .lean import DECODE_PRELUDE, bits_string, ident, rat, rat_matrix_def, to_fraction
from .project import Project
from .result import Result

EPS = 2.0 ** -53


# ---------------------------------------------------------------------------------------------
# Input handling
# ---------------------------------------------------------------------------------------------
def frac_matrix(A) -> List[List[Fraction]]:
    """``A`` (array-like, 2-D) as a list of rows of exact ``Fraction``."""
    arr = A.tolist() if hasattr(A, "tolist") else list(A)
    if arr and not isinstance(arr[0], (list, tuple)):
        raise ValueError("expected a 2-D matrix")
    return [[to_fraction(v) for v in row] for row in arr]


def float_matrix(F: Sequence[Sequence[Fraction]]) -> np.ndarray:
    return np.array([[float(v) for v in row] for row in F], dtype=np.float64).reshape(len(F), -1)


def _check_square(F):
    n = len(F)
    if n == 0 or any(len(r) != n for r in F):
        raise ValueError("expected a non-empty square matrix")
    return n


# ---------------------------------------------------------------------------------------------
# Linear systems: A X = B
# ---------------------------------------------------------------------------------------------
def lin_certificate(A: np.ndarray, B: np.ndarray, rad_B: Optional[np.ndarray] = None,
                    inflate: float = 4.0):
    """Untrusted certificate ``(R, Xt, D)`` for ``A X = B`` (all float64).

    ``R ≈ A⁻¹`` (one Newton-Schulz correction), ``Xt`` refined twice, and
    ``D_l ≈ inflate · β_l / (1 - α)`` with α = max-row-sum of ``|I - R A|`` and β_l = max |R(B - A Xt)|,
    both computed in floating point and widened by a rounding-error allowance.  Returns
    ``(R, Xt, D, alpha)``; ``alpha >= 1`` means R is too poor for the check to pass.
    """
    n = A.shape[0]
    I = np.eye(n)
    R = np.linalg.inv(A)
    R = R + R @ (I - A @ R)
    Xt = R @ B
    for _ in range(2):
        Xt = Xt + R @ (B - A @ Xt)
    absA, absR = np.abs(A), np.abs(R)
    C = I - R @ A
    Cerr = (n + 2) * EPS * (absR @ absA + I)
    rho = (np.abs(C) + Cerr).sum(axis=1)
    alpha = float(rho.max())
    Z = R @ (B - A @ Xt)
    Zerr = (n + 4) * EPS * (absR @ (np.abs(B) + absA @ np.abs(Xt)))
    if rad_B is not None:
        Zerr = Zerr + absR @ rad_B
    beta = (np.abs(Z) + Zerr).max(axis=0)
    if alpha < 1:
        D = inflate * beta / (1.0 - alpha)
    else:
        D = np.zeros_like(beta)
    D = np.maximum(D * (1 + 1e-9), 1e-290)
    return R, Xt, D, alpha


def _bounds_lean(bnds) -> str:
    if not bnds:
        return "[]"
    return "[" + ", ".join(f"({i}, {l}, {rat(lo)}, {rat(hi)})" for i, l, lo, hi in bnds) + "]"


_LIN_PROOF = """\
theorem lin_check : linCheck (ratMat {n} aq) (ratRect {n} {m} bq) Rb Xtb Db = true := by
  native_decide

theorem within_check : certWithin (ratMat {n} aq) (ratRect {n} {m} bq) ⟨Rb, Xtb, Db⟩ bnds = true := by
  native_decide

/-- **`A` is invertible** (exact rational matrix `A`). -/
theorem invertible : (Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ)).det ≠ 0 :=
  det_ne_zero_of_linCheck lin_check (ratMat_mem {n} aq) (ratRect_mem {n} {m} bq)

/-- **Every solution of `A X = B` obeys the listed bounds** (and `A` is invertible). -/
theorem solution {{X : Matrix (Fin {n}) (Fin {m}) ℝ}}
    (hX : (Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ)) * X =
      Matrix.of fun (i : Fin {n}) (l : Fin {m}) => ((bq i l : ℚ) : ℝ)) :
    (Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ)).det ≠ 0 ∧
      ∀ (i : Fin {n}) (l : Fin {m}) (lo hi : ℚ), ((i : ℕ), (l : ℕ), lo, hi) ∈ bnds →
        (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) :=
  bounds_of_certWithin within_check (ratMat_mem {n} aq) (ratRect_mem {n} {m} bq) hX
"""


def emit_solve(A, b=None, bounds=None, name: str = "solve", cert=None) -> LeanFile:
    """Lean file proving: ``A`` is invertible, and every solution of ``A X = B`` lies within
    ``bounds`` (a list of ``(i, l, lo, hi)``; may be empty).  ``b=None`` means ``B = I`` (bounds
    on the inverse).  ``cert=(R, Xt, D)`` overrides the numpy certificate."""
    Af = frac_matrix(A)
    n = _check_square(Af)
    if b is None:
        Bf = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    else:
        bb = b.tolist() if hasattr(b, "tolist") else list(b)
        if bb and not isinstance(bb[0], (list, tuple)):
            bb = [[v] for v in bb]
        Bf = [[to_fraction(v) for v in row] for row in bb]
        if len(Bf) != n:
            raise ValueError("b must have the same number of rows as A")
    m = len(Bf[0])
    Af_, Bf_ = float_matrix(Af), float_matrix(Bf)
    if cert is None:
        R, Xt, D, alpha = lin_certificate(Af_, Bf_)
    else:
        R, Xt, D = (np.asarray(c, dtype=np.float64) for c in cert)
        alpha = float("nan")
    ns = ident(name)
    lines = [
        "import RealFPMathlib.LinSolve", "",
        "open Interval64 Interval64.Lin RealFP.Lin Matrix", "",
        DECODE_PRELUDE,
        f"namespace RealfpGen.{ns}", "",
        "-- the exact rational data (this is the statement)",
        rat_matrix_def("aq", Af), rat_matrix_def("bq", Bf), "",
        "-- the untrusted certificate: IEEE-754 binary64 bit patterns",
        f'def Rb : FloatArray := realfpDecode "{bits_string(R)}"',
        f'def Xtb : FloatArray := realfpDecode "{bits_string(Xt)}"',
        f'def Db : FloatArray := realfpDecode "{bits_string(D)}"', "",
        f"def bnds : List Bound := {_bounds_lean(bounds)}", "",
        _LIN_PROOF.format(n=n, m=m), "",
        "-- printed for information only (never evidence of a proof)",
        "#eval show IO Unit from do",
        f"  let out := linOut (ratMat {n} aq) (ratRect {n} {m} bq) Rb Xtb Db",
        f"  for i in [0:{n}] do",
        f"    for l in [0:{m}] do",
        "      let e := enclOf " + str(m) + " out i l",
        '      IO.println s!"REALFP_ENCL lin_{i}_{l} {e.lo.toBits} {e.hi.toBits}"',
        "", f"end RealfpGen.{ns}", ""]
    stmt = (f"for the exact {n}x{n} rational matrix A in the file: det A != 0"
            + (f", and every X with A X = B lies in the {len(bounds)} listed bound(s)" if bounds else ""))
    decls = [f"RealfpGen.{ns}.invertible", f"RealfpGen.{ns}.solution"]
    return LeanFile(name=f"Solve_{ns}", source="\n".join(lines), declarations=decls, native=True,
                    statement=stmt, meta={"alpha": alpha, "n": n, "m": m, "A": Af_, "B": Bf_,
                                          "Xt": Xt, "D": D})


def parse_enclosures(result: Result, prefix: str, shape: Tuple[int, int]) -> np.ndarray:
    """Enclosure array of shape ``shape + (2,)`` (float64 ``lo``, ``hi``) from the
    ``REALFP_ENCL`` lines of a run.  Display / bound-suggestion only; the proof is Lean's."""
    out = np.full(tuple(shape) + (2,), np.nan)
    for key, body in result.enclosures.items():
        mt = re.fullmatch(rf"{prefix}_(\d+)_(\d+)", key)
        if not mt:
            continue
        i, l = int(mt.group(1)), int(mt.group(2))
        lo_b, hi_b = (int(t) for t in body.split())
        out[i, l, 0] = np.array([lo_b], dtype=np.uint64).view(np.float64)[0]
        out[i, l, 1] = np.array([hi_b], dtype=np.uint64).view(np.float64)[0]
    return out


def _outward(q: Fraction, digits: int, up: bool) -> Fraction:
    s = Fraction(10) ** digits
    v = q * s
    return Fraction(math.ceil(v) if up else math.floor(v)) / s


def solve(A, b=None, bounds="auto", tol: Optional[float] = None, digits: int = 6,
          project: Optional[Project] = None, name: str = "solve", timeout: Optional[float] = None
          ) -> Result:
    """Prove ``A`` invertible and bound the solution ``X`` of ``A X = b`` (``b=None``: ``A⁻¹``).

    ``bounds``: ``"auto"`` (default) asks Lean for the enclosures of a first run, rounds them
    outward to ``digits`` decimal digits and proves those; ``None`` proves invertibility only;
    or an explicit list of ``(i, l, lo, hi)``.  ``tol`` instead claims ``|X_il - Xt_il| <= tol``
    around Python's own approximate solution.  Returns a :class:`Result`; the claimed bounds are
    in ``result.statement`` and in the Lean source.
    """
    proj = project or default_project()
    need_mathlib(proj)
    f0 = emit_solve(A, b, None, name)
    Xt, n, m = f0.meta["Xt"], f0.meta["n"], f0.meta["m"]
    if f0.meta["alpha"] >= 1:
        r = Result(proved=False, reason=f"numpy's approximate inverse is not contractive "
                   f"(max row sum of |I - R A| is {f0.meta['alpha']:.3g} >= 1): the matrix is too "
                   "ill-conditioned for binary64; no certificate was tried")
        r.statement = f0.statement
        return r
    if tol is not None:
        bounds = [(i, l, to_fraction(float(Xt[i, l])) - to_fraction(tol),
                   to_fraction(float(Xt[i, l])) + to_fraction(tol)) for i in range(n) for l in range(m)]
    elif bounds == "auto":
        pass1 = proj.check(f0.source, [], name=f"{f0.name}_pass1", timeout=timeout)
        enc = parse_enclosures(pass1, "lin", (n, m))
        if np.isnan(enc).any():
            pass1.reason = pass1.reason or "Lean did not print the enclosures (the check failed?)"
            pass1.statement = f0.statement
            return pass1
        bounds = [(i, l, _outward(to_fraction(float(enc[i, l, 0])), digits, False),
                   _outward(to_fraction(float(enc[i, l, 1])), digits, True))
                  for i in range(n) for l in range(m)]
    f = emit_solve(A, b, bounds, name)   # same numpy certificate as pass 1 (deterministic)
    r = f.prove(proj, timeout)
    r.statement = f.statement
    return r
