"""Lyapunov / Stein certificates for linear stability (a small SDP application).

``lyapunov(A)`` proves that every complex eigenvalue of the exact rational matrix ``A`` has
negative real part (continuous time, ``kind="hurwitz"``) or modulus ``< 1`` (discrete time,
``kind="schur"``).  Python (scipy, untrusted) solves ``AᵀP + PA = -I`` (or ``P - AᵀPA = I``),
rounds ``P`` to a symmetric rational matrix and computes ``Q = -(AᵀP + PA)`` (``P - AᵀPA``)
exactly; Lean proves ``P ≻ 0`` and ``Q ≻ 0`` with ``pos_def`` (exact rational congruence,
kernel), checks the matrix identity for ``Q`` by ``norm_num``, and concludes with
``RealFP.Lyap.hurwitz_of_lyapunov`` / ``schur_of_stein``.  Standard axioms only.

The statement is ``∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (A.map (↑))) μ → μ.re < 0``
(``‖μ‖ < 1`` for Schur).  ``Result.extra["P"]`` is the certificate (``Fraction`` rows).
"""
from __future__ import annotations

from fractions import Fraction
from typing import List, Optional

class _MissingNumpy:
    def __getattr__(self, name):
        raise ImportError(
            "this realfp function requires numpy (install with: pip install realfp[numpy])"
        )


try:
    import numpy as np
except ImportError:  # pragma: no cover
    np = _MissingNumpy()  # type: ignore[assignment]

from .emit import LeanFile, default_project, need_mathlib
from .lean import ident, real
from .linalg import _check_square, exact_ldl_pivots, float_matrix, frac_matrix
from .project import Project, RealfpError
from .result import Result

Mat = List[List[Fraction]]


def _mul(X: Mat, Y: Mat) -> Mat:
    n, m, k = len(X), len(Y[0]), len(Y)
    return [[sum((X[i][t] * Y[t][j] for t in range(k)), Fraction(0)) for j in range(m)]
            for i in range(n)]


def _T(X: Mat) -> Mat:
    return [list(r) for r in zip(*X)]


def q_matrix(A: Mat, P: Mat, kind: str) -> Mat:
    """Exact ``-(AᵀP + PA)`` (hurwitz) or ``P - AᵀPA`` (schur)."""
    n = len(A)
    if kind == "hurwitz":
        X, Y = _mul(_T(A), P), _mul(P, A)
        return [[-(X[i][j] + Y[i][j]) for j in range(n)] for i in range(n)]
    Z = _mul(_mul(_T(A), P), A)
    return [[P[i][j] - Z[i][j] for j in range(n)] for i in range(n)]


def certificate(A, kind: str = "hurwitz", digits_list=(4, 6, 8, 12, 16)) -> Optional[Mat]:
    """Untrusted search: a symmetric rational ``P`` with ``P ≻ 0`` and ``Q ≻ 0`` (exact
    Python pre-check), or ``None``."""
    import scipy.linalg as sl
    Af = frac_matrix(A)
    n = _check_square(Af)
    a = float_matrix(Af)
    I = np.eye(n)
    try:
        if kind == "hurwitz":
            Pf = sl.solve_continuous_lyapunov(a.T, -I)      # Aᵀ P + P A = -I
        elif kind == "schur":
            Pf = sl.solve_discrete_lyapunov(a.T, I)         # Aᵀ P A - P = -I
        else:
            raise ValueError("kind must be 'hurwitz' or 'schur'")
    except (np.linalg.LinAlgError, ValueError) as e:
        if isinstance(e, ValueError) and "kind" in str(e):
            raise
        return None
    if not np.all(np.isfinite(Pf)):
        return None
    Pf = (Pf + Pf.T) / 2
    scale = float(np.max(np.abs(Pf))) or 1.0
    for d in digits_list:
        s = 10 ** d
        P = [[Fraction(round(Pf[i][j] / scale * s), s) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i):
                P[i][j] = P[j][i]
        if exact_ldl_pivots(P) and exact_ldl_pivots(q_matrix(Af, P, kind)):
            return P
    return None


def _rows(M: Mat, ty: str) -> str:
    def lit(q: Fraction) -> str:
        if ty == "ℝ":
            return real(q)
        return f"({q.numerator} : ℚ)" if q.denominator == 1 else f"(({q.numerator} : ℚ) / {q.denominator})"
    return "!![" + "; ".join(", ".join(lit(v) for v in row) for row in M) + "]"


def _mat(M: Mat) -> str:
    n = len(M)
    return f"({_rows(M, 'ℝ')} : Matrix (Fin {n}) (Fin {n}) ℝ)"


def emit_lyapunov(A, P, kind: str = "hurwitz", name: str = "lyap") -> LeanFile:
    """Lean file: ``P ≻ 0``, ``Q ≻ 0`` (``pos_def``), the identity for ``Q`` checked over ``ℚ``
    by ``decide +kernel`` and cast to ``ℝ``, and the spectral conclusion."""
    Af, Pf = frac_matrix(A), frac_matrix(P)
    n = _check_square(Af)
    Q = q_matrix(Af, Pf, kind)
    a, p, q = _mat(Af), _mat(Pf), _mat(Q)
    if kind == "hurwitz":
        concl, lem = "μ.re < 0", "hurwitz_of_lyapunov"
        qof = lambda A_, P_: f"(-(Matrix.transpose {A_} * {P_} + {P_} * {A_}))"
        pushmap = "Matrix.map_neg _ (map_neg _), Matrix.map_add _ (map_add _)"
    else:
        concl, lem = "‖μ‖ < 1", "schur_of_stein"
        qof = lambda A_, P_: f"({P_} - Matrix.transpose {A_} * {P_} * {A_})"
        pushmap = "Matrix.map_sub _ (map_sub _)"
    pushmap += ", Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map"
    ns = ident(name)
    stmt = (f"∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' ({a}.map (↑) : "
            f"Matrix (Fin {n}) (Fin {n}) ℂ)) μ → {concl}")
    M = f"Matrix (Fin {n}) (Fin {n})"
    hb = max(200000, 20000 * n * n)
    cast = "ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num"
    src = f"""import RealFPMathlib

namespace RealfpGen.{ns}

def Aq : {M} ℚ := {_rows(Af, 'ℚ')}
def Pq : {M} ℚ := {_rows(Pf, 'ℚ')}
def Qq : {M} ℚ := {_rows(Q, 'ℚ')}

/-- The identity for `Q`, exactly over `ℚ` (kernel evaluation). -/
theorem Q_eq_q : {qof('Aq', 'Pq')} = Qq := by decide +kernel

set_option maxHeartbeats {hb} in
theorem castA : Aq.map (Rat.castHom ℝ) = {a} := by
  unfold Aq; {cast}
set_option maxHeartbeats {hb} in
theorem castP : Pq.map (Rat.castHom ℝ) = {p} := by
  unfold Pq; {cast}
set_option maxHeartbeats {hb} in
theorem castQ : Qq.map (Rat.castHom ℝ) = {q} := by
  unfold Qq; {cast}

theorem Q_eq : {qof(a, p)} = {q} := by
  rw [← castA, ← castP, ← castQ, ← Q_eq_q, {pushmap}]

set_option maxHeartbeats {hb} in
/-- Lyapunov certificate `P ≻ 0`. -/
theorem P_pd : {p}.PosDef := by
  pos_def

set_option maxHeartbeats {hb} in
/-- `Q ≻ 0` for the exact `Q`. -/
theorem Q_pd : {q}.PosDef := by
  pos_def

/-- Every complex eigenvalue of `A`: {concl}. -/
theorem stable : {stmt} :=
  RealFP.Lyap.{lem} P_pd (Q_eq ▸ Q_pd)

end RealfpGen.{ns}
"""
    return LeanFile(name=f"Lyap_{ns}", source=src, declarations=[f"RealfpGen.{ns}.stable"],
                    statement=stmt, meta={"P": Pf, "Q": Q})


def lyapunov(A, kind: str = "hurwitz", P=None, project: Optional[Project] = None,
             name: str = "lyap", timeout: Optional[float] = None) -> Result:
    """Prove Hurwitz (``kind="hurwitz"``) or Schur (``"schur"``) stability of the exact rational
    matrix ``A`` by a Lyapunov certificate (found by scipy unless ``P`` is given)."""
    proj = project or default_project()
    need_mathlib(proj)
    if P is None:
        P = certificate(A, kind)
        if P is None:
            r = Result(proved=False, reason=f"no Lyapunov certificate found (is A {kind}?)")
            return r
    f = emit_lyapunov(A, P, kind, name)
    r = f.prove(proj, timeout)
    r.statement = f.statement
    r.extra["P"] = f.meta["P"]
    r.extra["Q"] = f.meta["Q"]
    return r
