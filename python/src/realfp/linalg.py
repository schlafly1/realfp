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
    try:
        R = np.linalg.inv(A)
    except np.linalg.LinAlgError:       # exactly singular in floating point: nothing to certify
        return np.zeros_like(A), np.zeros_like(B), np.zeros(B.shape[1]), float("inf")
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
        a = f0.meta["alpha"]
        why = ("numpy found the matrix singular" if a == float("inf") else
               f"numpy's approximate inverse is not contractive (max row sum of |I - R A| is "
               f"{a:.3g} >= 1): the matrix is too ill-conditioned for binary64")
        r = Result(proved=False, reason=why + "; no certificate was tried")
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


# ---------------------------------------------------------------------------------------------
# Symmetric eigenvalues: Gershgorin disks of the enclosed X⁻¹ A X
# ---------------------------------------------------------------------------------------------
_EIG_PRELUDE = """\
/-- The Gershgorin interval `i` of the certificate lies inside the rational interval `ivs[i]`. -/
def eigEnclOK (A : IMat) (c : EigCert) (ivs : List (ℚ × ℚ)) : Bool :=
  ivs.length == A.n && (List.range A.n).all fun i =>
    ((eigEncl A c).getD i zeroI).loGe (ivs.getD i (0, 0)).1 &&
      ((eigEncl A c).getD i zeroI).hiLe (ivs.getD i (0, 0)).2

/-- Every interval of `ivs` lies in `[lmin, lmax]`. -/
def ivsWithin (ivs : List (ℚ × ℚ)) (lmin lmax : ℚ) : Bool :=
  (List.range ivs.length).all fun k =>
    decide (lmin ≤ (ivs.getD k (0, 0)).1) && decide ((ivs.getD k (0, 0)).2 ≤ lmax)

theorem eig_in_ivs {A : IMat} {c : EigCert} {ivs : List (ℚ × ℚ)} (hc : eigCheck A c = true)
    (hb : eigEnclOK A c ivs = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    ∃ i : Fin A.n, ((ivs.getD i (0, 0)).1 : ℝ) ≤ μ ∧ μ ≤ ((ivs.getD i (0, 0)).2 : ℝ) := by
  obtain ⟨i, hi⟩ := eigCheck_sound hc hA hμ
  simp only [eigEnclOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hb
  obtain ⟨-, hb⟩ := hb
  obtain ⟨h1, h2⟩ := hb i i.isLt
  exact ⟨i, RealFP.ge_of_mem_loGe hi h1, RealFP.le_of_mem_hiLe hi h2⟩

theorem eig_range {A : IMat} {c : EigCert} {ivs : List (ℚ × ℚ)} {lmin lmax : ℚ}
    (hc : eigCheck A c = true) (hb : eigEnclOK A c ivs = true) (hr : ivsWithin ivs lmin lmax = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : (lmin : ℝ) ≤ μ ∧ μ ≤ (lmax : ℝ) := by
  obtain ⟨i, h1, h2⟩ := eig_in_ivs hc hb hA hμ
  have hlen : ivs.length = A.n := by
    simp only [eigEnclOK, Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1
  simp only [ivsWithin, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨r1, r2⟩ := hr i (by rw [hlen]; exact i.isLt)
  exact ⟨le_trans (by exact_mod_cast r1) h1, le_trans h2 (by exact_mod_cast r2)⟩

theorem symm_of_check {n : ℕ} {f : ℕ → ℕ → ℚ}
    (h : ((List.range n).all fun i => (List.range n).all fun j => decide (f i j = f j i)) = true) :
    ∀ i j, i < n → j < n → f i j = f j i := by
  intro i j hi hj
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i hi j hj
"""

_EIG_BODY = """\
def cert : EigCert := ⟨Xb, Rb, Xtb, Db⟩
def ivs : List (ℚ × ℚ) := {ivs}
def lmin : ℚ := {lmin}
def lmax : ℚ := {lmax}

theorem eig_check : eigCheck (ratMat {n} aq) cert = true := by native_decide
theorem ivs_check : eigEnclOK (ratMat {n} aq) cert ivs = true := by native_decide
theorem range_check : ivsWithin ivs lmin lmax = true := by native_decide
theorem symm_check : ((List.range {n}).all fun i => (List.range {n}).all fun j =>
    decide (aq i j = aq j i)) = true := by native_decide

/-- **Every real eigenvalue of the exact rational matrix `A` lies in `[lmin, lmax]`.** -/
theorem eigenvalue_range {{μ : ℝ}}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' (Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ))) μ) :
    (lmin : ℝ) ≤ μ ∧ μ ≤ (lmax : ℝ) :=
  eig_range eig_check ivs_check range_check (ratMat_mem {n} aq) hμ

/-- **Every real eigenvalue of `A` lies in one of the listed intervals.** -/
theorem eigenvalue_intervals {{μ : ℝ}}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' (Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ))) μ) :
    ∃ i : Fin {n}, ((ivs.getD i (0, 0)).1 : ℝ) ≤ μ ∧ μ ≤ ((ivs.getD i (0, 0)).2 : ℝ) :=
  eig_in_ivs eig_check ivs_check (ratMat_mem {n} aq) hμ
"""

_EIG_PD = """
theorem lmin_pos : (0 : ℚ) < lmin := by native_decide

/-- **`A` is positive definite.** -/
theorem posDef : (Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ)).PosDef := by
  have hs : (Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ))ᵀ =
      Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [symm_of_check symm_check j i j.isLt i.isLt]
  refine (isHermitian_of_symm hs).posDef_iff_eigenvalues_pos.2 fun i => ?_
  have := (eigenvalue_range (hasEigenvalue_eigenvalues (isHermitian_of_symm hs) i)).1
  have h0 : (0 : ℝ) < (lmin : ℝ) := by exact_mod_cast lmin_pos
  linarith
"""


def eig_certificate(A: np.ndarray):
    """Untrusted certificate for the symmetric eigenvalue check: ``X`` (eigenvectors, columns),
    and ``(R, Xt, D)`` for the linear system ``X C = A X``.  Returns ``(X, R, Xt, D, alpha)``."""
    n = A.shape[0]
    S = (A + A.T) / 2
    w, X = np.linalg.eigh(S)
    X = np.ascontiguousarray(X)
    # B = A X as an interval matrix in the checker; its midpoint and a radius allowance:
    Bmid = A @ X
    radB = 2 * (n + 2) * EPS * (np.abs(A) @ np.abs(X))
    R, Xt, D, alpha = lin_certificate(X, Bmid, rad_B=radB)
    return X, R, Xt, D, alpha, w


def emit_eig(A, intervals=None, lmin=None, lmax=None, pd: bool = False, name: str = "eig",
             cert=None) -> LeanFile:
    """Lean file proving enclosures of the real eigenvalues of the exact symmetric rational
    matrix ``A``.

    ``intervals`` is a list of ``n`` pairs ``(lo, hi)`` (each Gershgorin interval of the check must
    lie inside the corresponding pair); ``lmin``/``lmax`` bound all of them.  With ``pd=True`` the
    file also proves ``Matrix.PosDef`` (needs ``lmin > 0``).  Used by :func:`eigenvalues`."""
    Af = frac_matrix(A)
    n = _check_square(Af)
    for i in range(n):
        for j in range(i):
            if Af[i][j] != Af[j][i]:
                raise ValueError("A is not exactly symmetric (entry %d,%d differs from %d,%d)" % (i, j, j, i))
    Ff = float_matrix(Af)
    if cert is None:
        X, R, Xt, D, alpha, w = eig_certificate(Ff)
    else:
        X, R, Xt, D = (np.asarray(c, dtype=np.float64) for c in cert)
        alpha, w = float("nan"), None
    if intervals is None:   # trivial placeholder (check will fail); used for the first pass
        intervals = [(Fraction(-10**30), Fraction(10**30))] * n
        lmin, lmax = Fraction(-10**30), Fraction(10**30)
    if lmin is None or lmax is None:
        lmin = min(Fraction(lo) for lo, _ in intervals)
        lmax = max(Fraction(hi) for _, hi in intervals)
    if pd and not Fraction(lmin) > 0:
        raise ValueError("pd=True needs lmin > 0")
    ns = ident(name)
    ivs = "[" + ", ".join(f"({rat(lo)}, {rat(hi)})" for lo, hi in intervals) + "]"
    lines = [
        "import RealFPMathlib.LinEig", "",
        "open Interval64 Interval64.Mat Interval64.Lin RealFP.Lin Matrix", "",
        DECODE_PRELUDE,
        f"namespace RealfpGen.{ns}", "", _EIG_PRELUDE,
        "-- the exact rational data (this is the statement)",
        rat_matrix_def("aq", Af), "",
        "-- the untrusted certificate: eigenvectors X, and R, Xt, D for the system X C = A X",
        f'def Xb : FloatArray := realfpDecode "{bits_string(X)}"',
        f'def Rb : FloatArray := realfpDecode "{bits_string(R)}"',
        f'def Xtb : FloatArray := realfpDecode "{bits_string(Xt)}"',
        f'def Db : FloatArray := realfpDecode "{bits_string(D)}"', "",
        _EIG_BODY.format(n=n, ivs=ivs, lmin=rat(lmin), lmax=rat(lmax)),
    ]
    decls = [f"RealfpGen.{ns}.eigenvalue_range", f"RealfpGen.{ns}.eigenvalue_intervals"]
    stmt = f"every real eigenvalue of the exact {n}x{n} rational matrix A lies in [{float(lmin):.6g}, {float(lmax):.6g}]"
    if pd:
        lines.append(_EIG_PD.format(n=n))
        decls.append(f"RealfpGen.{ns}.posDef")
        stmt += "; A is positive definite"
    lines += ["", "-- printed for information only (never evidence of a proof)",
              "#eval show IO Unit from do",
              f"  let g := eigEncl (ratMat {n} aq) cert",
              f"  for i in [0:{n}] do",
              "    let e := g.getD i zeroI",
              '    IO.println s!"REALFP_ENCL eig_{i}_0 {e.lo.toBits} {e.hi.toBits}"',
              "", f"end RealfpGen.{ns}", ""]
    return LeanFile(name=f"Eig_{ns}", source="\n".join(lines), declarations=decls, native=True,
                    statement=stmt, meta={"alpha": alpha, "n": n, "approx_eigenvalues": w})


def eigenvalues(A, pd: bool = False, digits: int = 6, project: Optional[Project] = None,
                name: str = "eig", timeout: Optional[float] = None) -> Result:
    """Prove enclosures of all real eigenvalues of the symmetric rational matrix ``A``
    (Gershgorin disks of ``X⁻¹ A X``, ``X`` from ``numpy.linalg.eigh``), and, with ``pd=True``,
    that ``A`` is positive definite.

    First run: Lean prints the Gershgorin intervals of the numpy certificate; they are rounded
    outward to ``digits`` decimals and the proof run checks those rational intervals.  The
    intervals are in ``result.enclosures`` / ``result.statement``."""
    proj = project or default_project()
    need_mathlib(proj)
    f0 = emit_eig(A, None, name=name)
    n = f0.meta["n"]
    if f0.meta["alpha"] >= 1:
        r = Result(proved=False, reason="the eigenvector matrix from numpy is not well enough "
                   "conditioned for the binary64 check (alpha >= 1)")
        r.statement = f0.statement
        return r
    pass1 = proj.check(f0.source, [], name=f"{f0.name}_pass1", timeout=timeout)
    enc = parse_enclosures(pass1, "eig", (n, 1))
    if np.isnan(enc).any():
        pass1.reason = pass1.reason or "Lean did not print the Gershgorin intervals"
        pass1.statement = f0.statement
        return pass1
    ivs = [(_outward(to_fraction(float(enc[i, 0, 0])), digits, False),
            _outward(to_fraction(float(enc[i, 0, 1])), digits, True)) for i in range(n)]
    if pd and min(lo for lo, _ in ivs) <= 0:
        pass1.proved = False
        pass1.reason = ("the certified eigenvalue enclosures include values <= 0 (smallest lower end "
                        f"{float(min(lo for lo, _ in ivs)):.3g}): positive definiteness cannot be proved "
                        "with this certificate")
        pass1.statement = f0.statement
        return pass1
    f = emit_eig(A, ivs, pd=pd, name=name)
    r = f.prove(proj, timeout)
    r.statement = f.statement
    return r


# ---------------------------------------------------------------------------------------------
# Positive definiteness with the exact `pos_def` tactic (rational LDLᵀ congruence)
# ---------------------------------------------------------------------------------------------
def exact_ldl_pivots(A) -> Optional[List[Fraction]]:
    """Pivots of the exact ``LDLᵀ`` factorisation of the symmetric rational matrix ``A`` (no
    pivoting), or ``None`` if a pivot is ``<= 0`` (so ``A`` is not positive definite).  Python-side
    pre-check only: the proof is Lean's ``pos_def``."""
    M = [row[:] for row in frac_matrix(A)]
    n = len(M)
    piv: List[Fraction] = []
    for k in range(n):
        d = M[k][k]
        if d <= 0:
            return None
        piv.append(d)
        for i in range(k + 1, n):
            f = M[i][k] / d
            if f:
                for j in range(k + 1, n):
                    M[i][j] -= f * M[k][j]
    return piv


def emit_pos_def(A, name: str = "pd", trust: str = "kernel", precision: int = 64) -> LeanFile:
    """Lean file proving ``Matrix.PosDef`` for the exact rational symmetric matrix ``A`` with the
    ``pos_def`` tactic (kernel check of a rational congruence; standard axioms only)."""
    from .bounds import _options
    Af = frac_matrix(A)
    n = _check_square(Af)
    for i in range(n):
        for j in range(i):
            if Af[i][j] != Af[j][i]:
                raise ValueError("A is not exactly symmetric")
    from .lean import real
    rows = "; ".join(", ".join(real(v) for v in row) for row in Af)
    ns = ident(name)
    opts = _options(trust, {"precision": precision} if precision != 64 else {})
    src = (f"import RealFPMathlib\n\nnamespace RealfpGen.{ns}\n\n"
           f"/-- The exact rational matrix is positive definite. -/\n"
           f"theorem pd : (!![{rows}] : Matrix (Fin {n}) (Fin {n}) ℝ).PosDef := by\n"
           f"  pos_def{opts}\n\nend RealfpGen.{ns}\n")
    return LeanFile(name=f"PosDef_{ns}", source=src, declarations=[f"RealfpGen.{ns}.pd"],
                    native=(trust == "native"), statement=f"the exact {n}x{n} rational matrix is positive definite")


def pos_def(A, trust: str = "kernel", precision: int = 64, project: Optional[Project] = None,
            name: str = "pd", timeout: Optional[float] = None) -> Result:
    """Prove that the symmetric rational matrix ``A`` is positive definite (``pos_def`` tactic;
    kernel-checked by default).  If an exact Python ``LDLᵀ`` finds a non-positive pivot the matrix
    is not positive definite and no Lean run is made."""
    proj = project or default_project()
    need_mathlib(proj)
    if exact_ldl_pivots(A) is None:
        r = Result(proved=False, reason="exact LDL^T found a pivot <= 0 in Python: the matrix is not "
                   "positive definite (Python-side observation, not a Lean refutation)")
        return r
    f = emit_pos_def(A, name, trust, precision)
    r = f.prove(proj, timeout)
    r.statement = f.statement
    return r


# ---------------------------------------------------------------------------------------------
# Singular values / 2-norm / condition number (Lean produces its own certificate; Python picks
# the claimed thresholds from numpy's SVD)
# ---------------------------------------------------------------------------------------------
_SV_BODY = """\
def sUp : ℚ := {sup}
def sLo : ℚ := {slo}
"""

_SV_UP = """
theorem upper_check : svMaxLt (ratMat {n} aq) sUp = true := by native_decide

/-- **`‖A v‖₂ ≤ sUp ‖v‖₂` for all `v`** (so `σ_max(A) < sUp`). -/
theorem norm_upper (v : Fin {n} → ℝ) :
    ((Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ)) *ᵥ v) ⬝ᵥ
      ((Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ)) *ᵥ v) ≤ (sUp : ℝ) ^ 2 * (v ⬝ᵥ v) :=
  svMaxLt_sound upper_check (ratMat_mem {n} aq) v
"""

_SV_LO = """
theorem lower_check : svMinGt (ratMat {n} aq) sLo = true := by native_decide

/-- **`sLo ‖v‖₂ ≤ ‖A v‖₂` for all `v`** (so `σ_min(A) > sLo > 0`, and `A` is invertible). -/
theorem norm_lower (v : Fin {n} → ℝ) :
    (sLo : ℝ) ^ 2 * (v ⬝ᵥ v) ≤
    ((Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ)) *ᵥ v) ⬝ᵥ
      ((Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ)) *ᵥ v) :=
  svMinGt_sound lower_check (ratMat_mem {n} aq) v

theorem invertible : (Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ)).det ≠ 0 :=
  det_ne_zero_of_svMinGt lower_check (ratMat_mem {n} aq)
"""


def emit_singular_values(A, upper=None, lower=None, name: str = "sv") -> LeanFile:
    """Lean file proving ``σ_max(A) < upper`` and/or ``σ_min(A) > lower`` (both rationals) for the
    exact square rational matrix ``A``, as the norm inequalities ``‖A v‖ ≤ upper‖v‖`` and
    ``lower‖v‖ ≤ ‖A v‖`` (Jordan-Wielandt eigenvalue counts, ``svMaxLt`` / ``svMinGt``)."""
    Af = frac_matrix(A)
    n = _check_square(Af)
    if upper is None and lower is None:
        raise ValueError("give upper and/or lower")
    ns = ident(name)
    body = [
        "import RealFPMathlib.LinSV", "",
        "open Interval64 Interval64.Mat Interval64.Lin RealFP.Lin Matrix", "",
        f"namespace RealfpGen.{ns}", "", rat_matrix_def("aq", Af),
        _SV_BODY.format(sup=rat(upper) if upper is not None else "1", slo=rat(lower) if lower is not None else "0")]
    decls, parts = [], []
    if upper is not None:
        body.append(_SV_UP.format(n=n))
        decls.append(f"RealfpGen.{ns}.norm_upper")
        parts.append(f"||A v|| <= {float(to_fraction(upper)):.6g} ||v||")
    if lower is not None:
        body.append(_SV_LO.format(n=n))
        decls += [f"RealfpGen.{ns}.norm_lower", f"RealfpGen.{ns}.invertible"]
        parts.append(f"||A v|| >= {float(to_fraction(lower)):.6g} ||v||")
    body.append(f"\nend RealfpGen.{ns}\n")
    return LeanFile(name=f"SV_{ns}", source="\n".join(body), declarations=decls, native=True,
                    statement="for all v: " + "; ".join(parts))


def singular_values(A, upper=None, lower=None, margins=(1e-8, 1e-6, 1e-4, 1e-2),
                    project: Optional[Project] = None, name: str = "sv",
                    timeout: Optional[float] = None) -> Result:
    """Prove bounds on the singular values of a square rational matrix.

    With ``upper``/``lower`` omitted, Python takes ``σ_max(1 + m)`` / ``σ_min(1 - m)`` from numpy's
    SVD for the first margin ``m`` in ``margins`` that Lean accepts (each try is one Lean run).
    ``upper``/``lower`` given explicitly are checked as they are.  Result: the exact thresholds are
    in ``result.statement`` (``result.extra['upper'|'lower']``)."""
    proj = project or default_project()
    need_mathlib(proj)
    F = float_matrix(frac_matrix(A))
    sv = np.linalg.svd(F, compute_uv=False)
    auto = upper is None and lower is None
    want_up = upper is not None or auto
    want_lo = lower is not None or auto
    last: Optional[Result] = None
    tries = margins if auto else (None,)
    for m in tries:
        up = upper if upper is not None else (to_fraction(float(sv[0] * (1 + m))) if (auto and want_up) else None)
        lo = lower if lower is not None else (to_fraction(float(sv[-1] * (1 - m))) if (auto and want_lo) else None)
        f = emit_singular_values(A, up, lo, name)
        last = f.prove(proj, timeout)
        last.statement = f.statement
        last.extra.update({"upper": up, "lower": lo, "margin": m, "numpy_svd": (float(sv[0]), float(sv[-1]))})
        if last.proved:
            return last
    return last


# ---------------------------------------------------------------------------------------------
# Least squares (full column rank; Lean computes its own certificate on the augmented system)
# ---------------------------------------------------------------------------------------------
def emit_lsq(A, b, sol, eps, name: str = "lsq") -> LeanFile:
    """Lean file proving that the ``m x n`` rational matrix ``A`` has full column rank, and that
    every least-squares solution ``x`` of ``A x ≈ b`` satisfies ``|x_j - sol_j| <= eps``."""
    Af = frac_matrix(A)
    m, n = len(Af), len(Af[0])
    bb = [to_fraction(v) for v in (b.tolist() if hasattr(b, "tolist") else b)]
    if len(bb) != m:
        raise ValueError("b must have one entry per row of A")
    sols = [to_fraction(s) for s in sol]
    if len(sols) != n:
        raise ValueError("sol must have one entry per column of A")
    ns = ident(name)
    ysrc = "[" + ", ".join(rat(v) for v in bb) + "]"
    ssrc = "[" + ", ".join(rat(v) for v in sols) + "]"
    src = f"""import RealFPMathlib.LinLsq

open Interval64 Interval64.Lin RealFP.Lin RealFP.Lsq Matrix

namespace RealfpGen.{ns}

{rat_matrix_def('aq', Af)}
def yL : List ℚ := {ysrc}
def y (i : ℕ) : ℚ := yL.getD i 0
def solL : List ℚ := {ssrc}
def sol (j : ℕ) : ℚ := solL.getD j 0
def eps : ℚ := {rat(eps)}

theorem check : lsqWithin (ratRect {m} {n} aq) (ratRect {m} 1 fun i _ => y i)
    ((List.range {n}).map fun j => (j, 0, sol j - eps, sol j + eps)) = true := by
  native_decide

/-- **`A` has full column rank, and every least-squares solution is within `eps` of `sol`.** -/
theorem fit :
    (∀ z : Fin {n} → ℝ, (Matrix.of fun (i : Fin {m}) (j : Fin {n}) => ((aq i j : ℚ) : ℝ)) *ᵥ z = 0 →
        z = 0) ∧
    ∀ x : Fin {n} → ℝ, IsLSQ (Matrix.of fun (i : Fin {m}) (j : Fin {n}) => ((aq i j : ℚ) : ℝ))
        (fun i => ((y i : ℚ) : ℝ)) x → ∀ j : Fin {n}, |x j - (sol j : ℝ)| ≤ (eps : ℝ) := by
  obtain ⟨hr, -, hb⟩ := lsq_ratFit (ε := eps) check
  exact ⟨hr, fun x hx j => by simpa using hb x hx j⟩

end RealfpGen.{ns}
"""
    return LeanFile(name=f"Lsq_{ns}", source=src, declarations=[f"RealfpGen.{ns}.fit"], native=True,
                    statement=f"A ({m}x{n}) has full column rank; every least-squares solution is within "
                              f"{float(to_fraction(eps)):.3g} of the {n} listed values")


def least_squares(A, b, eps=None, digits: int = 6, project: Optional[Project] = None,
                  name: str = "lsq", timeout: Optional[float] = None) -> Result:
    """Prove full column rank and a bound ``|x_j - sol_j| <= eps`` on every least-squares solution of
    ``A x ≈ b`` (exact rational data).  ``sol`` is numpy's ``lstsq`` solution (exact float value).

    ``eps=None`` (default): ``eps`` is ``10^-digits`` times ``1 + max |sol_j|``, enlarged by 10 up to
    four times if Lean rejects it.  Give ``eps`` to claim a specific tolerance."""
    proj = project or default_project()
    need_mathlib(proj)
    Af = frac_matrix(A)
    F = float_matrix(Af)
    bf = np.array([float(to_fraction(v)) for v in (b.tolist() if hasattr(b, "tolist") else b)])
    sol = np.linalg.lstsq(F, bf, rcond=None)[0]
    solq = [to_fraction(float(s)) for s in sol]
    base = Fraction(10) ** -digits * (1 + Fraction(float(np.max(np.abs(sol)))))
    tries = [to_fraction(eps)] if eps is not None else [base * 10 ** k for k in range(5)]
    last = None
    for e in tries:
        f = emit_lsq(A, b, solq, e, name)
        last = f.prove(proj, timeout)
        last.statement = f.statement
        last.extra.update({"sol": sol, "eps": e})
        if last.proved:
            break
    return last


# ---------------------------------------------------------------------------------------------
# Nonsymmetric matrices: complex eigenvalues, spectral radius, Hurwitz / Schur stability
# ---------------------------------------------------------------------------------------------
_NS = {
    "hurwitz": ("hurwitzCheck (ratMat {n} aq) = true", "hurwitz_sound",
                "μ.re < 0", "every complex eigenvalue has negative real part (Hurwitz stable)"),
    "schur": ("schurCheck (ratMat {n} aq) = true", "schur_sound",
              "‖μ‖ < 1", "every complex eigenvalue has modulus < 1 (Schur stable)"),
    "rho": ("rhoLe (ratMat {n} aq) sB = true", "rhoLe_sound",
            "‖μ‖ ≤ (sB : ℝ)", "every complex eigenvalue has modulus <= {s}"),
    "re": ("reLe (ratMat {n} aq) sB = true", "reLe_sound",
           "μ.re ≤ (sB : ℝ)", "every complex eigenvalue has real part <= {s}"),
}


def emit_nonsym(A, kind: str, s=None, name: str = "ns") -> LeanFile:
    """Lean file for a statement about the complex eigenvalues of the exact rational matrix ``A``:
    ``kind`` = ``"hurwitz"`` (all ``Re λ < 0``), ``"schur"`` (all ``|λ| < 1``), ``"rho"`` (all
    ``|λ| <= s``) or ``"re"`` (all ``Re λ <= s``).  Lean computes its own (untrusted) complex
    Hessenberg/QR certificate and verifies it with Gershgorin disks (``docs/LINALG.md``)."""
    if kind not in _NS:
        raise ValueError(f"kind must be one of {sorted(_NS)}")
    if kind in ("rho", "re") and s is None:
        raise ValueError("this kind needs the bound s")
    Af = frac_matrix(A)
    n = _check_square(Af)
    chk, lem, concl, human = _NS[kind]
    ns = ident(name)
    sdef = f"def sB : ℚ := {rat(s)}\n" if kind in ("rho", "re") else ""
    src = f"""import RealFPMathlib.LinEigNs

open Interval64 Interval64.Mat Interval64.Lin RealFP.Lin Matrix

namespace RealfpGen.{ns}

{rat_matrix_def('aq', Af)}
{sdef}
theorem check : {chk.format(n=n)} := by native_decide

/-- {human.format(s=float(to_fraction(s)) if s is not None else '')}. -/
theorem eigenvalues_ok {{μ : ℂ}}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin'
      ((Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ)).map Complex.ofReal)) μ) :
    {concl} :=
  {lem} check (ratMat_mem {n} aq) hμ

end RealfpGen.{ns}
"""
    return LeanFile(name=f"NS_{ns}", source=src, declarations=[f"RealfpGen.{ns}.eigenvalues_ok"],
                    native=True, statement=human.format(s=float(to_fraction(s)) if s is not None else ""))


def stability(A, kind: str = "hurwitz", s=None, margins=(1e-8, 1e-6, 1e-4, 1e-2),
              project: Optional[Project] = None, name: str = "ns",
              timeout: Optional[float] = None) -> Result:
    """Prove ``kind`` (``"hurwitz"``, ``"schur"``, ``"rho"``, ``"re"``) for the real rational matrix
    ``A``.  For ``"rho"``/``"re"`` without ``s``, Python takes the largest ``|λ|`` / ``Re λ`` from
    ``numpy.linalg.eigvals`` enlarged by the first margin that Lean accepts."""
    proj = project or default_project()
    need_mathlib(proj)
    if kind in ("hurwitz", "schur") or s is not None:
        f = emit_nonsym(A, kind, s, name)
        r = f.prove(proj, timeout)
        r.statement = f.statement
        return r
    ev = np.linalg.eigvals(float_matrix(frac_matrix(A)))
    base = float(np.max(np.abs(ev))) if kind == "rho" else float(np.max(ev.real))
    last = None
    for m in margins:
        bound_ = base + m * max(abs(base), 1e-3)
        f = emit_nonsym(A, kind, to_fraction(bound_), name)
        last = f.prove(proj, timeout)
        last.statement = f.statement
        last.extra.update({"s": bound_, "numpy_value": base})
        if last.proved:
            break
    return last


# ---------------------------------------------------------------------------------------------
# Matrix exponential (scaling and squaring + Taylor with a proved tail; Lean picks parameters)
# ---------------------------------------------------------------------------------------------
_EXPM_PROOF = """\
theorem expm_check : expmWithin {mat} bnds = true := by
  native_decide

/-- **Every listed entry bound holds for `exp A'`** (Mathlib's `NormedSpace.exp`, the matrix
    exponential) for {who}. -/
theorem expm_bounds {hyp}:
    ∀ (i j : Fin {n}) (lo hi : ℚ), ((i : ℕ), (j : ℕ), lo, hi) ∈ bnds →
      (lo : ℝ) ≤ NormedSpace.exp {aexpr} i j ∧ NormedSpace.exp {aexpr} i j ≤ (hi : ℝ) :=
  bounds_of_expmWithin expm_check {memproof}
"""


def emit_expm(A, bounds=None, A_hi=None, name: str = "expm") -> LeanFile:
    """Lean file proving ``lo <= exp(A)_ij <= hi`` for each ``(i, j, lo, hi)`` in ``bounds``
    (exact rational ``A``), or, with ``A_hi``, for **every** real matrix with
    ``A <= A' <= A_hi`` entrywise.  ``bounds=None`` emits only the enclosure printout
    (pass 1 of :func:`expm`)."""
    Af = frac_matrix(A)
    n = _check_square(Af)
    box = A_hi is not None
    if box:
        Hf = frac_matrix(A_hi)
        if len(Hf) != n or any(len(r) != n for r in Hf):
            raise ValueError("A_hi must have the same shape as A")
        if any(Af[i][j] > Hf[i][j] for i in range(n) for j in range(n)):
            raise ValueError("need A <= A_hi entrywise")
        mat = f"(boxMat {n} aq hq)"
    else:
        mat = f"(ratMat {n} aq)"
    ns = ident(name)
    lines = [
        "import RealFPMathlib.LinExpm", "",
        "open Interval64 Interval64.Lin RealFP.Lin Matrix", "",
        f"namespace RealfpGen.{ns}", "",
        "-- the exact rational data (this is the statement)",
        rat_matrix_def("aq", Af)]
    if box:
        lines.append(rat_matrix_def("hq", Hf))
    lines += ["", f"def bnds : List Bound := {_bounds_lean(bounds or [])}", ""]
    decls = []
    if bounds:
        if box:
            proof = _EXPM_PROOF.format(
                mat=mat, n=n, who="every real `A'` in the box `[aq, hq]`",
                hyp=(f"{{A' : Matrix (Fin {n}) (Fin {n}) ℝ}}\n    (hA : ∀ i j : Fin {n}, "
                     "(aq i j : ℝ) ≤ A' i j ∧ A' i j ≤ hq i j) "),
                aexpr="A'", memproof="(boxMat_mem hA)")
        else:
            proof = _EXPM_PROOF.format(
                mat=mat, n=n, who="the exact rational matrix `A = aq`", hyp="",
                aexpr=f"(Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ))",
                memproof=f"(ratMat_mem {n} aq)")
        lines.append(proof)
        decls = [f"RealfpGen.{ns}.expm_bounds"]
    lines += [
        "-- printed for information only (never evidence of a proof)",
        "#eval show IO Unit from do",
        f"  match expm? {mat} with",
        "  | some (s, N, _, E) =>",
        '    IO.println s!"REALFP_EXPM_PARAMS {s} {N}"',
        f"    for i in [0:{n}] do",
        f"      for j in [0:{n}] do",
        "        let e := E.get i j",
        '        IO.println s!"REALFP_ENCL expm_{i}_{j} {e.lo.toBits} {e.hi.toBits}"',
        '  | none => IO.println "REALFP_EXPM_FAIL"',
        "", f"end RealfpGen.{ns}", ""]
    who = (f"every real {n}x{n} matrix A' in the box [A, A_hi]" if box
           else f"the exact {n}x{n} rational matrix A in the file")
    stmt = f"for {who}: the {len(bounds or [])} listed bound(s) on entries of exp(A) hold"
    return LeanFile(name=f"Expm_{ns}", source="\n".join(lines), declarations=decls, native=True,
                    statement=stmt, meta={"n": n, "box": box})


def expm(A, bounds="auto", digits: int = 6, A_hi=None, project: Optional[Project] = None,
         name: str = "expm", timeout: Optional[float] = None) -> Result:
    """Prove entrywise bounds on the matrix exponential ``exp(A)`` (``NormedSpace.exp``).

    ``A`` is exact (rationals, ints, decimal strings, or floats taken at their binary value).
    With ``A_hi``, the bounds hold for every real matrix ``A'`` with ``A <= A' <= A_hi``.
    ``bounds="auto"`` (default) runs Lean once to get the enclosures, rounds them outward to
    ``digits`` decimal digits and proves those; or pass a list of ``(i, j, lo, hi)``.
    The enclosure (float64 ``lo``, ``hi``) from pass 1 is in ``result.extra['enclosure']``."""
    proj = project or default_project()
    need_mathlib(proj)
    f0 = emit_expm(A, None, A_hi, name)
    n = f0.meta["n"]
    enc = None
    if bounds == "auto":
        pass1 = proj.check(f0.source, [], name=f"{f0.name}_pass1", timeout=timeout)
        enc = parse_enclosures(pass1, "expm", (n, n))
        if np.isnan(enc).any():
            pass1.reason = pass1.reason or ("Lean's expm check failed (matrix norm too large "
                                            "or entries not finite?)")
            pass1.statement = f0.statement
            return pass1
        bounds = [(i, j, _outward(to_fraction(float(enc[i, j, 0])), digits, False),
                   _outward(to_fraction(float(enc[i, j, 1])), digits, True))
                  for i in range(n) for j in range(n)]
    f = emit_expm(A, bounds, A_hi, name)
    r = f.prove(proj, timeout)
    r.statement = f.statement
    if enc is not None:
        r.extra["enclosure"] = enc
    r.extra["bounds"] = bounds
    return r


# ---------------------------------------------------------------------------------------------
# Sparse (CSR) linear systems: the sparse linCheck (spSolveWithin) or triangular substitution
# ---------------------------------------------------------------------------------------------

def csr_data(A):
    """``(n_rows, n_cols, rowPtr, colIdx, values)`` (exact ``Fraction`` values) of ``A``: a scipy
    sparse matrix (any format; converted to CSR with sorted indices) or a dense array / nested
    list (exact zeros are dropped)."""
    if hasattr(A, "tocsr"):
        C = A.tocsr().copy()
        C.sort_indices()
        nr, nc = C.shape
        rp = [int(v) for v in C.indptr]
        ci = [int(v) for v in C.indices]
        vals = [to_fraction(v.item() if hasattr(v, "item") else v) for v in C.data]
        return nr, nc, rp, ci, vals
    F = frac_matrix(A)
    nr = len(F)
    nc = len(F[0]) if nr else 0
    rp, ci, vals = [0], [], []
    for row in F:
        if len(row) != nc:
            raise ValueError("ragged matrix")
        for j, v in enumerate(row):
            if v != 0:
                ci.append(j)
                vals.append(v)
        rp.append(len(ci))
    return nr, nc, rp, ci, vals


def _nat_array(xs) -> str:
    return "#[" + ", ".join(str(int(x)) for x in xs) + "]"


def _rat_array(xs) -> str:
    return "#[" + ", ".join(rat(x) for x in xs) + "]"


_SP_PROOF = """\
theorem sp_check : {within} S (ratRect {n} {m} bq) bnds = true := by
  native_decide

/-- **Every solution of `A X = B` obeys the listed bounds** (and `A` is invertible), for the
    real matrix `A = ratCSR …` of the exact CSR data. -/
theorem solution {{X : Matrix (Fin {n}) (Fin {m}) ℝ}}
    (hX : ratCSR {n} {n} rp ci q * X =
      Matrix.of fun (i : Fin {n}) (l : Fin {m}) => ((bq i l : ℚ) : ℝ)) :
    (ratCSR {n} {n} rp ci q).det ≠ 0 ∧
      ∀ (i : Fin {n}) (l : Fin {m}) (lo hi : ℚ), ((i : ℕ), (l : ℕ), lo, hi) ∈ bnds →
        (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) :=
  {thm} (S := S) sp_check (mem_ofRatCSR {n} {n} rp ci q) (ratRect_mem {n} {m} bq) hX
"""

_SP_DENSE = """\
/-- The CSR data is the dense matrix `aq` (checked entrywise). -/
theorem csr_eq_dense : ratCSR {n} {n} rp ci q = Matrix.of fun i j : Fin {n} => ((aq i j : ℚ) : ℝ) :=
  ratCSR_eq_of (by native_decide)
"""

_SP_METHODS = {"lin": ("spSolveWithin", "bounds_of_spSolveWithin"),
               "lower": ("lowerWithin", "bounds_of_lowerWithin"),
               "upper": ("upperWithin", "bounds_of_upperWithin")}


def emit_sparse_solve(A, b, bounds=None, method: str = "lin", name: str = "spsolve",
                      dense_max: int = 20) -> LeanFile:
    """Lean file proving: the exact sparse matrix ``A`` (CSR data in the file) is invertible and
    every solution of ``A X = b`` lies within ``bounds``.  ``method``: ``"lin"`` (sparse
    ``linCheck``, any invertible well-conditioned ``A``), ``"lower"`` / ``"upper"`` (interval
    substitution; ``A`` triangular with nonzero diagonal).  For ``n <= dense_max`` the file
    also proves that the CSR matrix equals the dense matrix ``aq``."""
    if method not in _SP_METHODS:
        raise ValueError("method must be 'lin', 'lower' or 'upper'")
    nr, nc, rp, ci, vals = csr_data(A)
    if nr != nc or nr == 0:
        raise ValueError("A must be square and non-empty")
    n = nr
    bb = b.tolist() if hasattr(b, "tolist") else list(b)
    if bb and not isinstance(bb[0], (list, tuple)):
        bb = [[v] for v in bb]
    Bf = [[to_fraction(v) for v in row] for row in bb]
    if len(Bf) != n:
        raise ValueError("b must have the same number of rows as A")
    m = len(Bf[0])
    within, thm = _SP_METHODS[method]
    ns = ident(name)
    lines = [
        "import RealFPMathlib.Sparse", "",
        "open Interval64 Interval64.Lin Interval64.ISparse RealFP.Lin RealFP.Sparse Matrix", "",
        f"namespace RealfpGen.{ns}", "",
        "-- the exact data (this is the statement): CSR row pointers, columns, values",
        f"def rp : Array ℕ := {_nat_array(rp)}",
        f"def ci : Array ℕ := {_nat_array(ci)}",
        f"def q : Array ℚ := {_rat_array(vals)}",
        rat_matrix_def("bq", Bf),
        f"def S : ISparse := ofRatCSR {n} {n} rp ci q", "",
        f"def bnds : List Bound := {_bounds_lean(bounds or [])}", ""]
    decls = []
    if n <= dense_max:
        dense = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for k in range(rp[i], rp[i + 1]):
                dense[i][ci[k]] = vals[k]
        lines += [rat_matrix_def("aq", dense), _SP_DENSE.format(n=n)]
        decls.append(f"RealfpGen.{ns}.csr_eq_dense")
    if bounds:
        lines.append(_SP_PROOF.format(n=n, m=m, within=within, thm=thm))
        decls.append(f"RealfpGen.{ns}.solution")
    if method == "lin":
        out = (f"  let c := mkSpLinCert S (ratRect {n} {m} bq)\n"
               f"  let out := spLinOut S (ratRect {n} {m} bq) c.R c.Xt c.D\n"
               f"  IO.println s!\"REALFP_SP_OK {{spLinCheck S (ratRect {n} {m} bq) c.R c.Xt c.D}}\"\n"
               f"  for i in [0:{n}] do\n    for l in [0:{m}] do\n"
               f"      let e := enclOf {m} out i l\n")
    else:
        solver = "lowerSolve" if method == "lower" else "upperSolve"
        okf = "lowerOK" if method == "lower" else "upperOK"
        out = (f"  let Y := {solver} S (ratRect {n} {m} bq)\n"
               f"  IO.println s!\"REALFP_SP_OK {{{okf} S}}\"\n"
               f"  for i in [0:{n}] do\n    for l in [0:{m}] do\n"
               f"      let e := Y.get i l\n")
    lines += [
        "-- printed for information only (never evidence of a proof)",
        "#eval show IO Unit from do",
        out + '      IO.println s!"REALFP_ENCL sp_{i}_{l} {e.lo.toBits} {e.hi.toBits}"',
        "", f"end RealfpGen.{ns}", ""]
    stmt = (f"for the exact {n}x{n} sparse matrix A ({len(vals)} stored entries, CSR data in the "
            f"file): det A != 0" + (f", and every X with A X = B lies in the {len(bounds)} listed "
                                    f"bound(s)" if bounds else ""))
    return LeanFile(name=f"SpSolve_{ns}", source="\n".join(lines), declarations=decls,
                    native=True, statement=stmt, meta={"n": n, "m": m, "nnz": len(vals)})


def sparse_solve(A, b, bounds="auto", method: str = "lin", digits: int = 6,
                 project: Optional[Project] = None, name: str = "spsolve",
                 timeout: Optional[float] = None) -> Result:
    """Prove the sparse matrix ``A`` invertible and bound the solution of ``A X = b``.

    ``A``: a scipy sparse matrix or a dense array (stored as CSR in the Lean file).
    ``method="lin"`` uses the sparse ``linCheck`` (``I - R A`` and the residual from the CSR
    data; the certificate is computed inside Lean); ``"lower"`` / ``"upper"`` use interval
    forward / back substitution for triangular ``A``.  ``bounds="auto"`` runs Lean once for
    the enclosures and proves them rounded outward to ``digits`` decimal digits."""
    proj = project or default_project()
    need_mathlib(proj)
    f0 = emit_sparse_solve(A, b, None, method, name)
    n, m = f0.meta["n"], f0.meta["m"]
    if bounds == "auto":
        pass1 = proj.check(f0.source, [], name=f"{f0.name}_pass1", timeout=timeout)
        enc = parse_enclosures(pass1, "sp", (n, m))
        if np.isnan(enc).any() or not np.isfinite(enc).all():
            pass1.proved = False
            pass1.reason = pass1.reason or ("Lean's sparse check failed (singular, not "
                                            "triangular, or too ill-conditioned?)")
            pass1.statement = f0.statement
            return pass1
        bounds = [(i, l, _outward(to_fraction(float(enc[i, l, 0])), digits, False),
                   _outward(to_fraction(float(enc[i, l, 1])), digits, True))
                  for i in range(n) for l in range(m)]
    f = emit_sparse_solve(A, b, bounds, method, name)
    r = f.prove(proj, timeout)
    r.statement = f.statement
    r.extra["bounds"] = bounds
    return r
