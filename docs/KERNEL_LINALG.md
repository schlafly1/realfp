# Larger Kernel-Checked Linear Algebra (`RealFP.KLinInt`)

`RealFP.KLinInt` scales **purely kernel-checked** linear algebra (`decide +kernel`,
standard axioms `propext`, `Classical.choice`, `Quot.sound` only, zero `sorry`,
no `native_decide`) from the previous `n ≈ 6–8` ceiling in `RealFP.KLin` to
**`n = 16–32` dense** and **`n = 64–128` sparse**, and adds kernel-checked
**least squares**, **nonsymmetric / complex eigenvalues**, **matrix exponential**
(`NormedSpace.exp`), and **sparse matrices**.

## Why the old `KLinAlg` hit a wall at `n ≈ 6–8`

The earlier `RealFP.KLin` (`Interval64/Kernel/LinAlg.lean`) mirrors IEEE-754
binary64 intervals in pure `Nat` bit patterns (`KI`) stored in `Array`. In Lean's
kernel, `Array` reduces through its backing `List` (making random indexing
`O(n²)` for a flat `n × n` matrix and matrix multiplication `O(n⁵)`), and every
scalar multiply-add unpacks and re-packs IEEE-754 exponents and significands.

`RealFP.KLinInt` replaces both bottlenecks:
- **Scaled-integer matrices** `A : List (List Int)` with a common positive denominator
  `SA : Nat` representing `matOfList m n SA A = (i, j) ↦ A[i][j] / SA`.
- **Sequential list walks + explicit transpose** (`mulMatT X YT`), so inner dot
  products walk both lists in `O(n)` with GMP-backed `Int`/`Nat` arithmetic — zero
  `Array` indexing, zero IEEE-754 bit unpacking.
- **A-posteriori certificates** generated at elaboration time in untrusted `Float`
  (`Interval64/Kernel/LinAlgIntCert.lean`, spliced as integer literals via `int_mat%`,
  `int_vec%`, `nat_vec%`, `int_sp_mat%`, `nseig_int_cert%`) and verified once by
  `decide +kernel`.
- **Sorted row-list sparse format** `List (List (Nat × Int))` with structurally
  recursive `spDotDense` so large sparse systems reduce directly in the kernel.

## Modules

| File | Role |
|---|---|
| `Interval64/Kernel/LinAlgInt.lean` | Pure kernel checkers (`invIntCheck`, `linSolveVecIntCheck`, `linSolveMatIntCheck`, `detIntCheck`, `posDefGershIntCheck`, `posDefCongrIntCheck`, `symEigIntCheck`, `lsqIntCheck`, `lsqAugIntCheck`, `nsEigIntCheck`, `expmIntCompute`/`expmIntCheck`, `spPosDefCheck`, `spDiagDomSolveCheck`, `spLinSolveVecCheck`) |
| `Interval64/Kernel/LinAlgIntCert.lean` | Untrusted `Float` certificate generators and elaboration macros (`int_mat%`, `int_vec%`, `nat_vec%`, `int_sp_mat%`, `nseig_int_cert%`) |
| `RealFPMathlib/RealFPMathlib/KLinAlgInt.lean` | Kernel soundness proofs against Mathlib `Matrix` for solve, inverse, determinant, positive-definiteness, symmetric eigenvalues, least squares, nonsymmetric/complex eigenvalues, and sparse systems |
| `RealFPMathlib/RealFPMathlib/KLinAlgIntExpm.lean` | Kernel soundness proofs for `NormedSpace.exp` via scaling-and-squaring Horner Taylor + `L∞`-norm remainder |
| `RealFPMathlib/RealFPMathlib/Examples/KLinAlgInt.lean` | 17 kernel-checked examples across all 5 goals (`n = 8..128`) |
| `RealFPMathlib/RealFPMathlib/Tests/KLinAlgIntTest.lean` | Unit and negative tests |

## Before / after kernel timings

Measured on the same machine (Lean 4.37.1, `LEAN_NUM_THREADS=2`, `decide +kernel`
type-checking time) on the tridiagonal system `4 I - offdiag(1)`:

| Size `n` | Old `RealFP.KLin.linCheckL` | New `RealFP.KLinInt.linSolveVecIntCheck` | Speedup |
|---:|---:|---:|---:|
| 4 | 0.28 s | — | — |
| 6 | 0.87 s | — | — |
| 8 | 2.28 s | **0.08 s** | **29×** |
| 10 | 4.69 s | — | — |
| 12 | 8.84 s | — | — |
| 16 | practical timeout | **0.35 s** | — |
| 32 | impractical | **2.44 s** | — |

### All 17 examples in `RealFPMathlib/Examples/KLinAlgInt.lean`

All 17 theorems check with `[propext, Classical.choice, Quot.sound]` only (zero `sorry`,
no `native_decide`), total kernel type-checking time **18.4 s**:

| Goal | Theorem | Size | Certified result | Kernel time |
|---|---|---:|---|---:|
| 1. Scale (solve) | `solve_tridiag_8` | `n = 8` | `det ≠ 0`, `‖A⁻¹ b - x‖_∞ ≤ 10⁻⁶` | 0.08 s |
| 1. Scale (solve) | `solve_tridiag_16` | `n = 16` | `det ≠ 0`, `‖A⁻¹ b - x‖_∞ ≤ 10⁻⁶` | 0.35 s |
| 1. Scale (solve) | `solve_tridiag_32` | `n = 32` | `det ≠ 0`, `‖A⁻¹ b - x‖_∞ ≤ 10⁻⁶` | 2.44 s |
| 1. Scale (inverse) | `inv_tridiag_16` | `n = 16` | `det ≠ 0`, `‖A⁻¹ - X‖_∞ ≤ 10⁻⁶` | 0.99 s |
| 1. Scale (det) | `det_tridiag_16` | `n = 16` | LU factor bound on `det A` (`ρ ≈ 1.2×10⁻⁴`) | 0.59 s |
| 1. Scale (PosDef) | `posDef_congr_16` | `n = 16` | Non-diag-dominant SPD via `LDLᵀ` congruence `R A Rᵀ` | 0.60 s |
| 1. Scale (PosDef) | `posDef_gersh_32` | `n = 32` | Gershgorin `O(n²)` `PosDef` | 0.20 s |
| 1. Scale (sym eig) | `symEig_tridiag_16` | `n = 16` | All 16 real eigenvalues enclosed via `(Qᵀ A Q, Qᵀ Q)` | 1.07 s |
| 2. Least squares | `lsq_32x16` | `32 × 16` | Full column rank, normal eqs, optimality, `‖x* - x‖_∞ ≤ 10⁻⁵` | 1.18 s |
| 2. Least squares (augmented) | `lsqAug_32x16` | `32 × 16` (augmented `48 × 48`) | Same conclusions via `[[I, A], [Aᵀ, 0]] [r; x] = [b; 0]`, `10⁻⁵` | 12.1 s |
| 2. Least squares (ill-conditioned) | `lsqAug_ill` | `5 × 4`, `κ₂(A) ≈ 4.7·10⁹` | Augmented check succeeds, `10⁻⁵`; normal-equations check `lsqNormal_ill_fails` returns `false` | 0.11 s |
| 3. Nonsym eig | `nsEig_8` | `n = 8` | Complex conjugate eigenvalue discs via `(R A Q, R Q)` | 0.24 s |
| 3. Nonsym eig | `nsEig_16` | `n = 16` | Complex conjugate eigenvalue discs via `(R A Q, R Q)` | 1.85 s |
| 4. Matrix exp | `expm_8` | `n = 8` | `‖NormedSpace.exp A - M‖_∞ ≤ 10⁻⁶` | 0.61 s |
| 4. Matrix exp | `expm_16` | `n = 16` | `‖NormedSpace.exp A - M‖_∞ ≤ 10⁻⁶` | 5.50 s |
| 5. Sparse PosDef | `spPosDef_64` | `n = 64` | Sparse tridiagonal `PosDef` | 0.10 s |
| 5. Sparse solve | `spDiagDomSolve_64` | `n = 64` | Sparse diag-dom `det ≠ 0`, `‖A⁻¹ b - x‖_∞ ≤ 10⁻⁶` | 0.20 s |
| 5. Sparse solve | `spDiagDomSolve_128` | `n = 128` | Sparse diag-dom `det ≠ 0`, `‖A⁻¹ b - x‖_∞ ≤ 10⁻⁶` | 1.10 s |
| 5. Sparse solve | `spLinSolve_32` | `n = 32` | General sparse solve with dense `R` (`O(n · nnz)`), `10⁻⁶` | 1.30 s |

## Methods

- **Linear solve & inverse:** Rump/Krawczyk-style verification with integer approximate
  inverse `R / SR`: verifies `‖I - (R/SR)(A/SA)‖_∞ ≤ ρ < 1` (proving `det A ≠ 0`)
  and bounds `‖A⁻¹ b - x/SX‖_∞ ≤ ‖R (b - A x)‖_∞ / (1 - ρ)`.
- **Determinant:** Unit lower triangular `L_inv / SL` and upper triangular `U_inv / SU`
  such that `‖I - U_inv L_inv A‖_∞ ≤ ρ < 1`; since `det L_inv = 1` and `det U_inv = ∏ U_inv[i,i]`,
  Gershgorin on the eigenvalues of `I - E` gives `(1 - ρ)^n ≤ (det U_inv) (det A) ≤ (1 + ρ)^n`.
- **Positive-definiteness:** Either `O(n²)` strict diagonal dominance with positive diagonal
  (`posDefGershIntCheck`), or `O(n³)` congruence `R A Rᵀ` with unit lower triangular `R`
  (`posDefCongrIntCheck`), which works for general non-diagonally-dominant SPD matrices.
- **Symmetric & nonsymmetric eigenvalues:** Generalized Gershgorin on `(Qᵀ A Q, Qᵀ Q)`
  (real symmetric) and `(R A Q, R Q)` (complex general), proving every eigenvalue `μ` of
  `toLin' A` lies in at least one certified real interval or complex disc.
- **Least squares:** Exact integer normal equations `Aᵀ A x = Aᵀ b` verified by
  `linSolveVecIntCheck` on `(Aᵀ A, Aᵀ b)`, proving `Function.Injective A.mulVec`,
  `(Aᵀ A).det ≠ 0`, `Aᵀ (A x* - b) = 0`, global `L²` optimality, and entrywise bounds.
- **Least squares, augmented system:** `lsqAugIntCheck` builds the dense symmetric
  `(m + n) × (m + n)` matrix `K = [[SA·I, A], [Aᵀ, 0]]` (representing `[[I, A/SA], [Aᵀ/SA, 0]]`)
  and the right-hand side `[b; 0]`, then runs `linSolveVecIntCheck` on `K [r; x] = [b; 0]`.
  The certificate `z / SX` approximates `[r; x]`, and the bounds apply to its last `n` entries.
  `lsqAugIntCheck_sound` gives the same conclusions as `lsqIntCheck_sound`. The identity and zero
  blocks are stored densely; skipping them was not needed for the sizes below. `lsqIntCheck`
  remains the fast path (`n × n` instead of `(m + n) × (m + n)`).
- **Matrix exponential:** Scaling-and-squaring (`B = A / (SA · 2^s)` with `‖B‖_∞ ≤ 1`),
  degree-`p` Horner evaluation in scaled integers, Mathlib's `RealFP.Lin.exp_tail_le`
  remainder bound, and `s` squarings tracking `L∞` rounding + propagation error.
- **Sparse systems:** Sorted row-list format `List (List (Nat × Int))` with `O(nnz)`
  diagonally-dominant solve / `PosDef` and `O(n · nnz)` general sparse solve with dense `R`.

## Limitations

- **Point rational / scaled-integer data only:** `RealFP.KLinInt` takes exact scaled-integer
  matrices `A / SA` (use `ratMatExactOK_spec` to connect arbitrary rational entries `p / q`).
  Interval-valued matrices still use `RealFP.KLin` (small `n`) or `Interval64.Lin` (`native_decide`).
- **Eigenvalue certificates:** `symEigIntCheck` and `nsEigIntCheck` certify inclusion of
  every eigenvalue in the union of discs (and require a well-conditioned eigenvector basis `Q`
  for tight radii); they do not yet include a kernel-checked Sylvester inertia / eigenvalue-count
  certificate or defective Jordan blocks.
- **Least squares conditioning:** Forming the normal equations `Aᵀ A` squares the condition
  number `κ(A)`. `lsqAugIntCheck` avoids forming `Aᵀ A`, but the unscaled augmented matrix
  `[[I, A], [Aᵀ, 0]]` has condition about `κ(A)` only when the singular values of `A` are not
  all far below 1. For the `5 × 4` example `Aill` (`κ₂(A) ≈ 4.7·10⁹`, singular values about
  `4·10⁹` down to `0.86`) the augmented check succeeds with `SR = 2⁴⁰`, while the
  normal-equations check fails (`κ₂(AᵀA) ≈ 2·10¹⁹`, beyond `Float` precision). When instead the
  smallest singular value is tiny, as for a Läuchli matrix with `ε = 10⁻⁹`, the augmented matrix
  itself has condition about `10¹⁷`, and the `Float` certificate generator fails for both checks.
  Such problems need the native QR / SVD paths in `Interval64.Lin`, or a certificate computed
  in exact rational arithmetic (not implemented).
- **Augmented least squares cost:** the kernel checks a dense `(m + n) × (m + n)` system, so
  `lsqAug_32x16` takes 12.1 s versus 1.1 s for `lsq_32x16` on the same data.
- **Matrix exponential:** Dense `O((p + s) n³)` integer multiplications; practical up to
  roughly `n = 16–24` in the kernel (5.5 s at `n = 16`, `p = 12, s = 1`).
- **General sparse solve:** `spLinSolveVecCheck` still takes a dense approximate inverse `R`
  (checking `I - R A` in `O(n · nnz)`), while `spDiagDomSolveCheck` and `spPosDefCheck`
  are purely sparse (`O(nnz)`, tested to `n = 128` in 1.1 s).
