# Verified linear algebra

realfp can prove facts about linear systems `A x = b`, matrix inverses, determinants
and eigenvalues over ℝ: invertibility, an enclosure of every solution entry, bounds on
inverse entries, bounds on the determinant, and enclosures of the eigenvalues of a real
symmetric matrix (or of every symmetric member of an interval box), eigenvalue counts
in intervals, eigenvector enclosures, and bounds on singular values, the 2-norm and the
2-norm condition number, least-squares and minimum-norm solutions of rectangular
systems with rank and pseudo-inverse bounds, and, for general real matrices, an enclosure of all complex
eigenvalues with spectral-radius / Hurwitz / Schur checks, and enclosures of the matrix
exponential `exp A` ([Matrix exponential](#matrix-exponential), since v0.3.0), and sparse /
banded / triangular systems in CSR form ([Sparse and structured matrices](#sparse-and-structured-matrices), since v0.3.0). `A` and `b` may be
point matrices (for example rationals) or interval boxes. Box results hold for **every**
real matrix in the box (every real eigenvalue of every matrix in the box, and, when
symmetry is assumed, every eigenvalue).

The method is a Rump/Krawczyk-style a-posteriori check. Fast untrusted floating-point code
produces an approximate inverse `R` and an approximate solution `Xt`. A trusted check, using
interval arithmetic with directed rounding, then shows that a contraction holds. That check
is a Lean definition proved sound over ℝ. At runtime it runs as a C kernel
(`@[implemented_by]`) that is bit-identical to the Lean definition, and the proofs are
closed with `native_decide`.

- Lean (computation): `Interval64/LinSolve.lean`, `Interval64/LinDet.lean`,
  `Interval64/LinEig.lean` (namespace `Interval64.Lin`). No Mathlib needed.
  Double-double residual variants: `Interval64/LinSolve128.lean`,
  `Interval64/LinEig128.lean` (`linCheck128`, `eigCheck128`). Nonsymmetric / complex
  eigenvalues: `Interval64/LinEigNs.lean`, `Interval64/LinEigNs128.lean`. Eigenvalue counting,
  tight bounds, eigenvectors and singular values: `Interval64/LinCount.lean` (no new C
  kernels; it reuses `iv64_mul_xp`).
- C kernels: `c/iv64_matrix.h`, `c/iv64_matrix.c`, multithreaded drivers `c/iv64_matrix_mt.h` and
  `c/iv64_threads.h` (see [Multithreaded CPU kernels](#multithreaded-cpu-kernels)) (`iv64_lin_check`, `iv64_lin_check128`,
  `iv64_det_rho`, `iv64_mul_xp`, `iv64_mul_xp128`, and the untrusted `iv64_approx_inv`,
  `iv64_approx_inv_dd`, `iv64_lu_inv`, `iv64_approx_eig`, `iv64_approx_eig_dd`, `iv64_approx_eig_ns`).
- Proofs: `RealFPMathlib/RealFPMathlib/{LinAlg,LinSolve,LinDetAlg,LinDet,LinEigAlg,LinEig,LinSolve128,LinEig128}.lean`
  and `{LinCountAlg,LinCount,LinSVAlg,LinSV,LinEigNsAlg,LinEigNs,LinEigNs128}.lean`
  (namespace `RealFP.Lin`).
- Examples: `RealFPMathlib/RealFPMathlib/Examples/LinSolve.lean` and `Examples/LinEig.lean`,
  plus `Examples/LinSolve128.lean` (`hilbert12_invertible`) and
  `Examples/LinEig128.lean` (`hilbert12_posDef`), `Examples/LinCount.lean` (counting,
  eigenvectors), `Examples/LinSV.lean` (singular values, condition numbers) and
  `Examples/LinEigNs.lean`, `Examples/LinEigNs128.lean` (complex eigenvalues).
- Tests: `linTests`, `eigTests`, `countTests`, `linTests128`, `eigTests128` and `eigNsTests` in
  `tests/lean/Interval64Test.lean`. Benchmarks: `scripts/LinBench.lean`, `scripts/EigBench.lean`,
  `scripts/CountBench.lean`, `scripts/SVBench.lean`, `scripts/EigNsBench.lean`,
  `scripts/DDResSmoke.lean`, `scripts/LsqBench.lean`.
- Least squares, minimum norm, rank, `σ_min`: `Interval64/LinLsq.lean`, `Interval64/LinLsq128.lean`
  (no new C kernels), proofs `RealFPMathlib/{LinLsqAlg,LinLsq,LinLsq128}.lean`, examples
  `Examples/LinLsq{,128}.lean`, tests `lsqTests`. See
  [Least squares](#least-squares-minimum-norm-rank-and-σ_min).
- Opt-in GPU path: `Interval64/LinGpu.lean`, `Interval64/LinGpu2.lean`, `Interval64/LinGpu128.lean`, `c/iv64_gpu.c`,
  `c/iv64_gpu_kernels.cuh`; proofs `RealFPMathlib/RealFPMathlib/LinGpu.lean`; examples
  `Examples/LinGpu.lean`; tests `gpuTests` and `tests/gpulin/`. See [GPU](#gpu-opt-in).

## Quick start

```lean
import RealFPMathlib.LinSolve
open Interval64 Interval64.Lin RealFP.Lin Matrix

def hq (i j : ℕ) : ℚ := 1 / ((i : ℚ) + j + 1)          -- Hilbert matrix
def h8sol (i : ℕ) : ℚ := [-8, 504, -7560, 46200, -138600, 216216, -168168, 51480].getD i 0
def h8bnds : List Bound := (List.range 8).map fun i => (i, 0, h8sol i - 1 / 2, h8sol i + 1 / 2)

-- 1. The check, run natively.
theorem h8_check : solveWithin (ratMat 8 hq) (ratRect 8 1 fun _ _ => 1) h8bnds = true := by
  native_decide

-- 2. The real-number statement (standard axioms only).
example {x : Fin 8 → ℝ} (hx : (Matrix.of fun i j : Fin 8 => ((hq i j : ℚ) : ℝ)) *ᵥ x = fun _ => 1)
    (i : Fin 8) : (h8sol i - 1 / 2 : ℚ) ≤ x i ∧ x i ≤ (h8sol i + 1 / 2 : ℚ) :=
  (vec_bounds_of_solveWithin h8_check rfl (ratMat_mem 8 hq) (b := fun _ => 1)
    (fun i => by simpa using ratRect_vec_mem 8 (fun _ _ => 1) i) hx).2 i _ _
    (List.mem_map.2 ⟨i, List.mem_range.2 i.isLt, rfl⟩)
```

A `List Bound` is a list of `(row, column, lo, hi)` with rational `lo` and `hi`. To
get candidate bounds, evaluate `suggestBounds A B` (optionally rounded with
`roundBounds den`) and paste the result. See `Examples/LinSolve.lean` for complete proofs:
`hilbert8_solve`, `hilbert6_inv`, `box3_solve`, `rand100_det_ne_zero`, `hilbert6_det`,
`rand50_det`, `box3_det_pos`.

Eigenvalues (real symmetric, or every symmetric member of a box):

```lean
import RealFPMathlib.LinEig
open Interval64 Interval64.Lin RealFP.Lin Matrix

def a2 (i j : ℕ) : ℚ := if i = j then 2 else 1
def A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (a2 i j : ℝ)

theorem a2_pd_check : eigIsPD (ratMat 2 a2) = true := by native_decide

theorem sym2_posDef : A2.PosDef :=
  posDef_of_eigIsPD a2_pd_check (by ext i j; fin_cases i <;> fin_cases j <;> simp [A2, a2])
    (ratMat_mem 2 a2)

-- tighter rational enclosures of the two eigenvalues (exactly 1 and 3):
-- evaluate `suggestEigBounds (ratMat 2 a2)` (optionally `roundEigBounds den`) and paste
theorem a2_check : eigWithin (ratMat 2 a2) [(0, 999999/1000000, 1000001/1000000),
    (1, 2999999/1000000, 3000001/1000000)] = true := by native_decide
```

See `Examples/LinEig.lean` for complete proofs: `sym2_posDef`, `sym2_bounds`,
`hilbert11_posDef`, `box2_bounds`.

For worse-conditioned matrices, use the double-double residual path. The approximate
inverse (or almost-orthogonal `X`) is still computed in floating point, but as a
double-double, and the trusted residual `I − R A` (and `A X`) is computed in
`Interval128`. The binary64 API is unchanged.

```lean
import RealFPMathlib.LinEig128
open Interval64 Interval64.Lin RealFP.Lin Matrix

def hq (i j : ℕ) : ℚ := 1 / ((i : ℚ) + j + 1)

theorem h12_pd_check : eigIsPD128 (ratMat128 12 hq) = true := by native_decide

-- H₁₂ is positive definite; `eigIsPD (ratMat 12 hq)` is false.
theorem hilbert12_posDef : (Matrix.of fun i j : Fin 12 => ((hq i j : ℚ) : ℝ)).PosDef :=
  posDef_of_eigIsPD128 h12_pd_check (by ext i j; simp [hq]; field_simp; ring)
    (ratMat128_mem 12 hq)
```

`solveCheck128 (ratMat128 12 hq) (IRect128.eye 12)` similarly certifies that `H₁₂` is
invertible. The same checks succeed through `H₂₁` (see `linTests128` / `eigTests128`).

## API

**Data.**
- `IMat`: a square interval matrix, from `Interval64.Mat`.
- `IRect`: an `r × c` interval matrix with fields `rows cols lo hi`.
- Point or box matrices from rationals: `ratMat n q`, `boxMat n lo hi`, `ratRect r c q`,
  `boxRect r c lo hi`, `IRect.eye n`.
- Each constructor has a membership lemma: `ratMat_mem`, `boxMat_mem`, `ratRect_mem`,
  `boxRect_mem`, `ratRect_vec_mem`, `boxRect_vec_mem`, `one_mem_eye`.

**Linear systems** (`A : IMat`, `B : IRect` with `n` rows, holding `m` right-hand sides):

| Lean (`Interval64.Lin`) | meaning |
|---|---|
| `mkLinCert A B : LinCert` | untrusted certificate `R`, `Xt`, `D` |
| `linCheck A B R Xt D : Bool` | **the trusted check** |
| `linOut A B R Xt D` / `enclOf m out i l` | the enclosure of entry `(i, l)` |
| `solveCheck A B` | `linCheck` with a fresh certificate |
| `solveEncl A B` | the enclosures, as `Array Interval64` |
| `solveWithin A B bnds` | `solveCheck` plus all rational bounds in `bnds` |
| `suggestBounds A B` | rational bounds to paste into `bnds` |

| Theorem (`RealFP.Lin`) | statement, for all real `A' ∈ A`, `B' ∈ B` |
|---|---|
| `linCheck_sound` | `det A' ≠ 0`, `(A'⁻¹B')_il ∈ enclOf …` and `|(A'⁻¹B')_il − Xt_il| < D_l` |
| `mem_encl_of_linCheck` | every `X` with `A' X = B'` lies in the enclosure |
| `det_ne_zero_of_solveCheck` | `det A' ≠ 0` |
| `bounds_of_solveWithin` | `det A' ≠ 0` and `lo ≤ X_il ≤ hi` for each `(i,l,lo,hi) ∈ bnds` |
| `vec_bounds_of_solveWithin` | the same for one right-hand side, `A' *ᵥ x = b` |
| `inv_bounds_of_solveWithin` | with `B = IRect.eye n`: bounds on `(A'⁻¹)_ij` |

**Linear systems, double-double residual** (`A : IMat128`, `B : IRect128`; point
matrices `R` and `Xt` are `DDRect`). Tight outward `ofRat` into `Interval128` plus a
double-double approximate inverse let `‖I − R A‖ < 1` hold well past the binary64
limit.

| Lean (`Interval64.Lin`) | meaning |
|---|---|
| `IMat128`, `IRect128`, `DDRect` | interval and double-double point matrices |
| `ratMat128 n q`, `IRect128.eye n` | rationals and the identity, tight in `Interval128` |
| `mkLinCert128 A B` | untrusted double-double `R`, `Xt`, `D` |
| `linCheck128 A B R Xt D` | **the trusted check** (residual in `Interval128`) |
| `solveCheck128 A B` / `solveEncl128 A B` | with a fresh certificate |
| `solveWithin128 A B bnds` / `suggestBounds128` | plus rational bounds |

| Theorem (`RealFP.Lin`) | statement, for all real `A' ∈ A`, `B' ∈ B` |
|---|---|
| `linCheck128_sound` | `det A' ≠ 0` and `(A'⁻¹B')_il` lies in the (binary64 hull of the) enclosure |
| `mem_encl_of_linCheck128` | every `X` with `A' X = B'` lies in the enclosure |
| `det_ne_zero_of_solveCheck128` | `det A' ≠ 0` |
| `ratMat128_mem`, `eye128_mem` | membership for rational matrices and `I` |

**Determinants:**

| Lean | meaning |
|---|---|
| `mkDetCert A : DetCert` | untrusted LU certificate (swaps, `XL ≈ L⁻¹`, `XU ≈ U⁻¹`, `a`) |
| `detCheck A c` / `detEncl A c` | **the trusted check**, and the enclosure |
| `detOK A`, `detI A` | with a fresh certificate |
| `detWithin A lo hi` | `detOK` plus `lo ≤ det ≤ hi` |

| Theorem | statement, for all real `A' ∈ A` |
|---|---|
| `det_mem_of_detCheck`, `det_mem_of_detOK` | `det A' ∈ detEncl A c` |
| `det_bounds_of_detWithin` | `lo ≤ det A' ≤ hi` |

**Eigenvalues** (`A : IMat`; intended for real symmetric matrices, or every symmetric
member of a box). An untrusted Jacobi pass on the symmetrised midpoint produces almost
orthogonal `X`. The trusted check inverts `X` (condition number ≈ 1), not `A`, and
encloses `C = X⁻¹ A X`. The reported intervals are the Gershgorin disks of that
enclosure.

| Lean (`Interval64.Lin`) | meaning |
|---|---|
| `mkEigCert A : EigCert` | untrusted `X` plus a `linCheck` certificate for `X⁻¹(A X)` |
| `eigCheck A c : Bool` | **the trusted check** |
| `eigEncl A c` / `eigI A` | the `n` Gershgorin intervals |
| `eigOK A` | `eigCheck` with a fresh certificate |
| `eigDisjoint gs` | the intervals are pairwise disjoint (reported; for counts use `eigCountIn` / `eigBnds` below) |
| `lamMinLo` / `lamMaxHi` | `min` of the lower ends, `max` of the upper ends |
| `lamMinGe A s` / `lamMaxLe A s` | `eigOK` plus every interval is `≥ s` / `≤ s` |
| `eigIsPD A` | `eigOK` and every interval is strictly positive |
| `eigWithin A bnds` | `eigOK` plus rational bounds `(i, lo, hi)` on interval `i` |
| `suggestEigBounds A` / `roundEigBounds den` | rational bounds to paste into `bnds` |
| `naiveGersh A` | Gershgorin on `A` itself (comparison only) |

| Theorem (`RealFP.Lin`) | statement |
|---|---|
| `eigCheck_sound`, `ev_mem_of_eigOK` | every real eigenvalue of every real `A' ∈ A` lies in the union of the intervals |
| `ev_mem_of_eigCheck` | if `A'ᵀ = A'`, every `IsHermitian.eigenvalues i` lies in some interval |
| `lamMin_ge_of_lamMinGe` | every real eigenvalue of every `A' ∈ A` is `≥ s` |
| `lamMax_le_of_lamMaxLe` | every real eigenvalue of every `A' ∈ A` is `≤ s` |
| `posDef_of_eigIsPD` | every real symmetric `A' ∈ A` is positive definite |
| `bounds_of_eigWithin` | if `μ` already lies in interval `i`, the requested `(i, lo, hi)` holds |

**Eigenvalues, double-double residual** (`A : IMat128`). A double-double Jacobi sweep
produces `X`; the trusted products and the residual are in `Interval128`. Gershgorin
disks are reported as binary64 hulls (`gEncl`), so the soundness argument reuses
`mem_gEncl` / `eigenvalue_mem_ball`.

| Lean (`Interval64.Lin`) | meaning |
|---|---|
| `mkEigCert128 A` | untrusted double-double `X` plus a `linCheck128` certificate |
| `eigCheck128 A c` / `eigOK128 A` | **the trusted check** |
| `eigEncl128 A c` / `eigI128 A` | the `n` Gershgorin intervals (binary64 hulls) |
| `lamMinGe128` / `lamMaxLe128` / `eigIsPD128` / `eigWithin128` | as above |

| Theorem (`RealFP.Lin`) | statement |
|---|---|
| `eigCheck128_sound`, `ev_mem_of_eigOK128` | every real eigenvalue of every real `A' ∈ A` lies in the union of the intervals |
| `ev_mem_of_eigCheck128` | if `A'ᵀ = A'`, every `IsHermitian.eigenvalues i` lies in some interval |
| `lamMin_ge_of_lamMinGe128` / `lamMax_le_of_lamMaxLe128` | every real eigenvalue is `≥ s` / `≤ s` |
| `posDef_of_eigIsPD128` | every real symmetric `A' ∈ A` is positive definite |

**Eigenvalue counting, tight bounds and eigenvectors** (`A : IMat`, symmetric members).
These count eigenvalues below a rational threshold `q` by a verified congruence (Sylvester
inertia), so they give exact counts per interval and isolate eigenvalues one by one, even
inside clusters that Gershgorin cannot split. All theorems assume `A'ᵀ = A'` and `A.Mem A'`
and speak about `(isHermitian_of_symm hsym).eigenvalues`.

| Lean (`Interval64.Lin`) | meaning |
|---|---|
| `countAt (congrData A X) q d` | `some k`: exactly `k` eigenvalues `< q`, none `= q` (scaling `d > 0`) |
| `countsOK A X qs` | every query `(q, d, k)` in `qs` returns `some k` |
| `eigCountIn A lo hi m` | exactly `m` eigenvalues in `(lo, hi)` (clusters, multiplicities) |
| `eigSeparated A` / `eigSepPoints A` | all `n` eigenvalues simple: one between each pair of consecutive points |
| `eigBnds A` | `some [(lo₀, hi₀), …]`: the `k`-th smallest eigenvalue is the only one in `(lo_k, hi_k)` (tight, Rayleigh-quotient centred) |
| `eigBndCheck A X bs` | the trusted check behind `eigBnds` |
| `eigMinGt A q` / `eigMaxLt A q` / `eigCountPD A` | `λ_min > q` / `λ_max < q` / positive definite |
| `mkEigVec A k` / `eigVecCertOK A X c` | untrusted vector `x`, Rayleigh quotient and gap for eigenvalue `k`, and its check |
| `eigVecCheck A X k lo ρ hi x e` | **eigenvector check**: one eigenvalue in `(lo, hi)`, `k` below `lo`, an eigenvector within `e` of `x` |

| Theorem (`RealFP.Lin`) | statement |
|---|---|
| `countAt_sound`, `countsOK_sound` | `#{i | λᵢ < q} = k`, `#{i | q < λᵢ} = n − k`, `λᵢ ≠ q` |
| `eigCountIn_sound` | `#{i | lo < λᵢ < hi} = m` |
| `eigSeparated_sound`, `eigSepCheck_sound` | each interval `(t_k, t_{k+1})` holds exactly one eigenvalue |
| `eigBnds_sound`, `eigBndCheck_sound` | `#{λᵢ < lo_k} = k` and `#{lo_k < λᵢ < hi_k} = 1` |
| `eigMinGt_sound` / `eigMaxLt_sound` / `posDef_of_eigCountPD` | `q < λᵢ` / `λᵢ < q` / `A'.PosDef` |
| `eigVecCheck_sound` | `∃ i₀`, `{i | lo < λᵢ < hi} = {i₀}`, `#{λᵢ < lo} = k`, `∃ v`, `A' v = λ_{i₀} v ∧ ‖x − v‖₂² ≤ e²` |

**Singular values, 2-norm and condition number** (`A : IMat`, any real `A' ∈ A`, not
necessarily symmetric). These run the counting check on the Jordan–Wielandt matrix
`J = [[0, A], [Aᵀ, 0]]` (`jwI A`, size `2n`), whose eigenvalues are `±σᵢ(A')`. Norms are
stated with dot products: `‖v‖₂² = v ⬝ᵥ v`.

| Lean (`Interval64.Lin`) | meaning |
|---|---|
| `svMaxLt A s` | `σ_max(A') < s`, i.e. `‖A'‖₂ < s` |
| `svMinGt A s` | `σ_min(A') > s > 0`; `A'` is invertible |
| `cond2Le A lo hi c` | `svMinGt A lo`, `svMaxLt A hi`, `hi ≤ c·lo`: `cond₂(A') ≤ c` |
| `svBounds A` | `some (lo, hi)` with certified `lo < σ_min ≤ σ_max < hi` (`lo = 0` if `σ_min` is not certified) |
| `svApprox A` | untrusted approximate singular values of `mid(A)` |

| Theorem (`RealFP.Lin`) | statement |
|---|---|
| `svMaxLt_sound` | `(A' v) ⬝ᵥ (A' v) ≤ s² (v ⬝ᵥ v)` |
| `svMinGt_sound`, `det_ne_zero_of_svMinGt` | `s² (v ⬝ᵥ v) ≤ (A' v) ⬝ᵥ (A' v)`; `A'.det ≠ 0` |
| `cond2Le_sound` | `‖A' x‖² ‖y‖² ≤ c² ‖x‖² ‖A' y‖²` for all `x, y` |
| `svBounds_sound` | both bounds of `svBounds` |
| `sv_upper`, `sv_lower` (`LinSVAlg`) | the pure linear algebra: eigenvalue counts of `jw A'` bound `‖A' v‖` |

The existing `pdCheck` / `posDef_of_pdCheck` path is unchanged; `eigIsPD` also produces
quantitative `λ_min` / `λ_max` enclosures.

## How it works

**Linear systems.** The certificate is `R ≈ mid(A)⁻¹`, `Xt ≈ R·mid(B)` (with one step of
residual refinement) and a radius `δ_l > 0` per column. The trusted code computes, in
interval arithmetic:

```
C   = I − R·A                    ρ_i = Σ_j |C_ij|
Z   = R·(B − A·Xt)               t_il = |Z_il| + ρ_i·δ_l
```

It accepts when every `t_il.hi < δ_l` and every float is finite. The enclosure is
`E_il = Xt_il + Z_il + Σ_j C_ij·[−δ_l, δ_l]`.

Soundness, in `linCheck_sound`:
1. Fix real `A' ∈ A` and `B' ∈ B`. If `A' v = 0` with `v ≠ 0`, scale `v` so that its largest
   entry `|v_k|` is `δ`. Then `v = (I − RA')v`, so `|v_k| ≤ ρ_k δ < δ`, a contradiction.
   Hence `det A' ≠ 0`.
2. The error `e = X − Xt` satisfies `e = R(B' − A'Xt) + (I − RA')e`. At the index where
   `|e_il|` is largest this gives `|e| < δ_l` (`abs_lt_of_fixed`).
3. Substituting back puts each entry in `E_il`.

Every interval operation is the realfp `Interval64` operation, proved to enclose the real
result.

**Determinants.** LU with partial pivoting gives `PA ≈ LU`. The certificate is the swap
list, `XL ≈ L⁻¹` (unit lower triangular), `XU ≈ U⁻¹` (upper triangular) and a float
`a < 1`. The trusted code checks that the row sums of `|C|`, where `C = I − XU·XL·P·A`, are
all `≤ a`. Then:

- `det(XU XL P A') = det(I − C') ∈ [(1−a)ⁿ, (1+a)ⁿ]` for every `A' ∈ A` (`LinDetAlg.lean`):
  - The upper bound is a Hadamard-type bound by the product of row 1-norms.
  - The lower bound applies the same bound to `(I − C')⁻¹`, whose row sums are at most
    `1/(1 − a)`.
  - Positivity: `t ↦ det(I − tC')` is continuous and never zero on `[0, 1]`.
- `det XL = 1`, `det XU = ∏ XU_ii` and `det P = (−1)^#swaps`.

So `det A' ∈ ±[(1−a)ⁿ, (1+a)ⁿ] / ∏ XU_ii`.

**Eigenvalues.** An untrusted cyclic Jacobi pass (`iv64_approx_eig`) on the symmetrised
midpoint of `A` produces `X` whose columns are approximate eigenvectors, sorted by
increasing approximate eigenvalue and scaled to unit 2-norm. The trusted code computes the
interval product `B = A X` (`mulXP` / `iv64_mul_xp`, the same `idot` / `ivm_mulp` order as
the Lean spec) and runs `linCheck` on the *point* matrix `X` with right-hand side `B`. A
passing check encloses `C = X⁻¹ A X`, which is similar to `A` (same eigenvalues). The
reported interval for index `i` is the Gershgorin disk
`C_ii + [−r_i, r_i]`, `r_i = Σ_{j≠i} mag(C_ij)`.

Soundness, in `eigCheck_sound`:
1. `linCheck_sound` gives `det X ≠ 0` and `C = X⁻¹ A' X` is in the computed enclosure.
2. Similarity preserves eigenvalues (`hasEigenvalue_conj`).
3. Mathlib's `eigenvalue_mem_ball` puts every eigenvalue of `C` in some Gershgorin disk;
   `mem_gEncl` lifts that into the interval enclosure of `C`.

Hence every real eigenvalue of every `A' ∈ A` lies in the union of the disks. For a
symmetric `A'` all eigenvalues are real, so `λ_min ≥ min lo` and `λ_max ≤ max hi`, and if
every `lo > 0` then `A'` is positive definite (`posDef_of_eigIsPD`). Pairwise disjoint
disks would each contain exactly one eigenvalue; that counting theorem is not proved in
this version (`eigDisjoint` is reported only).

Because the check inverts `X` (condition number ≈ 1) rather than `A`, ill-conditioned
symmetric matrices still pass: Hilbert works at `n = 30`, where the linear solver already
fails at `n = 12`.

**Trust.** `R`, `Xt`, `D`, the LU factors, `a` and the approximate eigenvectors `X` are
untrusted: a wrong certificate can only make the check fail. The trusted code is the spec
(`linSpec`, `detRhoSpec`, `mulXPSpec`) plus `Interval64` arithmetic. Their C
implementations perform the same interval operations in the same order, and were compared
bit for bit (`mulXP` on 28 cases in `eigTests` with dimensions 0, 1, 2, 3, 5, 8, 13 and special values,
0 mismatches; the solver kernels on 336 random cases, 0 mismatches). As everywhere in
realfp, `native_decide` trusts the compiler and the C kernels; see
[SOUNDNESS.md](SOUNDNESS.md).

**Eigenvalue counting.** Take an untrusted orthogonal-ish `X` (Jacobi on `mid(A)`). For a
rational `q`, the trusted part encloses `N = Xᵀ(A' − qI)X` by `M − qG` with
`M = mulXP(Xᵀ, A X) ⊇ XᵀA'X` and `G = mulXP(Xᵀ, X) ⊇ XᵀX` (interval products by the
existing `iv64_mul_xp` kernel; `q` is enclosed once by `ofRat q`). With a positive
scaling `d`, row `i` is *positive* if `Σ_{j≠i} |N_ij| d_j < d_i N_ii` and *negative* if
`Σ_{j≠i} |N_ij| d_j < −d_i N_ii` (scaled diagonal dominance, checked with outward
rounding). When every row is signed, `N` is congruent to `A' − qI` with `X` invertible
(scaled dominance implies it), and a subspace-dimension argument (`card_le_of_quad`, via
Mathlib's `eigenvectorUnitary`) gives `#{λ < q} = #negative rows` and no eigenvalue equals
`q`. No continuity or homotopy argument is used.

**Tight bounds.** For eigenvalue `k`, `eigBnds` puts thresholds at the Rayleigh quotient
`ρ_k ± δ` and uses `d_k = 1`, `d_j = s` for `j ≠ k` (`tightScale`). Row `k` then needs
`s·Σ_j |N_kj| < |N_kk| ≈ δ`, and each other row `j` needs `|N_jk| < s·(|N_jj| − …)`, i.e.
`s ≳ ‖r‖/gap`. Together `δ ≈ ‖r‖²/gap`: second order in the residual `r`, instead of
Gershgorin's first-order `‖r‖`. The
untrusted search (doubling `δ` and `s`) is re-checked by `eigBndCheck`.

**Eigenvectors.** If exactly one eigenvalue `λ` lies in `(lo, hi)` and none in a gap
`g = min(ρ − lo, hi − ρ)` around `ρ`, then there is a unit-scaled eigenvector `v` with
`g² ‖x − v‖² ≤ ‖A' x − ρ x‖²` (Davis–Kahan, `evec_bound` in `LinCountAlg`). The residual
`A x − ρ x` is enclosed in interval arithmetic (`vres2`) for every `A' ∈ A`.

**Singular values.** The Jordan–Wielandt matrix `J(A')` is symmetric with eigenvalues
`±σᵢ`. `σ_max < s` iff all `2n` eigenvalues of `J` are `< s`; `σ_min > s` iff exactly `n`
are `< −s` and `n` are `< s`. `sv_upper` / `sv_lower` turn these counts into
`‖A' v‖² ≤ s²‖v‖²` / `≥ s²‖v‖²` by the spectral theorem for `J`.

## Benchmarks

`scripts/LinBench.lean` compares the verified solver with naive interval Gaussian
elimination (`igeSolve`, partial pivoting on midpoints, in C, comparison only). The right-hand
side is `b = 1`. Times are in ms on one core of an 8-core Xeon VM (box), interpreted driver
with C kernels:

- **cert**: computing the certificate.
- **check**: the trusted `linCheck`.
- **max rel width**: the largest enclosure width divided by `|midpoint|`.
- **fail**: an unbounded result (IGE divided by an interval containing 0) or a rejected
  certificate.

| matrix | n | verified | cert ms | check ms | max rel width | IGE ms | IGE max rel width | det ok | det ms |
|---|---|---|---|---|---|---|---|---|---|
| random int | 10 | true | 0.2 | 0.0 | 4.3e-14 | 0.0 | 2.1e-12 | true | 0.0 |
| random int | 50 | true | 0.7 | 0.4 | 6.5e-12 | 0.3 | 7.4e6 | true | 1.0 |
| random int | 100 | true | 4.6 | 3.2 | 9.8e-12 | 2.3 | fail | true | 7.2 |
| random int | 200 | true | 38 | 25 | 4.8e-9 | 12 | fail | true | 62 |
| random int | 400 | true | 314 | 219 | 1.0e-8 | 55 | fail | true | 415 |
| random int | 800 | true | 1879 | 1489 | 1.2e-8 | 262 | fail | true | 3209 |
| random, radius 1e-9 | 10 | true | 0.1 | 0.0 | 2.9e-7 | 0.0 | 1.5e-5 | true | 0.0 |
| random, radius 1e-9 | 50 | true | 0.8 | 0.5 | 2.4e-5 | 0.3 | fail | true | 1.2 |
| random, radius 1e-9 | 100 | true | 4.6 | 3.3 | 2.5e-5 | 1.5 | fail | true | 7.4 |
| random, radius 1e-9 | 200 | true | 32 | 24 | 8.3e-3 | 7.2 | fail | true | 55 |
| Hilbert | 4 | true | 0.0 | 0.0 | 2.7e-12 | 0.0 | 2.4e-10 | true | 0.0 |
| Hilbert | 6 | true | 0.0 | 0.0 | 1.9e-9 | 0.0 | 5.8e-4 | true | 0.0 |
| Hilbert | 8 | true | 0.0 | 0.0 | 2.2e-6 | 0.0 | 3.4e3 | true | 0.0 |
| Hilbert | 10 | true | 0.0 | 0.0 | 2.1e-3 | 0.0 | fail | true | 0.0 |
| Hilbert | 11 | true | 0.0 | 0.0 | 6.1e-2 | 0.0 | fail | true | 0.0 |
| Hilbert | 12 | false | 0.0 | 0.0 | fail | 0.0 | fail | false | 0.0 |

Naive IGE suffers from the wrapping effect: its widths grow exponentially with `n`. It
already loses all accuracy for random 50 × 50 matrices and Hilbert `n = 8`. The verified
solver stays near `cond(A)·u` for point matrices and near `cond(A)·radius` for boxes. Its
check costs about 3 interval matrix products, `O(n³)`.

End to end, a `native_decide` proof that a random integer matrix is invertible
(`solveCheck A (IRect.eye n)`, including Lean start-up and building `A` from rationals) takes
1.5 s for n = 100, 2.6 s for n = 200 and 9.1 s for n = 400.

## Eigenvalue benchmarks

`scripts/EigBench.lean` compares `mkEigCert` / `eigCheck` with naive Gershgorin disks of
`A` itself (`naiveGersh`, comparison only). Times are in ms on the same 8-core Xeon VM,
interpreted driver with C kernels.

| matrix | n | verified | cert ms | check ms | max width | disjoint | PD | naive ms | naive max width |
|---|---|---|---|---|---|---|---|---|---|
| random sym | 10 | true | 0.3 | 0.1 | 3.7e-11 | true | false | 0.0 | 1.2e4 |
| random sym | 50 | true | 11 | 5.6 | 1.3e-9 | true | false | 0.1 | 5.7e4 |
| random sym | 100 | true | 82 | 39 | 7.2e-9 | true | false | 0.4 | 1.1e5 |
| random sym | 200 | true | 664 | 283 | 3.9e-8 | true | false | 2.4 | 2.3e5 |
| random, radius 1e-9 | 10 | true | 0.2 | 0.1 | 1.5e-7 | true | false | 0.0 | 1.2e4 |
| random, radius 1e-9 | 50 | true | 11 | 5.1 | 3.5e-6 | true | false | 0.1 | 5.7e4 |
| random, radius 1e-9 | 100 | true | 81 | 38 | 1.4e-5 | true | false | 0.5 | 1.1e5 |
| Hilbert | 4 | true | 0.0 | 0.0 | 2.7e-15 | true | true | 0.0 | 2.2e0 |
| Hilbert | 6 | true | 0.1 | 0.0 | 5.8e-15 | true | true | 0.0 | 2.9e0 |
| Hilbert | 8 | true | 0.1 | 0.0 | 6.9e-15 | true | true | 0.0 | 3.4e0 |
| Hilbert | 10 | true | 0.1 | 0.1 | 8.7e-15 | true | true | 0.0 | 3.9e0 |
| Hilbert | 11 | true | 0.2 | 0.1 | 1.2e-14 | true | true | 0.0 | 4.0e0 |
| Hilbert | 12 | true | 0.2 | 0.1 | 1.1e-14 | true | false | 0.0 | 4.2e0 |
| Hilbert | 16 | true | 0.5 | 0.2 | 1.6e-14 | false | false | 0.0 | 4.8e0 |
| Hilbert | 20 | true | 0.8 | 0.4 | 2.3e-14 | false | false | 0.0 | 5.2e0 |
| cluster 1,1,1,10 | 4 | true | 0.0 | 0.0 | 1.1e-14 | false | true | 0.0 | 6.0e-12 |

Naive Gershgorin on `A` itself has radius equal to the off-diagonal 1-norm of each row, so
it is useless on a dense random matrix (widths 10⁴–10⁵) and on Hilbert (widths of order 1).
The verified intervals are about `n · u` wide on well-separated point eigenvalues, and
about `n · radius` on a box. The cluster `diag(1,1,1,10)` is certified positive definite;
the three copies of 1 are not reported as disjoint, because the intervals touch.

Hilbert `H₁₁` is certified positive definite, with a lower bound on `λ_min` of about
`1.8·10⁻¹⁵`. From `H₁₂` the true smallest eigenvalue is below a scale that binary64
residuals can certify as positive, so the lower bound is slightly negative and `eigIsPD`
fails, but `eigOK` still passes (through at least `H₃₀`). The linear solver, which inverts
`A` rather than `X`, already fails at `H₁₂`.

The double-double residual path certifies invertibility (`solveCheck128`) and
positive definiteness (`eigIsPD128`) for Hilbert matrices through `n = 21`
(PD fails at `n = 22`; invertibility fails at `n = 23`). The Gershgorin intervals
are binary64 hulls of the `Interval128` enclosures, so their widths sit at about
one unit in the last place (`≈ 6.7·10⁻¹⁶`); the certified lower bound on
`λ_min(H₂₀)` is about `7.7·10⁻²⁹`. Times from compiled `ddres_smoke` (AVX-512), in ms:

| n | solve64 | solve128 | pd64 | pd128 |
|---|---|---|---|---|
| 11 | 2.1 (pass) | 11 (pass) | 2.3 (pass) | 16 (pass) |
| 12 | 2.5 (fail) | 13 (pass) | 2.7 (fail) | 19 (pass) |
| 16 | 4.5 (fail) | 26 (pass) | 5.0 (fail) | 40 (pass) |
| 20 | 7.5 (fail) | 47 (pass) | 8.3 (fail) | 70 (pass) |

On well-conditioned matrices the binary64 path remains the faster default; use
the 128-bit path when `solveCheck` or `eigIsPD` fails because of conditioning.

## Counting, tight-bound and singular-value benchmarks

`scripts/CountBench.lean` compares the Gershgorin enclosures of `eigOK` with the tight
counting bounds of `eigBnds`, eigenvalue separation (`eigSeparated`) and eigenvector bounds
(`mkEigVec` + `eigVecCertOK`; `e` is the certified `‖x − v‖₂`). Same Xeon VM, interpreted
driver with C kernels, times in ms. "cluster gap ε" is the dense `10 × 10`
`Q·diag(1, 1+ε, 1+2ε, 4, …, 10)·Q` with the Householder `Q = I − (2/n)11ᵀ`.

| matrix | n | Gershgorin max width | eigOK ms | tight max width | eigBnds ms | separated (ms) | eigenvector max e (ms) |
|---|---|---|---|---|---|---|---|
| random sym | 10 | 3.7e-11 | 0.4 | 1.4e-11 | 7 | true (1.7) | 2.3e-14 (6) |
| random sym | 50 | 1.3e-9 | 21 | 1.8e-10 | 557 | true (118) | 1.0e-12 (589) |
| random sym | 100 | 7.2e-9 | 118 | 5.5e-10 | 4169 | true (926) | 3.9e-12 (6391) |
| random sym | 200 | 3.9e-8 | 915 | 1.6e-9 | 34189 | true (9499) | – |
| random, radius 1e-9 | 10 | 1.5e-7 | 0.3 | 3.2e-8 | 5 | true (1.2) | 9.8e-11 (4) |
| random, radius 1e-9 | 50 | 3.5e-6 | 16 | 1.5e-7 | 557 | true (117) | 1.8e-9 (588) |
| random, radius 1e-9 | 100 | 1.4e-5 | 114 | 3.0e-7 | 4217 | true (946) | – |
| Hilbert | 4 | 2.7e-15 | 0.1 | 4.0e-15 | 0.6 | true (0.2) | 6.7e-14 (0.7) |
| Hilbert | 8 | 6.9e-15 | 0.1 | 1.0e-14 | 2.8 | true (0.7) | 2.3e-8 (2.7) |
| Hilbert | 11 | 1.2e-14 | 0.2 | 1.6e-14 | 6.5 | true (1.6) | 7.7e-4 (6.2) |
| Hilbert | 12 | 1.1e-14 | 0.3 | 1.5e-14 | 8.3 | true (1.9) | 2.3e-2 (7.8) |
| cluster gap 1e-6 | 10 | 1.1e-13 | 0.2 | 4.0e-14 | 5 | true (1.2) | – |
| cluster gap 1e-10 | 10 | 9.5e-14 | 0.2 | 4.1e-14 | 4.7 | true (1.2) | – |
| cluster gap 1e-13 | 10 | 9.9e-14 | 0.2 | 4.4e-14 | 5 | true (1.2) | – |
| cluster gap 1e-17 | 10 | 9.7e-14 | 0.2 | fail | 18 | false (0.2) | – |

- On random matrices and boxes the tight bounds are **2.5–47× narrower** than Gershgorin,
  and come with a one-eigenvalue-per-interval count. The second-order scaling `d` (rather
  than `d = 1`) accounts for a factor of 2.5–10 of that.
- On Hilbert matrices both are at the binary64 floor (≈ `n·u·‖A‖`); counting is a little
  wider there, so the Gershgorin enclosures stay the better choice for widths, and counting
  adds the simple-spectrum proof (`eigSeparated` holds through `H₁₂`, fails from `H₁₃`).
- In the cluster family the three eigenvalues near `1` are isolated one by one down to gap
  `10⁻¹³`, where the Gershgorin intervals (`≈ 10⁻¹³` wide) overlap. At gap `10⁻¹⁷` (below
  binary64 resolution) individual isolation fails, but `eigCountIn A (1/2) 2 3` still
  certifies the cluster count `3` (also for gap `0`, a triple eigenvalue), in 0.2–0.3 ms.
- Positive definiteness by counting (`eigCountPD`) matches `eigIsPD`: true through `H₁₁`,
  false from `H₁₂`; the Cholesky path `Mat.isPD` reaches `H₁₂`.
- `eigBnds` costs `O(n)` counting checks of `O(n²)` each after two `O(n³)` products, about
  35× `eigOK` at `n = 100–200`. Use `eigOK` when Gershgorin widths are enough.

`scripts/SVBench.lean`: `svBounds` (random matrices are nonsymmetric integers in
`[−1000, 1000]`). "rel gap" is `(σ − bound)/σ` against the untrusted value; the values agree
with numpy / mpmath to the digits shown.

| matrix | n | σ_min | rel gap lo | σ_max | rel gap hi | cond₂ ≤ | ms |
|---|---|---|---|---|---|---|---|
| random | 10 | 79.5 | 2.3e-13 | 2981 | 2.8e-14 | 37.5 | 6 |
| random | 50 | 1.58 | 4.7e-10 | 7791 | 2.3e-13 | 4.9e3 | 226 |
| random | 100 | 201 | 1.5e-11 | 11311 | 9.1e-13 | 56.3 | 1364 |
| random, radius 1e-9 | 10 | 79.5 | 1.9e-9 | 2981 | 5.8e-11 | 37.5 | 9 |
| random, radius 1e-9 | 50 | 1.58 | 3.8e-6 | 7791 | 4.7e-10 | 4.9e3 | 292 |
| Hilbert | 4 | 9.67e-5 | 1.5e-11 | 1.50 | 3.6e-15 | 1.6e4 | 1.1 |
| Hilbert | 6 | 1.08e-7 | 1.5e-8 | 1.62 | 7.1e-15 | 1.5e7 | 2.7 |
| Hilbert | 8 | 1.11e-10 | 1.5e-5 | 1.70 | 1.4e-14 | 1.5e10 | 5.3 |
| Hilbert | 10 | 1.09e-13 | 3.1e-2 | 1.75 | 1.4e-14 | 1.7e13 | 9 |
| Hilbert | 11 | 3.39e-15 | fail | 1.77 | 1.4e-14 | fail | 9 |

`σ_min` is certified to an absolute accuracy of about `n·u·σ_max` (`J` has size `2n`); it
fails once `σ_min` is below that (Hilbert `n ≥ 11`). For a symmetric positive definite
matrix, `σᵢ = λᵢ`, so `eigBnds` / `eigMinGt` give the same information on a matrix of half
the size.

## Nonsymmetric matrices and complex eigenvalues

For a general real matrix `A` (or every real `A'` in a box `A`), `nsCheck` encloses **all**
complex eigenvalues in a union of `n` complex Gershgorin disks of a similar matrix.

**Method.** The untrusted C solver `iv64_approx_eig_ns` (complex Hessenberg reduction, shifted
QR, back-substitution; `c/iv64_eigns.h`) returns approximate eigenvalues and an approximate
complex eigenvector matrix `X = Xr + i·Xi`. The trusted check then does the following.

1. It writes `X` as the real `2n × 2n` matrix `X̂ = [[Xr, −Xi], [Xi, Xr]]`.
2. It certifies `X̂` invertible and encloses `W = X̂⁻¹ [A·Xr; A·Xi]`, through the same
   `linCheck` as for linear systems (no new trusted kernel; `mulXP` for the products). `W = [P; Q]`
   gives `C = X⁻¹ A X = P + i·Q` as an enclosure, because `X̂` represents multiplication by `X`.
3. Disk `i` has centre box `(Cᵢᵢ.re, Cᵢᵢ.im)` and radius `Σ_{j≠i} (|Pᵢⱼ| + |Qᵢⱼ|)` (rounded up),
   which bounds `Σ_{j≠i} |Cᵢⱼ|`.
4. Every eigenvalue of every real `A' ∈ A` is an eigenvalue of `X⁻¹ A' X` for some `X⁻¹ A' X ∈ C`
   (similarity), hence lies in the union of the disks (Gershgorin, Mathlib `eigenvalue_mem_ball`).

Soundness over ℂ: `RealFP.Lin.nsCheck_sound` (`RealFPMathlib/LinEigNsAlg.lean`,
`LinEigNs.lean`), standard axioms only. Spec: `Interval64/LinEigNs.lean`.

| Lean (`Interval64.Lin`) | meaning |
|---|---|
| `mkNsCert A : NsCert` | untrusted certificate (`Xr`, `Xi`, `R`, `Xt`, `D`) |
| `nsCheck A c : Bool` | **the check**: `X̂` invertible and `W` enclosed, all finite |
| `nsDisks A c : Array NsDisk` | the `n` disks `(re, im, r)` (meaningful when the check passed) |
| `nsOK A`, `nsI A` | check / disks with a fresh certificate |
| `rhoLe A s` | every eigenvalue has `‖λ‖ ≤ s` (`rhoLe_sound`) |
| `reLe A s` | every eigenvalue has `Re λ ≤ s` (`reLe_sound`) |
| `hurwitzCheck A` | every eigenvalue has `Re λ < 0` (`hurwitz_sound`) |
| `schurCheck A` | every eigenvalue has `‖λ‖ < 1` (`schur_sound`) |

The `128` variants (`mkNsCert128`, `nsCheck128`, `rhoLe128`, `reLe128`, `hurwitzCheck128`,
`schurCheck128`, `Interval64/LinEigNs128.lean`, `RealFPMathlib/LinEigNs128.lean`) take an `IMat128`
and compute the trusted residual in `Interval128` (the `X` still comes from the binary64 solver).
They are not imported by `Interval64.lean`, like the other 128-bit modules. A soundness statement
reads, for example (`μ` any complex eigenvalue of any real `A' ∈ A`):

```lean
theorem schur_sound {A : IMat} (h : schurCheck A = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) : ‖μ‖ < 1
```

**Examples** (`Examples/LinEigNs.lean`, `Examples/LinEigNs128.lean`, `native_decide`):
the 0.9-rotation is Schur stable (`‖λ‖ < 1`) with `ρ ≤ 0.9 + 10⁻⁹` and is not Hurwitz; the
companion matrix of `(x+1)(x+2)(x+3)` is Hurwitz, and so is every matrix within `10⁻⁶` of it;
`[[1,−2],[2,1]]` has `Re λ ≤ 1 + 10⁻⁹` (and the Hurwitz and tight-`ρ` checks correctly fail); a
5 × 5 matrix is Schur stable; a 14 × 14 Frank-type matrix has all eigenvalues with `Re λ > 0.02`,
which the binary64 check cannot prove and `hurwitzCheck128` can.

**Benchmarks** (`scripts/EigNsBench.lean`; 1 core, Xeon box; "naive" is the Gershgorin disks of `A`
itself, no similarity). `max disk radius` is the largest verified radius.

| matrix | n | verified | cert ms | check ms | max disk radius | max `|λ|` bound | naive ms | naive max radius |
|---|---|---|---|---|---|---|---|---|
| random nonsymmetric | 10 | true | 0.5 | 0.3 | 1.3e-13 | 1.9e0 | 0.0 | 5.9e0 |
| random nonsymmetric | 50 | true | 42 | 21 | 1.0e-11 | 4.3e0 | 0.1 | 2.8e1 |
| random nonsymmetric | 100 | true | 316 | 161 | 1.7e-10 | 6.0e0 | 0.6 | 5.8e1 |
| random nonsymmetric | 200 | true | 2510 | 1169 | 1.1e-9 | 8.2e0 | 2.1 | 1.1e2 |
| random, box radius 1e-9 | 50 | true | 41 | 20 | 2.1e-5 | 4.3e0 | 0.1 | 2.8e1 |
| random, box radius 1e-9 | 100 | true | 313 | 153 | 2.5e-4 | 6.0e0 | 0.6 | 5.8e1 |
| rotation blocks (ρ = 0.9) | 100 | true | 283 | 141 | 1.4e-15 | 9.0e-1 | 0.4 | 9.0e-1 |
| companion Π(x + k/2) | 10 | true | 0.4 | 0.2 | 3.1e-4 | 5.0e0 | 0.0 | 2.3e5 |
| companion Π(x + k/2) | 12 | true | 0.7 | 0.4 | 8.5e-1 | 6.1e0 | 0.0 | 1.1e7 |
| companion Π(x + k) (Wilkinson-like) | 10 | true | 0.4 | 0.2 | 4.8e0 | 1.3e1 | 0.0 | 4.0e7 |
| companion Π(x + k) (Wilkinson-like) | 15 | true | 1.3 | 0.7 | 3.2e9 | 3.2e9 | 0.0 | 2.1e13 |
| Jordan block (λ = 0.5, defective) | 8 | true | 0.2 | 0.2 | 3.5e-15 | 5.0e-1 | 0.0 | 1.0e0 |

Reading the table:
- On random and rotation matrices the verified disks are 10⁹–10¹³ times narrower than the naive
  ones. Hurwitz / Schur checks at `n = 100` take about 0.5 s.
- **Wide results are honest, not failures.** `verified = true` means the enclosure is *valid*; the
  radius can be huge. A Wilkinson-like companion matrix has eigenvalues that are extremely
  sensitive, so `n = 15` gives radius `3·10⁹` (a true statement, useless), and a `rhoLe` /
  `hurwitzCheck` on it correctly returns `false`. Check the radii (or the application booleans),
  not only `nsCheck`.
- **Defective matrices.** A *point* Jordan block passes with a tiny radius. That is correct: the
  solver returns a valid but ill-conditioned `X` that the check certifies as invertible, so
  `X⁻¹ A X` is the block itself up to rounding and Gershgorin on it is exact for the diagonal.
  Boxes around defective matrices (or `X` too ill-conditioned to certify) give wide disks or a
  failing check.
- **128-bit variant.** Same disks, residual in `Interval128`: about 20–30× smaller radii on
  matrices with very sensitive eigenvalues (Frank-type, `n = 14–20`: 2·10⁻² → 5·10⁻⁴ at `n = 14`,
  125 → 10 at `n = 20`), the same on well-conditioned ones, and it cannot repair an `X` that is
  itself inaccurate (companion matrices are unchanged). Cost at `n = 100`: certificate 4.2 s and
  check 8.3 s against 0.3 s and 0.15 s for binary64.

**Tests** (`eigNsTests` in `tests/lean/Interval64Test.lean`): C kernels vs the Lean spec on the embedded
problem, bit for bit (point and box matrices, `n = 1…11`; 128-bit variant too); known spectra
(rotation, companion, unstable `x² − x + 1`); rejection of bad certificates (`X = 0`, singular `X`,
NaN); Monte-Carlo containment of eigenvalues of random matrices in a box (n = 6).

**What it does not do.** It does not count eigenvalues per connected component of the disks (the
proof would need continuity of the roots in the matrix entries); the disks are a union
enclosure with no one-to-one matching of disks and eigenvalues, so, for example, "exactly one
eigenvalue in this disk" is not available. There is no eigenvector enclosure for nonsymmetric
matrices. `nsCheckGpu` and friends run the products on the GPU (see the GPU section); the solver
is the untrusted single-threaded C code.

## Multithreaded CPU kernels

The `O(n³)` trusted kernels run on several CPU threads when the matrix is big enough. The
results are **bit-identical** to the single-thread kernels, so nothing about the proofs
changes.

**What is parallelized** (C kernels in `c/iv64_matrix.h`, drivers in `c/iv64_matrix_mt.h`,
thread layer in `c/iv64_threads.h`): `linCheck` / `linOut` (`iv64_lin_check`) and its
double-double version (`iv64_lin_check128`), `mulXP` (`iv64_mul_xp`, used by `eigCheck` and the
counting / singular-value checks) and `mulXP128` (`iv64_mul_xp128`), `pdMargins`
(`iv64_pd_margins`, `isPD`) and `detRho` (`iv64_det_rho`, `detCheck`). The CPU fallback of the
GPU entry points uses the same drivers. Not parallelized: the untrusted searches (approximate
inverse, LU, Jacobi and the nonsymmetric eigensolver), which are single-threaded round-to-nearest
code, and the Lean specifications.

**Why the answer cannot change.** Each kernel is a set of row-range helpers. The single-thread
kernel runs a helper over all rows; the multithreaded driver runs the same helper over disjoint
blocks of rows, one phase after another (for `linCheck`: `C = I − RA`, then `res = B − A·Xt`,
then the outputs, with a join between phases). An output entry is computed by exactly the same
sequence of directed-rounding operations in the same order as before; no sum is split and no
reduction is reordered. Threads only decide which core computes which row.

**Trust.** The trusted C kernel is the same code. Scheduling is the only change, so the trust
statement is unchanged: the proofs trust the Lean compiler and the C kernels, exactly as
before, and the `@[extern]` / `iv64_by` link to the Lean specifications is untouched. No Lean
definition or theorem changed, and the axiom audit is unchanged. What is new, and unproved, is
the scheduling code itself (`c/iv64_threads.h`: the fork-join and the work counter). A bug there
could only show up as a wrong or missing row, which the tests below would detect; it cannot
produce a result that the single-thread kernel would not. The tests are listed under
[Tests](#threading-tests).

**Controls.**

| setting | effect |
|---|---|
| `IV64_THREADS=k` (environment) | use at most `k` threads; `1` turns threading off |
| default | the physical cores available to the process (Linux: distinct sysfs cores in the CPU affinity set; else `sysconf`), capped at 32 |
| `IV64_MT_MIN_WORK=w` (environment) | a kernel runs threaded only if it does at least `w` interval multiply-adds (default 2¹⁹, about 2 ms of single-thread work with AVX-512); `0` forces threads (used by tests) |

Small problems stay on one thread, so they do not get slower. Threads are started per call
(fork-join, no pool): at the default threshold the start-up cost is a small fraction of the
kernel time.
Build: pthreads on Linux (tested) and other POSIX systems (macOS: not tested). Native Windows, the pure-Lean backend and
`-DIV64_NO_THREADS` build the single-thread path only (the pure backend has no C kernels at all).
No Lake option is needed; the Lean runtime already links the thread library.

**Speed** (C backend, AVX-512; seconds, single thread vs default threads; 8 cores here, 20 on
the GB10 Spark; random interval matrices, `m = n`):

| kernel | n | box, 1 thread | box, 8 threads | speedup | Spark, 1 thread | Spark, 20 threads | speedup |
|---|---|---|---|---|---|---|---|
| linCheck | 100 | 0.014 | 0.003 | 4.9× | 0.023 | 0.003 | 6.8× |
| linCheck128 | 100 | 0.107 | 0.017 | 6.2× | 0.342 | 0.028 | 12.1× |
| mulXP | 100 | 0.003 | 0.001 | 5.1× | 0.006 | 0.001 | 8.5× |
| mulXP128 | 100 | 0.031 | 0.005 | 6.0× | 0.093 | 0.008 | 11.0× |
| pdMargins | 100 | 0.002 | 0.002 | 1.0× | 0.004 | 0.004 | 1.0× |
| detRho | 100 | 0.003 | 0.001 | 2.4× | 0.005 | 0.001 | 5.2× |
| linCheck | 200 | 0.110 | 0.018 | 6.3× | 0.184 | 0.015 | 11.9× |
| linCheck128 | 200 | 0.877 | 0.132 | 6.6× | 2.69 | 0.208 | 13.0× |
| mulXP | 200 | 0.024 | 0.005 | 4.9× | 0.052 | 0.005 | 11.1× |
| mulXP128 | 200 | 0.266 | 0.038 | 7.0× | 0.738 | 0.060 | 12.4× |
| pdMargins | 200 | 0.016 | 0.003 | 4.6× | 0.035 | 0.004 | 7.8× |
| detRho | 200 | 0.022 | 0.005 | 4.5× | 0.041 | 0.004 | 10.7× |
| linCheck | 500 | 1.68 | 0.299 | 5.6× | 2.85 | 0.221 | 12.9× |
| linCheck128 | 500 | 13.4 | 2.02 | 6.7× | 41.7 | 3.03 | 13.7× |
| mulXP | 500 | 0.417 | 0.063 | 6.6× | 0.805 | 0.060 | 13.5× |
| mulXP128 | 500 | 3.93 | 0.600 | 6.5× | 11.5 | 0.843 | 13.7× |
| pdMargins | 500 | 0.286 | 0.041 | 6.9× | 0.545 | 0.039 | 13.9× |
| detRho | 500 | 0.329 | 0.052 | 6.4× | 0.623 | 0.047 | 13.4× |
| linCheck | 1000 | 13.6 | 2.08 | 6.5× | 22.8 | 1.68 | 13.5× |
| linCheck128 | 1000 | 109 | 15.7 | 6.9× | 332 | 24.1 | 13.8× |
| mulXP | 1000 | 3.97 | 0.588 | 6.8× | 6.56 | 0.473 | 13.9× |
| mulXP128 | 1000 | 36.9 | 5.48 | 6.8× | 92.6 | 6.77 | 13.7× |
| pdMargins | 1000 | 2.9 | 0.408 | 7.1× | 4.47 | 0.304 | 14.7× |
| detRho | 1000 | 2.67 | 0.377 | 7.1× | 4.99 | 0.357 | 14.0× |
| linCheck | 2000 | 111 | 15.6 | 7.1× | 182 | 13.1 | 13.9× |
| mulXP | 2000 | 44.4 | 6.26 | 7.1× | 54.6 | 3.53 | 15.4× |
| pdMargins | 2000 | 36.1 | 5.13 | 7.0× | 40.2 | 2.59 | 15.5× |
| detRho | 2000 | 21.4 | 2.96 | 7.2× | 39.9 | 2.81 | 14.2× |

Box: Xeon, 8 cores, AVX-512 backend. Spark: GB10, 20 Arm cores (10 Cortex-X925, 10 Cortex-A725), portable backend. Missing rows (128-bit, `n = 2000`) were not run (a single-thread `linCheck128` at `n = 2000` takes 15 to 45 minutes). `pdMargins` at `n = 100` is below the size threshold and runs on one thread.


Speedups are close to the core count once `n ≥ 200` (6–7× on 8 cores, 13–15× on the Spark's 20
cores, which are 10 fast and 10 slower ones, so 20 is not a clean multiple). With `IV64_THREADS=10`
the Spark gives 8–10×. Small
sizes are served by the threshold. The binary64 and double-double kernels scale alike.
End to end from Lean (`lake exe mtlin_bench`, including the untrusted certificate search, which
stays single-threaded): on this box `linCheck` for `n = 1000`, `m = n` goes from 13.5 s to 2.6 s,
and `mulXP` from 4.2 s to 0.8 s. The certificate search then dominates (`mkLinCert` for
`n = 1000`, `m = n` takes about a minute), so whole `solveCheck` calls speed up less than the
check itself.

### Threading tests

- `tests/mtlin/mt_test.c` (standalone, `tests/mtlin/build.sh`): for every parallelized kernel,
  random, Hilbert-like and special-value (±∞, NaN, ±0, subnormal) inputs, `n` in
  0, 1, 2, 3, 5, 7, 16, 17, 31, 64, 100, 129, 200, 257 (primes and non-multiples of the block
  size), `m` in 1, 3, `n`, and 2, 3, 5, 8, 13 threads plus the default: 4536 comparisons,
  60 364 224 output entries, 0 bit mismatches against the single-thread kernel. Also run with the
  portable `-DIV64_FORCE_RNERR` backend (0 mismatches), and under ThreadSanitizer (no report).
  `mt_test hashes` shows that the row-range refactor of the single-thread kernels gives the same
  bits as the previous kernels (756 of 756 hashes equal).
- `lake exe interval64_tests` with `IV64_MT_MIN_WORK=0` (threads on for every size),
  `IV64_THREADS=1` and the default: all C-versus-Lean-specification linear-algebra checks
  (`linOut` / `detRho` 336 cases, `linOut128C` 72, `pdMargins` 120, the GPU-fallback paths 288 and
  189) pass with 0 mismatches, and the three runs print identical results.
- `lake exe mtlin_bench` prints a hash of each check's output floats; the hashes are the same for
  `IV64_THREADS=1` and the default.

## GPU (opt-in)

The trusted checks spend almost all their time in a few `O(n³)` interval matrix products:
`I − R·A`, `A·Xt`, `R·(B − A·Xt)` and `Σ_j C_ij·[−δ, δ]` in `linCheck`, and `A·X` in
`eigCheck`. On a CUDA GPU these can run as GPU kernels. The CPU functions are unchanged and
stay the default; the GPU versions have their own names:

| CPU | GPU | double-double CPU | double-double GPU |
|---|---|---|---|
| `linCheck`, `linOut` | `linCheckGpu`, `linOutGpu` | `linCheck128`, `linOut128` | `linCheck128Gpu`, `linOut128Gpu` |
| `solveCheck`, `solveEncl`, `solveWithin` | `solveCheckGpu`, `solveEnclGpu`, `solveWithinGpu` | `solveCheck128` | `solveCheck128Gpu` |
| `mulXP`, `eigCheck`, `eigEncl` | `mulXPGpu`, `eigCheckGpu`, `eigEnclGpu` | `eigCheck128`, `eigEncl128` | `eigCheck128Gpu`, `eigEncl128Gpu` |
| `eigOK`, `eigI`, `eigIsPD`, `lamMinGe`, `lamMaxLe`, `eigWithin` | same names + `Gpu` | `eigOK128`, `eigIsPD128`, … | same names + `Gpu` |

`Lin.gpuStatus` reports `"gpu: NVIDIA GB10 (sm_121)"` or `"cpu: <reason>"`.

```lean
import RealFPMathlib.LinGpu
open Interval64.Lin RealFP.Lin

theorem h12_pd_check : eigIsPD128Gpu (ratMat128 12 hq) = true := by native_decide
-- then posDef_of_eigIsPD128Gpu h12_pd_check …   (see Examples/LinGpu.lean)
```

**Nothing to install at build time.** The GPU code is plain C (`c/iv64_gpu.c`). At the first
call it loads the CUDA driver (`libcuda.so.1`) and NVRTC (`libnvrtc.so`; set `REALFP_NVRTC`
to its path if it is not on the loader path) with `dlopen`, and compiles the kernels for the
GPU it finds, which takes about 0.2 s. The kernel sources are embedded in the library at
build time. If anything is missing (no driver, no NVRTC, no device, a compile or launch
error, Windows, or `REALFP_NO_GPU=1`), every `…Gpu` function runs the CPU kernel instead,
with the same result.

**Same bits as the CPU.** Each GPU thread computes one matrix entry with the same
`Interval64` / `Interval128` operations, from the same header (`c/interval128.h` gained a
CUDA backend that maps `add_dn` etc. to CUDA's IEEE directed-rounding intrinsics
`__dadd_rd`, `__dmul_ru`, `__fma_rd`, …), in the same left-to-right order over `k`. Only the
loop over entries is parallel; no sum is reordered, and the kernels are compiled without
contraction (`-fmad=false`). So the GPU result is bit-identical to the C kernel, which is
bit-identical to the Lean specification (NaN payloads aside). Tested: `gpuTests` in
`Interval64Test` (288 binary64 and 189 double-double cases, random and special values
including ±∞, NaN, ±0 and subnormals, GPU vs C vs Lean spec, 0 mismatches, all on the GPU on
the Spark), and `tests/gpulin` (96 cases n ≤ 100, then full comparisons at n = 500 to 2000,
0 mismatches). The CPU on the Spark is aarch64, so this also compares the CUDA backend with
the RN + error-term backend.

**Trust.** `linOutGpu` *is* `linSpec` (only its `@[implemented_by]` differs), so
`linCheckGpu = linCheck`, `eigCheckGpu = eigCheck`, `eigIsPD128Gpu = eigIsPD128` and so on hold
by `rfl`, and the soundness theorems carry over unchanged (`linCheckGpu_sound`,
`posDef_of_eigIsPDGpu`, `posDef_of_eigIsPD128Gpu`, … in `RealFPMathlib/LinGpu.lean`; standard
axioms only). What changes is what `native_decide` trusts when the GPU is used: the GPU kernel
(the same source as the C kernel, compiled by NVRTC), the CUDA driver and the GPU hardware,
in place of the C compiler and CPU. This is the same kind of trust as every other
`@[implemented_by]` kernel. (The grid tool in [GPU.md](GPU.md) is different: there the GPU
only searches, and the CPU re-checks.) If you do not want to trust the GPU, explore with the
GPU and prove with the CPU names, or set `REALFP_NO_GPU=1`; because the bits are the same,
the CPU proof succeeds exactly when the GPU check did.

The binary64 certificate helpers `mkLinCertGpu` / `mkEigCertGpu` also run their
round-to-nearest products (`R·b`, residual refinement) on the GPU. They are untrusted, and a bad
certificate only makes the check fail. The approximate inverse (`approxInvF`, Gauss–Jordan)
and the Jacobi eigensolver stay on the CPU. The double-double certificates are the CPU ones
(`mkLinCert128Gpu = mkLinCert128`), apart from `chooseD128Gpu` calling the GPU kernel.

**Benchmarks.** These time the full residual check (`linCheck`: `C = I − R·A`, `ρ`,
`Y = A·X̃ − B`, the final enclosure) with `m = n` right-hand sides, using `tests/gpulin`
(`./build.sh && build/gpulin_bench bench|bench128`). GPU times include host↔device transfers
and exclude the one-time NVRTC compile and context setup (about 0.21 s on the first call).
GPU: NVIDIA GB10 (DGX Spark). CPU baselines are **one core**: the Spark's aarch64 core (RN +
error-term backend), and an x86 AVX-512 core (directed-rounding backend, idle machine). All
GPU results were compared with the CPU bit for bit wherever the CPU ran, with 0 mismatches.
Times are in seconds; "–" means not run (at O(n³), roughly 8× the previous row).

| format | n | CPU aarch64, 1 core | CPU x86 AVX-512, 1 core | GPU GB10 | GPU vs aarch64 | GPU vs x86 |
|---|---:|---:|---:|---:|---:|---:|
| binary64 | 100 | 0.023 | 0.017 | 0.0014¹ | 17× | 13× |
| binary64 | 200 | 0.185 | 0.139 | 0.0056¹ | 33× | 25× |
| binary64 | 500 | 2.886 | 2.04 | 0.072 | 40× | 28× |
| binary64 | 1000 | 23.13 | 15.67 | 0.554 | 42× | 28× |
| binary64 | 2000 | 184.9 | – | 4.37 | 42× | |
| binary64 | 3000 | – | – | 14.8 | | |
| binary64 | 4000 | – | – | 35.1 | | |
| double-double | 100 | 0.319 | 0.121 | 0.0034¹ | 93× | 35× |
| double-double | 200 | 2.535 | 1.00 | 0.019 | 132× | 53× |
| double-double | 500 | 39.37 | 15.37 | 0.254 | 155× | 61× |
| double-double | 1000 | 314.0 | – | 1.96 | 160× | |
| double-double | 2000 | – | – | 15.7 | | |
| double-double | 3000 | – | – | 52.7 | | |
| double-double | 4000 | – | – | 125.6 | | |

¹ The harness prints millisecond resolution (0.001, 0.006, 0.003 s); these values are the
aarch64 time divided by the speedup that the harness printed.

End to end from Lean (`lake exe gpulin_lean_bench 100 200 500 1000` on the Spark, compiled
code as under `native_decide`, one aarch64 core vs GB10, ms). The test matrix is a random
symmetric matrix with radius 1e-12 plus √n on the diagonal. It is invertible but not
positive definite, so `eigIsPD` returns `false` on both paths after running the full
eigenvalue enclosure. "cert" builds the certificate; "check" runs `linCheck` / `linCheckGpu`.
The double-double CPU column is the Lean specification (`solveCheck128`, `eigIsPD128`).

| n | b64 inverse cert+check, CPU | same, GPU | b64 `eigIsPD`, CPU | same, GPU | dd `solveCheck128`, CPU | same, GPU | dd `eigIsPD128`, CPU | same, GPU |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 66 + 23 | 3.2 + 1.2 | 170 | 17 | 2231 | 50 | 6564 | 139 |
| 200 | 544 + 186 | 13 + 6.4 | 1362 | 115 | 17926 | 331 | 52462 | 953 |
| 500 | 8622 + 2886 | 221 + 77 | 21634 | 1868 | – | – | – | – |
| 1000 | 67535 + 23160 | 1474 + 803 | 178557 | 21094 | – | – | – | – |

All results agreed. `eigIsPDGpu` gains less (8–10×) because the Jacobi eigensolver stays on one
CPU core. The binary64 certificate gains more than you might expect because its
round-to-nearest products and residual refinement also move to the GPU.

What this means, honestly:

- **The CPU column above is one core.** The C kernels are now multithreaded (see
  [Multithreaded CPU kernels](#multithreaded-cpu-kernels)), which divides the CPU time by about the
  core count (the GB10 Spark has 20 cores, a typical x86 desktop 8 to 16). The GPU table was
  measured with a single CPU thread; against all cores the GPU's lead in binary64 shrinks to
  about 2–5×. Double-double keeps more of its lead, because double-double arithmetic does much
  more work per entry.
- **The GB10 is weak at fp64.** The kernels are fp64-throughput bound. Shared-memory tiling
  was tried and gave nothing. A data-centre GPU with full-rate fp64 (H100, B200) should be
  several times faster, but this has not been measured.
- **Only the matrix products are on the GPU.** End to end (`solveCheckGpu`, `eigIsPDGpu`),
  the untrusted CPU parts dominate for large n: the Gauss–Jordan approximate inverse and,
  for eigenvalues, the Jacobi eigensolver. These run on one core, so end-to-end speedups are
  smaller than in the table. `lake exe gpulin_lean_bench [n …]` measures them.
- **Worth it** for double-double, for n in the hundreds and above, and for repeated checks.
  **Not worth it** for small n (below about 100), where setup costs as much as the check.

## Counting, singular values, nonsymmetric and least squares on the GPU

`Interval64/LinGpu2.lean` (opt-in, Linux + CUDA, same loader as [GPU](#gpu-opt-in); without a GPU
the multithreaded C kernels run; native Windows and the pure-Lean build run the Lean
specifications, unchanged). The CPU functions are untouched; each has a `…Gpu` twin.

| Check | GPU entry points | What runs on the GPU | Equal to CPU |
|---|---|---|---|
| counting | `countsOKGpu`, `eigSepCheckGpu`, `eigSeparatedGpu`, `eigBndCheckGpu`, `eigBndsGpu`, `eigMinGtGpu`, `eigMaxLtGpu`, `eigCountPDGpu`, `eigCountInGpu`, `eigVecCheckGpu` / `eigVecCertOKGpu` | `congrDataGpu` (the two `mulXP`), new kernel `countRowsOutGpu` (the `O(n)` row sums `d_i N_ii`, `Σ_{j≠i}|N_ij| d_j` of all queries in one launch), untrusted `tightDataOutGpu` | proved: `countsOKGpu_eq`, `eigSepCheckGpu_eq`, `eigBndCheckGpu_eq`, … (RealFPMathlib `LinGpu2`); `eigBndsGpu` is an untrusted batched search re-checked by `eigBndCheckGpu` (`eigBndsGpu_sound`) |
| singular values | `svMaxLtGpu`, `svMinGtGpu`, `cond2LeGpu`, `svBoundsGpu` | same counting kernels on `jwI A` (`2n × 2n`); `svBoundsGpu` does one Jacobi of `J` (the CPU `svBounds` does three) and batched candidate searches | `svMaxLtGpu_eq`, `svMinGtGpu_eq`, `cond2LeGpu_eq`; `svBoundsCheckGpu_sound` (any `X`), `svBoundsGpu_sound` |
| nonsymmetric | `nsCheckGpu`, `nsDisksGpu`, `nsOKGpu`, `rhoLeGpu`, `reLeGpu`, `hurwitzCheckGpu`, `schurCheckGpu` | `linOutGpu` / `mulXPGpu` (existing kernels) | `nsCheckGpu = nsCheck` by `rfl`; soundness restated (`rhoLeGpu_sound`, …) |
| least squares | `lsqCheckGpu`, `mnCheckGpu`, `lsqSolveGpu`, `mnSolveGpu`, `lsqWithinGpu`, `mnWithinGpu`, `fullColRankCheckGpu`, `fullRowRankCheckGpu` | `linOutGpu` on `augMat α A` and the RN certificate products | `rfl` for the checks; `lsq_bounds_of_lsqWithinGpu`, … |
| `σ_min` | `sigMinGtGpu`, `sigMinGtTGpu`, `sigSqGtGpu`, `gramIGpu` | new kernel `gramOutGpu` (`Aᵀ A`, interval × interval, `O(m n²)`) | `gramIGpu_eq`, `sigMinGtGpu_eq` |

**Exactness.** The three new kernels have a Lean specification (`countRowsSpec`, `gramSpec`,
`tightDataSpec`); the GPU, the multithreaded C and the single-thread C versions use the same
`Interval64` operations from `c/iv64_matrix.h` in the same order, compiled without FMA
contraction, one thread per output entry. They are bit-identical to the specification, not just
sound. The `RealFP.Lin.*Gpu_eq` theorems prove that the GPU-path checks compute what the CPU
checks compute (`countAtI` reads the row data only through `countRowsSpec`; `countsAtGpu_getD`),
so no new soundness argument is needed, and `native_decide` trusts the kernel, the CUDA driver
and the hardware exactly as in [GPU](#gpu-opt-in). `tightDataOutGpu`, `tightBndsGpu`,
`svFindGpu`, `mkNsCertGpu` and the certificate searches are untrusted (re-checked).

**What stays on one CPU core** (untrusted, so it does not affect soundness): the Jacobi
eigensolver (counting and `svBounds`, size `n` or `2n`), the nonsymmetric eigensolver and the
Gauss–Jordan approximate inverse of `mkNsCert` / `lsqCert`, and `chooseAlpha`. They dominate
end to end for large `n`, which caps the gain (table below).

**Tests.** `gpu2Tests` (`tests/lean/Interval64Test.lean`): the kernels vs their specifications on random,
special-value (±∞, NaN, ±0, subnormals), short and padded arrays (256 cases, 52,832 entries, 0
mismatches) and every GPU check against its CPU twin on random, Hilbert, Vandermonde and NaN
inputs (1,428 comparisons, 0 failures). `tests/gpulin/gpucount_test` (standalone C): single
thread vs multithreaded vs GPU, 351 cases, 1,979,754 entries, 0 mismatches (on the GPU on
the Spark, and without a GPU on x86), clean under `compute-sanitizer` memcheck, initcheck and
racecheck. `lake exe gpucount_bench count|sv|ns|lsq|e2e… n …` times and compares end to end.

**Measured** (DGX Spark GB10, 20 Arm cores, fp64-weak GPU; `gpucount_test bench`, C kernels,
seconds; mismatches 0 everywhere; the GPU is also compared with the single-thread kernel
wherever that ran):

| kernel | size | CPU 1 thread | CPU 20 threads | GPU |
|---|---|---|---|---|
| counting rows, `n+1` queries | n = 500 | 2.78 | 0.181 | 0.048 |
| | n = 1000 | 22.2 | 1.42 | 0.364 |
| | n = 2000 | 177.8 | 11.3 | 2.88 |
| | n = 4000 | – | 90.9 | 23.0 |
| Gram `Aᵀ A` | 1000 × 500 | 2.01 | 0.158 | 0.058 |
| | 2000 × 1000 | 16.3 | 1.23 | 0.450 |
| | 4000 × 2000 | 130.6 | 9.45 | 3.58 |
| | 8000 × 4000 | – | 75.7 | 28.7 |
| | 16000 × 8000 | – | 603 | 229 |

So the GPU is about 2.6 times (Gram) to 4 times (counting) faster than 20 threads and 35 to 60
times faster than one core on these kernels (one counting query, `n ≤ 2000`, is too small to gain). End to end
from Lean (`gpucount_bench e2e…`, random matrices, entries in [-1,1], radius 1e-12, Spark;
"CPU" is the existing Lean CPU function with default threads, "GPU" the `…Gpu` twin; the first
GPU call also compiles the kernels, 0.3 s; results compared, all `same = true`):

| check (seconds) | n | CPU (Lean, default threads) | GPU path | untrusted CPU part (shared) |
|---|---|---|---|---|
| `eigSepCheck` (n+1 queries) | 200 | 4.05 | 0.021 | Jacobi 0.06 |
| | 400 | 32.1 | 0.150 | Jacobi 0.83 |
| | 1000 | – | 1.66 | Jacobi 16.5 |
| | 2000 | – | 7.68 | Jacobi 216 |
| `eigBnds` (all eigenvalues) | 200 | 18.4 | 0.147 | (included) |
| | 1000 | – | 21.5 | (included) |
| `svBounds` | 200 | 5.77 | 0.983 | (included) |
| | 400 | 41.8 | 8.49 | (included) |
| `svMinGt` | 400 | 9.05 | 7.97 | Jacobi of size 2n dominates |
| `nsCheck` (given certificate) | 400 | 1.38 | 0.265 | `mkNsCert` 11.0 |
| `nsOK` (certificate + check) | 400 | 12.4 | 1.41 | |
| `gramI` (2n × n) | 400 | 34.3 | 0.038 | – |
| | 1000 | – | 0.76 | – |
| | 4000 | – | 29.2 | – |
| `sigMinGt` | 400 | 34.3 | 0.121 | – |
| | 1000 | – | 1.54 | – |
| | 2000 | – | 11.7 | – |
| | 4000 | – | 92.2 | (lamMinGt Cholesky on the Gram matrix, CPU) |
| `lsqSolve` (2n × n) | 400 | 4.12 | 2.17 | `lsqCert` approxInv of size 3n dominates |

Single CPU thread, no GPU (`IV64_THREADS=1 REALFP_NO_GPU=1`, the `…Gpu` code on the C fallback
kernels), n = 400: `eigSepCheck` 33.2 s → 2.69 s, `svBounds` 69.1 → 29.8 s, `nsOK` 36.8 → 19.8 s,
`gramI` 34.1 → 1.05 s: most of the counting and Gram gain does not need a GPU, it comes from
replacing the Lean `O(n²)`-per-query loops by a C kernel; the GPU adds the rest. In the same
single-thread setting `nsCheck` is also 2.1× faster through the `…Gpu` name although the Lean
code is the same (not explained; both call the same C products). Full logs:
`realfp-notes` `gpu021/s4_spark2.log`. Where the CPU column is "–" the Lean CPU path was not
run (hours).

What this does **not** speed up: the Jacobi eigensolver, `mkNsCert` / `lsqCert` (approximate
inverse) and `chooseAlpha` stay on one CPU core, so end to end a large symmetric check is
bounded by Jacobi (216 s at n = 2000 against 7.7 s for the GPU check), `svBounds` /
`svMinGt` by the Jacobi of the `2n × 2n` matrix, and `lsqSolve` by the approximate inverse
(only 1.4 to 1.9× faster). The GPU `eigBnds` at n = 1000 (21 s) also includes Jacobi. The
GB10's fp64 rate is low; a data-centre GPU should gain more, not measured. The box that
developed this has no GPU: every result above is from the Spark, and the box ran the same
tests on the C fallback (0 mismatches).


## Least squares, minimum norm, rank and `σ_min`

For an `m × n` matrix `A` (a point matrix or an interval box) and a right-hand side `b`,
realfp certifies the least-squares solution (`m ≥ n`, full column rank) and the minimum-norm
solution (`m < n`, full row rank) of every real `A' ∈ A`, `b' ∈ b`, and it certifies the rank
and a lower bound for the smallest singular value. There is **no new C kernel** and no new
trusted check: everything reduces to the square `linCheck` / `linCheck128` of
[Linear systems](#how-it-works).

**Method (Rump's augmented system).** For a scale `α > 0` (a power of two near `σ_min/√2`),

```
K_α(A) = [ α·I   A ]       K_α [s; x] = [b; 0]   ⇔   α s + A x = b,  Aᵀ s = 0.
         [ Aᵀ    0 ]
```

If `K_α(A')` is invertible then `x` is the least-squares solution (`‖b − A'x‖₂` minimal) and
`r = b − A'x = α s`; invertibility of `K_α` is equivalent to `A'` having full column rank.
Binary64 (or double-double) code computes an approximate `R ≈ K_α⁻¹` and solution; the trusted
`linCheck` on `K_α` then yields enclosures of `x` and `r` and the invertibility of `K_α(A')`
for every `A' ∈ A`. Using `K_α(A')` with `[0; b]` as right-hand side and `α s + A'ᵀ y = 0`,
`A' s = b` gives the minimum-norm solution `s` (it lies in the row space) for `m < n`. The `α`
scaling matters: with `α = 1` the check is accurate only for `σ_min ≳ 1`, with `α ≈ σ_min`
the condition number of `K_α` is about `cond(A)` rather than `cond(A)²`, so the check works up
to `cond(A) ≈ 10¹⁵` in binary64, far beyond the normal-equations route.

| Lean (`Interval64.Lin`) | meaning |
|---|---|
| `lsqSolve A b`, `mnSolve A b : LsqResult` | `ok`, enclosures `x` (and residual `r` for least squares) |
| `lsqCheck α A b R Xt D`, `mnCheck …` | the trusted check (`= linCheck` on `augMat α A`) |
| `lsqWithin A b bnds`, `mnWithin A b bnds` | check plus rational bounds `(j, 0, lo, hi)`, for `native_decide` |
| `lsqSuggestBounds`, `mnSuggestBounds` | suggested outward-rounded rational bounds |
| `fullColRankCheck A`, `fullRowRankCheck A` | rank certificate (`lsqWithin` / `mnWithin` with `b = 0`, no bounds) |
| `sigMinGt A s`, `sigMinGtT A s` | `σ_min(A') > s` for `m ≥ n` / `m ≤ n` (Gram matrix + `lamMinGt`) |
| `lsqSolve128`, `mnSolve128`, `lsqWithin128`, `mnWithin128` | double-double residual variants (`Interval64/LinLsq128.lean`) |

Soundness theorems (namespace `RealFP.Lin`, over ℝ, standard axioms only):

- `lsqCheck_sound`: if `lsqCheck α A b R Xt D = true` then every `A' ∈ A` has full column rank
  and, for every `b' ∈ b`, its (unique) least-squares solution `x` and residual `r` lie in the
  enclosures. `mnCheck_sound` is the minimum-norm analogue (`s` lies in the row space).
- `lsq_bounds_of_lsqWithin`, `mn_bounds_of_mnWithin`, and for rational data `lsq_ratFit`,
  `mn_ratFit` (`lsq_ratFit128`, `mn_ratFit128`): "the least-squares solution is within `ε` of
  `sol`" as a real-number statement.
- `fullColRank_of_check` (`A' x = 0 → x = 0`), `fullRowRank_of_check` (`A'ᵀ y = 0 → y = 0`).
- `sigMinGt_sound` (`s²‖v‖² < ‖A'v‖²`), `lsq_norm_bound` and `mn_norm_bound`: the
  pseudo-inverse bound `‖A'⁺‖₂ ≤ 1/s`, i.e. `s²‖x‖² ≤ ‖b'‖²` for every least-squares solution `x`
  of `A' x ≈ b'`. `sigMinGt` goes through the Gram matrix (`gramI`, `lamMinGt`), so it only
  certifies `σ_min` only down to roughly `10⁻⁸·σ_max`; use `fullColRankCheck` for rank beyond that.
- Algebra in `RealFPMathlib/LinLsqAlg.lean`: `IsLSQ`, `IsMinNorm`, uniqueness by Pythagoras
  (`‖b − A y‖² = ‖r‖² + ‖A(x − y)‖²`), `normal_of_isLSQ`, `pinv_bound`, `mn_bound`.

Files: `Interval64/LinLsq.lean`, `Interval64/LinLsq128.lean` (no Mathlib);
`RealFPMathlib/{LinLsqAlg,LinLsq,LinLsq128}.lean`; examples `Examples/LinLsq.lean`
(line fit, degree-5 Vandermonde fit, `12 × 8` Hilbert-like, random `60 × 20`, box fit,
minimum norm, rank, `σ_min ≥ 10⁻³` and `‖x‖² ≤ 10⁶‖b'‖²` for the Vandermonde matrix) and
`Examples/LinLsq128.lean` (`30 × 12` and `40 × 16` Hilbert-like, minimum norm `8 × 12`);
tests `lsqTests`; benchmark `scripts/LsqBench.lean`.

**Tests (`lsqTests`).** Random `m × n` integer systems (`3×2` to `40×12`) and their wide
transposes, against exact rational normal equations: all 56 least-squares and 56 minimum-norm
solutions, residuals and 128-bit results are enclosed. 24 interval boxes with 120 sampled member
matrices: all enclosed. Rejected: scale `α ∈ {0, NaN, ∞, −1}`, zero / scaled / NaN `R`,
duplicate-column and duplicate-row matrices, a box containing a rank-1 matrix. `sigMinGt`
holds on a known diagonal case and is consistent with sampled Rayleigh quotients.

**Benchmark** (`scripts/LsqBench.lean`, one core of the box VM, interpreted driver, C kernels).
The baseline is the naive interval normal equations: `gramI [A | b]` followed by interval
Gaussian elimination. "Width" is the largest relative enclosure width. The 128 columns use
exact rational input (`ratRect128`) for the Vandermonde and Hilbert-like rows; the width is
then limited by the binary64 hull of the output. The 128-bit path is run only for `m + n ≤ 150`.

| matrix | size | verified | ms | max rel width | 128 ok | 128 ms | 128 width | naive ms | naive width |
|---|---|---|---|---|---|---|---|---|---|
| random int | 20×5 | true | 0.5 | 1.2e-14 | true | 78 | 2.2e-16 | 0.4 | 3.7e-15 |
| random int | 100×20 | true | 21 | 1.6e-13 | true | 7531 | 2.2e-16 | 23 | 1.2e-13 |
| random int | 200×50 | true | 164 | 1.1e-11 | - | - | - | 255 | 1.1e-10 |
| random int | 400×100 | true | 1252 | 2.8e-10 | - | - | - | 1935 | 7.7e-9 |
| random, radius 1e-9 | 20×5 | true | 0.4 | 5.4e-8 | true | 86 | 5.4e-8 | 0.5 | 1.5e-7 |
| random, radius 1e-9 | 100×20 | true | 21 | 3.2e-7 | true | 7503 | 3.2e-7 | 22 | 3.4e-6 |
| random, radius 1e-9 | 200×50 | true | 162 | 1.5e-5 | - | - | - | 255 | 3.0e-3 |
| Vandermonde deg 5 | 60×6 | true | 4.1 | 8.4e-13 | true | 1256 | 2.0e-16 | 1.5 | 7.8e-4 |
| Vandermonde deg 7 | 60×8 | true | 4.5 | 1.9e-11 | true | 1372 | 2.0e-16 | 2.5 | 5.4e3 |
| Vandermonde deg 9 | 60×10 | true | 4.6 | 5.0e-10 | true | 1548 | 2.0e-16 | 4.0 | fail |
| Vandermonde deg 11 | 60×12 | true | 5.3 | 1.4e-8 | true | 1619 | 2.2e-16 | 5.0 | fail |
| Vandermonde deg 13 | 60×14 | true | 5.7 | 4.3e-7 | true | 1764 | 2.1e-16 | 9.6 | fail |
| Hilbert-like | 30×6 | true | 0.9 | 1.6e-10 | true | 262 | 2.0e-16 | 0.8 | 2.8e2 |
| Hilbert-like | 30×8 | true | 1.1 | 4.6e-8 | true | 266 | 1.9e-16 | 1.3 | fail |
| Hilbert-like | 30×10 | true | 1.2 | 1.8e-5 | true | 307 | 2.1e-16 | 2.5 | fail |
| Hilbert-like | 30×12 | false | 2.6 | fail | true | 363 | 2.2e-16 | 2.7 | fail |
| Hilbert-like | 30×14 | false | 3.2 | fail | true | 412 | 9.4e-16 | 3.3 | fail |

The verified solver is as fast as the naive method (and faster on large random systems),
its enclosures are 1–10⁹ times narrower on ill-conditioned fits, and the naive method fails
(unbounded) from `cond(A)² ≈ 10¹⁶`. On the `30 × 12` Hilbert-like matrix (beyond binary64)
only the double-double path certifies. The 128-bit path costs `~10²–10³` times more here because
the double-double kernels are not vectorised.

**Limits.** Full column (row) rank is required and is proved, not assumed: a rank-deficient
`A'` anywhere in the box makes the check fail. `lsqSolve` expects the data to be exact or
narrow; wide boxes fail once `cond(A)·rad(A) ≳ 1`. The binary64 check is limited to roughly
`cond(A) < 10¹⁵`; double-double reaches Hilbert-like `30 × 14`. `sigMinGt` squares the
condition number (Gram route). GPU: `lsqCheckGpu`, `lsqSolveGpu`, `sigMinGtGpu`, … (see
[Counting, singular values, nonsymmetric and least squares on the GPU](#counting-singular-values-nonsymmetric-and-least-squares-on-the-gpu));
`gramI` is where the GPU gains most, `lsqSolve` is limited by the CPU approximate inverse.

## Matrix exponential

`expm?` / `expmWithin` enclose `exp A'` (Mathlib's `NormedSpace.exp`, the matrix exponential)
for a real square point matrix or for **every** real matrix in an interval box. Available since v0.3.0.

- Lean (computation): `Interval64/LinExpm.lean` (namespace `Interval64.Lin`, no Mathlib).
- C kernel: `iv64_mul_ii` (interval × interval product, `c/iv64_matrix.c`; row-parallel,
  bit-identical to `mulIISpec`).
- Proofs: `RealFPMathlib/RealFPMathlib/LinExpm.lean`: `exp_tail_le`, `expm_mem`, `expm?_mem`,
  `bounds_of_expmWithin` (standard axioms only). Examples: `Examples/LinExpm.lean`
  (`exp_rot`, `exp_stiff`, `exp_box`). Tests: `expmTests` in `tests/lean/Interval64Test.lean`.
- Python: `realfp.expm(A, digits=6, A_hi=None)` (proves outward-rounded entry bounds;
  `A_hi` gives a box).

**Method.** Scaling and squaring with a Taylor polynomial whose tail is proved:

1. `B = A · 2⁻ˢ` (exact point interval `ofRat (1/2^s)`).
2. Taylor terms `T₀ = I`, `T_{k+1} = (T_k B) · [1/(k+1)]` and `S = Σ_{k<N} T_k`, all in
   interval arithmetic (`mulII`).
3. The check `expmCheck A s N q`: every absolute row sum of `B` is `≤ q` (`hiLe`, exact
   rational comparison), `q ≤ 1`, `N > 0`, and the radius `r ≥ τ = q^N (N+1)/(N! N)` is
   finite. Then `‖B'‖_∞ ≤ q` and `‖exp B' − Σ_{k<N} B'^k/k!‖_∞ ≤ τ` (`exp_tail_le`, from
   `Real.exp_bound`), so `exp B' ∈ S + [−r, r]` entrywise.
4. `s` interval squarings, since `exp A' = (exp (2⁻ˢ A'))^(2^s)` (`Matrix.exp_nsmul`).

`s`, `N`, `q` are untrusted (`expmParams`: smallest `s` with `‖A‖_∞ 2⁻ˢ ≤ 0.9` by a float
estimate, `N = 20`, `q = 1`, so `τ ≈ 4·10⁻¹⁹`); `expm?` tries `s`, `s+1`, `s+2`.

```lean
-- Lean
theorem exp_box {A' : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, (boxLo i j : ℝ) ≤ A' i j ∧ A' i j ≤ boxHi i j) :
    ∀ (i j : Fin 2) (lo hi : ℚ), ((i : ℕ), (j : ℕ), lo, hi) ∈ boxB →
      (lo : ℝ) ≤ exp A' i j ∧ exp A' i j ≤ (hi : ℝ) :=
  bounds_of_expmWithin box_check (boxMat_mem hA)
```

```python
# Python
r = realfp.expm([[0, -1], [1, 0]], digits=10)   # cos 1, ∓ sin 1
r.proved, r.extra["bounds"]
```

**Tests and timings (box, 8 cores).** 92 matrices (random `n ≤ 200` with `‖A‖` up to about 30,
interval boxes of radius `10⁻¹²…10⁻⁴`, nilpotent, diagonal, rotations up to angle 100, stiff
`diag(−1, −100, −10⁴)` and `[[−1, 1], [0, −1000]]`, non-normal Jordan-like and triangular
matrices with off-diagonal `10⁴`, Hilbert): 0 containment failures in 21 813 entries against
mpmath (60 digits; corners and random points of each box). Relative widths
(max width / max |entry|): about `4·10⁻¹⁵` for `‖A‖ ≲ 1`, `10⁻¹³` at `‖A‖ ≈ 5`,
`10⁻¹¹`–`10⁻¹⁰` at `‖A‖ ≈ 30` and for the stiff cases (`s = 11…14` squarings). Time:
under 1 ms for `n ≤ 10`, 7 ms at `n = 20`, 35 ms at `n = 40`, 0.2 s at `n = 100`, 1 s at
`n = 200` (C kernel, interpreted driver). scipy's `expm` agrees with the enclosure midpoint to
`≲ 3·10⁻¹³` relative; 11 of 21 813 scipy entries fall just outside the (very narrow)
enclosures, which are scipy rounding errors (mpmath agrees with the enclosures).

**Limits.** Interval squaring has no cancellation, so widths grow roughly like
`2ˢ · ‖|exp(B)|‖`-style overestimation: fine for `‖A‖` up to a few hundred and for the stiff
examples above, but for a large-norm matrix whose `exp` is much smaller than `exp ‖A‖`
(strongly non-normal, oscillatory with large norm) the enclosure can become wide; boxes widen
it further (`exp` of the whole box). Only entrywise bounds are exported (no norm-wise
statement). There is no double-double variant and no `decide` (kernel) path.

## Sparse and structured matrices

`ISparse` stores an interval matrix in CSR form (row pointers, column indices, `lo`/`hi`
values; entries outside the pattern are exactly `0`). Banded, diagonal, triangular and general
sparse matrices are built with `ISparse.band n kl ku f`, `diag`, `ofRows`, `ofIMat`,
`ofRatCSR` (exact rational CSR data). Available since v0.3.0.

- Lean (computation): `Interval64/Sparse.lean` (namespaces `Interval64.ISparse`,
  `Interval64.Lin`; no Mathlib).
- C kernels (`c/iv64_matrix.c`, attached with `@[iv64_by]`; the Lean definitions are the
  pure-Lean fallback): `iv64_spmv` (row-parallel), `iv64_sp_lower`, `iv64_sp_upper`
  (sequential), `iv64_sp_lin` (three row-parallel phases, reusing the dense
  `iv64m_lin_out_rows`). They are bit-identical to the specifications for **every** input,
  including malformed CSR data (missing entries read as `0`, `Nat` subtraction truncates), so
  no well-formedness assumption is trusted. The triangular kernels use a C interval division
  that follows `Interval64.div` exactly (NaN-corner fallback included).
- Proofs: `RealFPMathlib/RealFPMathlib/Sparse.lean` (namespace `RealFP.Sparse`, standard
  axioms only). Examples: `Examples/Sparse.lean`. Tests: `sparseTests` in `tests/lean/Interval64Test.lean`.
- Python: `realfp.sparse_solve(A, b, method="lin" | "lower" | "upper")` (`A` a scipy sparse
  matrix or dense array).

| Lean | Computes | Cost | Soundness theorem |
|---|---|---|---|
| `spmv S X` | `S X` (`X` an interval `cols × m` matrix) | `O(nnz·m)` | `mem_spmv` |
| `spResidual S B Xt` | `B − S Xt` | `O(nnz·m)` | `mem_spResidual` |
| `lowerSolve S B` / `upperSolve S B` | interval forward / back substitution | `O(nnz·m)` | `lowerSolve_sound`, `mem_lowerSolve`, `upperSolve_sound`, `mem_upperSolve` (with `lowerOK S` / `upperOK S`) |
| `spLinCheck S B R Xt D` | the `linCheck` contraction test with `I − R S` and `B − S Xt` from the CSR data | `O(n·nnz + n²m)` | `spLinCheck_sound`, `mem_encl_of_spLinCheck` |
| `spSolveCheck`, `spSolveWithin` | `spLinCheck` with a certificate built in Lean (dense `R = mid(S)⁻¹`, untrusted) | `O(n³)` floats + check | `det_ne_zero_of_spSolveCheck`, `bounds_of_spSolveWithin` |
| `lowerWithin`, `upperWithin` | `lowerOK`/`upperOK` plus rational bounds | `O(nnz·m)` | `bounds_of_lowerWithin`, `bounds_of_upperWithin` |

`S.Mem A'` means `A'` is `S.rows × S.cols` and every entry lies in `S.get i j`; `mem_ofRatCSR`
gives `ratCSR … ∈ ofRatCSR …` for exact data, and `ratCSR_eq_of` (a decidable entrywise check)
identifies it with a dense rational matrix. `lowerOK S` checks: CSR well formed, square, every
row has its diagonal stored last (first for `upperOK`) and `0 ∉` the diagonal interval; then
every `A' ∈ S` is triangular with nonzero diagonal (`det_ne_zero_of_lowerOK`). The sparse
`linCheck` reuses the dense argument through the new generic `linOf_sound` (any `C ∋ I − R A'`,
`res ∋ B' − A' Xt`; `linCheck_sound` itself is unchanged).

```lean
-- Lean (Examples/Sparse.lean): a tridiagonal system from exact CSR data
def triS : ISparse := ofRatCSR 3 3 #[0, 2, 5, 7] #[0, 1, 0, 1, 2, 1, 2] #[4, -1, -1, 4, -1, -1, 4]
theorem tri_check : spSolveWithin triS triB triBnds = true := by native_decide
-- tri_solve: det ≠ 0 and every solution of A X = (1,2,3)ᵀ is within 10⁻¹² of (13/28, 6/7, 27/28)
```

```python
# Python
import scipy.sparse as sp
A = sp.diags([[-1] * 99, [4] * 100, [-1] * 99], [-1, 0, 1])
r = realfp.sparse_solve(A, [1] * 100, digits=8)
r.proved, r.extra["bounds"][:3]
```

**Tests and timings (box, 8 cores).** C vs Lean spec, bit-exact: 160 random cases × 4 kernels
(`n ≤ 40`, random patterns, tridiagonal, triangular, and malformed CSR data with garbage row
pointers, duplicate / unsorted / out-of-range columns and short arrays; NaN/∞ endpoints):
0 mismatches. Sparse vs dense (`spmv` vs the dense product of `toIMat`, `spLinOut` vs
`linOut`, `spLinCheck` vs `linCheck`, `spSolveCheck` vs `solveCheck`), 28 cases up to
`n = 64`: 0 mismatches (same values; zero signs may differ). Exact rational triangular and
sparse systems (`n ≤ 25`): every enclosure contains the exact solution. Threaded results are
bit-identical (`IV64_THREADS=1` vs `8`, forced threading, same hash). Tridiagonal `n × n`,
one right-hand side:

| n | `spmv` | `spLinCheck` | dense `linCheck` (same certificate) | `lowerSolve` (bidiagonal) | certificate (dense, untrusted) |
|---|---|---|---|---|---|
| 500 | 0.3 ms | 12 ms | 97 ms | 0.08 ms | 0.19 s |
| 1000 | 0.6 ms | 31 ms | 0.66 s | 0.08 ms | 0.87 s |
| 2000 | 1.2 ms | 0.14 s | 4.5 s | 0.16 ms | 3.6 s |

**Limits.** The sparse `linCheck` still uses a dense approximate inverse `R` (`n²` floats, an
`O(n³)` untrusted float inversion and `O(n²m)` interval work), so it pays off when the
`O(n³)` interval product `R A` dominates, up to a few thousand unknowns; there is no sparse
`R` or iterative certificate. Interval substitution has no cancellation, so its widths grow with
the condition of the triangular factor (fine for diagonally dominant factors; for a
general matrix use `spLinCheck`). No sparse LU / Cholesky, no sparse eigenvalue routines;
`toIMat` gives a dense copy for the other dense checks. CSR input must have strictly
increasing columns in each row (`wf`); the checks reject other layouts.

## Kernel-checked linear algebra (small matrices; see [KERNEL_LINALG.md](KERNEL_LINALG.md) for `n = 16–128`)

> **New:** For larger kernel-checked problems (`n = 16–32` dense, `n = 64–128` sparse), plus
> kernel-checked least squares, nonsymmetric/complex eigenvalues, matrix exponential
> (`NormedSpace.exp`), and sparse systems, see [`RealFP.KLinInt`](KERNEL_LINALG.md) (29× faster
> than `RealFP.KLin` at `n = 8`).

### Small-matrix interval mirror (`RealFP.KLin`)

For small matrices (roughly `n ≤ 6–8`), linear solve, determinant bounds, and real symmetric
eigenvalue bounds can be verified purely inside the Lean kernel with `decide +kernel` —
no `native_decide`, no `Lean.ofReduceBool`, and standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).

- **Checkers & macros:** `Interval64/Kernel/LinAlg.lean` and `Interval64/Kernel/LinAlgCert.lean`
  (namespace `Interval64.KF.KLin`).
- **Soundness proofs:** `RealFPMathlib/RealFPMathlib/KLinAlg.lean` (namespace `RealFP.KLin`),
  proved by reflecting pure-`Nat` bit-pattern interval arithmetic (`KI` / `KF`) into
  `RealFP.Lin` with zero duplicated real-number proofs.
- **Examples:** `RealFPMathlib/RealFPMathlib/Examples/KLinAlg.lean`.

Just like `KMatrix` (`pd_certs%`), elaboration macros compute the untrusted floating-point
witnesses and intermediate `KI` arrays natively at elaboration time and splice them as
literals so `decide +kernel` checks every entry once without redundant recomputation:

| Task | Macro | Kernel checker (`Interval64.KF.KLin`) | Soundness (`RealFP.KLin`) |
|---|---|---|---|
| Linear solve | `lin_cert% n m A B` | `linCheckL`, `solveWithinL` | `det_ne_zero_of_linCheckL`, `bounds_of_solveWithinL`, `vec_bounds_of_solveWithinL`, `inv_bounds_of_solveWithinL` |
| Determinant | `det_cert% n A` | `detCheckL`, `detWithinL` | `det_mem_of_detCheckL`, `det_bounds_of_detWithinL` |
| Symmetric eigenvalues | `eig_cert% n A` | `eigCheckL`, `eigWithinL`, `lamMinGeL`, `lamMaxLeL`, `eigIsPDL` | `ev_mem_of_eigCheckL`, `ev_bounds_of_eigWithinL`, `lamMin_ge_of_lamMinGeL`, `lamMax_le_of_lamMaxLeL`, `posDef_of_eigIsPDL` |

Matrix entries are spliced with `ki_lit%` (`ofRatFn`, `ofRatRectFn`, `ofBoxMatFn`,
`ofBoxRectFn`, `eyeK`) and checked against rational or box specifications via
`ratMatOK`, `ratRectOK`, `boxMatOK`, `boxRectOK` (`toIMat_mem_of_ratMatOK`, etc.).

```lean
import RealFPMathlib.KLinAlg
open Interval64 Interval64.KF Interval64.KF.KM Interval64.KF.KLin Interval64.Lin RealFP.KLin Matrix

def hq (i j : ℕ) : ℚ := 1 / ((i : ℚ) + j + 1)
def H4 : Array KI := ki_lit% (ofRatFn 4 hq)
def ones4 : Array KI := ki_lit% (ofRatRectFn 4 1 fun _ _ => 1)

-- 1. Solve: H₄ x = 1 (kernel-checked)
theorem h4_solve_check :
    linCheckL 4 1 H4 ones4 (lin_cert% 4 1 H4 ones4) = true := by decide +kernel

-- 2. Determinant: det H₄ ∈ [1/6048001, 1/6047999] (kernel-checked)
theorem h4_det_check :
    detWithinL 4 H4 (det_cert% 4 H4) (1 / 6048001) (1 / 6047999) = true := by decide +kernel

-- 3. Symmetric eigenvalues: H₄ is positive definite (kernel-checked)
theorem h4_pd_check :
    eigIsPDL 4 H4 (eig_cert% 4 H4) = true := by decide +kernel
```

**Measured `decide +kernel` timings** (Lean v4.37.1, 2 threads, `Examples/KLinAlg.lean`):

| Check | Matrix | `decide +kernel` time | Axioms |
|---|---|---|---|
| `solveWithinL` | 3×3 interval box (`box3`, `m = 1`) | 0.23 s | `[propext, Classical.choice, Quot.sound]` |
| `solveWithinL` | 5×5 Hilbert (`H₅ x = 1`, `m = 1`) | 1.07 s | `[propext, Classical.choice, Quot.sound]` |
| `solveWithinL` | 4×4 Hilbert inverse (`H₄⁻¹`, `m = 4`) | 1.52 s | `[propext, Classical.choice, Quot.sound]` |
| `linCheckL` | 8×8 Hilbert (`H₈ x = 1`, `m = 1`) | 4.96 s | `[propext, Classical.choice, Quot.sound]` |
| `detWithinL` | 3×3 interval box (`box3`) | 0.19 s | `[propext, Classical.choice, Quot.sound]` |
| `detWithinL` | 4×4 Hilbert (`H₄`) | 0.42 s | `[propext, Classical.choice, Quot.sound]` |
| `detWithinL` | 5×5 Hilbert (`H₅`) | 0.95 s | `[propext, Classical.choice, Quot.sound]` |
| `eigWithinL` / `eigIsPDL` | 2×2 symmetric (`!![2, 1; 1, 2]`) | 0.14–0.16 s | `[propext, Classical.choice, Quot.sound]` |
| `lamMinGeL` / `lamMaxLeL` | 3×3 symmetric interval box | 0.64–0.69 s | `[propext, Classical.choice, Quot.sound]` |
| `eigIsPDL` | 4×4 Hilbert (`H₄`) | 1.75 s | `[propext, Classical.choice, Quot.sound]` |

Because the kernel checks are `O(n³)` in `KI` operations, `decide +kernel` is practical up
to roughly `n = 6–8` (and up to `n = 10` for `KMatrix` PD); for larger matrices, or for
double-double / counting / nonsymmetric / least-squares / sparse / GPU paths, use the
`native_decide` path above.

## Limitations

- **Pure-Lean backend (no C compiler, native Windows).** Results are bit-identical to the C
  kernels, but the checks run about 90× slower (`linCheck` on a random 200 × 200 matrix: 2.1 s
  compiled, versus 23 ms with C; under `native_decide` in the interpreter a random 100 × 100
  `solveCheck` takes about 40 s). Small systems (Hilbert up to `n = 12` in double-double) take
  seconds. See [PURE_LEAN.md](PURE_LEAN.md).
- **Kernel vs `native_decide`.** Binary64 solve, determinant, and symmetric eigenvalue
  checks have a `decide +kernel` fast path for small matrices (`n ≤ 6–8`, standard axioms
  only; see [Kernel-checked linear algebra](#kernel-checked-linear-algebra-small-matrices)).
  Larger matrices, and the double-double / counting / nonsymmetric / least-squares / matrix
  exponential / sparse / GPU paths, remain `native_decide`-only (adding `Lean.ofReduceBool`).
- **Ill-conditioning (linear systems and determinants).** The binary64 check needs
  `ρ < 1`, roughly `cond(A)·2⁻⁵³·n < 1`, with `R` computed in binary64. Hilbert works
  up to `n = 11`, and `n = 12` fails. The double-double path (`linCheck128`,
  `solveCheck128`) uses a double-double approximate inverse and an `Interval128`
  residual; Hilbert invertibility is certified through `n = 21` (`α ≈ 6·10⁻⁴` at
  `n = 20`). The check is still true at `n = 22` but not at `n = 23`. Absolute
  inverse widths still grow like `cond(A)` and are huge for large
  Hilbert inverses; use relative widths, or `det_ne_zero_of_solveCheck128` when you only
  need invertibility.
- **Eigenvalue tightness.** The check inverts the almost-orthogonal `X`, so it is not
  limited by `cond(A)` in the same way. Residual error in binary64 eigenvectors still
  limits the smallest Hilbert eigenvalues on the binary64 path: `H₁₁` is certified
  positive definite, `H₁₂` and larger get a slightly negative lower bound on `λ_min`.
  The double-double path (`eigCheck128`, `eigIsPD128`, with a double-double Jacobi
  sweep) certifies positive definiteness through `H₂₁` (`λ_min(H₂₀) ≈ 7.7·10⁻²⁹`).
  Overlapping Gershgorin disks give a union enclosure only; for counts per interval and
  one-by-one isolation use `eigCountIn` / `eigSeparated` / `eigBnds`. Counting needs every
  row of `Xᵀ(A − qI)X` to be diagonally dominant, so a threshold closer to an eigenvalue
  than about `n·u·‖A‖` (or the box radius) cannot be certified, and eigenvalues closer than
  that cannot be separated (the cluster count still works).
- **Real eigenvalues; symmetric for positive definiteness.** `eigCheck_sound` encloses every
  *real* eigenvalue of every real `A' ∈ A`. Positive definiteness, counting and eigenvectors use
  symmetry so that every eigenvalue is real. For nonsymmetric matrices the complex eigenvalues
  are enclosed by `nsCheck` (see [Nonsymmetric matrices](#nonsymmetric-matrices-and-complex-eigenvalues)):
  a Gershgorin union only, with no per-disk eigenvalue count, and wide (or failing) for
  eigenvalues that are very sensitive (Wilkinson-like companions, boxes around defective
  matrices). Eigenvector bounds are for simple (isolated) symmetric eigenvalues only; for a
  cluster there is no invariant-subspace enclosure.
- **Counting cost and precision.** `eigBnds` / `eigSeparated` / eigenvector checks are
  binary64 only (no `Interval128` variant; GPU variants in `LinGpu2`) and cost `O(n)` `O(n²)` checks after
  two `O(n³)` products; `svBounds` works on a `2n × 2n` matrix.
- **Wide boxes.** The enclosure holds for every matrix in the box, so its width cannot be
  smaller than the solution set's hull (or the eigenvalue hull). Wide boxes or a
  poorly conditioned `X` make the check fail.
- **Determinant widths.** Relative width grows like `(1+a)ⁿ/(1−a)ⁿ`: about 5e−5 for H₈ and
  0.07 for H₁₀. Use `detWithin` with loose bounds, or `det_ne_zero_of_solveCheck` when you
  only need invertibility.
- **Square vs rectangular.** `linCheck`, `solveCheck`, determinants and the eigenvalue checks take
  square matrices. Rectangular systems have their own checks: least squares (`m ≥ n`, full column
  rank) and minimum norm (`m < n`, full row rank), with rank and `σ_min` bounds
  (`lsqCheck`, `mnCheck`, `lsqSolve`, `mnSolve`, double-double variants; see
  [Least squares](#least-squares-minimum-norm-rank-and-σ_min)). They reduce to a square `linCheck`
  on Rump's augmented matrix, so they need full rank (proved, not assumed) and are limited to
  roughly `cond(A) < 10¹⁵` in binary64 (see that section's limits).
- **GPU path.** Opt-in and Linux-only (CUDA driver + NVRTC at run time). It accelerates the
  trusted interval products and the binary64 RN certificate products; the approximate inverse,
  the Jacobi sweeps and the double-double certificate helpers stay on one CPU core. GB10
  numbers are in [GPU](#gpu-opt-in); a data-centre GPU with full-rate fp64 should do much
  better, but this has not been measured. The counting, singular-value, nonsymmetric and least-squares checks have `…Gpu` twins
  (`Interval64/LinGpu2.lean`; what they accelerate and what stays on the CPU is in
  [that section](#counting-singular-values-nonsymmetric-and-least-squares-on-the-gpu)).
