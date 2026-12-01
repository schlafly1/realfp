# Verified linear algebra

realfp can prove facts about linear systems `A x = b`, matrix inverses, determinants
and eigenvalues over ℝ: invertibility, an enclosure of every solution entry, bounds on
inverse entries, bounds on the determinant, and enclosures of the eigenvalues of a real
symmetric matrix (or of every symmetric member of an interval box). `A` and `b` may be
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
  `Interval64/LinEig128.lean` (`linCheck128`, `eigCheck128`).
- C kernels: `c/iv64_matrix.h`, `c/iv64_matrix.c` (`iv64_lin_check`, `iv64_lin_check128`,
  `iv64_det_rho`, `iv64_mul_xp`, `iv64_mul_xp128`, and the untrusted `iv64_approx_inv`,
  `iv64_approx_inv_dd`, `iv64_lu_inv`, `iv64_approx_eig`, `iv64_approx_eig_dd`).
- Proofs: `RealFPMathlib/RealFPMathlib/{LinAlg,LinSolve,LinDetAlg,LinDet,LinEigAlg,LinEig,LinSolve128,LinEig128}.lean`
  (namespace `RealFP.Lin`).
- Examples: `RealFPMathlib/RealFPMathlib/Examples/LinSolve.lean` and `Examples/LinEig.lean`,
  plus `Examples/LinSolve128.lean` (`hilbert12_invertible`) and
  `Examples/LinEig128.lean` (`hilbert12_posDef`).
- Tests: `linTests`, `eigTests`, `linTests128` and `eigTests128` in `Interval64Test.lean`.
  Benchmarks: `scripts/LinBench.lean`, `scripts/EigBench.lean`, `scripts/DDResSmoke.lean`.
- Opt-in GPU path: `Interval64/LinGpu.lean`, `Interval64/LinGpu128.lean`, `c/iv64_gpu.c`,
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
| `eigDisjoint gs` | the intervals are pairwise disjoint (reported; no counting theorem yet) |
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

- **The baseline is one core.** The C kernels are single-threaded. A multithreaded CPU
  kernel (not written) would divide the CPU column by about the core count: the GB10 Spark
  has 20 cores, and a typical x86 desktop has 8 to 16. Against all cores, the GPU's lead in
  binary64 would shrink to about 2–5×. Double-double keeps more of its lead, because
  double-double arithmetic does much more work per entry.
- **The GB10 is weak at fp64.** The kernels are fp64-throughput bound. Shared-memory tiling
  was tried and gave nothing. A data-centre GPU with full-rate fp64 (H100, B200) should be
  several times faster, but this has not been measured.
- **Only the matrix products are on the GPU.** End to end (`solveCheckGpu`, `eigIsPDGpu`),
  the untrusted CPU parts dominate for large n: the Gauss–Jordan approximate inverse and,
  for eigenvalues, the Jacobi eigensolver. These run on one core, so end-to-end speedups are
  smaller than in the table. `lake exe gpulin_lean_bench [n …]` measures them.
- **Worth it** for double-double, for n in the hundreds and above, and for repeated checks.
  **Not worth it** for small n (below about 100), where setup costs as much as the check.

## Limitations

- **`native_decide` only.** There is no kernel (`decide`) path. Proofs trust the Lean
  compiler and the C kernels; examples add the `native_decide` axiom (`#print axioms`).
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
  Overlapping disks (tight clusters) still give a union enclosure, not a 1–1
  assignment; `eigDisjoint` is reported only, with no counting theorem in this version.
- **Real eigenvalues; intended use is symmetric.** `eigCheck_sound` encloses every *real*
  eigenvalue of every real `A' ∈ A`. Positive definiteness and “all `n` eigenvalues” use
  symmetry so that every eigenvalue is real. There is no enclosure of complex eigenvalues,
  of eigenvectors, or of a spectral radius for a nonsymmetric matrix.
- **Wide boxes.** The enclosure holds for every matrix in the box, so its width cannot be
  smaller than the solution set's hull (or the eigenvalue hull). Wide boxes or a
  poorly conditioned `X` make the check fail.
- **Determinant widths.** Relative width grows like `(1+a)ⁿ/(1−a)ⁿ`: about 5e−5 for H₈ and
  0.07 for H₁₀. Use `detWithin` with loose bounds, or `det_ne_zero_of_solveCheck` when you
  only need invertibility.
- Square systems only. There is no least-squares solver.
- **GPU path.** Opt-in and Linux-only (CUDA driver + NVRTC at run time). It accelerates the
  trusted interval products and the binary64 RN certificate products; the approximate inverse,
  the Jacobi sweeps and the double-double certificate helpers stay on one CPU core. GB10
  numbers are in [GPU](#gpu-opt-in); a data-centre GPU with full-rate fp64 should do much
  better, but this has not been measured.
