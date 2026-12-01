# Verified linear algebra

realfp can prove facts about linear systems `A x = b`, matrix inverses and determinants
over ℝ: invertibility, an enclosure of every solution entry, bounds on inverse entries and
bounds on the determinant. `A` and `b` may be point matrices (for example rationals) or
interval boxes. Box results hold for **every** real matrix in the box.

The method is a Rump/Krawczyk-style a-posteriori check. Fast untrusted floating-point code
produces an approximate inverse `R` and an approximate solution `Xt`. A trusted check, using
interval arithmetic with directed rounding, then shows that a contraction holds. That check
is a Lean definition proved sound over ℝ. At runtime it runs as a C kernel
(`@[implemented_by]`) that is bit-identical to the Lean definition, and the proofs are
closed with `native_decide`.

- Lean (computation): `Interval64/LinSolve.lean`, `Interval64/LinDet.lean` (namespace
  `Interval64.Lin`). No Mathlib needed.
- C kernels: `c/iv64_matrix.h`, `c/iv64_matrix.c` (`iv64_lin_check`, `iv64_det_rho`, and the
  untrusted `iv64_approx_inv`, `iv64_lu_inv`).
- Proofs: `RealFPMathlib/RealFPMathlib/{LinAlg,LinSolve,LinDetAlg,LinDet}.lean` (namespace
  `RealFP.Lin`).
- Examples: `RealFPMathlib/RealFPMathlib/Examples/LinSolve.lean`.
- Tests: `linTests` in `Interval64Test.lean`. Benchmark: `scripts/LinBench.lean`.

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

**Trust.** `R`, `Xt`, `D`, the LU factors and `a` are untrusted: a wrong certificate can only
make the check fail. The trusted code is the spec (`linSpec`, `detRhoSpec`) plus
`Interval64` arithmetic. Their C implementations perform the same interval operations in the
same order, and were compared bit for bit on 336 random cases with 0 mismatches. As
everywhere in realfp, `native_decide` trusts the compiler and the C kernels; see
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

## Limitations

- **`native_decide` only.** There is no kernel (`decide`) path. Proofs trust the Lean
  compiler and the C kernels; examples add the `native_decide` axiom (`#print axioms`).
- **Ill-conditioning.** The check needs `ρ < 1`, roughly `cond(A)·2⁻⁵³·n < 1`, with
  `R` computed in binary64. Hilbert works up to `n = 11`, and `n = 12` fails. There is no
  double-double residual or iterative refinement of `R`.
- **Wide boxes.** The enclosure holds for every matrix in the box, so its width cannot be
  smaller than the solution set's hull. Wide boxes or large `cond(A)` make the check fail.
- **Determinant widths.** Relative width grows like `(1+a)ⁿ/(1−a)ⁿ`: about 5e−5 for H₈ and
  0.07 for H₁₀. Use `detWithin` with loose bounds, or `det_ne_zero_of_solveCheck` when you
  only need invertibility.
- Square systems only. There is no least-squares solver or eigenvalue enclosure, and no GPU
  path.
