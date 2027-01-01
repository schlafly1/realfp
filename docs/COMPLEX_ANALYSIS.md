# Certified Complex Analysis

Modules:
- `RealFPMathlib/ComplexZeroCount.lean` — winding-number theory (`HasWind`), Rouché's theorem (`HasWind.rouche`), adaptive 4-half-plane certificate checker (`WindTree`), rational circle/rectangle contours (`circleLoop`, `rectLoop`), and polynomial root-counting certificate theorems (`poly_roots_in_disk_of_cert`, `poly_roots_in_rect_of_cert`).
- `RealFPMathlib/ComplexZeroCountTactic.lean` — the `complex_zero_count` tactic.
- `RealFPMathlib/ContourIntegral.lean` — reduction of Mathlib's `circleIntegral` and counterclockwise rectangle integrals (`rectIntegral`) to 1D `intervalIntegral`s on rational endpoints for `integral_bound`.
- `RealFPMathlib/Complex.lean` & `ComplexTactic.lean` — branch-cut-aware principal-branch enclosures for `Complex.arg`, `z ^ (1 / 2 : ℂ)`, and `Complex.log`.
- `RealFPMathlib/Examples/ComplexAnalysis.lean` & `RealFPMathlib/Tests/ComplexAnalysisTest.lean` — worked examples and regression tests.

All theorems are kernel-checked and depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Certified polynomial zero counting (`complex_zero_count`)

### Method
1. **Discrete argument principle via 4 open half-planes.** We define `HasWind g w` for a continuous non-vanishing loop `g : ℝ → ℂ` on `[0, 1]` with `g 0 = g 1` via a continuous argument lift `θ : ℝ → ℝ` satisfying `g t = ‖g t‖ · exp(i θ t)` and `θ 1 - θ 0 = 2π w`. Uniqueness (`HasWind.unique`), multiplicativity (`HasWind.mul`), and Rouché's theorem (`HasWind.rouche`: `‖f - g‖ < ‖g‖` on `[0, 1]` implies equal winding numbers) are proved directly from this definition.
2. **Adaptive binary-split certificate (`WindTree`).** Rather than evaluating `atan2` in the kernel, each leaf of a `WindTree` certifies that the kernel complex interval enclosure `KCBox` of `g([a, b])` lies strictly inside one of the four open half-planes (`Re > 0`, `Im > 0`, `Re < 0`, `Im < 0`). Adjacent leaves may step by at most one quarter-turn (`hpStep ∈ {-1, 0, +1}`), so the total quarter-turn sum divided by 4 equals the exact winding number `w`.
3. **Rational contours (zero trig in the kernel).**
   - Circles `‖z - c‖ = R` are parameterized by two stereographic rational arcs `stereoArc t = (1 - t²)/(1 + t²) + i · 2t/(1 + t²)` on `[0, 1/2]` and its negation on `[1/2, 1]`.
   - Rectangles `[x₀, x₁] × [y₀, y₁]` are parameterized piecewise linearly around the four counterclockwise edges (`rectLoop`).
4. **Polynomial factorization.** Using Mathlib's fundamental theorem of algebra (`IsAlgClosed.splits` and `Polynomial.Splits.eval_eq_prod_roots`), `p.eval z = p.leadingCoeff · ∏ (z - r)` over `r ∈ p.roots`. Each factor `γ - r` has winding number `+1` if `r` is strictly inside the contour and `0` if `r` is strictly outside, while `HasWind` implies `p` has no roots on the boundary. Hence the certified winding number equals `(p.roots.filter (· ∈ region)).card` (counting multiplicity).

### Usage
Represent a complex-rational polynomial `∑ cₖ zᵏ` as `polyOfCoeffs cs` where `cs : List (ℚ × ℚ)` lists `(Re cₖ, Im cₖ)` from degree `0` upward:

```lean
open RealFP.ComplexZeroCount

def poly6Coeffs : List (ℚ × ℚ) :=
  [(1, 0), (0, 0), (-5, 0), (0, 0), (0, 0), (0, 0), (1, 0)]

theorem poly6_unit_disk_roots :
    ((polyOfCoeffs poly6Coeffs).roots.filter (fun r => ‖r‖ < (1 : ℝ))).card = 2 := by
  complex_zero_count
```

Off-center disks `‖r - ((cr : ℂ) + (ci : ℂ) * I)‖ < R` and open rectangles
`x₀ < r.re ∧ r.re < x₁ ∧ y₀ < r.im ∧ r.im < y₁` are supported with the same tactic.
An optional depth limit can be passed as `complex_zero_count 16` (default `14`).

---

## 2. Certified contour integral enclosures

`RealFPMathlib/ContourIntegral.lean` reduces complex contour integrals to 1D real `intervalIntegral`s on rational endpoints so `integral_bound` can enclose their real and imaginary parts in kernel mode:

- **Circle integrals (`circleIntegral`):** `circleIntegral_re_eq` and `circleIntegral_im_eq` substitute `θ = 2π t` (`t ∈ [0, 1]`) and commute `Complex.reCLM` / `Complex.imCLM` with `intervalIntegral`.
- **Rectangle integrals (`rectIntegral`):** `rectIntegral f x₀ x₁ y₀ y₁` is the counterclockwise sum of the four edge integrals; `rectIntegral_re_eq` and `rectIntegral_im_eq` combine opposite edges into one `x`-integral over `x₀..x₁` and one `y`-integral over `y₀..y₁`.

See `circleIntegral_exp_div_z_im` (`∮ z in C(0, 1), exp(z / 2) / z = 2π i`) and `rectIntegral_inv_im` (`rectIntegral (1 / ·) (-1) 1 (-1) 1 = 2π i`) in `RealFPMathlib/Examples/ComplexAnalysis.lean`.

---

## 3. Enclosures across branch cuts

Principal-branch enclosures in `RealFPMathlib/Complex.lean` and `RealFPMathlib/ComplexTactic.lean` handle the negative real axis `(-∞, 0]` soundly:

- **`Complex.arg` (`CBox.carg`, `KCBox.carg`):**
  - Boxes in `Re < 0, Im ≥ 0` (touching `(-∞, 0)` from the upper half-plane, including points on `(-∞, 0)` where `arg z = π`) now get the tight enclosure `atan(Im / Re) + π`, instead of falling back to `[-π, π]`.
  - Boxes strictly straddling `(-∞, 0)` (`Re < 0` with `Im.lo < 0 ≤ Im.hi`) soundly return `[-π, π]`.
- **`z ^ (1 / 2 : ℂ)` (`CBox.csqrt`, `KCBox.csqrt`, `csqrt_mem_all`):**
  - Replaced `cexp (clog / 2)` with the algebraic half-angle formula `u = √((‖z‖ + Re z) / 2)`, `v = √((‖z‖ - Re z) / 2)` with exact sign tracking on `Im z`.
  - Sound everywhere on `ℂ`, including `z = 0`, exact negative reals (e.g. `(-4)^(1/2) = 2i`), and boxes straddling the branch cut, with a tight non-negative real-part enclosure.
- **`Complex.log` (`CBox.clog`, `KCBox.clogS`):**
  - Boxes straddling `(-∞, 0)` away from `0` return a sound principal-branch enclosure (`Re = log ‖z‖`, `Im = [-π, π]`).
  - Boxes containing `0` cleanly return `KCBox.whole` so `realfp_complex` fails cleanly rather than producing an unsound bound.

---

## Measured timings

Measured on `RealFPMathlib/Examples/ComplexAnalysis.lean` (`LEAN_NUM_THREADS=2`, kernel mode, standard axioms only):

| Example | Description | Tactic search | Kernel check |
|---|---|---:|---:|
| `poly6_unit_disk_roots` | deg 6 `z⁶ - 5z² + 1`, unit disk (2 roots) | 0.24 s | 2.14 s |
| `poly7_unit_disk_roots` | deg 7 complex-rational, unit disk (3 roots) | 0.59 s | 7.66 s |
| `poly5_rect_roots` | deg 5 `z⁵ - 3z² + 1`, `(-1,1)²` (2 roots) | 0.19 s | 9.60 s |
| `polyMult_unit_disk_roots` | deg 5 with double root at `1/4`, unit disk (3 roots) | 0.30 s | 12.7 s |
| `circleIntegral_exp_div_z_im` | `∮_{C(0,1)} exp(z/2)/z` ∈ `[6.283, 6.284]` | — | ~8 s |
| `rectIntegral_inv_im` | `rectIntegral (1/z)` on `[-1,1]²` ∈ `[6.283, 6.284]` | — | ~1 s |
| `arg_touching_neg_real_upper` | `arg z` on `[-2,-1] × [0, 1/2]` | 27 ms | 13 ms |
| Full `Examples/ComplexAnalysis.lean` | all 11 examples | — | 43 s total |

---

## Known limits and gaps

- **General analytic functions:** `HasWind` and `HasWind.rouche` work for any continuous non-vanishing loop, so Rouché-style reductions from a general analytic function to a polynomial are supported at the lemma level. However, a full general analytic argument principle (`∑ ord_z(f) = w`) is not yet built because Mathlib does not yet provide the general analytic argument principle / isolated-zero multiplicity theorem on arbitrary Jordan regions; `complex_zero_count` therefore targets complex-rational polynomials `polyOfCoeffs cs`.
- **Boundary zeros:** if a polynomial has a root on (or very close to) the contour, no finite half-plane subdivision can exclude zero and `complex_zero_count` fails cleanly.
- **Contour integral tactic:** `ContourIntegral.lean` provides the reduction theorems (`circleIntegral_re_eq`, `circleIntegral_im_eq`, `rectIntegral_re_eq`, `rectIntegral_im_eq`); users currently rewrite with these and simplify the real/imaginary parts before calling `integral_bound`.
- **Inverse trig/hyperbolic branch cuts:** `Complex.arctan`, `carcsin`, `carccos`, `carsinh`, `carcosh`, `cartanh` still require boxes disjoint from their branch cuts.
