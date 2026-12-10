# SDP bounds (`realfp_sdp`)

Rigorous bounds on semidefinite programs by weak duality (phase 3 of the LP/SDP work,
[LP.md](LP.md)). For the primal

    max ⟨C, X⟩   s.t.   ⟨Aᵢ, X⟩ = bᵢ (i ∈ E),   ⟨Aᵢ, X⟩ ≤ bᵢ (i ∉ E),   X ⪰ 0

(`X` real symmetric `n × n`; `≥` rows are negated), a certificate is a multiplier vector `y`
(`yᵢ ≥ 0` on `≤` rows), a number `λ` and, when `λ < 0`, weights `μ`:

* `Z = Σ yᵢ Aᵢ − C` satisfies `Z − λ I ≻ 0`;
* if `λ < 0`: `Σ μᵢ Aᵢ = I` exactly (`μᵢ ≥ 0` on `≤` rows), so `tr X ≤ T := Σ μᵢ bᵢ`.

Then for every feasible `X ⪰ 0` (Jansson-style bound)

    ⟨C, X⟩ = Σ yᵢ ⟨Aᵢ, X⟩ − ⟨Z, X⟩ ≤ Σ yᵢ bᵢ − λ tr X ≤ Σ yᵢ bᵢ + max(0, −λ) · T

using `⟨Z − λI, X⟩ ≥ 0` for two PSD matrices (spectral theorem). A solver's `y` makes `Z`
slightly indefinite; the `λ` term pays for that rigorously. Lower bounds use `−C`;
infeasibility uses `C = 0` and a negative bound (a Farkas certificate).

Contents: [Usage](#usage) · [Data format](#data-format) · [Certificates](#certificates) ·
[Theorems](#theorems) · [The tool](#the-tool) · [Polynomial bounds (SOS)](#polynomial-and-quadratic-form-bounds) ·
[Examples and timings](#examples-and-timings) · [Trust](#trust) · [Limitations](#limitations)

## Usage

```lean
import RealFPMathlib.SDP.Tactic
open RealFP.SDP

def c5cut : RatSDP := maxcut 5 (cycle 5)       -- Goemans–Williamson relaxation of C₅

theorem c5cut_le : ∀ X : c5cut.Mat, X.PosSemidef → c5cut.feasible X →
    c5cut.objVal X ≤ 4.5226 := by
  realfp_sdp (cert := "sdpdata/c5cut.cert")    -- file written by the tool when missing

def p3 : RatSDP := parse "realfp-sdp-data 1
size 3
obj 0:1:1 1:2:1
row eq 1 0:0:1 1:1:1 2:2:1
"
theorem p3_ge : ∀ X : p3.Mat, X.PosSemidef → p3.feasible X → -1.4143 ≤ p3.objVal X := by
  realfp_sdp (cert := "realfp-sdpf-cert 1
lambda be52ca42a06fe8f8
y 3ff6a09e65988239
mu 1")
```

Goal shapes (`D` a closed `RatSDP` term; `v` a rational numeral or `((q : ℚ) : ℝ)`):

* `∀ X : D.Mat, X.PosSemidef → D.feasible X → D.objVal X ≤ v` (also `<`, `≥`, `>`)
* `¬ ∃ X : D.Mat, X.PosSemidef ∧ D.feasible X`

`D.Mat` is `Matrix (Fin D.n) (Fin D.n) ℝ`. `D.objVal X = ⟨C, X⟩` and `D.feasible X` read the
entries directly (`RealFPMathlib/SDP/Basic.lean`), so the statement is about the real matrix.

Options (as `realfp_lp`): `(cert := "file")` — a path relative to the current file, read if it
exists, else the tool runs and writes it; `(cert := "…")` inline certificate text;
no `cert` — run the tool each time; `(float := true | false)` — force the float or exact
checker (default: exact for `n ≤ 6`, float above; an existing certificate's header decides);
`(timing := true)`, `(quiet := true)`.

## Data format

`RatSDP` (`RealFPSDPFloat.lean`, Mathlib-free): `n`, `obj : List (ℕ × ℕ × ℚ)`, `rows`,
`rhs`, `isEq`. An entry `(p, q, v)` means `M p q = M q p = v` (repeated entries add up). Text
(`RatSDP.parse`, `include_str`-friendly; `toText` writes it):

    realfp-sdp-data 1
    size 3
    obj 0:0:1 0:2:-1 1:1:2       # C
    row le 2 0:0:1 1:1:1 2:2:1   # tr X ≤ 2
    row ge 1/2 2:2:1             # X₂₂ ≥ 1/2   (stored negated as a ≤ row)
    row eq 0 0:1:1               # X₀₁ + X₁₀ = 0

Generators: `maxcut n edges` (`max ¼⟨L, X⟩`, `Xᵢᵢ = 1`; `L` the Laplacian), `theta n edges`
(Lovász `ϑ`: `max ⟨J, X⟩`, `tr X = 1`, `Xₐᵦ = 0` on edges), `cycle n`, `randomGraph n pct seed`.

## Certificates

Float (`realfp-sdpf-cert 1`), binary64 as 16 hex digits:

    realfp-sdpf-cert 1
    sense le
    bound 4.522542536            # informational
    lambda be459732ba921a97      # λ
    y 3fecf1bbcdc49162 …         # one per row
    mu 1 1 1 1 1                 # rationals, only needed when λ < 0

Exact (`realfp-sdp-cert 1`): the same lines with rationals (`lambda -1/99463742`,
`y 588608/650749 …`). The `sense`/`bound` lines are ignored by Lean.

## Theorems

`RealFPMathlib/SDP/Basic.lean`, namespace `RealFP.SDP` (all standard axioms only):

| float checker (`native_decide`) | exact checker (`decide +kernel`) | statement |
|---|---|---|
| `le_of_checkF` | `le_of_checkQ` | `D.objVal X ≤ v` |
| `lt_of_checkFLt` | `lt_of_checkQLt` | `D.objVal X < v` |
| `ge_of_checkFGe` | `ge_of_checkQGe` | `v ≤ D.objVal X` |
| `false_of_checkFInf`, `not_exists_of_checkFInf` | `false_of_checkQInf`, `not_exists_of_checkQInf` | infeasible |

each from `check… = true`, `X.PosSemidef` and `D.feasible X`. The core lemmas:
`objVal_le_core` (weak duality with a PSD slack), `frob_nonneg` (`⟨A, B⟩ ≥ 0` for PSD `A`, `B`),
`trace_le_of_muOk` (trace bound), `bound_step` (the Jansson step).

* **Float** (`checkF`, `RealFPSDPFloat.lean`, precompiled): `Z` is enclosed entrywise by
  outward-rounded `Interval64` arithmetic from the binary64 `y` (the LP machinery:
  `resid`, `sumYB`), `Z − λI ≻ 0` by the existing interval check `Interval64.Mat.lamMinGt`
  (`RealFP.Mat.posDef_sub_of_lamMinGt`), `μ` is checked exactly over `ℚ`, and the bound
  `Σ yᵢ bᵢ + max(0, −λ)T` is evaluated with outward rounding.
* **Exact** (`checkQ`): rational `y`, `λ`; the tactic computes `Z` exactly and an `LDLᵀ`
  congruence `X` of `Z − λI` (`RealFP.PDQ.ldlInv`, untrusted), and the kernel checks `Z`,
  `X (Z − λI) Xᵀ` diagonal positive (`RealFP.PDQ.congrCheckQ`, the `pos_def` check), the signs,
  `μ` and the bound. When the kernel cannot unfold the data (`parse` of a string), the tactic
  checks the same `checkQ` by `native_decide` and says so.

## The tool

`sdp/realfp_sdp.py` (untrusted; numpy + cvxpy with Clarabel, SCS fallback — the SOS
environment, `pip install -r sos/requirements.txt`):

    python sdp/realfp_sdp.py problem.sdp [--sense le|ge|inf] [--exact] [-o cert]

It solves the dual `min bᵀy` s.t. `Σ yᵢAᵢ − C ⪰ 0`, sets `λ = λ_min(Z) − 10⁻⁸·max|Z|`, finds
`μ` by least squares + rationalization (verified exactly), and if no `μ` exists re-solves with
`Z ⪰ δI` so that `λ > 0`. `--exact` rounds `y` to rationals and checks `Z − λI ≻ 0` by exact
`LDLᵀ`. The tactic finds it via `$REALFP_SDP` (a path), `realfp-sdp` on `PATH`, or
`sdp/realfp_sdp.py` next to the package; the Python is `$REALFP_SDP_PYTHON`, else
`$REALFP_SOS_PYTHON`, else `python3`. Tests: `sdp/test_tool.sh`.

## Polynomial and quadratic-form bounds

Polynomial lower bounds `p ≥ γ` are Gram-matrix SDPs (`p − γ = mᵀQm`, `Q ⪰ 0`); realfp
already checks those certificates exactly with `realfp_sos` ([SOS.md](SOS.md): Clarabel search,
exact `LDLᵀ`, the `q · p = eps + Σ g σ` identity). Use it directly:

```lean
theorem quartic_lb (x : ℝ) : -3 ≤ x ^ 4 - 4 * x := by realfp_sos
```

(`Examples/SDP.lean` carries the inline certificate `(x² − 1)² + 2(x − 1)²`.) A quadratic form
`xᵀAx ≥ c‖x‖²` is the matrix statement `A − cI ⪰ 0`: use `pos_def` / `lamMinGt`
([LINALG.md](LINALG.md)). `realfp_sdp` adds the general SDP dual bound, which SOS does not cover
(max-cut, Lovász theta, matrix constraints).

## Examples and timings

`RealFPMathlib/Examples/SDP.lean` (certificates in `Examples/sdpdata/`), tests
`RealFPMathlib/Tests/SDPTest.lean` (inline certificates: every goal shape, both checkers, mixed
rows, infeasibility, rejected certificates, parsers). Timings on the build box (check only;
"data" is evaluating the `RatSDP` term and the bound in the elaborator):

| example | n | rows | bound | checker | check | tool |
|---|---|---|---|---|---|---|
| `c5cut` max-cut `C₅` | 5 | 5 | ≤ 4.5226 (opt. 4.52254) | exact / float | 0.67 s / 4 ms | 0.5 s |
| `c5theta` `ϑ(C₅)` | 5 | 6 | ≤ 2.23607 (= √5) | exact | 0.63 s | 0.5 s |
| `cut60` max-cut, random | 60 | 60 | ≤ 258.7124 | float | 0.28 s (data 1.4 s) | 2.8 s |
| `cut100` max-cut, random | 100 | 100 | ≤ 358.8512 | float | 0.93 s (data 1.7 s) | 16 s |
| `th40` `ϑ`, random | 40 | 235 | ≤ 10.262 | float | 0.12 s (data 2.7 s) | 0.9 s |

The whole file elaborates in about 10 s. The tool time is cvxpy + Clarabel (dense `n × n` PSD
variable); the check is dominated by the interval Cholesky (`O(n³)`).

## Trust

The exact checker is kernel-checked (standard axioms). The float checker needs `native_decide`
(compiler + the interval C kernels behind `Interval64`), like the float LP check; the
soundness theorems themselves use standard axioms only. The tool is never trusted.
See [SOUNDNESS.md](SOUNDNESS.md).

## Limitations

* Real symmetric `X` only (no complex Hermitian, no multiple blocks — encode blocks as one
  block-diagonal `X` with zero rows for the off-diagonal entries, or as larger `n`).
* `λ < 0` needs an exact `Σ μᵢAᵢ = I` (trace-bounded feasible sets). Otherwise the tool
  re-solves with a strictly feasible dual (`λ > 0`), which fails when the dual has no interior.
* Bounds, not optimality: no primal certificate (the primal `X` is not checked).
* The float `λ_min` check is a Cholesky/Gershgorin test: `λ` must be below `λ_min(Z)` by a
  margin of order `n · 2⁻⁵² · ‖Z‖`; the tool's `10⁻⁸·max|Z|` suffices for well-scaled data.
* Exact certificates suit `n ≲ 10` (rational `LDLᵀ` growth); use the float checker beyond.
* The checks are dense in `n` (`n² ×` the nonzeros for `μ`); `n` in the low hundreds is fine.
* Data as a `parse` of a string is opaque to the kernel: the exact path then uses
  `native_decide`.
