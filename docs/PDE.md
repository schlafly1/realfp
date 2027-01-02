# Verified PDE time-evolution enclosures

Rigorous finite-time enclosures for dissipative periodic PDEs via Fourier–Galerkin truncation,
a verified 2nd-order Duhamel ODE integrator on the low modes, and a self-consistent Zgliczyński-style
tail-isolation bound on the infinitely many discarded high modes.

## Architecture

| Module | Contents |
|---|---|
| `RealFPMathlib/PDE/Basic.lean` | `MemK`, Duhamel order-1 and order-2 enclosure inequalities (`duhamel_tube_mem`, `duhamel_order2_mem`), `TailRegular`, and the infinite-dimensional first-exit theorem `first_exit_infinite`. |
| `RealFPMathlib/PDE/IntInterval.lean` | Scaled-integer interval arithmetic `II` (`⟨lo, hi⟩` at scale `S`, e.g. `10¹²`), certified `KI → II` embedding (`kiSubsetII_sound`), Duhamel lemmas over `II`, and `first_exit_infinite_II`. Uses GMP integer arithmetic inside `decide +kernel` (~500× faster than bit-level `KI`), calling `KI.exp` only once at startup to certify the Duhamel factors `E_k, P1_k, P2_k`. |
| `RealFPMathlib/PDE/Burgers.lean` | Full infinite Fourier-sine Burgers ODE system `IsBurgersSol`, sharp Zgliczyński tail-isolation check `burgersTailIsoCheck`, and `KI`-based soundness theorems `RealFP.burgers_sound` and `RealFP.burgersC_sound`. |
| `RealFPMathlib/PDE/BurgersInt.lean` | Fast scaled-integer checkers `burgersIntCheck` and certificate-driven `burgersCertCheck`, with soundness theorems `RealFP.burgersInt_sound` and `RealFP.burgersCert_sound` for the full infinite Fourier system. |
| `RealFPMathlib/PDE/BurgersCert.lean` | Untrusted elaboration-time certificate generator `burgers_cert%` for `burgersCertCheck` under `decide +kernel` (zero native hooks). |
| `RealFPMathlib/Examples/PDEBurgers.lean` | Worked examples for `u_0(x) = sin x` at `T = 1`: `burgers_nu02_T1` (`ν = 0.2`, `decide +kernel`) and `burgers_nu01_T1` (`ν = 0.1`, `native_decide`). |
| `RealFPMathlib/Tests/PDETest.lean` | Fast kernel-checked (`decide +kernel`) unit tests covering accepted trajectories and rejected tight/invalid/tampered inputs. |

## 1D viscous Burgers' equation (Phase 1)

On the circle `[0, 2π]` in the odd (Fourier-sine) invariant subspace,
$$u_t + u u_x = \nu u_{xx}, \qquad u(x, t) = \sum_{k=1}^{\infty} a_k(t) \sin(k x),$$
the Fourier coefficients satisfy the infinite coupled ODE system (`IsBurgersSol ν a t0 t1`):
$$a_k'(t) = -\nu k^2 a_k(t) + \frac{k}{2} \sum_{j=1}^{\infty} a_j(t) a_{j+k}(t) - \frac{k}{4} \sum_{j=1}^{k-1} a_j(t) a_{k-j}(t) \qquad (k \ge 1).$$

### What the soundness theorems state

`RealFP.burgers_sound`, `RealFP.burgersC_sound`, `RealFP.burgersInt_sound`, and
`RealFP.burgersCert_sound` all prove the same **full infinite-dimensional** statement:

> Suppose `a : ℝ → ℕ → ℝ` satisfies `IsBurgersSol ν a 0 T` on `[0, T]` (every mode `k ≥ 1`
> is differentiable with the exact infinite-sum Burgers derivative, and the tail series
> `∑' j, a t j * a t (j + k)` is summable), together with `TailRegular (fun k => (max k 1)^s) a 0 T`
> (weighted uniform continuity and `k^s |a t k| → 0` as `k → ∞`). If at `t = 0` the low modes
> `1 ≤ k ≤ N` lie in `X0` and the high modes satisfy `k^s |a 0 k| < C` for all `k > N`, and
> the checker returns `true`, then at `t = T`:
> - every low mode `1 ≤ k ≤ N` lies in the target enclosure `Y`, and
> - every high mode `k > N` still satisfies `k^s |a T k| < C`.

All four soundness theorems are proved using only the three standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

### Examples, timings, and Cole–Hopf cross-check

For `u(x, 0) = sin x` (`a_1(0) = 1`, `a_k(0) = 0` for `k ≥ 2`) at `T = 1`, every verified
interval was cross-checked against 40-digit exact Cole–Hopf Fourier coefficients (via `mpmath`
modified Bessel series):

| Example | Parameters | Checker / Axioms | Build time | Mode | Verified enclosure | Width | Cole–Hopf (12 digits) |
|---|---|---|---|---|---|---|---|
| `burgers_nu02_T1` | `ν = 0.2`, `N = 16`, `s = 3`, `C = 2`, 40 steps | `decide +kernel` (standard 3 axioms only) | 77 s | `a_1(1)` | `[0.7531, 0.7541]` | `1.00e-3` | `0.753600053626` |
| | | | | `a_2(1)` | `[-0.2264, -0.2243]` | `2.10e-3` | `-0.225356893448` |
| | | | | `a_3(1)` | `[0.0884, 0.0914]` | `3.00e-3` | `0.089920663175` |
| | | | | `a_4(1)` | `[-0.0410, -0.0375]` | `3.50e-3` | `-0.039255130855` |
| `burgers_nu01_T1` | `ν = 0.1`, `N = 24`, `s = 3`, `C = 6`, 100 steps | `native_decide` (+`Lean.ofReduceBool`; `burgersInt_sound` is standard 3 axioms) | ~0.9 s | `a_1(1)` | `[0.81745, 0.81771]` | `2.60e-4` | `0.817578054755` |
| | | | | `a_2(1)` | `[-0.28632, -0.28568]` | `6.40e-4` | `-0.285996679565` |
| | | | | `a_3(1)` | `[0.13930, 0.14045]` | `1.15e-3` | `0.139877581099` |
| | | | | `a_4(1)` | `[-0.07817, -0.07649]` | `1.68e-3` | `-0.077338820101` |

For both examples, all modes `k > N` are simultaneously proved to satisfy `k³ |a_k(1)| < C`
(`C = 2` for `ν = 0.2`, `C = 6` for `ν = 0.1`).

## Limits and Phase 2 roadmap (2D Navier–Stokes)

### Current limits
- **Fourier-mode formulation:** theorems are stated for solutions `a : ℝ → ℕ → ℝ` of the
  infinite Fourier ODE system (`IsBurgersSol`) with `TailRegular` regularity, not tied to a
  Mathlib weak/strong PDE solution definition.
- **Existence is not proved:** as in `docs/ODE.md`, the theorems enclose *every* solution
  satisfying the hypotheses on `[0, T]` without constructing existence.
- **Odd (sine-only) subspace:** `Burgers.lean` / `BurgersInt.lean` handle odd periodic data
  `u(x, t) = ∑_{k ≥ 1} a_k(t) sin(kx)`. General periodic data (sine + cosine) requires complex
  or paired real modes.
- **Fixed uniform step size `h` and constant tail `C / k^s`:** no adaptive step size or
  exponential/time-varying tail yet; smaller `ν` requires larger `N` and more steps (making
  pure `decide +kernel` slow at `N ≥ 24, nSteps ≥ 100` without an `Array`-based kernel checker).

### Phase 2: 2D Navier–Stokes in vorticity form on `T²`
The foundational infrastructure (`PDE/Basic.lean` and `PDE/IntInterval.lean`, including
`duhamel_tube_memI`, `duhamel_order2_memI`, and `first_exit_infinite_II` over an arbitrary
countable index type `ι`) is already generic and ready for 2D Navier–Stokes vorticity
`ω_t + (u · ∇)ω = ν Δω` on `T² = [0, 2π]²`. What remains for Phase 2:
1. Define `IsNS2DVortSol` in the odd-odd sine invariant subspace
   `ω(x, y, t) = ∑_{m,n ≥ 1} w_{m,n}(t) sin(mx) sin(ny)` with dissipation `λ_{m,n} = ν(m² + n²)`
   and Biot–Savart streamfunction `ψ_{m,n} = w_{m,n} / (m² + n²)`.
2. Prove the 2D lattice convolution split (finite block `1 ≤ m, n ≤ M` plus tail) and an
   explicit 2D tail-sum bound under the algebraic weight `(m² + n²)^{s/2}` (convergent for
   `s > 2`, e.g. `s = 4`).
3. Implement the scaled-integer 2D Duhamel + tail-isolation checker and soundness theorem
   (reusing `first_exit_infinite_II` with `ι = ℕ × ℕ`), plus a short-time moderate-`ν`
   example cross-checked against a spectral Python solver.
