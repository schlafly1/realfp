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
| `RealFPMathlib/PDE/NavierStokes2D.lean` | Full infinite 2D Navier–Stokes vorticity Fourier sine-sine ODE system `IsNS2DVortSol` with Biot–Savart, 2D shell counting (`card_nsShell_le`), 2D tail `ℓ¹` bound (`summable_abs_oddExt_and_tail_le`), low-mode convolution split (`nsNonlin_tail_bound`), and sharp 3-part Zgliczyński high-mode tail-isolation bound (`nsNonlin_high_mode_bound`). |
| `RealFPMathlib/PDE/NavierStokes2DInt.lean` | Scaled-integer 2D Duhamel + tail checkers `ns2dIntCheck` and certificate-driven `ns2dCertCheck`, with full infinite-dimensional soundness theorems `RealFP.ns2dInt_sound` and `RealFP.ns2dCert_sound`. |
| `RealFPMathlib/PDE/NavierStokes2DCert.lean` | Untrusted elaboration-time certificate generator `ns2d_cert%` for `ns2dCertCheck` under `decide +kernel` (zero native hooks). |
| `RealFPMathlib/Examples/PDENavierStokes2D.lean` | Kernel-checked (`decide +kernel`) 2D Navier–Stokes vorticity example `ns2d_nu025_T05` (`ν = 1/4`, `T = 1/2`, `M = 5`, 25 modes, 10 steps). |
| `RealFPMathlib/Tests/PDETest.lean` | Fast kernel-checked (`decide +kernel`) unit tests for both 1D Burgers and 2D Navier–Stokes covering accepted trajectories and rejected tight/invalid/tampered inputs. |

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

## 2D incompressible Navier–Stokes vorticity on `T²` (Phase 2)

On `T² = [0, 2π]²` in the odd-odd sine-sine invariant subspace,
$\partial_t \omega + (u \cdot \nabla) \omega = \nu \Delta \omega, \qquad
  \omega(x, y, t) = \sum_{m, n \ge 1} w_{m, n}(t) \sin(m x) \sin(n y),$
with velocity `u = (-\partial_y \psi, \partial_x \psi)` recovered via Biot–Savart
`-\Delta \psi = \omega` (`\psi_{m,n} = w_{m,n} / (m^2 + n^2)`), the Fourier coefficients
satisfy the infinite coupled ODE system (`IsNS2DVortSol ν w t0 t1`):
$\frac{d}{dt} w_{m, n}(t) = -\nu (m^2 + n^2) w_{m, n}(t) +
  \frac{1}{4} \sum_{p \in \mathbb{Z}^2 \setminus \{0\}}
  \frac{p_1 n - p_2 m}{p_1^2 + p_2^2} \tilde{w}(p_1, p_2) \tilde{w}(m - p_1, n - p_2),$
where `\tilde{w}(p_1, p_2) = \operatorname{sgn}(p_1)\operatorname{sgn}(p_2) w(|p_1|, |p_2|)`
is the odd-odd extension `oddExt w`.

### Tail bounds and soundness

Using the `ℓ^∞` lattice weight `|k|_∞^s = (max(m, n))^s` with `s ≥ 3`:
- **2D shell counting & tail `ℓ¹` bound** (`card_nsShell_le`, `summable_abs_oddExt_and_tail_le`):
  each `ℓ^∞` shell of radius `r ≥ 1` has at most `8 r` integer points, giving
  `∑_{|p|_∞ > M} |oddExt w p| ≤ 8 C / ((s - 2) M^{s - 2})`.
- **Low-mode convolution split** (`nsNonlin_tail_bound`): splits `nsNonlin w k` into the
  finite-block sum `nsFinNonlin M w k` over `[-M, M]²` plus an explicit remainder bound.
- **High-mode sharp 3-part Zgliczyński tail isolation** (`nsNonlin_high_mode_bound`):
  splits `p` into `|p|_∞ < Mhalf`, `Mhalf ≤ |p|_∞ ≤ r/2`, and `r/2 < |p|_∞` to bound
  `r^{s - 2} |nsNonlin w k|` uniformly for all `r = |k|_∞ > M`, which gives strict inward
  pointing `|nsNonlin w k| < ν(m² + n²) C / r^s` whenever `lhs < ν C`.
- **Full infinite-dimensional soundness** (`RealFP.ns2dInt_sound`, `RealFP.ns2dCert_sound`):
  reuses `first_exit_infinite_II` (with `ι = ℕ × ℕ`, `S_fin = nsFinModes M`),
  `duhamel_tube_memI`, and `duhamel_order2_memI`, proved using only the three standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

### Example, timing, and spectral RK4 cross-check

For `ω_0(x, y) = 0.1 sin(x) sin(y) + 0.1 sin(2x) sin(y)` at `T = 0.5`, cross-checked against
a 2D spectral RK4 reference solver (`M_ref = 16`, `dt = 2 × 10⁻⁴`; direct grid formula
verified to `5.6 × 10⁻¹⁸`):

| Example | Parameters | Checker / Axioms | Build time | Mode | Verified enclosure | Width | RK4 ref (8 digits) |
|---|---|---|---|---|---|---|---|
| `ns2d_nu025_T05` | `ν = 0.25`, `M = 5` (25 modes), `s = 3`, `C = 0.01`, 10 steps | `decide +kernel` (standard 3 axioms only) | 103 s | `w(1, 1)(0.5)` | `[0.077872, 0.077888]` | `1.60e-5` | `0.07788016` |
| | | | | `w(2, 1)(0.5)` | `[0.053513, 0.053533]` | `2.00e-5` | `0.05352319` |
| | | | | `w(1, 2)(0.5)` | `[0.000519, 0.000547]` | `2.80e-5` | `0.00053279` |
| | | | | `w(3, 2)(0.5)` | `[-0.000122, -0.000098]` | `2.40e-5` | `-0.00010996` |

Modes `(1, 2)` and `(3, 2)` start at `0` and are rigorously proved strictly positive and
strictly negative respectively (genuine nonlinear vorticity cascade), while all high modes
`|k|_∞ > 5` are simultaneously proved to satisfy `|k|_∞³ |w(0.5, k)| < 0.01`.

## Limits

- **Fourier-mode formulation:** theorems are stated for solutions of the infinite Fourier ODE
  systems (`IsBurgersSol`, `IsNS2DVortSol`) with `TailRegular` regularity, not tied to a
  Mathlib weak/strong PDE solution definition.
- **Existence is not proved:** as in `docs/ODE.md`, the theorems enclose *every* solution
  satisfying the hypotheses on `[0, T]` without constructing existence.
- **Symmetric invariant subspaces:** 1D Burgers uses the odd sine subspace; 2D Navier–Stokes
  uses the odd-odd sine-sine subspace. General periodic data requires full complex/paired
  sine+cosine modes.
- **Fixed uniform step size `h` and constant algebraic tail `C / |k|_∞^s`:** no adaptive
  step size or time-varying/exponential tail yet; smaller `ν` or larger `M` increases the
  `O(M⁴)` per-step 2D convolution cost under `decide +kernel` (`M = 5, 10 steps` takes
  ~103 s in the kernel; larger `M` would benefit from an `Array`-based or FFT/Karatsuba
  checker or `native_decide` in examples).
