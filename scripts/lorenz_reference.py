# High-precision Lorenz reference (sigma=10, rho=28, beta=8/3, x(0)=(15,15,36)) by a Taylor series
# integrator in mpmath (order 40, step 1/200, 80 digits). Used for docs/ODE.md; check against
# ode_reference.py (mpmath odefun) at T = 1, 2, 3, 5. DIGITS=45 prints 45 digits (default 20).
import mpmath as mp, os, sys
mp.mp.dps = 80
s, r, b = mp.mpf(10), mp.mpf(28), mp.mpf(8) / 3
def step(x, y, z, h, N=40):
    X, Y, Z = [x], [y], [z]
    for k in range(N):
        xy = mp.fsum(X[i] * Y[k - i] for i in range(k + 1))
        xz = mp.fsum(X[i] * Z[k - i] for i in range(k + 1))
        X.append(s * (Y[k] - X[k]) / (k + 1))
        Y.append((r * X[k] - xz - Y[k]) / (k + 1))
        Z.append((xy - b * Z[k]) / (k + 1))
    ev = lambda C: mp.fsum(C[k] * h**k for k in range(len(C)))
    return ev(X), ev(Y), ev(Z)
Ts = [int(a) for a in sys.argv[1:]] or [1, 2, 3, 5, 10, 15, 20]
M = 200
st, t = (mp.mpf(15), mp.mpf(15), mp.mpf(36)), 0
for k in range(1, max(Ts) * M + 1):
    st = step(*st, mp.mpf(1) / M)
    if k % M == 0 and k // M in Ts:
        print(f"lorenz T={k // M}", [mp.nstr(c, int(os.environ.get("DIGITS", "20"))) for c in st], flush=True)
