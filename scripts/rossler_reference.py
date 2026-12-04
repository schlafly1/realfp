# Rössler (a = b = 1/5, c = 57/10) from (1, 1, 1): Taylor series integrator in mpmath (order 40,
# step 1/100, 60 digits), for docs/ODE.md.
import mpmath as mp, sys
mp.mp.dps = 60
a, b, c = mp.mpf(1) / 5, mp.mpf(1) / 5, mp.mpf(57) / 10
def step(x, y, z, h, N=40):
    X, Y, Z = [x], [y], [z]
    for k in range(N):
        xz = mp.fsum(X[i] * Z[k - i] for i in range(k + 1))
        X.append((-Y[k] - Z[k]) / (k + 1))
        Y.append((X[k] + a * Y[k]) / (k + 1))
        Z.append(((b if k == 0 else 0) + xz - c * Z[k]) / (k + 1))
    return tuple(mp.fsum(C[k] * h**k for k in range(len(C))) for C in (X, Y, Z))
Ts = [int(t) for t in sys.argv[1:]] or [10, 20, 50]
M = 100
st = (mp.mpf(1), mp.mpf(1), mp.mpf(1))
for k in range(1, max(Ts) * M + 1):
    st = step(*st, mp.mpf(1) / M)
    if k % M == 0 and k // M in Ts:
        print(f"rossler T={k // M}", [mp.nstr(v, 20) for v in st], flush=True)
