# Reference values for docs/ODE.md (needs mpmath).
# High-precision reference values (mpmath odefun, 40 digits) for the ODE examples.
import mpmath as mp
mp.mp.dps = 40
def sol(F, x0, T):
    f = mp.odefun(lambda t, y: F(t, y), 0, x0)
    return f(T)
cases = {
 "exp T=1": (lambda t,y: [y[0]], [1], 1),
 "harmonic T=1": (lambda t,y: [y[1], -y[0]], [1,0], 1),
 "harmonic T=2pi": (lambda t,y: [y[1], -y[0]], [1,0], mp.mpf('6.283185307179586')),
 "pendulum T=1": (lambda t,y: [y[1], -mp.sin(y[0])], [1,0], 1),
 "pendulum T=3": (lambda t,y: [y[1], -mp.sin(y[0])], [1,0], 3),
 "pendulum T=10": (lambda t,y: [y[1], -mp.sin(y[0])], [1,0], 10),
 "vdp T=1": (lambda t,y: [y[1], (1-y[0]**2)*y[1]-y[0]], [2,0], 1),
 "vdp T=2": (lambda t,y: [y[1], (1-y[0]**2)*y[1]-y[0]], [2,0], 2),
 "vdp T=3": (lambda t,y: [y[1], (1-y[0]**2)*y[1]-y[0]], [2,0], 3),
 "vdp T=4": (lambda t,y: [y[1], (1-y[0]**2)*y[1]-y[0]], [2,0], 4),
 "vdp T=5": (lambda t,y: [y[1], (1-y[0]**2)*y[1]-y[0]], [2,0], 5),
 "vdp T=10": (lambda t,y: [y[1], (1-y[0]**2)*y[1]-y[0]], [2,0], 10),
 "vdp T=20": (lambda t,y: [y[1], (1-y[0]**2)*y[1]-y[0]], [2,0], 20),
 "lorenz T=2": (lambda t,y: [10*(y[1]-y[0]), y[0]*(28-y[2])-y[1], y[0]*y[1]-mp.mpf(8)/3*y[2]], [15,15,36], 2),
 "lorenz T=3": (lambda t,y: [10*(y[1]-y[0]), y[0]*(28-y[2])-y[1], y[0]*y[1]-mp.mpf(8)/3*y[2]], [15,15,36], 3),
 "lorenz T=5": (lambda t,y: [10*(y[1]-y[0]), y[0]*(28-y[2])-y[1], y[0]*y[1]-mp.mpf(8)/3*y[2]], [15,15,36], 5),
 "lorenz T=1": (lambda t,y: [10*(y[1]-y[0]), y[0]*(28-y[2])-y[1], y[0]*y[1]-mp.mpf(8)/3*y[2]],
                [15,15,36], 1),
}
import sys
if len(sys.argv) > 1:
    cases = {k: v for k, v in cases.items() if any(a in k for a in sys.argv[1:])}
# exact solutions of the harmonic oscillator x(0)=1, x'(0)=0: (cos T, -sin T)
for T in [20, 100]:
    print(f"harmonic T={T} (exact)", [mp.nstr(mp.cos(T), 20), mp.nstr(-mp.sin(T), 20)])
for k,(F,x0,T) in cases.items():
    v = sol(F, x0, T)
    print(k, [mp.nstr(c, 20) for c in v])
