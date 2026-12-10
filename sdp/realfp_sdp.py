#!/usr/bin/env python3
"""realfp-sdp: untrusted search for SDP weak-duality certificates (docs/SDP.md).

Reads `realfp-sdp-data 1` (written by `realfp_sdp (problem := "file")`, by
`RealFP.SDP.RatSDP.toText`, or by hand):

    realfp-sdp-data 1
    size 3
    obj 0:1:1 1:2:1          # C: entries p:q:v meaning C[p,q] = C[q,p] = v
    row eq 1 0:0:1           # <A, X> = 1
    row le 2 0:1:1/2 2:2:1   # <A, X> <= 2

and writes a dual certificate for  max <C, X>  s.t. the rows, X PSD (`--sense le`), the minimum
(`--sense ge`), or infeasibility (`--sense inf`):

    realfp-sdpf-cert 1       # float (default): binary64 as 16 hex digits
    sense le
    bound 2.2360680
    lambda 3e112e0be826d695  # s with Z - s I > 0, Z = sum y_i A_i - C
    y 3fe0000000000000 ...
    mu 1 0 0                 # only if s < 0: sum mu_i A_i = I exactly, so tr X <= sum mu_i b_i

`--exact` writes `realfp-sdp-cert 1` with rationals instead (for the exact `decide +kernel`
path; small problems). The bound is sum y_i b_i + max(0, -s) * sum mu_i b_i. Lean re-checks
everything (`RealFP.SDP.checkF` / `checkQ`); nothing here is trusted.

Needs numpy and cvxpy with Clarabel (SCS fallback): `pip install -r sos/requirements.txt`.
"""
import argparse, math, struct, sys
from fractions import Fraction as F

import numpy as np


def log(*a):
    print(*a, file=sys.stderr, flush=True)


def parse_rat(s):
    if "/" in s:
        a, b = s.split("/")
        return F(int(a), int(b))
    return F(s)


def parse(txt):
    n, obj, rows, hdr = None, [], [], False
    for raw in txt.splitlines():
        w = raw.split("#")[0].split()
        if not w:
            continue
        if w == ["realfp-sdp-data", "1"]:
            hdr = True
        elif w[0] == "size":
            n = int(w[1])
        elif w[0] == "obj":
            obj += [ent(e) for e in w[1:]]
        elif w[0] == "row":
            kind, b, es = w[1], parse_rat(w[2]), [ent(e) for e in w[3:]]
            if kind == "ge":
                rows.append(("le", -b, [(p, q, -v) for p, q, v in es]))
            else:
                rows.append((kind, b, es))
        else:
            raise SystemExit(f"realfp-sdp: unknown line: {raw}")
    if not hdr or n is None:
        raise SystemExit("realfp-sdp: missing header or size")
    return n, obj, rows


def ent(s):
    p, q, v = s.split(":")
    return int(p), int(q), parse_rat(v)


def dense(n, es, dtype=float):
    M = np.zeros((n, n), dtype=object if dtype is F else float)
    if dtype is F:
        M[:, :] = F(0)
    for p, q, v in es:
        M[p, q] += v if dtype is F else float(v)
        if p != q:
            M[q, p] += v if dtype is F else float(v)
    return M


def hexf(x):
    return struct.pack(">d", float(x)).hex()


def solve_dual(n, Cs, rows, inf, shift=0.0):
    """min b.y s.t. sum y_i A_i - Cs >= shift I, y >= 0 on le rows."""
    import cvxpy as cp
    m = len(rows)
    y = cp.Variable(m)
    As = [dense(n, es) for _, _, es in rows]
    b = np.array([float(bb) for _, bb, _ in rows])
    Z = sum(y[i] * As[i] for i in range(m)) - Cs - shift * np.eye(n)
    S = cp.Variable((n, n), PSD=True)
    cons = [S == Z]
    le = [i for i, r in enumerate(rows) if r[0] == "le"]
    if le:
        cons.append(y[le] >= 0)
    if inf:
        cons.append(b @ y >= -1)
    prob = cp.Problem(cp.Minimize(b @ y), cons)
    for solver in ("CLARABEL", "SCS"):
        try:
            kw = {} if solver == "CLARABEL" else {"eps": 1e-10, "max_iters": 200000}
            prob.solve(solver=solver, **kw)
            if y.value is not None and prob.status in ("optimal", "optimal_inaccurate"):
                break
        except Exception as e:  # pragma: no cover
            log(f"realfp-sdp: {solver} failed: {e}")
    if y.value is None:
        raise SystemExit(f"realfp-sdp: no dual solution ({prob.status})")
    yv = np.array(y.value, dtype=float)
    for i in le:
        yv[i] = max(yv[i], 0.0)
    return yv, As, b


def find_mu(n, rows):
    """Exact rational mu with sum mu_i A_i = I (mu >= 0 on le rows), or None."""
    m = len(rows)
    idx = [(p, q) for p in range(n) for q in range(p, n)]
    pos = {k: t for t, k in enumerate(idx)}
    M = np.zeros((len(idx), m))
    for i, (_, _, es) in enumerate(rows):
        for p, q, v in es:
            a, c = min(p, q), max(p, q)
            M[pos[(a, c)], i] += float(v)
    rhs = np.array([1.0 if p == q else 0.0 for p, q in idx])
    sol, *_ = np.linalg.lstsq(M, rhs, rcond=None)
    for den in (1, 10**3, 10**6):
        mu = [F(float(x)).limit_denominator(den) for x in sol]
        if any(mu[i] < 0 for i, r in enumerate(rows) if r[0] == "le"):
            continue
        acc = {}
        for i, (_, _, es) in enumerate(rows):
            if mu[i] == 0:
                continue
            for p, q, v in es:
                k = (min(p, q), max(p, q))
                acc[k] = acc.get(k, F(0)) + mu[i] * v
        if all(acc.get(k, F(0)) == (1 if k[0] == k[1] else 0) for k in idx):
            return mu
    return None


def ldl_pd(Z):
    """Exact test: is the rational symmetric matrix Z positive definite (LDL^T pivots > 0)?"""
    n = len(Z)
    A = [list(r) for r in Z]
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            if f:
                for j in range(k, n):
                    A[i][j] -= f * A[k][j]
    return True


def dec_up(x, digits=10):
    """A short decimal >= x."""
    if x == 0:
        return F(0)
    e = digits - 1 - int(math.floor(math.log10(abs(float(x)))))
    s = F(10) ** e if e >= 0 else F(1, 10 ** (-e))
    return F(math.ceil(x * s)) / s


def fmt(q):
    """`a/b`, or a decimal when the denominator is 2^i 5^j."""
    d, k = q.denominator, 0
    for f in (2, 5):
        while d % f == 0:
            d //= f
    if q.denominator == 1 or d != 1:
        return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"
    while (q * 10**k).denominator != 1:
        k += 1
    a = abs((q * 10**k).numerator)
    st = str(a).rjust(k + 1, "0")
    return f"{'-' if q < 0 else ''}{st[:-k]}.{st[-k:]}"


def certificate(txt, sense="le", exact=False):
    n, obj, rows = parse(txt)
    inf = sense == "inf"
    sign = -1 if sense == "ge" else 1
    Cq = [] if inf else [(p, q, sign * v) for p, q, v in obj]
    Cs = dense(n, Cq)
    mu = find_mu(n, rows)
    for shift in (0.0, 1e-6, 1e-4):
        y, As, b = solve_dual(n, Cs, rows, inf, shift * max(1.0, np.abs(Cs).max()))
        Z = sum(y[i] * As[i] for i in range(len(rows))) - Cs
        scale = max(1.0, np.abs(Z).max())
        lam = float(np.linalg.eigvalsh(Z).min())
        s = lam - 1e-8 * scale
        if s >= 0 or mu is not None:
            break
        log(f"realfp-sdp: lambda_min {lam:.3g} < 0 and no exact mu with sum mu_i A_i = I; shifting")
    else:
        raise SystemExit("realfp-sdp: no certificate (slack not PSD and no trace bound)")
    T = sum((mu[i] * bb for i, (_, bb, _) in enumerate(rows)), F(0)) if (s < 0 and mu) else F(0)
    if not exact:
        sq = F(s)
        bound = sum(F(float(y[i])) * bb for i, (_, bb, _) in enumerate(rows)) + max(F(0), -sq) * T
        if inf and not bound < 0:
            raise SystemExit(f"realfp-sdp: Farkas bound {float(bound):.3g} is not negative")
        bv = dec_up(bound) * (-1 if sense == "ge" else 1) if not inf else F(0)
        out = [f"realfp-sdpf-cert 1", f"sense {sense}", f"bound {fmt(bv)}", f"lambda {hexf(s)}",
               "y " + " ".join(hexf(v) for v in y)]
        if s < 0:
            out.append("mu " + " ".join(fmt(v) for v in mu))
        return "\n".join(out) + "\n", bv
    # exact rationals
    yq = [F(float(v)).limit_denominator(10**6) for v in y]
    for i, r in enumerate(rows):
        if r[0] == "le" and yq[i] < 0:
            yq[i] = F(0)
    Zq = dense(n, [], F)
    for i, (_, _, es) in enumerate(rows):
        for p, q, v in es:
            Zq[p, q] += yq[i] * v
            if p != q:
                Zq[q, p] += yq[i] * v
    for p, q, v in Cq:
        Zq[p, q] -= v
        if p != q:
            Zq[q, p] -= v
    d = 1e-8 * scale
    for _ in range(8):
        sq = F(lam - d).limit_denominator(10**8)
        if sq < 0 and mu is None:
            sq = F(0)
        Zs = [[Zq[i, j] - (sq if i == j else 0) for j in range(n)] for i in range(n)]
        if ldl_pd(Zs):
            break
        d *= 10
    else:
        raise SystemExit("realfp-sdp: rounded slack is not positive definite")
    T = sum((mu[i] * bb for i, (_, bb, _) in enumerate(rows)), F(0)) if sq < 0 else F(0)
    bound = sum(yq[i] * bb for i, (_, bb, _) in enumerate(rows)) + max(F(0), -sq) * T
    if inf and not bound < 0:
        raise SystemExit(f"realfp-sdp: Farkas bound {float(bound):.3g} is not negative")
    bv = (-bound if sense == "ge" else bound) if not inf else F(0)
    out = ["realfp-sdp-cert 1", f"sense {sense}", f"bound {fmt(bv)}", f"lambda {fmt(sq)}",
           "y " + " ".join(fmt(v) for v in yq)]
    if sq < 0:
        out.append("mu " + " ".join(fmt(v) for v in mu))
    return "\n".join(out) + "\n", bv


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("problem", help="problem file ('-' for stdin)")
    ap.add_argument("-o", "--output", help="write the certificate here (default stdout)")
    ap.add_argument("--sense", choices=["le", "ge", "inf"], default="le")
    ap.add_argument("--exact", action="store_true", help="rational certificate (exact path)")
    a = ap.parse_args(argv)
    txt = sys.stdin.read() if a.problem == "-" else open(a.problem).read()
    out, bv = certificate(txt, a.sense, a.exact)
    rel = {"le": "<=", "ge": ">=", "inf": ""}[a.sense]
    log("realfp-sdp: infeasible" if a.sense == "inf" else f"realfp-sdp: objective {rel} {float(bv):.12g}")
    if a.output:
        open(a.output, "w").write(out)
    else:
        sys.stdout.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
