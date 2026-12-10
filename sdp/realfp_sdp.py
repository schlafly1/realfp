#!/usr/bin/env python3
"""realfp-sdp: untrusted search for SDP weak-duality certificates (docs/SDP.md).

Reads `realfp-sdp-data 1` (written by `realfp_sdp (problem := "file")`, by
`RealFP.SDP.RatSDP.toText`, or by hand):

    realfp-sdp-data 1
    size 3
    obj 0:1:1 1:2:1          # C: entries p:q:v meaning C[p,q] = C[q,p] = v
    row eq 1 0:0:1           # <A, X> = 1
    row le 2 0:1:1/2 2:2:1   # <A, X> <= 2

Block-diagonal SDPs (several matrix variables X_0, ..., X_{B-1}, each PSD) use a `blocks`
line and entries k:p:q:v (block k); p:q:v means block 0:

    realfp-sdp-data 1
    blocks 3 2
    obj 0:0:1:1 1:0:0:2
    row eq 1 0:0:0:1 1:1:1:1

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

try:
    import numpy as np
except ImportError:  # pragma: no cover
    raise SystemExit("realfp-sdp: needs numpy and cvxpy with Clarabel (No module named 'numpy'): "
                     "pip install numpy cvxpy clarabel")


def log(*a):
    print(*a, file=sys.stderr, flush=True)


def parse_rat(s):
    if "/" in s:
        a, b = s.split("/")
        return F(int(a), int(b))
    return F(s)


def parse_blocks(txt):
    """(sizes, obj, rows) with entries (k, p, q, v); `ge` rows negated to `le`."""
    sizes, obj, rows, hdr = None, [], [], False
    for raw in txt.splitlines():
        w = raw.split("#")[0].split()
        if not w:
            continue
        if w == ["realfp-sdp-data", "1"]:
            hdr = True
        elif w[0] == "size":
            sizes = [int(w[1])]
        elif w[0] == "blocks":
            sizes = [int(t) for t in w[1:]]
        elif w[0] == "obj":
            obj += [bent(e) for e in w[1:]]
        elif w[0] == "row":
            kind, b, es = w[1], parse_rat(w[2]), [bent(e) for e in w[3:]]
            if kind == "ge":
                rows.append(("le", -b, [(k, p, q, -v) for k, p, q, v in es]))
            elif kind in ("eq", "le"):
                rows.append((kind, b, es))
            else:
                raise SystemExit(f"realfp-sdp: bad row kind: {kind}")
        else:
            raise SystemExit(f"realfp-sdp: unknown line: {raw}")
    if not hdr or sizes is None:
        raise SystemExit("realfp-sdp: missing header or size / blocks")
    for k, p, q, _ in obj + [e for _, _, es in rows for e in es]:
        if not (0 <= k < len(sizes) and 0 <= p < sizes[k] and 0 <= q < sizes[k]):
            raise SystemExit(f"realfp-sdp: entry {k}:{p}:{q} out of range (blocks {sizes})")
    return sizes, obj, rows


def parse(txt):
    """(n, obj, rows) with entries (p, q, v), for a single-block problem."""
    sizes, obj, rows = parse_blocks(txt)
    if len(sizes) != 1:
        raise SystemExit("realfp-sdp: a block SDP (use parse_blocks)")
    strip = lambda es: [(p, q, v) for _, p, q, v in es]
    return sizes[0], strip(obj), [(k, b, strip(es)) for k, b, es in rows]


def bent(s):
    t = s.split(":")
    if len(t) == 4:
        return int(t[0]), int(t[1]), int(t[2]), parse_rat(t[3])
    p, q, v = t
    return 0, int(p), int(q), parse_rat(v)


def bproj(k, es):
    return [(p, q, v) for kk, p, q, v in es if kk == k]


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


def solve_dual(sizes, Cs, rows, inf, shift=0.0):
    """min b.y s.t. sum y_i A_i - C >= shift I in every block, y >= 0 on le rows.
    Cs: list of dense float blocks of C."""
    try:
        import cvxpy as cp
    except ImportError:
        raise SystemExit("realfp-sdp: needs cvxpy with Clarabel (No module named 'cvxpy'): "
                         "pip install cvxpy clarabel")
    import scipy.sparse as sps
    m = len(rows)
    y = cp.Variable(m)
    b = np.array([float(bb) for _, bb, _ in rows])
    # per block: a sparse (n*n) x m matrix with vec(sum y_i (A_i)_k) = M_k y
    trip = [([], [], []) for _ in sizes]
    for i, (_, _, es) in enumerate(rows):
        for k, p, q, v in es:
            n = sizes[k]
            fv = float(v)
            trip[k][0].append(fv); trip[k][1].append(p * n + q); trip[k][2].append(i)
            if p != q:
                trip[k][0].append(fv); trip[k][1].append(q * n + p); trip[k][2].append(i)
    cons = []
    for k, n in enumerate(sizes):
        if n == 0:
            continue
        Mk = sps.csr_matrix((trip[k][0], (trip[k][1], trip[k][2])), shape=(n * n, m))
        Zk = cp.reshape(Mk @ y, (n, n), order="C") - Cs[k] - shift * np.eye(n)
        cons.append((Zk + Zk.T) / 2 >> 0)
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
    return yv, b


def find_mu(sizes, rows):
    """Exact rational mu with sum mu_i A_i = I in every block (mu >= 0 on le rows), or None."""
    m = len(rows)
    idx = [(k, p, q) for k, n in enumerate(sizes) for p in range(n) for q in range(p, n)]
    pos = {t: i for i, t in enumerate(idx)}
    M = np.zeros((len(idx), m))
    for i, (_, _, es) in enumerate(rows):
        for k, p, q, v in es:
            M[pos[(k, min(p, q), max(p, q))], i] += float(v)
    rhs = np.array([1.0 if p == q else 0.0 for _, p, q in idx])
    sol, *_ = np.linalg.lstsq(M, rhs, rcond=None)
    for den in (1, 10**3, 10**6):
        mu = [F(float(x)).limit_denominator(den) for x in sol]
        if any(mu[i] < 0 for i, r in enumerate(rows) if r[0] == "le"):
            continue
        acc = {}
        for i, (_, _, es) in enumerate(rows):
            if mu[i] == 0:
                continue
            for k, p, q, v in es:
                t = (k, min(p, q), max(p, q))
                acc[t] = acc.get(t, F(0)) + mu[i] * v
        if all(acc.get(t, F(0)) == (1 if t[1] == t[2] else 0) for t in idx):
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


def zblocks_exact(sizes, Cq, rows, y):
    """The exact slack blocks Z_k = sum y_i (A_i)_k - C_k (lists of Fractions)."""
    Z = [[[F(0)] * n for _ in range(n)] for n in sizes]
    for t, (_, _, es) in zip(y, rows):
        if t:
            for k, p, q, v in es:
                Z[k][p][q] += t * v
                if p != q:
                    Z[k][q][p] += t * v
    for k, p, q, v in Cq:
        Z[k][p][q] -= v
        if p != q:
            Z[k][q][p] -= v
    return Z


def certificate(txt, sense="le", exact=False):
    sizes, obj, rows = parse_blocks(txt)
    if not sizes:
        raise SystemExit("realfp-sdp: no blocks")
    inf = sense == "inf"
    sign = -1 if sense == "ge" else 1
    Cq = [] if inf else [(k, p, q, sign * v) for k, p, q, v in obj]
    Cs = [dense(n, bproj(k, Cq)) for k, n in enumerate(sizes)]
    mu = find_mu(sizes, rows)
    for shift in (0.0, 1e-6, 1e-4):
        cmax = max([1.0] + [float(np.abs(C).max()) for C in Cs if C.size])
        y, b = solve_dual(sizes, Cs, rows, inf, shift * cmax)
        Zs = [-C for C in Cs]
        for i, (_, _, es) in enumerate(rows):
            if y[i]:
                for k, p, q, v in es:
                    Zs[k][p, q] += y[i] * float(v)
                    if p != q:
                        Zs[k][q, p] += y[i] * float(v)
        scale = max([1.0] + [float(np.abs(Z).max()) for Z in Zs if Z.size])
        lam = min([float(np.linalg.eigvalsh(Z).min()) for Z in Zs if Z.size] or [0.0])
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
    Zq = zblocks_exact(sizes, Cq, rows, yq)
    d = 1e-8 * scale
    for _ in range(8):
        sq = F(lam - d).limit_denominator(10**8)
        if sq < 0 and mu is None:
            sq = F(0)
        if all(ldl_pd([[Z[i][j] - (sq if i == j else 0) for j in range(n)] for i in range(n)])
               for Z, n in zip(Zq, sizes)):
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


def parse_cert(txt):
    """(kind, sense, lambda, y, mu) of a `realfp-sdpf-cert 1` / `realfp-sdp-cert 1` text, exact."""
    kind = sense = None
    lam = y = None
    mu = []
    for raw in txt.splitlines():
        w = raw.split("#")[0].split()
        if not w:
            continue
        if w[0] in ("realfp-sdpf-cert", "realfp-sdp-cert"):
            kind = "float" if w[0] == "realfp-sdpf-cert" else "exact"
        elif w[0] == "sense":
            sense = w[1]
        elif w[0] == "lambda":
            lam = unhex(w[1]) if kind == "float" else parse_rat(w[1])
        elif w[0] == "y":
            y = [unhex(t) if kind == "float" else parse_rat(t) for t in w[1:]]
        elif w[0] == "mu":
            mu = [parse_rat(t) for t in w[1:]]
    if kind is None or lam is None or y is None:
        raise SystemExit("realfp-sdp: certificate needs a header, `lambda` and `y` lines")
    return kind, sense, lam, y, mu


def unhex(h):
    """The exact value of a binary64 given as 16 hex digits (a Fraction)."""
    x = struct.unpack(">d", bytes.fromhex(h))[0]
    if not math.isfinite(x):
        raise SystemExit(f"realfp-sdp: non-finite float {h}")
    return F(x)


def verify(problem_txt, cert_txt, sense=None, bound=None, max_n=80):
    """Re-check a certificate in exact rational arithmetic (no rounding at all; the Lean float
    checker encloses the same quantities with outward rounding, so this is a pre-check, not a
    proof). Block SDPs are checked block by block; `max_n` limits the largest block. Returns a
    dict: ok, bound (the certified bound as a Fraction: an upper bound of the objective, a lower
    bound for `ge`, the Farkas value for `inf`), reason."""
    sizes, obj, rows = parse_blocks(problem_txt)
    kind, csense, lam, y, mu = parse_cert(cert_txt)
    sense = sense or csense or "le"
    res = {"ok": False, "bound": None, "reason": "", "kind": kind, "sense": sense}
    if not sizes:
        res["reason"] = "no blocks"
        return res
    if len(y) != len(rows):
        res["reason"] = f"{len(y)} multipliers for {len(rows)} rows"
        return res
    if max(sizes) > max_n:
        res["reason"] = f"n = {max(sizes)} > {max_n}: exact re-check skipped"
        res["skipped"] = True
        return res
    for (kd, _, _), t in zip(rows, y):
        if kd == "le" and t < 0:
            res["reason"] = "a multiplier of a <= row is negative"
            return res
    sign = -1 if sense == "ge" else 1
    Cq = [] if sense == "inf" else [(k, p, q, sign * v) for k, p, q, v in obj]
    Z = zblocks_exact(sizes, Cq, rows, y)
    for k, (Zk, n) in enumerate(zip(Z, sizes)):
        if not ldl_pd([[Zk[i][j] - (lam if i == j else 0) for j in range(n)] for i in range(n)]):
            res["reason"] = "Z - lambda*I is not positive definite" + (f" (block {k})" if len(sizes) > 1 else "")
            return res
    yb = sum((t * bb for t, (_, bb, _) in zip(y, rows)), F(0))
    if lam < 0:
        if len(mu) != len(rows):
            res["reason"] = "lambda < 0 needs `mu` (sum mu_i A_i = I)"
            return res
        acc = {}
        for m_, (kd, _, es) in zip(mu, rows):
            if kd == "le" and m_ < 0:
                res["reason"] = "a mu of a <= row is negative"
                return res
            if m_:
                for k, p, q, v in es:
                    t = (k, min(p, q), max(p, q))
                    acc[t] = acc.get(t, F(0)) + m_ * v
        for k, n in enumerate(sizes):
            for p in range(n):
                for q in range(p, n):
                    if acc.get((k, p, q), F(0)) != (1 if p == q else 0):
                        res["reason"] = "sum mu_i A_i != I"
                        return res
        yb += -lam * sum((m_ * bb for m_, (_, bb, _) in zip(mu, rows)), F(0))
    certified = -yb if sense == "ge" else yb
    res["bound"] = certified
    if sense == "inf":
        res["ok"] = yb < 0
        res["reason"] = "" if res["ok"] else "the Farkas value is not negative"
    elif bound is not None:
        res["ok"] = certified >= bound if sense == "ge" else certified <= bound
        res["reason"] = "" if res["ok"] else f"certified bound {float(certified):.12g} misses {float(bound):.12g}"
    else:
        res["ok"] = True
    return res


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("problem", help="problem file ('-' for stdin)")
    ap.add_argument("-o", "--output", help="write the certificate here (default stdout)")
    ap.add_argument("--sense", choices=["le", "ge", "inf"], default="le")
    ap.add_argument("--exact", action="store_true", help="rational certificate (exact path)")
    ap.add_argument("--max-n", type=int, default=80, help="largest n for --check (exact LDL)")
    ap.add_argument("--check", metavar="CERT", help="do not search: re-check this certificate "
                    "file in exact arithmetic (a pre-check; Lean is the judge)")
    a = ap.parse_args(argv)
    txt = sys.stdin.read() if a.problem == "-" else open(a.problem).read()
    if a.check:
        r = verify(txt, open(a.check).read(), a.sense if a.sense != "le" else None, max_n=a.max_n)
        if r.get("skipped"):
            print(f"realfp-sdp: skipped: {r['reason']} (raise --max-n)")
            return 2
        if r["ok"]:
            print(f"realfp-sdp: ok: {r['kind']} certificate, certified bound {float(r['bound']):.12g}")
        else:
            print(f"realfp-sdp: REJECTED: {r['reason']}")
        return 0 if r["ok"] else 1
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
