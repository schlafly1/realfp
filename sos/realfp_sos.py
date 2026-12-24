#!/usr/bin/env python3
"""realfp-sos: untrusted search for sum-of-squares certificates (docs/SOS.md).

Reads a problem (written by the Lean tactic `sos`, or by hand):

    realfp-sos-problem 1
    vars 2
    goal nonneg            # or: pos
    p 1@4,2 1@2,4 -3@2,2 1@
    g 1@1 1@               # constraint g >= 0 (any number of lines)

A polynomial is a list of terms `coef@e0,e1,...` (coef an integer or a/b; `1@` is the constant 1).
Writes a certificate

    realfp-sos-cert 1
    qc 1                   # multiplier q = qc + sum d l^2
    qsq 1 1@1
    eps 0
    block -                # block over the product of the listed constraints (- = 1)
    sq 1/2 1@2,1 -1@0,1    # d l^2 in that block

such that q*p = eps + sum_K g_K * sum d l^2 holds EXACTLY (checked here with rationals, and
again in Lean by `RealFP.SOS.Cert.check`). Nothing here is trusted by Lean.

Method: Gram-matrix SDP (cvxpy + Clarabel, SCS fallback) with Newton-polytope pruning
(unconstrained goals) and facial reduction at rational zeros; the solution is rounded to
rationals, projected exactly onto the coefficient equations (python-flint, or Fractions), and
factored exactly as L D L^T. Needs: numpy, scipy, cvxpy, clarabel; python-flint optional.

With --gram the exact L D L^T is skipped: the output is a `realfp-sos-gram 1` certificate
whose blocks carry the basis and the rational Gram matrix (`gram K`, `b <poly>` per basis
element, `q i j v` per upper-triangle entry); Lean checks the identity exactly and Q > 0 by
interval Cholesky (native_decide). Needs Q positive definite with some margin.

With --lower the goal line is ignored: the tool maximises g such that p - g is SOS (plus the
constraint terms; multiplier fixed to 1), rounds g down to a short rational, and writes a
certificate for p - g >= 0 with a comment line `# lower g`.
"""
import argparse, itertools, math, os, random, sys, time
from fractions import Fraction as F

import numpy as np

try:
    import flint
except ImportError:  # pragma: no cover
    flint = None


def log(*a):
    print(*a, file=sys.stderr, flush=True)


# ---------------------------------------------------------------- polynomials (dict mon->Fraction)

def trim(m):
    m = list(m)
    while m and m[-1] == 0:
        m.pop()
    return tuple(m)


def pad(m, n):
    return tuple(m) + (0,) * (n - len(m))


def padd(a, b, s=1):
    r = dict(a)
    for m, c in b.items():
        v = r.get(m, 0) + s * c
        if v == 0:
            r.pop(m, None)
        else:
            r[m] = v
    return r


def pmul(a, b):
    r = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            v = r.get(m, 0) + c1 * c2
            if v == 0:
                r.pop(m, None)
            else:
                r[m] = v
    return r


def pscale(a, c):
    return {m: c * v for m, v in a.items()} if c != 0 else {}


def deg(p):
    return max((sum(m) for m in p), default=0)


def peval(p, x):
    s = 0
    for m, c in p.items():
        t = c
        for xi, e in zip(x, m):
            t *= xi ** e
        s += t
    return s


def parse_rat(s):
    return F(s)


def parse_poly(toks, n):
    p = {}
    for t in toks:
        c, _, e = t.partition("@")
        ex = tuple(int(v) for v in e.split(",")) if e else ()
        m = pad(ex, n)
        p = padd(p, {m: parse_rat(c)})
    return p


def fmt_rat(c):
    return str(c.numerator) if c.denominator == 1 else f"{c.numerator}/{c.denominator}"


def fmt_poly(p):
    return " ".join(f"{fmt_rat(c)}@{','.join(map(str, trim(m)))}" for m, c in sorted(p.items()))


def monomials(n, d):
    """All exponent tuples of total degree <= d."""
    out = []
    for tot in range(d + 1):
        for c in itertools.combinations_with_replacement(range(n), tot):
            m = [0] * n
            for i in c:
                m[i] += 1
            out.append(tuple(m))
    return out


# ---------------------------------------------------------------- problem I/O

def read_problem(path):
    n, goal, p, gs = None, "nonneg", None, []
    lines = open(path).read().splitlines()
    for ln in lines:
        ln = ln.split("#", 1)[0].strip()
        if not ln:
            continue
        w = ln.split()
        if w[0] == "realfp-sos-problem":
            continue
        if w[0] == "vars":
            n = int(w[1])
        elif w[0] == "goal":
            goal = w[1]
        elif w[0] == "p":
            p = parse_poly(w[1:], n)
        elif w[0] == "g":
            gs.append(parse_poly(w[1:], n))
        else:
            raise SystemExit(f"realfp-sos: unknown line {ln!r}")
    return n, goal, p, gs


# ---------------------------------------------------------------- exact linear algebra

def nullspace_rat(rows, ncols):
    """Rational basis (list of column vectors) of {v : r.v = 0 for r in rows}."""
    if not rows:
        return [[F(int(i == j)) for i in range(ncols)] for j in range(ncols)]
    M = [list(map(F, r)) for r in rows]
    piv, r = [], 0
    for c in range(ncols):
        k = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if k is None:
            continue
        M[r], M[k] = M[k], M[r]
        inv = 1 / M[r][c]
        M[r] = [v * inv for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = [F(0)] * ncols
        v[fc] = F(1)
        for i, pc in enumerate(piv):
            v[pc] = -M[i][fc]
        basis.append(v)
    return basis


def project_exact(A_rows, b, x0):
    """Exact x with A x = b nearest to x0 (least-norm correction). A_rows: list of sparse dicts
    {col: Fraction}. Returns None if A x = b has no solution."""
    nv = len(x0)
    r = [b[i] - sum(c * x0[j] for j, c in row.items()) for i, row in enumerate(A_rows)]
    if flint is not None:
        m = len(A_rows)
        A = flint.fmpq_mat(m, nv)
        for i, row in enumerate(A_rows):
            for j, c in row.items():
                A[i, j] = flint.fmpq(c.numerator, c.denominator)
        # independent rows: pivots of rref(A^T)
        At = A.transpose()
        R, rank = At.rref()
        piv, col = [], 0
        for i in range(rank):
            while R[i, col] == 0:
                col += 1
            piv.append(col)
            col += 1
        Ar = flint.fmpq_mat(rank, nv)
        rr = flint.fmpq_mat(rank, 1)
        for k, i in enumerate(piv):
            for j, c in A_rows[i].items():
                Ar[k, j] = flint.fmpq(c.numerator, c.denominator)
            rr[k, 0] = flint.fmpq(r[i].numerator, r[i].denominator)
        y = (Ar * Ar.transpose()).solve(rr)
        d = Ar.transpose() * y
        x = [x0[j] + F(int(d[j, 0].p), int(d[j, 0].q)) for j in range(nv)]
    else:
        # dense Fraction Gaussian elimination (small problems only)
        rows = [dict(row) for row in A_rows]
        AAt = [[sum(c * rj.get(k, 0) for k, c in ri.items()) for rj in rows] for ri in rows]
        # solve AAt y = r with pivoting, dropping dependent rows
        m = len(rows)
        M = [AAt[i] + [r[i]] for i in range(m)]
        piv, rk = [], 0
        for c in range(m):
            k = next((i for i in range(rk, m) if M[i][c] != 0), None)
            if k is None:
                continue
            M[rk], M[k] = M[k], M[rk]
            inv = 1 / M[rk][c]
            M[rk] = [v * inv for v in M[rk]]
            for i in range(m):
                if i != rk and M[i][c] != 0:
                    f = M[i][c]
                    M[i] = [a - f * bb for a, bb in zip(M[i], M[rk])]
            piv.append(c)
            rk += 1
        y = [F(0)] * m
        for i, c in enumerate(piv):
            y[c] = M[i][m]
        x = list(x0)
        for i, row in enumerate(rows):
            if y[i] != 0:
                for j, c in row.items():
                    x[j] += c * y[i]
    for i, row in enumerate(A_rows):
        if sum(c * x[j] for j, c in row.items()) != b[i]:
            return None
    return x


def ldl_exact(Q):
    """Q = L D L^T over Q (unit lower L). Returns (L, D) or None if Q is not PSD."""
    n = len(Q)
    A = [row[:] for row in Q]
    L = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    D = [F(0)] * n
    for k in range(n):
        d = A[k][k]
        if d < 0:
            return None
        if d == 0:
            if any(A[i][k] != 0 for i in range(k + 1, n)):
                return None
            continue
        D[k] = d
        for i in range(k + 1, n):
            L[i][k] = A[i][k] / d
        for i in range(k + 1, n):
            if A[i][k] == 0:
                continue
            lik = L[i][k]
            for j in range(k + 1, i + 1):
                A[i][j] -= lik * A[j][k]
                A[j][i] = A[i][j]
    return L, D


# ---------------------------------------------------------------- Newton polytope pruning

def newton_basis(target, n, extra_mons=()):
    """Monomials m with 2m in the Newton polytope of target, then diagonal pruning."""
    from scipy.optimize import linprog
    S = [np.array(m, float) for m in target]
    d = deg(target)
    lo = min(sum(m) for m in target)
    maxe = [max(m[i] for m in target) for i in range(n)]
    mine = [min(m[i] for m in target) for i in range(n)]
    cand = [m for m in monomials(n, d // 2)
            if 2 * sum(m) >= lo and all(mine[i] <= 2 * m[i] <= maxe[i] for i in range(n))]
    Smat = np.array(S).T  # n x |S|
    keep = []
    for m in cand:
        A_eq = np.vstack([Smat, np.ones((1, Smat.shape[1]))])
        b_eq = np.concatenate([2 * np.array(m, float), [1.0]])
        res = linprog(np.zeros(Smat.shape[1]), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        if res.status == 0:
            keep.append(m)
    # diagonal pruning: 2m not in supp(target) and not m_i + m_j (i != j) -> Q[m,m] = 0
    changed = True
    supp = set(target)
    while changed:
        changed = False
        sums = {}
        for i, a in enumerate(keep):
            for j, b in enumerate(keep):
                if i < j:
                    s = tuple(x + y for x, y in zip(a, b))
                    sums[s] = sums.get(s, 0) + 1
        for a in list(keep):
            s = tuple(2 * x for x in a)
            if s not in supp and s not in sums:
                keep.remove(a)
                changed = True
                break
    return keep


# ---------------------------------------------------------------- zeros (for facial reduction)

def find_zeros(p, gs, n, box, tries=60, given=()):
    """Rational points where p = 0 and all g >= 0 (searched numerically, verified exactly)."""
    from scipy.optimize import minimize
    zs = []
    for z in given:
        z = tuple(F(v) for v in z)
        if peval(p, z) == 0 and all(peval(g, z) >= 0 for g in gs):
            zs.append(z)
    pf = [(np.array(m, float), float(c)) for m, c in p.items()]
    gf = [[(np.array(m, float), float(c)) for m, c in g.items()] for g in gs]

    def ev(P, x):
        return sum(c * np.prod(x ** m) for m, c in P)

    def obj(x):
        pen = sum(min(0.0, ev(G, x)) ** 2 for G in gf)
        return ev(pf, x) + 1e3 * pen

    rng = random.Random(1)
    for _ in range(tries):
        x0 = np.array([rng.uniform(*box) for _ in range(n)])
        try:
            res = minimize(obj, x0, method="BFGS", options={"gtol": 1e-12, "maxiter": 2000})
        except Exception:
            continue
        if not np.all(np.isfinite(res.x)) or abs(res.fun) > 1e-6:
            continue
        for den in (1, 2, 3, 4, 6, 8, 12, 16, 32, 64):
            z = tuple(F(round(v * den), den) for v in res.x)
            if peval(p, z) == 0 and all(peval(g, z) >= 0 for g in gs):
                if z not in zs:
                    zs.append(z)
                break
    return zs


# ---------------------------------------------------------------- the SDP

def pos_var(g):
    """If g is c * x_v with c > 0: v, else None."""
    if len(g) != 1:
        return None
    (m, c), = g.items()
    if c <= 0 or sum(m) != 1:
        return None
    return list(m).index(1)


def solve(n, goal, p, gs, args):
    t0 = time.time()
    # multiplier q = (1 + sum x_i^2)^k, written as qc + sum d (x^b)^2
    k = args.mult
    qc, qsq = F(1), []
    q = {(0,) * n: F(1)}
    qlin = []
    if getattr(args, "qlin", False):
        # constraint-sum multiplier q = sum of the constraints that are positive multiples of
        # a variable (Lean checks the q = 0 case with "qc 0" + "qlin" lines)
        k = 0
        qc = F(0)
        q = {}
        for i, g in enumerate(gs):
            if pos_var(g) is not None:
                qlin.append((F(1), i))
                q = padd(q, g)
        if not qlin:
            return None
    if k > 0:
        s = {(0,) * n: F(1)}
        for i in range(n):
            e = [0] * n; e[i] = 2
            s = padd(s, {tuple(e): F(1)})
        q = {(0,) * n: F(1)}
        for _ in range(k):
            q = pmul(q, s)
        for b in monomials(n, k):
            if sum(b) == 0:
                continue
            j = sum(b)
            coef = math.comb(k, j) * math.factorial(j)
            for bi in b:
                coef //= math.factorial(bi)
            qsq.append((F(coef), {b: F(1)}))
    target = pmul(q, p)
    # constraint products
    G = [((), {(0,) * n: F(1)})]
    idx = list(range(len(gs)))
    for r in range(1, args.products + 1):
        for K in itertools.combinations_with_replacement(idx, r) if args.squares else itertools.combinations(idx, r):
            gk = {(0,) * n: F(1)}
            for i in K:
                gk = pmul(gk, gs[i])
            G.append((K, gk))
    D = max([deg(target)] + [deg(g) for _, g in G])
    if args.degree:
        D = max(D, args.degree)
    D += D % 2
    blocks = []
    for K, gk in G:
        if K == () and not gs:
            basis = newton_basis(target, n) if not args.no_newton else monomials(n, D // 2)
        else:
            dk = (D - deg(gk)) // 2
            if dk < 0:
                continue
            basis = monomials(n, dk)
        if basis:
            blocks.append([K, gk, basis, None])
    log(f"realfp-sos: {n} vars, deg(q p) = {deg(target)}, D = {D}, blocks = "
        f"{[(b[0], len(b[2])) for b in blocks]}")
    # facial reduction at rational zeros
    zeros = []
    if not args.no_zeros:
        zeros = find_zeros(p, gs, n, (-args.box, args.box), given=args.zeros)
        if zeros:
            log(f"realfp-sos: zeros {[tuple(map(str, z)) for z in zeros]}")
    for blk in blocks:
        K, gk, basis, _ = blk
        rows = []
        for z in zeros:
            if peval(gk, z) != 0:
                rows.append([peval({m: F(1)}, z) for m in basis])
        if rows:
            N = nullspace_rat(rows, len(basis))
            blk[3] = N  # list of column vectors (length len(basis))
        else:
            blk[3] = None
    blocks = [b for b in blocks if b[3] is None or len(b[3]) > 0]
    if not blocks:
        log("realfp-sos: no monomials left (the zeros force every square to vanish)")
        return None

    for rnd in range(4):
        res = sdp_round(n, goal, target, blocks, F(0), args)
        if not (isinstance(res, tuple) and res[0] == "kernel"):
            break
        # facial reduction from the numerical kernel of the Gram matrices (rationalised)
        for bi, K in res[1].items():
            K, gk, basis, N = blocks[bi]
            r = len(N) if N is not None else len(basis)
            Nw = nullspace_rat(res[1][bi], r)
            old = N if N is not None else [[F(int(i == j)) for i in range(len(basis))] for j in range(r)]
            blocks[bi][3] = [[sum(Nw[c][i] * old[i][k] for i in range(r)) for k in range(len(basis))]
                             for c in range(len(Nw))]
        blocks = [b for b in blocks if b[3] is None or len(b[3]) > 0]
        log(f"realfp-sos: facial reduction (kernel), block sizes now {[len(b[3]) if b[3] is not None else len(b[2]) for b in blocks]}")
        if not blocks:
            res = None
            break
    if not isinstance(res, tuple) or res[0] == "kernel":
        return None
    if res[0] == "lower":
        return res
    eps, sqs = res
    grams = []
    if isinstance(sqs, tuple) and sqs[0] == "gram":
        grams, sqs = sqs[1], []
    cert = {"qc": qc, "qsq": qsq, "eps": eps, "blocks": sqs, "grams": grams, "qlin": qlin}
    # exact self-check
    rhs = {(0,) * n: eps} if eps != 0 else {}
    for K, w, Q in grams:
        gk = {(0,) * n: F(1)}
        for i in K:
            gk = pmul(gk, gs[i])
        s = {}
        for i in range(len(w)):
            for j in range(len(w)):
                if Q[i][j] != 0:
                    s = padd(s, pscale(pmul(w[i], w[j]), Q[i][j]))
        rhs = padd(rhs, pmul(gk, s))
    for K, L in sqs:
        gk = {(0,) * n: F(1)}
        for i in K:
            gk = pmul(gk, gs[i])
        s = {}
        for d, l in L:
            s = padd(s, pscale(pmul(l, l), d))
        rhs = padd(rhs, pmul(gk, s))
    qq = padd({(0,) * n: qc}, {})
    for c, i in qlin:
        qq = padd(qq, pscale(gs[i], c))
    for d, l in qsq:
        qq = padd(qq, pscale(pmul(l, l), d))
    assert padd(pmul(qq, p), rhs, -1) == {}, "internal error: certificate does not check"
    log(f"realfp-sos: certificate found in {time.time() - t0:.2f} s")
    return cert


def sdp_round(n, goal, target, blocks, eps_fixed, args):
    import cvxpy as cp
    import scipy.sparse as sps
    # column layout: per block, upper-triangle entries (i <= j) of the r x r Gram matrix
    rows = {}  # monomial -> {col: coef}
    cols = []  # (block, i, j)
    wpolys = []
    for bi, (K, gk, basis, N) in enumerate(blocks):
        mons = [{m: F(1)} for m in basis]
        if N is None:
            w = mons
        else:
            w = []
            for v in N:
                pw = {}
                for c, m in zip(v, basis):
                    if c != 0:
                        pw = padd(pw, {m: c})
                w.append(pw)
        wpolys.append(w)
        gw = [pmul(gk, wi) for wi in w]
        r = len(w)
        for i in range(r):
            for j in range(i, r):
                col = len(cols)
                cols.append((bi, i, j))
                prod = pmul(gw[i], w[j])
                f = 1 if i == j else 2
                for m, c in prod.items():
                    rows.setdefault(m, {})
                    rows[m][col] = rows[m].get(col, 0) + f * c
    mons_all = sorted(set(rows) | set(target))
    b = []
    for m in mons_all:
        v = target.get(m, F(0))
        if m == (0,) * n:
            v -= eps_fixed
        b.append(v)
    nv = len(cols)
    A_rows = [rows.get(m, {}) for m in mons_all]
    # float SDP
    Qs = [cp.Variable((len(w), len(w)), symmetric=True) for w in wpolys]
    t = cp.Variable()
    eps = cp.Variable()
    trip = [[] for _ in blocks]
    for col, (bi, i, j) in enumerate(cols):
        trip[bi].append((col, i, j))
    # A acting on vec(Q_bi) (column-major), one sparse matrix per block
    mon_pos = {m: k for k, m in enumerate(mons_all)}
    Ablk = [(len(w), [], [], []) for w in wpolys]
    for m, row in rows.items():
        k = mon_pos[m]
        for col, c in row.items():
            bi, i, j = cols[col]
            r = Ablk[bi][0]
            fc = float(c)
            if i == j:
                Ablk[bi][1].append(fc); Ablk[bi][2].append(k); Ablk[bi][3].append(i + j * r)
            else:
                Ablk[bi][1].append(fc / 2); Ablk[bi][2].append(k); Ablk[bi][3].append(i + j * r)
                Ablk[bi][1].append(fc / 2); Ablk[bi][2].append(k); Ablk[bi][3].append(j + i * r)
    lhs = 0
    for bi, (r, data, ri, ci) in enumerate(Ablk):
        M = sps.csr_matrix((data, (ri, ci)), shape=(len(mons_all), r * r))
        lhs = lhs + M @ cp.vec(Qs[bi], order="F")
    bf = np.array([float(v) for v in b])
    e0 = np.zeros(len(mons_all))
    if (0,) * n in mon_pos:
        e0[mon_pos[(0,) * n]] = 1.0
    cons = [Q >> t * np.eye(Q.shape[0]) for Q in Qs] + [t <= 1, eps >= 0]
    strict = goal == "pos"
    if strict:
        cons.append(lhs + eps * e0 == bf)
    else:
        cons.append(lhs == bf)
    def run(obj, cons):
        prob = cp.Problem(cp.Maximize(obj), cons)
        for solver in ("CLARABEL", "SCS"):
            try:
                kw = {"max_iter": 400} if solver == "CLARABEL" else {"eps": 1e-10, "max_iters": 200000}
                prob.solve(solver=solver, **kw)
                if prob.status in ("optimal", "optimal_inaccurate"):
                    return prob
            except Exception as ex:  # noqa
                log(f"realfp-sos: {solver} failed: {ex}")
        return prob
    if getattr(args, "lower_probe", False):
        prob = run(eps, [c for c in cons if c is not cons[-2]] + [t >= 0])
        if prob.status not in ("optimal", "optimal_inaccurate") or eps.value is None:
            log(f"realfp-sos: SDP status {prob.status} (no lower bound)")
            return None
        return ("lower", float(eps.value))
    if strict:
        prob = run(eps, cons + [t >= 0])
        if prob.status not in ("optimal", "optimal_inaccurate") or eps.value is None or eps.value <= 0:
            log(f"realfp-sos: SDP status {prob.status} (no positive slack)")
            return None
        epsv = float(eps.value)
        log(f"realfp-sos: max slack eps* = {epsv:.6g}")
        # fix eps to a rational below the optimum, then centre the Gram matrices
        # a simple rational in (0, eps*/2]: the first nonzero floor(eps*/2 * den) / den
        e_rat = F(0)
        for den in [1, 2, 4, 5, 8, 10, 16, 20, 32, 50, 64, 100] + [1 << k for k in range(7, 61)]:
            e_rat = F(math.floor(epsv / 2 * den), den)
            if e_rat > 0:
                break
        if e_rat <= 0:
            log("realfp-sos: slack too small")
            return None
        cons2 = [c for c in cons[:-1]] + [lhs + float(e_rat) * e0 == bf]
        b = [v - (e_rat if m == (0,) * n else 0) for v, m in zip(b, mons_all)]
        prob = run(t, cons2)
        eps_out = e_rat
    else:
        prob = run(t, cons)
        eps_out = F(0)
    if prob.status not in ("optimal", "optimal_inaccurate") or t.value is None:
        log(f"realfp-sos: SDP status {prob.status}")
        return None
    log(f"realfp-sos: SDP {prob.status}, min eigenvalue margin t = {t.value:.3g}")
    if t.value < -1e-6:
        log("realfp-sos: no SOS certificate at this degree (try --degree, --mult, --products)")
        return None
    xf = [float(Qs[bi].value[i, j]) for (bi, i, j) in cols]
    # rounding schedule
    dens = list(range(1, 13)) + [16, 24, 32, 48, 64] + [1 << e for e in range(7, 61, 3)]
    for den in dens:
        x0 = [F(round(v * den), den) for v in xf]
        x = project_exact(A_rows, b, x0)
        if x is None:
            log("realfp-sos: coefficient equations have no exact solution (monomial basis too small)")
            return None
        ok, sqs, grams = True, [], []
        for bi, (K, gk, basis, N) in enumerate(blocks):
            r = len(wpolys[bi])
            Q = [[F(0)] * r for _ in range(r)]
            for col, i, j in trip[bi]:
                Q[i][j] = Q[j][i] = x[col]
            if getattr(args, "gram", False):
                Qf = np.array([[float(v) for v in row] for row in Q])
                scale = max(1.0, float(np.max(np.abs(Qf))))
                if float(np.linalg.eigvalsh(Qf)[0]) <= 1e-9 * scale * r:
                    ok = False
                    break
                grams.append((K, wpolys[bi], Q))
                continue
            fac = ldl_exact(Q)
            if fac is None:
                ok = False
                break
            L, Dg = fac
            terms = []
            for i in range(r):
                if Dg[i] == 0:
                    continue
                l = {}
                for j in range(i, r):
                    if L[j][i] != 0:
                        l = padd(l, pscale(wpolys[bi][j], L[j][i]))
                terms.append((Dg[i], l))
            if terms:
                sqs.append((K, terms))
        if ok:
            log(f"realfp-sos: rounded with denominator {den}")
            if getattr(args, "gram", False):
                return eps_out, ("gram", grams)
            return eps_out, sqs
    # rounding failed: if the Gram matrices are (numerically) singular, return their kernels,
    # rationalised, so the caller can restrict the bases and solve again
    kern = {}
    for bi in range(len(blocks)):
        Qv = np.array(Qs[bi].value)
        w, V = np.linalg.eigh((Qv + Qv.T) / 2)
        tol = 1e-6 * max(1.0, float(np.max(np.abs(w))))
        Kf = V[:, w < tol]
        if Kf.shape[1] == 0:
            continue
        rows = rationalise_rows(Kf.T)
        log(f"realfp-sos: block {bi}: {Kf.shape[1]} small eigenvalues {np.sort(w)[:Kf.shape[1]+1]}, rationalised: {bool(rows)}")
        if os.environ.get("REALFP_SOS_DEBUG"):
            log("kernel float:", np.round(Kf.T, 6).tolist(), "basis:", blocks[bi][2], "rows:", [[str(x) for x in r] for r in rows])
        if rows:
            kern[bi] = rows
    if kern:
        return ("kernel", kern)
    log("realfp-sos: rounding failed (Gram matrix not PSD after projection; zeros not found?)")
    return None


def rationalise_rows(Kt, maxden=100, tol=2e-3):
    """Rational row basis close to the row space of the float matrix Kt (k x r): RREF with
    complete pivoting, noise below `tol` set to 0, entries rounded to rationals with
    denominator <= maxden. Returns [] if that does not look reliable. (A wrong guess only makes
    the next SDP smaller or infeasible; the final certificate is checked exactly anyway.)"""
    A = np.array(Kt, float)
    k, r = A.shape
    rows_left, cols_left, pivots = list(range(k)), list(range(r)), []
    for _ in range(k):
        sub = np.abs(A[np.ix_(rows_left, cols_left)])
        i, j = np.unravel_index(int(np.argmax(sub)), sub.shape)
        pi, pc = rows_left[i], cols_left[j]
        if abs(A[pi, pc]) < 1e-6:
            break
        A[pi] /= A[pi, pc]
        for ii in range(k):
            if ii != pi:
                A[ii] -= A[ii, pc] * A[pi]
        pivots.append((pi, pc))
        rows_left.remove(pi)
        cols_left.remove(pc)
    rows = []
    for pi, pc in pivots:
        row = []
        for v in A[pi]:
            if abs(v) < tol:
                row.append(F(0))
                continue
            q = F(v).limit_denominator(maxden)
            if abs(float(q) - v) > tol:
                return []
            row.append(q)
        rows.append(row)
    return rows


def write_cert(cert, out):
    grams = cert.get("grams") or []
    lines = ["realfp-sos-gram 1" if grams else "realfp-sos-cert 1"]
    if cert.get("lower") is not None:
        lines.append(f"# lower {fmt_rat(cert['lower'])}")
    lines.append(f"qc {fmt_rat(cert['qc'])}")
    for c, i in cert.get("qlin") or []:
        lines.append(f"qlin {fmt_rat(c)} {i}")
    for d, l in cert["qsq"]:
        lines.append(f"qsq {fmt_rat(d)} {fmt_poly(l)}")
    lines.append(f"eps {fmt_rat(cert['eps'])}")
    for K, L in cert["blocks"]:
        lines.append("block " + (",".join(map(str, K)) if K else "-"))
        for d, l in L:
            lines.append(f"sq {fmt_rat(d)} {fmt_poly(l)}")
    for K, w, Q in grams:
        lines.append("gram " + (",".join(map(str, K)) if K else "-"))
        for wi in w:
            lines.append(f"b {fmt_poly(wi)}")
        for i in range(len(w)):
            for j in range(i, len(w)):
                if Q[i][j] != 0:
                    lines.append(f"q {i} {j} {fmt_rat(Q[i][j])}")
    text = "\n".join(lines) + "\n"
    if out == "-":
        sys.stdout.write(text)
    else:
        open(out, "w").write(text)


def lower_main(n, p, gs, args):
    """--lower: best g with p - g = sigma_0 + sum g_K sigma_K (multiplier 1), rounded down."""
    if args.mult:
        log("realfp-sos: --lower uses the multiplier 1 (--mult ignored)")
    args.mult = 0
    if not args.degree:
        d = max([deg(p)] + [deg(g) for g in gs])
        args.degree = d + d % 2
    args.lower_probe = True
    args.no_zeros = True
    res = solve(n, "pos", p, gs, args)
    if res is None:
        return 1
    gstar = res[1]
    log(f"realfp-sos: lower bound (float) {gstar:.12g}")
    args.lower_probe = False
    args.no_zeros = False
    zero = (0,) * n
    for k in range(6):
        delta = max(1e-9, abs(gstar)) * 10.0 ** (k - args.digits)
        g = gstar - delta
        e = math.floor(math.log10(max(abs(g), 1e-12)))
        den = 10 ** max(0, args.digits - 1 - e)
        gq = F(math.floor(g * den), den)
        p2 = padd(p, {zero: -gq})
        log(f"realfp-sos: trying p - ({fmt_rat(gq)}) >= 0")
        cert = solve(n, "nonneg", p2, gs, args)
        if cert is not None:
            cert["lower"] = gq
            write_cert(cert, args.out)
            return 0
    return 1


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("problem")
    ap.add_argument("-o", "--out", default="-")
    ap.add_argument("--degree", type=int, default=0, help="relaxation degree (default: try the problem's, then +2)")
    ap.add_argument("--mult", type=int, default=None, help="multiply p by (1 + sum x_i^2)^k (default: try 0, 1, 2)")
    ap.add_argument("--products", type=int, default=None, help="products of up to this many constraints (default 2 for 2..6 constraints, else 1)")
    ap.add_argument("--qlin", action="store_true", help="use the constraint-sum multiplier q = sum of the constraints that are positive multiples of a variable (also tried automatically)")
    ap.add_argument("--squares", action="store_true", help="allow repeated constraints in products")
    ap.add_argument("--zeros", default="", help="known zeros, e.g. '1,1;-1,1'")
    ap.add_argument("--no-zeros", action="store_true", help="no facial reduction")
    ap.add_argument("--no-newton", action="store_true")
    ap.add_argument("--box", type=float, default=3.0, help="zero search in [-box, box]^n")
    ap.add_argument("--gram", action="store_true", help="write a Gram-matrix certificate (realfp-sos-gram 1; Lean checks Q > 0 in floating point)")
    ap.add_argument("--lower", action="store_true", help="find the best lower bound g (p - g >= 0) instead of proving the goal")
    ap.add_argument("--digits", type=int, default=6, help="--lower: significant digits of g")
    args = ap.parse_args()
    args.zeros = [tuple(v.split(",")) for v in args.zeros.split(";") if v]
    n, goal, p, gs = read_problem(args.problem)
    if args.products is None:
        args.products = 2 if 2 <= len(gs) <= 6 else 1
    if args.lower:
        return lower_main(n, p, gs, args)
    if args.mult is not None or args.degree:
        args.mult = args.mult or 0
        cert = solve(n, goal, p, gs, args)
    else:
        # default: escalate (plain, higher degree), then, for constrained problems, triple
        # constraint products and the constraint-sum multiplier q = sum of the variable
        # constraints, and finally the multiplier (1 + |x|^2)^k.
        cert = None
        base_products = args.products
        for mult, extra in ((0, 0), (0, 2)):
            if extra and not gs:
                continue  # unconstrained: a higher degree does not help a plain SOS
            args.mult = mult
            dpq = max(deg(p) + 2 * mult, max([deg(g) for g in gs], default=0))
            args.degree = dpq + (dpq % 2) + extra
            log(f"realfp-sos: trying mult={mult} degree={args.degree} products={args.products}")
            cert = solve(n, goal, p, gs, args)
            if cert is not None:
                break
        if cert is None and gs and base_products < 3 and 3 <= len(gs) <= 6:
            args.products = 3
            for mult, extra in ((0, 0), (0, 2)):
                args.mult = mult
                dpq = max(deg(p), max(deg(g) for g in gs), 3)
                args.degree = dpq + (dpq % 2) + extra
                log(f"realfp-sos: trying mult={mult} degree={args.degree} products=3")
                cert = solve(n, goal, p, gs, args)
                if cert is not None:
                    break
            args.products = base_products
        if cert is None and gs and any(pos_var(g) is not None for g in gs) \
                and p.get((0,) * n, 0) == 0:
            args.qlin = True
            for prods, extra in ((base_products, 0), (base_products, 2), (3, 0)):
                if prods == 3 and not (base_products < 3 and 3 <= len(gs) <= 6):
                    continue
                args.products = prods
                args.mult = 0
                dpq = max(deg(p) + 1, max(deg(g) for g in gs))
                args.degree = dpq + (dpq % 2) + extra
                log(f"realfp-sos: trying qlin multiplier degree={args.degree} products={prods}")
                cert = solve(n, goal, p, gs, args)
                if cert is not None:
                    break
            args.qlin = False
        if cert is None:
            for mult in (1, 2):
                args.mult = mult
                args.products = base_products
                dpq = max(deg(p) + 2 * mult, max([deg(g) for g in gs], default=0))
                args.degree = dpq + (dpq % 2)
                log(f"realfp-sos: trying mult={mult} degree={args.degree} products={args.products}")
                cert = solve(n, goal, p, gs, args)
                if cert is not None:
                    break
    if cert is None:
        return 1
    write_cert(cert, args.out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
