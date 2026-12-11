"""Command line: ``python -m realfp ...`` / ``realfp ...``.

Exit status: 0 proved, 1 not proved, 2 setup or usage error.  The CLI prints what Lean said;
it never turns a Python-side observation into a proof.
"""
from __future__ import annotations

import argparse
import json
import sys
from typing import Dict, List, Optional, Tuple

from . import __version__
from .project import Project, RealfpError, init as init_project


def _domain(items: Optional[List[str]]) -> Dict[str, Tuple[str, str]]:
    d: Dict[str, Tuple[str, str]] = {}
    for it in items or []:
        try:
            name, rng = it.split("=", 1)
            lo, hi = rng.split(":", 1)
        except ValueError:
            raise SystemExit(f"realfp: bad --var {it!r}; expected NAME=LO:HI, e.g. x=0:1") from None
        d[name.strip()] = (lo.strip(), hi.strip())
    return d


def _proj(args) -> Project:
    try:
        return Project(args.project) if args.project else Project.find()
    except RealfpError as e:
        print(f"realfp: {e}", file=sys.stderr)
        raise SystemExit(2)


def _report(r, args) -> int:
    if getattr(args, "json", False):
        print(json.dumps({"proved": r.proved, "trust": r.trust, "reason": r.reason,
                          "axioms": r.axioms, "statement": r.statement, "seconds": r.seconds,
                          "errors": [str(e) for e in r.errors][:5]}, indent=2))
    else:
        print(r)
        if r.statement:
            print("statement:", r.statement)
        if r.proved and r.native:
            print("note: this proof uses native_decide, i.e. it trusts the Lean compiler "
                  "(axiom shown above).")
        if getattr(args, "show_source", False):
            print("\n" + r.source)
    return 0 if r.proved else 1


def _lp_sdp(args) -> int:
    """``realfp lp|sdp DATA``: search (untrusted), Python re-check, optional Lean proof."""
    from pathlib import Path
    from .lp import LP
    from .sdp import SDP, BlockSDP
    if args.cmd == "lp":
        prob = LP.from_file(args.data)
    else:
        txt = Path(args.data).read_text(encoding="utf-8")
        blocks = any(l.split()[:1] == ["blocks"] for l in txt.splitlines())
        prob = (BlockSDP if blocks else SDP).from_text(txt)
    if args.check:
        cert = Path(args.check).read_text(encoding="utf-8")
    else:
        kw = {"solver": args.solver} if args.cmd == "lp" else {"exact": args.exact}
        cert = prob.certificate(args.sense, **kw)
    chk = prob.verify(cert, sense=args.sense)
    text = cert if isinstance(cert, str) else cert.text
    print(f"{args.cmd}: {'re-check ok' if chk.ok else 'RE-CHECK FAILED'}"
          + (f", certified bound {chk.bound:.12g}" if chk.bound is not None else "")
          + ("" if chk.ok else f" ({chk.reason})"), file=sys.stderr)
    if args.output:
        Path(args.output).write_text(text, encoding="utf-8")
    elif not (args.lean or args.prove):
        sys.stdout.write(text)
    if not chk.ok:
        return 1
    if args.lean:
        print(prob.lean(cert, name=args.name, sense=args.sense))
    if args.prove:
        proj = _proj(args)
        r = prob.prove(cert, name=args.name, sense=args.sense, project=proj, timeout=args.timeout)
        return _report(r, args)
    return 0


def _qp(args) -> int:
    """``realfp qp DATA``: Clarabel dual certificate, Python re-check, optional Lean proof."""
    from pathlib import Path
    from .qp import QP
    prob = QP.from_file(args.data)
    if args.check:
        cert = prob._parse(Path(args.check).read_text(encoding="utf-8"))
    else:
        cert = prob.certificate(args.sense, point=not args.no_point)
    chk = prob.verify(cert)
    what = ("infeasible" if cert.sense == "inf" else f"min >= {cert.bound}"
            + (f", feasible point with value <= {cert.value}" if cert.value is not None else ""))
    print(f"qp: {'re-check ok' if chk.ok else 'RE-CHECK FAILED'}: {what}"
          + ("" if chk.ok else f" ({chk.reason})"), file=sys.stderr)
    if args.output:
        Path(args.output).write_text(cert.text, encoding="utf-8")
    elif not (args.lean or args.prove):
        sys.stdout.write(cert.text)
    if not chk.ok:
        return 1
    if args.lean:
        print(prob.lean(cert, name=args.name))
    if args.prove:
        proj = _proj(args)
        r = prob.prove(cert, name=args.name, project=proj, timeout=args.timeout)
        return _report(r, args)
    return 0


def _milp(args) -> int:
    """``realfp milp DATA``: branch-and-bound certificate, Python re-check, optional Lean proof."""
    from pathlib import Path
    from .milp import MILP
    prob = MILP.from_file(args.data)
    if args.check:
        cert = prob._parse(Path(args.check).read_text(encoding="utf-8"))
    else:
        cert = prob.certificate(args.sense, mode="exact" if args.exact else "float",
                                max_nodes=args.max_nodes)
    chk = prob.verify(cert)
    what = ("infeasible" if cert.sense == "inf" else
            f"{'max' if cert.sense == 'le' else 'min'} c·x {'<=' if cert.sense == 'le' else '>='} {cert.bound}")
    if cert.value is not None:
        what += f", incumbent value {cert.value}" + (" (optimal)" if cert.exact_optimum else "")
    print(f"milp: {'re-check ok' if chk.ok else 'RE-CHECK FAILED'}: {what}"
          + (f" ({cert.nodes} nodes, {cert.leaves} leaves, depth {cert.depth})" if cert.nodes else "")
          + ("" if chk.ok else f" ({chk.reason})"), file=sys.stderr)
    if args.output:
        Path(args.output).write_text(cert.text, encoding="utf-8")
    elif not (args.lean or args.prove):
        sys.stdout.write(cert.text)
    if not chk.ok:
        return 1
    if args.lean:
        print(prob.lean(cert, name=args.name))
    if args.prove:
        proj = _proj(args)
        r = prob.prove(cert, name=args.name, project=proj, timeout=args.timeout)
        return _report(r, args)
    return 0


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(prog="realfp", description=(
        "Python front end for realfp. Python searches; Lean checks. Exit 0 = proved by Lean "
        "(standard axioms; native_decide reported), 1 = not proved, 2 = setup error."))
    ap.add_argument("--version", action="version", version=f"realfp {__version__}")
    ap.add_argument("--project", help="Lean project directory (default: $REALFP_PROJECT or search upwards)")
    ap.add_argument("--json", action="store_true", help="machine readable output")
    ap.add_argument("--show-source", action="store_true", help="print the generated Lean file")
    ap.add_argument("--timeout", type=float, default=None, help="seconds per Lean run")
    sub = ap.add_subparsers(dest="cmd", required=True)

    c = sub.add_parser("check", help="run Lean on a .lean file and judge it (axioms of every theorem/example)")
    c.add_argument("file")
    c.add_argument("--allow-native", action="store_true",
                   help="accept the native_decide axiom (trusts the Lean compiler); reported")
    c.add_argument("--decl", action="append", help="declaration to judge (default: all top-level theorems/examples)")
    c.add_argument("--no-examples", action="store_true", help="do not rename/judge `example`s")
    c.add_argument("--replay", action="store_true",
                   help="stronger: compile to .olean, re-check it with leanchecker, read axioms from the .olean")

    b = sub.add_parser("bound", help="prove LO <= EXPR <= HI on a box with the realfp tactic")
    b.add_argument("expr")
    b.add_argument("--lo")
    b.add_argument("--hi")
    b.add_argument("--var", action="append", help="NAME=LO:HI (repeat for several variables)")
    b.add_argument("--native", action="store_true", help="trust := native")
    b.add_argument("--precheck", action="store_true", help="Python sampling first (can only refuse)")
    b.add_argument("--precision", type=int, choices=[64, 128], help="interval precision: 128 = 128-bit dyadic endpoints")

    pr = sub.add_parser("prove", help='prove a relation on a box, e.g. "sin(x) <= x + 1/1000"')
    pr.add_argument("relation")
    pr.add_argument("--var", action="append")
    pr.add_argument("--native", action="store_true")
    pr.add_argument("--precision", type=int, choices=[64, 128], help="interval precision: 128 = 128-bit dyadic endpoints")

    mn = sub.add_parser("minimize", help="estimate (untrusted) and prove outward-rounded min bounds")
    mn.add_argument("expr")
    mn.add_argument("--var", action="append")
    mn.add_argument("--max", action="store_true", help="maximise instead")
    mn.add_argument("--digits", type=int, default=6)
    mn.add_argument("--precision", type=int, choices=[64, 128], help="interval precision: 128 = 128-bit dyadic endpoints")

    en = sub.add_parser("enclose", help="prove sInf/sSup (f '' box) ∈ [lo, hi] as one theorem")
    en.add_argument("expr")
    en.add_argument("--var", action="append")
    en.add_argument("--max", action="store_true", help="enclose the maximum (sSup)")
    en.add_argument("--lo")
    en.add_argument("--hi")
    en.add_argument("--method", choices=["interval", "sos"], default="interval",
                    help="inner side: realfp branch and bound, or an SOS certificate (polynomials)")
    en.add_argument("--digits", type=int, default=6)
    en.add_argument("--native", action="store_true")
    en.add_argument("--depth", type=int)
    en.add_argument("--precision", type=int, choices=[64, 128])
    en.add_argument("--emit", help="also write the Lean file here")

    ly = sub.add_parser("lyapunov", help="prove Hurwitz/Schur stability by a Lyapunov certificate")
    ly.add_argument("matrix", help='rows separated by ";", entries by ",", e.g. "-1,2;0,-3"')
    ly.add_argument("--kind", choices=["hurwitz", "schur"], default="hurwitz")

    s = sub.add_parser("sum", help="prove a bound on a finite sum with sum_bound")
    s.add_argument("expr")
    s.add_argument("--index", default="i")
    s.add_argument("--from", dest="start", type=int, default=1)
    s.add_argument("--to", dest="stop", type=int, required=True)
    s.add_argument("--kind", default="Icc", choices=["Icc", "Ico", "Ioc", "Ioo", "range"])
    s.add_argument("--lo")
    s.add_argument("--hi")
    s.add_argument("--native", action="store_true")
    s.add_argument("--block", type=int, help="leaf block size of the summation tree")
    s.add_argument("--precheck", action="store_true", help="Python sum first (can only refuse)")

    i = sub.add_parser("integral", help="prove a bound on an integral with integral_bound")
    i.add_argument("expr")
    i.add_argument("a")
    i.add_argument("b")
    i.add_argument("--lo")
    i.add_argument("--hi")
    i.add_argument("--var")
    i.add_argument("--native", action="store_true")
    i.add_argument("--precision", type=int, choices=[64, 128], help="interval precision: 128 = 128-bit dyadic endpoints")

    ev = sub.add_parser("eventually", help="prove a bound for all large n (ℕ) or x (ℝ) with eventually_bound")
    ev.add_argument("claim", help='comparison, e.g. "n**3 <= 2**n" or "1/x**2 <= 1/100"')
    ev.add_argument("--var", help="variable name (inferred if the claim has exactly one)")
    ev.add_argument("--kind", choices=["nat", "real"], help="ℕ or ℝ (inferred from the variable name)")
    ev.add_argument("--cutoff", help="cut-off N or X (default: prove ∃ N, ∀ n ≥ N, P)")
    ev.add_argument("--exists", action="store_true", help="prove ∃ N, ∀ n ≥ N, P (default when no --cutoff)")
    ev.add_argument("--at-top", action="store_true", dest="at_top", help="prove ∀ᶠ var in atTop, P")
    ev.add_argument("--least", action="store_true",
                    help="run #realfp_eventually and print the least certified N (display only, ℕ only)")
    ev.add_argument("--native", action="store_true")
    ev.add_argument("--strategy", choices=["poly", "plain", "log", "exp", "inv", "all"])
    ev.add_argument("--tactic-timeout", type=float, dest="tactic_timeout",
                    help="Lean tactic timeout in seconds (not the process timeout)")

    rt = sub.add_parser("root", help="prove a root (exactly one unless --exists) of one equation in an interval "
                                     "with root_unique / root_exists")
    rt.add_argument("equation", help='"x**2 - 2" (= 0) or "cos(x) == x"')
    rt.add_argument("--in", dest="interval", required=True, metavar="LO:HI",
                    help="the interval (with --digits: where to search)")
    rt.add_argument("--var")
    rt.add_argument("--exists", action="store_true", help="existence only (default: exactly one root)")
    rt.add_argument("--digits", type=int, help="search the root with mpmath (untrusted) and prove it in a "
                                               "decimal box of width 10^-DIGITS (> 12 uses 128 bits)")
    rt.add_argument("--native", action="store_true")
    rt.add_argument("--precision", type=int, choices=[64, 128])

    sy = sub.add_parser("system", help="prove a solution (exactly one unless --exists) of a square system "
                                       "in a box (Krawczyk)")
    sy.add_argument("equations", nargs="+", help='one per variable, e.g. "x**2 + y == 2"')
    sy.add_argument("--var", action="append", required=True, help="NAME=LO:HI, once per variable")
    sy.add_argument("--exists", action="store_true")
    sy.add_argument("--digits", type=int, help="Newton search (untrusted), then a box of width 10^-DIGITS")
    sy.add_argument("--start", action="append", help="NAME=VALUE starting point of the search")
    sy.add_argument("--native", action="store_true")
    sy.add_argument("--precision", type=int, choices=[64, 128])

    ex = sub.add_parser("exclude", help="prove EXPR != VALUE (default 0) at every point of a box")
    ex.add_argument("expr")
    ex.add_argument("--var", action="append")
    ex.add_argument("--value", default="0")
    ex.add_argument("--native", action="store_true")
    ex.add_argument("--precision", type=int, choices=[64, 128])

    so = sub.add_parser("sos", help="prove a polynomial inequality with an SOS certificate")
    so.add_argument("goal")
    so.add_argument("--hyp", action="append", default=[])
    so.add_argument("--native", action="store_true")
    so.add_argument("--args", default="", help="options for the search tool, e.g. '--mult 1'")
    so.add_argument("--gram", action="store_true",
                    help="Gram-matrix certificate (float PSD check by native_decide)")
    so.add_argument("--lower", action="store_true",
                    help="GOAL is a polynomial: find and prove its best rational lower bound")
    so.add_argument("--digits", type=int, default=6, help="--lower: significant digits")

    for kind, what in (("lp", "an LP (realfp-lp-data 1 file): binary64 dual certificate"),
                       ("sdp", "an SDP (realfp-sdp-data 1 file, one block or `blocks`): weak-duality certificate")):
        q = sub.add_parser(kind, help=f"bound {what}, re-check it in Python, optionally have Lean prove it")
        q.add_argument("data", help=f"data file (docs/{kind.upper()}.md)")
        q.add_argument("--sense", choices=["le", "ge", "inf"], default="le",
                       help="upper bound of the objective (le), lower bound (ge) or infeasibility (inf)")
        q.add_argument("-o", "--output", help="write the certificate here (default: print it)")
        q.add_argument("--check", metavar="CERT", help="do not search: re-check this certificate file")
        q.add_argument("--lean", action="store_true", help="print the Lean file (theorem + realfp_%s call)" % kind)
        q.add_argument("--prove", action="store_true", help="have Lean prove it (needs a Lean project)")
        q.add_argument("--name", default=f"{kind}1", help="Lean namespace suffix")
        if kind == "lp":
            q.add_argument("--solver", choices=["auto", "highs", "simplex"], default="auto")
        else:
            q.add_argument("--exact", action="store_true", help="rational certificate (kernel-checked; small n)")

    q = sub.add_parser("lp-batch", help="infeasibility certificates for many LPs in one process "
                       "(files may be concatenations of realfp-lp-data blocks)")
    q.add_argument("data", nargs="+", help="data files")
    q.add_argument("-o", "--output", help="write the concatenated certificates (for a batch theorem)")
    q.add_argument("--out-dir", help="write one NAME.cert per LP")
    q.add_argument("--duals", help="caller-supplied duals (concatenated `y` lines), cleaned and used "
                   "when their bound is negative")
    q.add_argument("--solver", choices=["auto", "highs", "simplex"], default="auto")

    q = sub.add_parser("milp", help="bound a mixed-integer LP (realfp-milp-data 1 file) by a "
                       "branch-and-bound tree, re-check it in Python, optionally have Lean prove it")
    q.add_argument("data", help="data file (docs/Optimization.md)")
    q.add_argument("--sense", choices=["le", "ge", "inf"], default="le",
                   help="max c·x (le), min c·x (ge) or no integral feasible point (inf)")
    q.add_argument("--exact", action="store_true", help="rational leaf duals (decide +kernel; small problems)")
    q.add_argument("--max-nodes", type=int, default=200000)
    q.add_argument("-o", "--output", help="write the certificate here (default: print it)")
    q.add_argument("--check", metavar="CERT", help="do not search: re-check this certificate file")
    q.add_argument("--lean", action="store_true", help="print the Lean file (theorem + realfp_milp call)")
    q.add_argument("--prove", action="store_true", help="have Lean prove it (needs a Lean project)")
    q.add_argument("--name", default="milp1", help="Lean namespace suffix")

    q = sub.add_parser("qp", help="bound a convex QP / SOCP (realfp-qp-data 1 file) by a Clarabel "
                       "dual certificate, re-check it in Python, optionally have Lean prove it")
    q.add_argument("data", help="data file (docs/Optimization.md)")
    q.add_argument("--sense", choices=["min", "inf"], default="min",
                   help="lower bound / enclosure of the minimum (min) or infeasibility (inf)")
    q.add_argument("--no-point", action="store_true", help="only the lower bound (no feasible point)")
    q.add_argument("-o", "--output", help="write the certificate here (default: print it)")
    q.add_argument("--check", metavar="CERT", help="do not solve: re-check this certificate file")
    q.add_argument("--lean", action="store_true", help="print the Lean file (theorem + realfp_qp call)")
    q.add_argument("--prove", action="store_true", help="have Lean prove it (needs a Lean project)")
    q.add_argument("--name", default="qp1", help="Lean namespace suffix")

    d = sub.add_parser("doctor", help="show what was found (lake, project, toolchain)")
    n = sub.add_parser("init", help="scaffold a Lean project that depends on realfp")
    n.add_argument("directory")
    n.add_argument("--realfp-path", help="local realfp checkout (default: the GitHub tag)")
    n.add_argument("--rev")
    n.add_argument("--overwrite", action="store_true")
    n.add_argument("--fetch", action="store_true", help="also run `lake update` and `lake exe cache get`")

    args = ap.parse_args(argv)
    try:
        if args.cmd == "init":
            p = init_project(args.directory, realfp_path=args.realfp_path, rev=args.rev,
                             overwrite=args.overwrite, fetch=args.fetch)
            print(f"created project in {p.path}; next: cd there, `lake update && lake exe cache get`")
            return 0
        if args.cmd in ("lp", "sdp"):
            return _lp_sdp(args)
        if args.cmd == "lp-batch":
            from ._search import load_tool
            argv2 = ["--batch", *args.data, "--solver", args.solver]
            for k in ("output", "out_dir", "duals"):
                if getattr(args, k):
                    argv2 += ["--" + k.replace("_", "-") if k != "output" else "-o", getattr(args, k)]
            return load_tool("lp").main(argv2)
        if args.cmd == "milp":
            return _milp(args)
        if args.cmd == "qp":
            return _qp(args)
        proj = _proj(args)
        if args.cmd == "doctor":
            for k, v in proj.info().items():
                print(f"{k}: {v}")
            return 0 if proj.available() else 2
        if args.cmd == "check":
            r = proj.check_file(args.file, args.decl, allow_native=args.allow_native,
                                examples=not args.no_examples, timeout=args.timeout,
                                replay=args.replay)
            return _report(r, args)
        from . import bounds as B
        from . import sos as S
        trust = "native" if getattr(args, "native", False) else "kernel"
        kw = dict(project=proj, timeout=args.timeout)
        popt = {"precision": args.precision} if getattr(args, "precision", None) else {}
        if args.cmd == "bound":
            r = B.bound(args.expr, args.lo, args.hi, _domain(args.var), trust=trust,
                        precheck=args.precheck, **popt, **kw)
        elif args.cmd == "prove":
            r = B.prove(args.relation, _domain(args.var), trust=trust, **popt, **kw)
        elif args.cmd == "minimize":
            e = (B.maximize if args.max else B.minimize)(args.expr, _domain(args.var),
                                                         digits=args.digits, **popt, **kw)
            print(e)
            return 0 if e.proved else 1
        elif args.cmd == "enclose":
            from . import nlopt as NL
            eo = dict(popt)
            if args.depth is not None:
                eo["depth"] = args.depth
            e = (NL.enclose_max if args.max else NL.enclose_min)(
                args.expr, _domain(args.var), lo=args.lo, hi=args.hi, method=args.method,
                digits=args.digits, trust="native" if args.native else "kernel", **eo, **kw)
            print(e)
            if e.statement:
                print("  " + e.statement)
            if args.emit and e.lean_source:
                open(args.emit, "w", encoding="utf-8").write(e.lean_source)
            if not e.proved and e.result is not None:
                print("  reason:", e.result.reason)
            return 0 if e.proved else 1
        elif args.cmd == "lyapunov":
            from .lyapunov import lyapunov as LY
            A = [[c.strip() for c in row.split(",")] for row in args.matrix.split(";")]
            r = LY(A, args.kind, **kw)
            print(("PROVED" if r.proved else "NOT proved") + f" ({args.kind}): {r.statement or ''}")
            if not r.proved:
                print("  reason:", r.reason)
            return 0 if r.proved else 1
        elif args.cmd == "sum":
            skw = dict(kw)
            if args.block is not None:
                skw["block"] = args.block
            r = B.finite_sum(args.expr, args.index, args.start, args.stop, args.lo, args.hi,
                             kind=args.kind, trust=trust, precheck=args.precheck, **skw)
        elif args.cmd == "eventually":
            eopts = {}
            if args.strategy:
                eopts["strategy"] = args.strategy
            if args.tactic_timeout is not None:
                eopts["tactic_timeout"] = args.tactic_timeout
            form = "atTop" if args.at_top else ("exists" if args.exists else None)
            if args.least:
                c = B.least_cutoff(args.claim, var=args.var, kind=args.kind, trust=trust, **kw, **eopts)
                if getattr(args, "json", False):
                    print(json.dumps({
                        "cutoff": c.cutoff, "n0": c.n0, "evidence": c.evidence,
                        "milliseconds": c.milliseconds, "found": c.found,
                        "statement": c.statement,
                        "returncode": None if c.result is None else c.result.returncode,
                    }, indent=2))
                else:
                    print(c)
                    if c.statement:
                        print("statement:", c.statement)
                    if getattr(args, "show_source", False) and c.result is not None:
                        print("\n" + c.result.source)
                return 0 if c.found else 1
            r = B.eventually(args.claim, cutoff=args.cutoff, var=args.var, kind=args.kind,
                             form=form, trust=trust, **kw, **eopts)
        elif args.cmd == "integral":
            r = B.integral(args.expr, args.a, args.b, args.lo, args.hi, args.var, trust=trust, **popt, **kw)
        elif args.cmd == "root":
            from . import roots as R
            try:
                lo, hi = args.interval.split(":", 1)
            except ValueError:
                raise SystemExit(f"realfp: bad --in {args.interval!r}; expected LO:HI") from None
            r = R.root(args.equation, (lo.strip(), hi.strip()), var=args.var, unique=not args.exists,
                       digits=args.digits, trust=trust, **popt, **kw)
            if "box_text" in r.extra and not getattr(args, "json", False):
                print("box:", r.extra["box_text"])
        elif args.cmd == "system":
            from . import roots as R
            st = {}
            for it in args.start or []:
                try:
                    k, v = it.split("=", 1)
                except ValueError:
                    raise SystemExit(f"realfp: bad --start {it!r}; expected NAME=VALUE") from None
                st[k.strip()] = v.strip()
            r = R.root_system(args.equations, _domain(args.var), unique=not args.exists,
                              digits=args.digits, start=st or None, trust=trust, **popt, **kw)
            if "box_text" in r.extra and not getattr(args, "json", False):
                print("box:", r.extra["box_text"])
        elif args.cmd == "exclude":
            from . import roots as R
            r = R.no_root(args.expr, _domain(args.var), args.value, trust=trust, **popt, **kw)
        elif args.cmd == "sos":
            if args.lower:
                r = S.lower_bound(args.goal, args.hyp, gram=args.gram, digits=args.digits,
                                  args=args.args, **kw)
                if "lower" in r.extra and not getattr(args, "json", False):
                    print("lower bound:", r.extra["lower"])
            else:
                r = S.sos(args.goal, args.hyp, native=args.native, args=args.args, gram=args.gram,
                          **kw)
        else:  # pragma: no cover
            return 2
        return _report(r, args)
    except (RealfpError, ValueError, OSError) as e:
        print(f"realfp: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())
