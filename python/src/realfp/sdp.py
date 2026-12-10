"""Semidefinite programs: build the data in Python, find a dual certificate, re-check it, and get
Lean to prove the bound (``realfp_sdp``, ``docs/SDP.md``).

For ``max ⟨C, X⟩`` over real symmetric ``X ⪰ 0`` with ``⟨Aᵢ, X⟩ = bᵢ`` (or ``≤``), a certificate
is the multipliers ``y`` and a number ``λ`` with ``Z − λI ≻ 0`` for ``Z = Σ yᵢAᵢ − C`` (and, when
``λ < 0``, weights ``μ`` with ``Σ μᵢAᵢ = I``).  The search (cvxpy + Clarabel) is untrusted; the
Python re-check is exact rational arithmetic; Lean proves the bound.

Example::

    import realfp
    sdp = realfp.SDP.maxcut(5, [(i, (i + 1) % 5) for i in range(5)])   # Goemans–Williamson, C5
    cert = sdp.certificate()                  # float (binary64) certificate; exact=True for ℚ
    cert.bound                                # Fraction, a decimal just above 4.52254...
    sdp.verify(cert).ok
    print(sdp.lean(cert))                     # ready-to-paste Lean theorem
    sdp.prove(cert).proved                    # Lean (native_decide for floats)
"""
from __future__ import annotations

import time
from dataclasses import dataclass
from fractions import Fraction
from typing import List, Optional, Sequence, Tuple, Union

from ._search import load_tool, run_tool, tool_error
from .emit import LeanFile, default_project, need_mathlib
from .lean import ident, lean_string, rat, to_fraction
from .lp import Check, _check_sense, _fmt, _num
from .project import Project, RealfpError
from .result import Result

Ent = Tuple[int, int, Fraction]


def _entries(M, ld: Optional[int] = None) -> List[Ent]:
    """Entries ``(p, q, v)`` (``p ≤ q``) of a symmetric matrix (dense or scipy sparse); an exact
    symmetry check."""
    if hasattr(M, "tocoo"):
        coo = M.tocoo()
        pairs = [(int(i), int(j), _num(v, ld)) for i, j, v in zip(coo.row, coo.col, coo.data)]
    else:
        pairs = [(i, j, _num(v, ld)) for i, row in enumerate(M) for j, v in enumerate(row) if v != 0]
    d = {}
    for i, j, v in pairs:
        d[(i, j)] = d.get((i, j), Fraction(0)) + v
    out = []
    for (i, j), v in sorted(d.items()):
        if d.get((j, i), Fraction(0)) != v:
            raise ValueError(f"matrix is not exactly symmetric at ({i}, {j})")
        if i <= j and v:
            out.append((i, j, v))
    return out


def _ents_text(es: Sequence[Ent]) -> str:
    return " ".join(f"{p}:{q}:{_fmt(v)}" for p, q, v in es)


@dataclass
class SDPCertificate:
    """``kind`` is ``"float"`` (``realfp-sdpf-cert 1``: binary64 hex) or ``"exact"``
    (``realfp-sdp-cert 1``: rationals).  ``bound``: ≥ the maximum (``sense="le"``), ≤ the minimum
    (``"ge"``), ``0`` (``"inf"``)."""
    sense: str
    kind: str
    text: str
    bound: Fraction
    seconds: float = 0.0
    stderr: str = ""


class SDP:
    """``max ⟨C, X⟩`` s.t. ``⟨Aᵢ, X⟩ (= | ≤) bᵢ``, ``X ⪰ 0``, ``X`` real symmetric ``n × n``
    (``realfp-sdp-data 1``).

    Low-level constructor: ``SDP(n, obj, rows)`` with ``obj`` a list of ``(p, q, v)`` meaning
    ``C[p,q] = C[q,p] = v`` and ``rows`` a list of ``(kind, rhs, entries)``, ``kind`` in
    ``"eq"``, ``"le"``, ``"ge"`` (a ``ge`` row is stored negated as ``le``).  Usually use
    :meth:`from_matrices`, :meth:`maxcut` or :meth:`theta`."""

    def __init__(self, n: int, obj: Sequence[Tuple[int, int, object]],
                 rows: Sequence[Tuple[str, object, Sequence[Tuple[int, int, object]]]] = ()):
        self.n = int(n)
        self.obj: List[Ent] = [(int(p), int(q), to_fraction(v)) for p, q, v in obj]
        self.rows: List[Tuple[str, Fraction, List[Ent]]] = []
        for kind, b, es in rows:
            es2 = [(int(p), int(q), to_fraction(v)) for p, q, v in es]
            b2 = to_fraction(b)
            if kind == "ge":
                kind, b2, es2 = "le", -b2, [(p, q, -v) for p, q, v in es2]
            if kind not in ("eq", "le"):
                raise ValueError("row kind must be 'eq', 'le' or 'ge'")
            self.rows.append((kind, b2, es2))
        for _, _, es in self.rows + [("", 0, self.obj)]:
            for p, q, _ in es:
                if not (0 <= p < self.n and 0 <= q < self.n):
                    raise ValueError(f"entry ({p}, {q}) outside 0..{self.n - 1}")

    @classmethod
    def from_matrices(cls, C, A: Sequence, b: Sequence, kinds: Union[str, Sequence[str]] = "eq",
                      limit_denominator: Optional[int] = None) -> "SDP":
        """From symmetric matrices (numpy, nested lists or scipy sparse): objective ``C``,
        constraint matrices ``A[i]``, right sides ``b[i]``, ``kinds`` ``"eq"|"le"|"ge"`` (one
        for all, or one per row).  Floats are used with their exact binary value unless
        ``limit_denominator`` is given."""
        n = C.shape[0] if hasattr(C, "shape") else len(C)
        ks = [kinds] * len(A) if isinstance(kinds, str) else list(kinds)
        if not (len(A) == len(b) == len(ks)):
            raise ValueError("A, b and kinds must have the same length")
        rows = [(k, _num(bb, limit_denominator), _entries(M, limit_denominator))
                for k, M, bb in zip(ks, A, b)]
        return cls(n, _entries(C, limit_denominator), rows)

    @classmethod
    def maxcut(cls, n: int, edges: Sequence[Tuple[int, int]]) -> "SDP":
        """Goemans–Williamson relaxation: ``max ¼⟨L, X⟩``, ``Xᵢᵢ = 1`` (same data as Lean's
        ``RealFP.SDP.maxcut``)."""
        deg = [0] * n
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        obj = [(i, i, Fraction(deg[i], 4)) for i in range(n) if deg[i]]
        obj += [(a, b, Fraction(-1, 4)) for a, b in edges]
        return cls(n, obj, [("eq", 1, [(i, i, 1)]) for i in range(n)])

    @classmethod
    def theta(cls, n: int, edges: Sequence[Tuple[int, int]]) -> "SDP":
        """Lovász theta: ``max ⟨J, X⟩``, ``tr X = 1``, ``Xₐᵦ = 0`` on edges (as Lean's
        ``RealFP.SDP.theta``)."""
        J = [(j, i, 1) for i in range(n) for j in range(i + 1)]
        rows = [("eq", 1, [(i, i, 1) for i in range(n)])] + [("eq", 0, [(a, b, 1)]) for a, b in edges]
        return cls(n, J, rows)

    @classmethod
    def from_text(cls, text: str) -> "SDP":
        """From ``realfp-sdp-data 1`` text (the format of :meth:`to_text`)."""
        n, obj, rows = load_tool("sdp").parse(text)
        return cls(n, obj, rows)

    @classmethod
    def from_file(cls, path) -> "SDP":
        from pathlib import Path
        return cls.from_text(Path(path).read_text(encoding="utf-8"))

    # ---- data ---------------------------------------------------------------------------
    @property
    def m(self) -> int:
        return len(self.rows)

    @property
    def nnz(self) -> int:
        return len(self.obj) + sum(len(e) for _, _, e in self.rows)

    def to_text(self) -> str:
        """``realfp-sdp-data 1`` text (what ``RealFP.SDP.parse`` reads)."""
        out = ["realfp-sdp-data 1", f"size {self.n}", f"obj {_ents_text(self.obj)}"]
        for k, b, es in self.rows:
            out.append(f"row {k} {_fmt(b)} {_ents_text(es)}")
        return "\n".join(out) + "\n"

    def write(self, path) -> str:
        from pathlib import Path
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(self.to_text(), encoding="utf-8", newline="\n")
        return str(p)

    # ---- search and re-check ---------------------------------------------------------
    def certificate(self, sense: str = "le", exact: bool = False, project: Optional[Project] = None,
                    timeout: Optional[float] = 600) -> SDPCertificate:
        """Find a certificate (untrusted; cvxpy + Clarabel).  ``exact=True`` gives rationals
        (kernel-checkable, ``n`` up to about 10); the default binary64 certificate scales to
        ``n`` in the hundreds.  Raises :class:`~realfp.RealfpError` when none is found."""
        _check_sense(sense)
        t0 = time.time()
        rc, out, err = run_tool("sdp", ["--sense", sense] + (["--exact"] if exact else []),
                                self.to_text(), project, timeout)
        if rc != 0:
            raise RealfpError("no SDP certificate: " + tool_error("sdp", err))
        bound = Fraction(0)
        for l in out.splitlines():
            w = l.split()
            if len(w) == 2 and w[0] == "bound":
                bound = Fraction(w[1])
        return SDPCertificate(sense, "exact" if exact else "float", out, bound, time.time() - t0, err)

    def verify(self, cert: Union[SDPCertificate, str], bound=None, sense: Optional[str] = None,
               max_n: int = 80, project: Optional[Project] = None) -> Check:
        """Re-check the certificate here in exact rational arithmetic (exact ``LDLᵀ`` of
        ``Z − λI``, exact ``μ`` test, exact bound; no rounding).  A pre-check; Lean is the judge.
        Skipped (``ok`` False, reason says so) above ``max_n`` (cost grows like ``n³`` big
        rationals; about 20 s at ``n = 100``)."""
        tool = load_tool("sdp", project)
        text = cert.text if isinstance(cert, SDPCertificate) else cert
        sense = sense or (cert.sense if isinstance(cert, SDPCertificate) else None)
        r = tool.verify(self.to_text(), text, sense, None if bound is None else _num(bound), max_n=max_n)
        return Check(bool(r["ok"]), None if r["bound"] is None else float(r["bound"]), r["reason"])

    # ---- Lean ---------------------------------------------------------------------------
    def literal(self) -> str:
        """The data as a Lean structure literal (the kernel can evaluate it, unlike ``parse`` of
        a string, so exact certificates check by ``decide +kernel``)."""
        def q(v: Fraction) -> str:
            return rat(v)
        def ents(es):
            return "[" + ", ".join(f"({p}, {qq}, {q(v)})" for p, qq, v in es) + "]"
        return ("\n  { n := %d, obj := %s,\n    rows := #[%s],\n    rhs := #[%s],\n    isEq := #[%s] }" % (
            self.n, ents(self.obj), ", ".join(ents(es) for _, _, es in self.rows),
            ", ".join(q(b) for _, b, _ in self.rows),
            ", ".join("true" if k == "eq" else "false" for k, _, _ in self.rows)))

    def statement(self, sense: str, bound=None, name: str = "D") -> str:
        _check_sense(sense)
        if sense == "inf":
            return f"¬ ∃ X : {name}.Mat, X.PosSemidef ∧ {name}.feasible X"
        v = f"({rat(bound)} : ℝ)"
        rel = f"{name}.objVal X ≤ {v}" if sense == "le" else f"{v} ≤ {name}.objVal X"
        return f"∀ X : {name}.Mat, X.PosSemidef → {name}.feasible X → {rel}"

    def lean(self, cert: Union[SDPCertificate, str, None] = None, name: str = "sdp1",
             sense: Optional[str] = None, bound=None, data: str = "auto",
             data_file: Optional[str] = None, project: Optional[Project] = None) -> str:
        """A complete Lean file: the data, the theorem and ``realfp_sdp (cert := …)``.
        ``data``: ``"auto"`` (structure literal for an exact certificate, ``parse`` of a string for
        a float one), ``"literal"``, ``"inline"`` or ``"file"`` (``include_str data_file``)."""
        if cert is None:
            cert = self.certificate(sense or "le", project=project)
        text = cert.text if isinstance(cert, SDPCertificate) else cert
        kind = cert.kind if isinstance(cert, SDPCertificate) else ("float" if "realfp-sdpf-cert" in text else "exact")
        sense = sense or (cert.sense if isinstance(cert, SDPCertificate) else _sense_of(text))
        if bound is None and sense != "inf":
            bound = cert.bound if isinstance(cert, SDPCertificate) else _bound_of(text)
        mode = ("literal" if kind == "exact" else "inline") if data == "auto" else data
        if mode == "literal":
            d = self.literal()
        elif mode == "inline":
            d = f"parse {lean_string(self.to_text())}"
        elif mode == "file":
            d = f"parse (include_str {lean_string(data_file or 'problem.sdp')})"
        else:
            raise ValueError("data must be 'auto', 'literal', 'inline' or 'file'")
        ns = ident(name)
        return (f"import RealFPMathlib\n\nopen RealFP.SDP\n\nnamespace RealfpGen.{ns}\n\n"
                f"def D : RatSDP :={d if d.startswith(chr(10)) else ' ' + d}\n\n"
                f"theorem claim : {self.statement(sense, bound)} := by\n"
                f"  realfp_sdp (cert := {lean_string(text)})\n\nend RealfpGen.{ns}\n")

    def prove(self, cert: Union[SDPCertificate, str, None] = None, name: str = "sdp1",
              sense: Optional[str] = None, bound=None, project: Optional[Project] = None,
              timeout: Optional[float] = None, precheck: bool = True, max_n: int = 80) -> Result:
        """Ask Lean to prove the bound: ``decide +kernel`` for an exact certificate
        (``trust == "kernel"``), ``native_decide`` for a float one (``"native"``).  ``precheck``:
        refuse early when :meth:`verify` rejects (not when it is skipped for size)."""
        proj = project or default_project()
        need_mathlib(proj)
        if cert is None:
            cert = self.certificate(sense or "le", project=proj)
        c = cert if isinstance(cert, SDPCertificate) else None
        text = c.text if c else cert
        sense = sense or (c.sense if c else _sense_of(text))
        native = ("realfp-sdpf-cert" in text)
        if precheck:
            tool = load_tool("sdp", proj)
            chk = tool.verify(self.to_text(), text, sense, None if bound is None else _num(bound), max_n=max_n)
            if not chk["ok"] and not chk.get("skipped"):
                r = Result(proved=False, reason="Python re-check of the certificate failed: " + chk["reason"])
                r.extra["certificate"] = text
                return r
        src = self.lean(cert, name, sense, bound, project=proj)
        ns = ident(name)
        f = LeanFile(name=f"Sdp_{ns}", source=src, declarations=[f"RealfpGen.{ns}.claim"], native=native,
                     statement=f"SDP (n = {self.n}, {self.m} rows) bound, sense {sense}")
        r = f.prove(proj, timeout)
        r.statement = f.statement
        r.extra["certificate"] = text
        r.extra["lean"] = src
        return r


def _sense_of(text: str) -> str:
    for l in text.splitlines():
        w = l.split()
        if len(w) == 2 and w[0] == "sense":
            return w[1]
    return "le"


def _bound_of(text: str) -> Fraction:
    for l in text.splitlines():
        w = l.split()
        if len(w) == 2 and w[0] == "bound":
            return Fraction(w[1])
    raise ValueError("the certificate has no `bound` line: pass bound=")


BEnt = Tuple[int, int, int, Fraction]


class BlockSDP:
    """A block-diagonal SDP: ``max Σₖ ⟨Cₖ, Xₖ⟩`` s.t. ``Σₖ ⟨(Aᵢ)ₖ, Xₖ⟩ (= | ≤) bᵢ``, every
    ``Xₖ ⪰ 0`` (``Xₖ`` real symmetric ``nₖ × nₖ``; a ``1 × 1`` block is a nonnegative scalar).
    Lean: ``RatBSDP`` and ``realfp_sdp`` (checked block by block, ``docs/SDP.md``).

    Low-level constructor: ``BlockSDP(sizes, obj, rows)`` with entries ``(k, p, q, v)`` (block
    ``k``: ``M[p,q] = M[q,p] = v``) and rows ``(kind, rhs, entries)``.  Usually use
    :meth:`from_blocks` or :meth:`from_sdp`.

    Example::

        import realfp
        B = realfp.BlockSDP.from_blocks(
            [[[0, 1], [1, 0]], [[0.5]]],              # C₀ (2×2), C₁ (1×1)
            [[[[1, 0], [0, 1]], [[1]]]], [1], "eq")    # tr X₀ + X₁ = 1
        cert = B.certificate()                         # bound ≈ 1
        B.prove(cert).proved
    """

    def __init__(self, sizes: Sequence[int], obj: Sequence[Tuple[int, int, int, object]],
                 rows: Sequence[Tuple[str, object, Sequence[Tuple[int, int, int, object]]]] = ()):
        self.sizes = [int(n) for n in sizes]
        if not self.sizes:
            raise ValueError("a block SDP needs at least one block")
        self.obj: List[BEnt] = [(int(k), int(p), int(q), to_fraction(v)) for k, p, q, v in obj]
        self.rows: List[Tuple[str, Fraction, List[BEnt]]] = []
        for kind, b, es in rows:
            es2 = [(int(k), int(p), int(q), to_fraction(v)) for k, p, q, v in es]
            b2 = to_fraction(b)
            if kind == "ge":
                kind, b2, es2 = "le", -b2, [(k, p, q, -v) for k, p, q, v in es2]
            if kind not in ("eq", "le"):
                raise ValueError("row kind must be 'eq', 'le' or 'ge'")
            self.rows.append((kind, b2, es2))
        for _, _, es in self.rows + [("", 0, self.obj)]:
            for k, p, q, _ in es:
                if not (0 <= k < len(self.sizes) and 0 <= p < self.sizes[k] and 0 <= q < self.sizes[k]):
                    raise ValueError(f"entry ({k}, {p}, {q}) outside the blocks {self.sizes}")

    @classmethod
    def from_blocks(cls, C: Sequence, A: Sequence[Sequence], b: Sequence,
                    kinds: Union[str, Sequence[str]] = "eq", limit_denominator: Optional[int] = None,
                    sizes: Optional[Sequence[int]] = None) -> "BlockSDP":
        """From per-block symmetric matrices: ``C[k]`` the objective blocks, ``A[i][k]`` block
        ``k`` of constraint ``i`` (``None`` for a zero block), right sides ``b[i]``, ``kinds``.
        ``sizes`` is needed only when some ``C[k]`` is ``None``."""
        def size(M):
            return M.shape[0] if hasattr(M, "shape") else len(M)
        if sizes is None:
            sizes = [size(M) for M in C]
        ks = [kinds] * len(A) if isinstance(kinds, str) else list(kinds)
        if not (len(A) == len(b) == len(ks)):
            raise ValueError("A, b and kinds must have the same length")
        def ents(blocks):
            out = []
            for k, M in enumerate(blocks):
                if M is None:
                    continue
                out += [(k, p, q, v) for p, q, v in _entries(M, limit_denominator)]
            return out
        rows = [(kd, _num(bb, limit_denominator), ents(Ai)) for kd, Ai, bb in zip(ks, A, b)]
        return cls(sizes, ents(C), rows)

    @classmethod
    def from_sdp(cls, sdp: "SDP") -> "BlockSDP":
        """A single-block :class:`SDP` as a block SDP with one block."""
        return cls([sdp.n], [(0, p, q, v) for p, q, v in sdp.obj],
                   [(k, b, [(0, p, q, v) for p, q, v in es]) for k, b, es in sdp.rows])

    @classmethod
    def from_text(cls, text: str) -> "BlockSDP":
        """From ``realfp-sdp-data 1`` text (``blocks`` or ``size``)."""
        sizes, obj, rows = load_tool("sdp").parse_blocks(text)
        return cls(sizes, obj, rows)

    @classmethod
    def from_file(cls, path) -> "BlockSDP":
        from pathlib import Path
        return cls.from_text(Path(path).read_text(encoding="utf-8"))

    @property
    def m(self) -> int:
        return len(self.rows)

    def to_text(self) -> str:
        """``realfp-sdp-data 1`` text with a ``blocks`` line (what ``RealFP.SDP.parseB`` reads)."""
        def et(es):
            return " ".join(f"{k}:{p}:{q}:{_fmt(v)}" for k, p, q, v in es)
        out = ["realfp-sdp-data 1", "blocks " + " ".join(map(str, self.sizes)), f"obj {et(self.obj)}"]
        for k, b, es in self.rows:
            out.append(f"row {k} {_fmt(b)} {et(es)}")
        return "\n".join(out) + "\n"

    def write(self, path) -> str:
        from pathlib import Path
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(self.to_text(), encoding="utf-8", newline="\n")
        return str(p)

    certificate = SDP.certificate
    verify = SDP.verify

    def literal(self) -> str:
        """The data as a Lean ``RatBSDP`` structure literal (kernel-evaluable)."""
        def ents(es):
            return "[" + ", ".join(f"({k}, {p}, {q}, {rat(v)})" for k, p, q, v in es) + "]"
        return ("\n  { sizes := #[%s], obj := %s,\n    rows := #[%s],\n    rhs := #[%s],\n    isEq := #[%s] }" % (
            ", ".join(map(str, self.sizes)), ents(self.obj), ", ".join(ents(es) for _, _, es in self.rows),
            ", ".join(rat(b) for _, b, _ in self.rows),
            ", ".join("true" if k == "eq" else "false" for k, _, _ in self.rows)))

    def statement(self, sense: str, bound=None, name: str = "D") -> str:
        _check_sense(sense)
        psd = "(∀ k, (X k).PosSemidef)"
        if sense == "inf":
            return f"¬ ∃ X : {name}.Mat, {psd} ∧ {name}.feasible X"
        v = f"({rat(bound)} : ℝ)"
        rel = f"{name}.objVal X ≤ {v}" if sense == "le" else f"{v} ≤ {name}.objVal X"
        return f"∀ X : {name}.Mat, {psd} → {name}.feasible X → {rel}"

    def lean(self, cert=None, name: str = "bsdp1", sense: Optional[str] = None, bound=None,
             data: str = "auto", data_file: Optional[str] = None,
             project: Optional[Project] = None) -> str:
        """A complete Lean file (as :meth:`SDP.lean`, with ``RatBSDP`` / ``parseB``)."""
        if cert is None:
            cert = self.certificate(sense or "le", project=project)
        text = cert.text if isinstance(cert, SDPCertificate) else cert
        kind = cert.kind if isinstance(cert, SDPCertificate) else ("float" if "realfp-sdpf-cert" in text else "exact")
        sense = sense or (cert.sense if isinstance(cert, SDPCertificate) else _sense_of(text))
        if bound is None and sense != "inf":
            bound = cert.bound if isinstance(cert, SDPCertificate) else _bound_of(text)
        mode = ("literal" if kind == "exact" else "inline") if data == "auto" else data
        if mode == "literal":
            d = self.literal()
        elif mode == "inline":
            d = f"parseB {lean_string(self.to_text())}"
        elif mode == "file":
            d = f"parseB (include_str {lean_string(data_file or 'problem.sdp')})"
        else:
            raise ValueError("data must be 'auto', 'literal', 'inline' or 'file'")
        ns = ident(name)
        return (f"import RealFPMathlib\n\nopen RealFP.SDP\n\nnamespace RealfpGen.{ns}\n\n"
                f"def D : RatBSDP :={d if d.startswith(chr(10)) else ' ' + d}\n\n"
                f"theorem claim : {self.statement(sense, bound)} := by\n"
                f"  realfp_sdp (cert := {lean_string(text)})\n\nend RealfpGen.{ns}\n")

    def prove(self, cert=None, name: str = "bsdp1", sense: Optional[str] = None, bound=None,
              project: Optional[Project] = None, timeout: Optional[float] = None,
              precheck: bool = True, max_n: int = 80) -> Result:
        """Ask Lean to prove the bound (as :meth:`SDP.prove`)."""
        proj = project or default_project()
        need_mathlib(proj)
        if cert is None:
            cert = self.certificate(sense or "le", project=proj)
        c = cert if isinstance(cert, SDPCertificate) else None
        text = c.text if c else cert
        sense = sense or (c.sense if c else _sense_of(text))
        native = ("realfp-sdpf-cert" in text)
        if precheck:
            tool = load_tool("sdp", proj)
            chk = tool.verify(self.to_text(), text, sense, None if bound is None else _num(bound), max_n=max_n)
            if not chk["ok"] and not chk.get("skipped"):
                r = Result(proved=False, reason="Python re-check of the certificate failed: " + chk["reason"])
                r.extra["certificate"] = text
                return r
        src = self.lean(cert, name, sense, bound, project=proj)
        ns = ident(name)
        f = LeanFile(name=f"Bsdp_{ns}", source=src, declarations=[f"RealfpGen.{ns}.claim"], native=native,
                     statement=f"block SDP (blocks {self.sizes}, {self.m} rows) bound, sense {sense}")
        r = f.prove(proj, timeout)
        r.statement = f.statement
        r.extra["certificate"] = text
        r.extra["lean"] = src
        return r
