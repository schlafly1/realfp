"""Interval64 result certificates for Lean 4 (realfp.certify, Section 8).

Python evaluates an expression with ``Interval64`` and emits a Lean 4 file that
records the exact IEEE bit patterns of the inputs and result, then proves the
result and optional claim (``hi < 0``, ``lo >= 0``, ``lo > 0``, ``hi <= 0``,
``contains 0``, or comparison against a constant) in Lean:

* ``mode="kernel"`` (default): uses ``Interval64.KF.KI`` and ``decide +kernel``
  (trusts only the Lean kernel).
* ``mode="native"``: uses ``Interval64`` (``Float.ofBits``) and ``native_decide``
  (trusts the Lean compiler and C kernels).

Example::

    from realfp.interval import Interval64 as I, certify

    X, Y, Z = I(1/3), I(1/3), I(1/3)
    R = X + Y + Z - 1
    cert = certify.enclosure(
        expr="x + y + z - 1",
        inputs={"x": X, "y": Y, "z": Z},
        result=R,
        claim="hi < 0",
        mode="kernel",
    )
    cert.write("Thirds.lean")
    res = cert.check()     # res.proved, res.trust, res.axioms
"""
from __future__ import annotations

import ast
import re
from dataclasses import dataclass, field
from typing import Dict, List, Mapping, Optional, Tuple

from .emit import LeanFile
from .interval import Interval64
from .lean import float_bits, ident
from .project import Project
from .result import Result

__all__ = ["EnclosureCertificate", "enclosure"]

_CLAIM_RE = re.compile(
    r"^\s*(?:(lo|hi)\s*(<=|>=|<|>)\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)"
    r"|(contains\s+0))\s*$"
)


def _to_iv(v) -> Interval64:
    if isinstance(v, Interval64):
        return v
    if isinstance(v, tuple) and len(v) == 2:
        return Interval64(v[0], v[1])
    return Interval64(v)


def _eval_ast(node: ast.AST, env: Mapping[str, Interval64], use_inv_div: bool = False) -> Interval64:
    if isinstance(node, ast.Expression):
        return _eval_ast(node.body, env, use_inv_div)
    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool) or not isinstance(node.value, (int, float)):
            raise ValueError(f"unsupported constant {node.value!r}")
        return Interval64(node.value)
    if isinstance(node, ast.Name):
        if node.id not in env:
            raise KeyError(f"unknown variable {node.id!r} (not in inputs)")
        return env[node.id]
    if isinstance(node, ast.UnaryOp):
        v = _eval_ast(node.operand, env, use_inv_div)
        if isinstance(node.op, ast.USub):
            return -v
        if isinstance(node.op, ast.UAdd):
            return +v
        raise ValueError(f"unsupported unary operator {type(node.op).__name__}")
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow):
            if not (isinstance(node.right, ast.Constant) and isinstance(node.right.value, int)
                    and not isinstance(node.right.value, bool) and node.right.value >= 0):
                raise ValueError("power exponent must be a non-negative integer literal")
            return _eval_ast(node.left, env, use_inv_div).pown(node.right.value)
        a = _eval_ast(node.left, env, use_inv_div)
        b = _eval_ast(node.right, env, use_inv_div)
        if isinstance(node.op, ast.Add):
            return a + b
        if isinstance(node.op, ast.Sub):
            return a - b
        if isinstance(node.op, ast.Mult):
            return a * b
        if isinstance(node.op, ast.Div):
            if use_inv_div:
                return a * Interval64(1.0).div_whole(b)
            return a.div_whole(b)
        raise ValueError(f"unsupported binary operator {type(node.op).__name__}")
    if isinstance(node, ast.Call):
        if not isinstance(node.func, ast.Name) or node.keywords:
            raise ValueError("only simple function calls (sqrt, sqr, abs) are supported")
        fn = node.func.id
        if len(node.args) != 1:
            raise ValueError(f"{fn}() expects 1 argument")
        a = _eval_ast(node.args[0], env, use_inv_div)
        if fn == "sqrt":
            return a.sqrt()
        if fn in ("sqr", "square"):
            return a.sqr()
        if fn == "abs":
            return abs(a)
        raise ValueError(f"unsupported function {fn!r} (supported: sqrt, sqr, abs)")
    raise ValueError(f"unsupported expression node {type(node).__name__}")


def _emit_ki(node: ast.AST, var_names: Mapping[str, str]) -> str:
    if isinstance(node, ast.Expression):
        return _emit_ki(node.body, var_names)
    if isinstance(node, ast.Constant):
        iv = Interval64(node.value)
        lb, hb = iv.to_bits()
        return f"(⟨0x{lb:016x}, 0x{hb:016x}⟩ : KI)"
    if isinstance(node, ast.Name):
        return var_names[node.id]
    if isinstance(node, ast.UnaryOp):
        v = _emit_ki(node.operand, var_names)
        if isinstance(node.op, ast.USub):
            return f"(KI.neg {v})"
        return v
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow):
            return f"(KI.pown {_emit_ki(node.left, var_names)} {node.right.value})"
        a = _emit_ki(node.left, var_names)
        b = _emit_ki(node.right, var_names)
        if isinstance(node.op, ast.Add):
            return f"(KI.add {a} {b})"
        if isinstance(node.op, ast.Sub):
            return f"(KI.sub {a} {b})"
        if isinstance(node.op, ast.Mult):
            return f"(KI.mul {a} {b})"
        if isinstance(node.op, ast.Div):
            return f"(KI.mul {a} (KI.inv {b}))"
    if isinstance(node, ast.Call):
        fn = node.func.id
        a = _emit_ki(node.args[0], var_names)
        if fn == "sqrt":
            return f"(KI.sqrt {a})"
        if fn in ("sqr", "square"):
            return f"(KI.square {a})"
        if fn == "abs":
            return f"(KI.abs {a})"
    raise ValueError(f"cannot emit KI for {ast.dump(node)}")


def _emit_iv64(node: ast.AST, var_names: Mapping[str, str]) -> str:
    if isinstance(node, ast.Expression):
        return _emit_iv64(node.body, var_names)
    if isinstance(node, ast.Constant):
        iv = Interval64(node.value)
        lb, hb = iv.to_bits()
        return f"(⟨Float.ofBits 0x{lb:016x}, Float.ofBits 0x{hb:016x}⟩ : Interval64)"
    if isinstance(node, ast.Name):
        return var_names[node.id]
    if isinstance(node, ast.UnaryOp):
        v = _emit_iv64(node.operand, var_names)
        if isinstance(node.op, ast.USub):
            return f"(Interval64.neg {v})"
        return v
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow):
            return f"(Interval64.pown {_emit_iv64(node.left, var_names)} {node.right.value})"
        a = _emit_iv64(node.left, var_names)
        b = _emit_iv64(node.right, var_names)
        if isinstance(node.op, ast.Add):
            return f"(Interval64.add {a} {b})"
        if isinstance(node.op, ast.Sub):
            return f"(Interval64.sub {a} {b})"
        if isinstance(node.op, ast.Mult):
            return f"(Interval64.mul {a} {b})"
        if isinstance(node.op, ast.Div):
            return f"(Interval64.div {a} {b})"
    if isinstance(node, ast.Call):
        fn = node.func.id
        a = _emit_iv64(node.args[0], var_names)
        if fn == "sqrt":
            return f"(Interval64.sqrt {a})"
        if fn in ("sqr", "square"):
            return f"(Interval64.square {a})"
        if fn == "abs":
            return f"(Interval64.abs {a})"
    raise ValueError(f"cannot emit Interval64 for {ast.dump(node)}")


def _parse_claim(claim: str) -> Tuple[str, str, Optional[float]]:
    m = _CLAIM_RE.match(claim)
    if not m:
        raise ValueError(
            f"unsupported claim {claim!r}; expected e.g. 'hi < 0', 'lo >= 0', 'lo > 0', "
            "'hi <= 0', 'contains 0', or 'lo >= <number>'"
        )
    if m.group(4):
        return ("contains0", "", None)
    return (m.group(1), m.group(2), float(m.group(3)))


def _claim_ki_expr(var: str, claim: str) -> str:
    kind, op, val = _parse_claim(claim)
    if kind == "contains0":
        return f"KI.containsZero {var} = true"
    cbits = float_bits(val)
    end = f"{var}.{kind}"
    if op == "<":
        return f"Interval64.KF.lt {end} 0x{cbits:016x} = true"
    if op == "<=":
        return f"Interval64.KF.le {end} 0x{cbits:016x} = true"
    if op == ">":
        return f"Interval64.KF.lt 0x{cbits:016x} {end} = true"
    return f"Interval64.KF.le 0x{cbits:016x} {end} = true"


def _claim_iv64_expr(var: str, claim: str) -> str:
    kind, op, val = _parse_claim(claim)
    if kind == "contains0":
        return f"Interval64.containsZero {var} = true"
    cbits = float_bits(val)
    end = f"{var}.{kind}"
    c = f"(Float.ofBits 0x{cbits:016x})"
    if op == "<":
        return f"decide ({end} < {c}) = true"
    if op == "<=":
        return f"decide ({end} ≤ {c}) = true"
    if op == ">":
        return f"decide ({c} < {end}) = true"
    return f"decide ({c} ≤ {end}) = true"


@dataclass
class EnclosureCertificate(LeanFile):
    """Result certificate returned by :func:`enclosure`.

    Subclasses :class:`~realfp.emit.LeanFile`, adding :meth:`check` as an alias for
    :meth:`~realfp.emit.LeanFile.prove` (matching Section 8 of the API spec).
    """
    result: Interval64 = field(default_factory=Interval64.invalid)
    mode: str = "kernel"
    claim: Optional[str] = None

    def check(self, project: Optional[Project] = None, timeout: Optional[float] = None) -> Result:
        """Verify the certificate with Lean and return a :class:`~realfp.result.Result`."""
        return self.prove(project=project, timeout=timeout)


def enclosure(
    expr: str,
    inputs: Mapping[str, object],
    result: Optional[Interval64] = None,
    *,
    claim: Optional[str] = None,
    mode: str = "kernel",
    name: str = "EnclosureCert",
) -> EnclosureCertificate:
    """Build a Lean 4 result certificate for an Interval64 expression.

    Args:
        expr: Python arithmetic expression over ``inputs`` (``+ - * / **n sqrt sqr abs``).
        inputs: mapping from variable name to ``Interval64`` (or float/int/Fraction/str/(lo,hi)).
        result: expected ``Interval64`` enclosure (if omitted, computed automatically).
        claim: optional property to certify on the result (e.g. ``"hi < 0"``, ``"lo >= 0"``,
            ``"lo > 0"``, ``"hi <= 0"``, ``"contains 0"``, or ``"lo >= 1.5"``).
        mode: ``"kernel"`` (uses ``Interval64.KF.KI`` + ``decide +kernel``, kernel-only trust)
            or ``"native"`` (uses ``Interval64`` + ``native_decide``).
        name: Lean namespace / file stem.
    """
    if mode not in ("kernel", "native"):
        raise ValueError(f"mode must be 'kernel' or 'native', got {mode!r}")
    tree = ast.parse(expr, mode="eval")
    iv_inputs: Dict[str, Interval64] = {k: _to_iv(v) for k, v in inputs.items()}
    computed = _eval_ast(tree, iv_inputs, use_inv_div=(mode == "kernel"))
    expected = computed if result is None else _to_iv(result)
    ns = ident(name, "EnclosureCert")
    var_map = {k: ident(f"v_{k}", "v") for k in iv_inputs}
    rb_lo, rb_hi = expected.to_bits()

    lines: List[str] = [f"-- Generated by realfp.certify.enclosure (mode={mode})"]
    decls: List[str] = []

    if mode == "kernel":
        lines += [
            "import Interval64.Kernel.Interval",
            "",
            f"namespace {ns}",
            "open Interval64.KF",
            "",
        ]
        for k, iv in iv_inputs.items():
            lb, hb = iv.to_bits()
            lines.append(f"def {var_map[k]} : KI := ⟨0x{lb:016x}, 0x{hb:016x}⟩")
        lean_expr = _emit_ki(tree, var_map)
        lines += [
            f"def evalResult : KI := {lean_expr}",
            f"def expectedResult : KI := ⟨0x{rb_lo:016x}, 0x{rb_hi:016x}⟩",
            "",
            "theorem result_eq : (evalResult == expectedResult) = true := by decide +kernel",
        ]
        decls.append(f"{ns}.result_eq")
        if claim is not None:
            c_prop = _claim_ki_expr("evalResult", claim)
            lines.append(f"theorem claim_holds : {c_prop} := by decide +kernel")
            decls.append(f"{ns}.claim_holds")
        lines += ["", f"end {ns}", ""]
    else:
        lines += [
            "import Interval64.Ops",
            "",
            f"namespace {ns}",
            "",
        ]
        for k, iv in iv_inputs.items():
            lb, hb = iv.to_bits()
            lines.append(
                f"def {var_map[k]} : Interval64 := ⟨Float.ofBits 0x{lb:016x}, Float.ofBits 0x{hb:016x}⟩"
            )
        lean_expr = _emit_iv64(tree, var_map)
        lines += [
            f"def evalResult : Interval64 := {lean_expr}",
            f"def expectedResult : Interval64 := ⟨Float.ofBits 0x{rb_lo:016x}, Float.ofBits 0x{rb_hi:016x}⟩",
            "",
            "theorem result_eq : (evalResult == expectedResult) = true := by native_decide",
        ]
        decls.append(f"{ns}.result_eq")
        if claim is not None:
            c_prop = _claim_iv64_expr("evalResult", claim)
            lines.append(f"theorem claim_holds : {c_prop} := by native_decide")
            decls.append(f"{ns}.claim_holds")
        lines += ["", f"end {ns}", ""]

    stmt = f"{expr} -> {expected}" + (f" ({claim})" if claim else "")
    return EnclosureCertificate(
        name=ns,
        source="\n".join(lines),
        declarations=decls,
        native=(mode == "native"),
        statement=stmt,
        meta={"expr": expr, "mode": mode, "claim": claim, "computed_bits": computed.to_bits(),
              "expected_bits": expected.to_bits()},
        result=expected,
        mode=mode,
        claim=claim,
    )
