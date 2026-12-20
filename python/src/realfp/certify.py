"""Interval64 result and trace certificates for Lean 4 (realfp.certify, Section 8).

Two certificate styles are supported:

1. **Result certificates** (:func:`enclosure`): Python evaluates an expression with
   ``Interval64`` and emits a Lean 4 file recording the exact IEEE bit patterns of the
   inputs and result, proving ``result_eq`` and an optional ``claim_holds``.  Passing
   ``lift_real=True`` also emits ``real_enclosure`` (and ``real_claim`` for zero-bound
   claims), lifting the interval result to a theorem over ``ℝ`` via ``RealFPMathlib``.

2. **Trace / tape certificates** (:func:`trace` / :func:`tape`): Python records every
   intermediate interval of a computation via :class:`TraceRecorder`.  Lean checks each
   step individually against its recorded bit pattern (avoiding exponential re-evaluation
   of shared subexpressions) and, when ``lift_real=True``, chains enclosure theorems
   linearly along the trace to prove ``real_enclosure`` and ``real_claim`` over ``ℝ``.

Trust modes:

* ``mode="kernel"`` (default): uses ``Interval64.KF.KI`` and ``decide +kernel``
  (trusts only the Lean kernel).
* ``mode="native"``: uses ``Interval64`` (``Float.ofBits``) and ``native_decide``
  (trusts the Lean compiler and C kernels).
"""
from __future__ import annotations

import ast
import re
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Mapping, Optional, Tuple, Union

from .emit import LeanFile
from .interval import Interval64
from .lean import float_bits, ident
from .project import Project
from .result import Result

__all__ = [
    "EnclosureCertificate",
    "TraceCertificate",
    "TraceRecorder",
    "TracedInterval",
    "enclosure",
    "trace",
    "tape",
]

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


def _rat_lean(val: Union[int, float, Fraction]) -> str:
    q = Fraction(val)
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"(({q.numerator} : ℚ) / ({q.denominator} : ℚ))"


def _real_const_lean(val: Union[int, float, Fraction]) -> str:
    q = Fraction(val)
    if q.denominator == 1:
        return f"({q.numerator} : ℝ)"
    return f"(({q.numerator} : ℝ) / ({q.denominator} : ℝ))"


def _eval_ast(node: ast.AST, env: Mapping[str, Interval64]) -> Interval64:
    if isinstance(node, ast.Expression):
        return _eval_ast(node.body, env)
    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool) or not isinstance(node.value, (int, float)):
            raise ValueError(f"unsupported constant {node.value!r}")
        return Interval64(node.value)
    if isinstance(node, ast.Name):
        if node.id not in env:
            raise KeyError(f"unknown variable {node.id!r} (not in inputs)")
        return env[node.id]
    if isinstance(node, ast.UnaryOp):
        v = _eval_ast(node.operand, env)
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
            return _eval_ast(node.left, env).pown(node.right.value)
        a = _eval_ast(node.left, env)
        b = _eval_ast(node.right, env)
        if isinstance(node.op, ast.Add):
            return a + b
        if isinstance(node.op, ast.Sub):
            return a - b
        if isinstance(node.op, ast.Mult):
            return a * b
        if isinstance(node.op, ast.Div):
            return a / b
        raise ValueError(f"unsupported binary operator {type(node.op).__name__}")
    if isinstance(node, ast.Call):
        if not isinstance(node.func, ast.Name) or node.keywords:
            raise ValueError("only simple function calls (sqrt, sqr, abs) are supported")
        fn = node.func.id
        if len(node.args) != 1:
            raise ValueError(f"{fn}() expects 1 argument")
        a = _eval_ast(node.args[0], env)
        if fn == "sqrt":
            return a.sqrt()
        if fn in ("sqr", "square"):
            return a.sqr()
        if fn == "abs":
            return a.abs()
        raise ValueError(f"unsupported function {fn!r}; supported: sqrt, sqr, abs")
    raise ValueError(f"unsupported expression syntax {type(node).__name__}")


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
            return f"(KI.div {a} {b})"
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


def _emit_real(node: ast.AST, rvar_names: Mapping[str, str]) -> str:
    if isinstance(node, ast.Expression):
        return _emit_real(node.body, rvar_names)
    if isinstance(node, ast.Constant):
        return _real_const_lean(node.value)
    if isinstance(node, ast.Name):
        return rvar_names[node.id]
    if isinstance(node, ast.UnaryOp):
        v = _emit_real(node.operand, rvar_names)
        if isinstance(node.op, ast.USub):
            return f"(-{v})"
        return v
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow):
            return f"({_emit_real(node.left, rvar_names)} ^ {node.right.value})"
        a = _emit_real(node.left, rvar_names)
        b = _emit_real(node.right, rvar_names)
        if isinstance(node.op, ast.Add):
            return f"({a} + {b})"
        if isinstance(node.op, ast.Sub):
            return f"({a} - {b})"
        if isinstance(node.op, ast.Mult):
            return f"({a} * {b})"
        if isinstance(node.op, ast.Div):
            return f"({a} / {b})"
    if isinstance(node, ast.Call):
        fn = node.func.id
        a = _emit_real(node.args[0], rvar_names)
        if fn == "sqrt":
            return f"(Real.sqrt {a})"
        if fn in ("sqr", "square"):
            return f"({a} ^ 2)"
        if fn == "abs":
            return f"|{a}|"
    raise ValueError(f"cannot emit real expression for {ast.dump(node)}")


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


def _emit_real_claim_lines(
    claim: str,
    mode: str,
    res_var: str,
    real_call: str,
    real_params: str,
    real_hyps: str,
    real_encl_call: str,
    wf_proof: str,
) -> Optional[List[str]]:
    """Emit a real_claim theorem lifting a zero-bound claim to ℝ."""
    kind, op, val = _parse_claim(claim)
    if kind == "contains0" or val != 0.0:
        return None
    if kind == "hi" and op == "<":
        prop = f"{real_call} < 0"
        if mode == "kernel":
            body = (
                f"  have hneg : kiIsNeg {res_var} = true := by decide +kernel\n"
                f"  exact RealFP.neg_of_kiIsNeg {wf_proof} ({real_encl_call}) hneg"
            )
        else:
            body = (
                f"  have hneg : {res_var}.hi < (0 : Float) := of_decide_eq_true claim_holds\n"
                f"  exact RealFP.neg_of_mem_hi ({real_encl_call}) hneg"
            )
    elif kind == "lo" and op == ">":
        prop = f"0 < {real_call}"
        if mode == "kernel":
            body = (
                f"  have hpos : kiIsPos {res_var} = true := by decide +kernel\n"
                f"  exact RealFP.pos_of_kiIsPos {wf_proof} ({real_encl_call}) hpos"
            )
        else:
            body = (
                f"  have hpos : (0 : Float) < {res_var}.lo := of_decide_eq_true claim_holds\n"
                f"  exact RealFP.pos_of_mem_lo ({real_encl_call}) hpos"
            )
    elif kind == "hi" and op == "<=":
        prop = f"{real_call} ≤ 0"
        if mode == "kernel":
            body = (
                f"  have hle : (!isNaN {res_var}.lo && !isNaN {res_var}.hi && le {res_var}.hi 0) = true := by decide +kernel\n"
                f"  exact RealFP.le_zero_of_kiLeZero {wf_proof} ({real_encl_call}) hle"
            )
        else:
            body = (
                f"  have hle : {res_var}.hi ≤ (0 : Float) := of_decide_eq_true claim_holds\n"
                f"  exact RealFP.le_zero_of_mem_hi_le ({real_encl_call}) hle"
            )
    elif kind == "lo" and op == ">=":
        prop = f"0 ≤ {real_call}"
        if mode == "kernel":
            body = (
                f"  have hge : (!isNaN {res_var}.lo && !isNaN {res_var}.hi && le 0 {res_var}.lo) = true := by decide +kernel\n"
                f"  exact RealFP.ge_zero_of_kiGeZero {wf_proof} ({real_encl_call}) hge"
            )
        else:
            body = (
                f"  have hge : (0 : Float) ≤ {res_var}.lo := of_decide_eq_true claim_holds\n"
                f"  exact RealFP.ge_zero_of_mem_lo_ge ({real_encl_call}) hge"
            )
    else:
        return None
    return [
        f"theorem real_claim {real_params}{real_hyps} :",
        f"    {prop} := by",
        body,
    ]


class _RealProofBuilder:
    """Compile an AST into step-by-step Lean enclosure proof steps."""

    def __init__(self, mode: str, var_map: Mapping[str, str], rvar_map: Mapping[str, str]):
        self.mode = mode
        self.var_map = var_map
        self.rvar_map = rvar_map
        self.counter = 0
        self.side_hyps: List[Tuple[str, str]] = []
        self.lines: List[str] = []

    def _fresh(self, prefix: str = "h") -> str:
        self.counter += 1
        return f"{prefix}_{self.counter}"

    def build(self, node: ast.AST) -> Tuple[str, Optional[str]]:
        if isinstance(node, ast.Expression):
            return self.build(node.body)
        if isinstance(node, ast.Name):
            h = f"h_{self.rvar_map[node.id]}"
            if self.mode == "kernel":
                return (h, f"wf_{self.var_map[node.id]}")
            return (h, None)
        if isinstance(node, ast.Constant):
            iv = Interval64(node.value)
            lb, hb = iv.to_bits()
            q = _rat_lean(node.value)
            r = _real_const_lean(node.value)
            hm = self._fresh("hc")
            if self.mode == "kernel":
                hw = self._fresh("wfc")
                ki_lit = f"(⟨0x{lb:016x}, 0x{hb:016x}⟩ : KI)"
                self.lines.append(f"  have {hw} : WF {ki_lit} := ⟨by decide, by decide⟩")
                self.lines.append(f"  have {hm} : {r} ∈ (toI {ki_lit}).toSet := by")
                self.lines.append(f"    have heq : KI.ofRat {q} = {ki_lit} := by decide +kernel")
                self.lines.append(f"    rw [← heq, (ofRat_toI {q}).1]")
                self.lines.append(f"    simpa using RealFP.mem_toSet_ofRat {q}")
                return (hm, hw)
            else:
                iv_lit = f"(⟨Float.ofBits 0x{lb:016x}, Float.ofBits 0x{hb:016x}⟩ : Interval64)"
                self.lines.append(f"  have {hm} : {r} ∈ {iv_lit}.toSet := by")
                self.lines.append(f"    have heq : KI.ofRat {q} = ⟨0x{lb:016x}, 0x{hb:016x}⟩ := by decide +kernel")
                self.lines.append(f"    have h1 := (ofRat_toI {q}).1")
                self.lines.append(f"    rw [heq] at h1")
                self.lines.append(f"    have h2 : toI ⟨0x{lb:016x}, 0x{hb:016x}⟩ = {iv_lit} := rfl")
                self.lines.append(f"    rw [← h2, h1]")
                self.lines.append(f"    simpa using RealFP.mem_toSet_ofRat {q}")
                return (hm, None)
        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.UAdd):
                return self.build(node.operand)
            if isinstance(node.op, ast.USub):
                ha, wa = self.build(node.operand)
                hm = self._fresh("hneg")
                if self.mode == "kernel":
                    hw = self._fresh("wf")
                    self.lines.append(f"  have {hw} := neg_wf {wa}")
                    self.lines.append(f"  have {hm} := (neg_toI {wa}).symm ▸ RealFP.mem_neg {ha}")
                    return (hm, hw)
                self.lines.append(f"  have {hm} := RealFP.mem_neg {ha}")
                return (hm, None)
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Pow):
                n = node.right.value
                ha, wa = self.build(node.left)
                hm = self._fresh("hpow")
                if self.mode == "kernel":
                    hw = self._fresh("wf")
                    self.lines.append(f"  have {hw} := (pown_toI {wa} {n}).2")
                    self.lines.append(f"  have {hm} := (pown_toI {wa} {n}).1.symm ▸ RealFP.mem_pown {ha} {n}")
                    return (hm, hw)
                self.lines.append(f"  have {hm} := RealFP.mem_pown {ha} {n}")
                return (hm, None)
            ha, wa = self.build(node.left)
            hb, wb = self.build(node.right)
            hm = self._fresh("hbin")
            if isinstance(node.op, ast.Add):
                if self.mode == "kernel":
                    hw = self._fresh("wf")
                    self.lines.append(f"  have {hw} := add_wf {wa} {wb}")
                    self.lines.append(f"  have {hm} := (add_toI {wa} {wb}).symm ▸ RealFP.add_mem_toSet {ha} {hb}")
                    return (hm, hw)
                self.lines.append(f"  have {hm} := RealFP.add_mem_toSet {ha} {hb}")
                return (hm, None)
            if isinstance(node.op, ast.Sub):
                if self.mode == "kernel":
                    hw = self._fresh("wf")
                    self.lines.append(f"  have {hw} := sub_wf {wa} {wb}")
                    self.lines.append(f"  have {hm} := (sub_toI {wa} {wb}).symm ▸ RealFP.sub_mem_toSet {ha} {hb}")
                    return (hm, hw)
                self.lines.append(f"  have {hm} := RealFP.sub_mem_toSet {ha} {hb}")
                return (hm, None)
            if isinstance(node.op, ast.Mult):
                if self.mode == "kernel":
                    hw = self._fresh("wf")
                    self.lines.append(f"  have {hw} := mul_wf {wa} {wb}")
                    self.lines.append(f"  have {hm} := (mul_toI {wa} {wb}).symm ▸ RealFP.mem_toSet_mul {ha} {hb}")
                    return (hm, hw)
                self.lines.append(f"  have {hm} := RealFP.mem_toSet_mul {ha} {hb}")
                return (hm, None)
            if isinstance(node.op, ast.Div):
                rden = _emit_real(node.right, self.rvar_map)
                hside = self._fresh("hne")
                self.side_hyps.append((hside, f"{rden} ≠ 0"))
                if self.mode == "kernel":
                    hw = self._fresh("wf")
                    self.lines.append(f"  have {hw} := div_wf {wa} {wb}")
                    self.lines.append(
                        f"  have {hm} := (div_toI {wa} {wb}).symm ▸ RealFP.mem_toSet_div {ha} {hb} {hside}"
                    )
                    return (hm, hw)
                self.lines.append(f"  have {hm} := RealFP.mem_toSet_div {ha} {hb} {hside}")
                return (hm, None)
        if isinstance(node, ast.Call):
            fn = node.func.id
            ha, wa = self.build(node.args[0])
            hm = self._fresh(f"h{fn}")
            if fn in ("sqr", "square"):
                if self.mode == "kernel":
                    hw = self._fresh("wf")
                    self.lines.append(f"  have {hw} := square_wf {wa}")
                    self.lines.append(f"  have {hm} := (square_toI {wa}).symm ▸ RealFP.mem_square {ha}")
                    return (hm, hw)
                self.lines.append(f"  have {hm} := RealFP.mem_square {ha}")
                return (hm, None)
            if fn == "abs":
                if self.mode == "kernel":
                    hw = self._fresh("wf")
                    self.lines.append(f"  have {hw} := abs_wf {wa}")
                    self.lines.append(f"  have {hm} := (abs_toI {wa}).symm ▸ RealFP.mem_abs {ha}")
                    return (hm, hw)
                self.lines.append(f"  have {hm} := RealFP.mem_abs {ha}")
                return (hm, None)
            if fn == "sqrt":
                rarg = _emit_real(node.args[0], self.rvar_map)
                hside = self._fresh("hnn")
                self.side_hyps.append((hside, f"0 ≤ {rarg}"))
                if self.mode == "kernel":
                    hw = self._fresh("wf")
                    self.lines.append(f"  have {hw} := sqrt_wf {wa}")
                    self.lines.append(f"  have {hm} := (sqrt_toI {wa}).symm ▸ RealFP.mem_toSet_sqrt {ha} {hside}")
                    return (hm, hw)
                self.lines.append(f"  have {hm} := RealFP.mem_toSet_sqrt {ha} {hside}")
                return (hm, None)
        raise ValueError(f"cannot build real enclosure proof for {ast.dump(node)}")


@dataclass
class EnclosureCertificate(LeanFile):
    """Result certificate returned by :func:`enclosure`."""
    result: Interval64 = field(default_factory=Interval64.invalid)
    mode: str = "kernel"
    claim: Optional[str] = None
    lift_real: bool = False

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
    lift_real: bool = False,
) -> EnclosureCertificate:
    """Build a Lean 4 result certificate for an Interval64 expression."""
    if mode not in ("kernel", "native"):
        raise ValueError(f"mode must be 'kernel' or 'native', got {mode!r}")
    tree = ast.parse(expr, mode="eval")
    iv_inputs: Dict[str, Interval64] = {k: _to_iv(v) for k, v in inputs.items()}
    computed = _eval_ast(tree, iv_inputs)
    expected = computed if result is None else _to_iv(result)
    ns = ident(name, "EnclosureCert")
    var_map = {k: ident(f"v_{k}", "v") for k in iv_inputs}
    rvar_map = {k: ident(f"r_{k}", "r") for k in iv_inputs}
    rb_lo, rb_hi = expected.to_bits()

    lines: List[str] = [f"-- Generated by realfp.certify.enclosure (mode={mode}, lift_real={lift_real})"]
    decls: List[str] = []

    if mode == "kernel":
        if lift_real:
            lines += ["import RealFPMathlib.Predicates", "import RealFPMathlib.Pow"]
        else:
            lines += ["import Interval64.Kernel.Interval"]
        lines += [
            "",
            f"namespace {ns}",
            "open Interval64 Interval64.KF" + (" RealFP" if lift_real else ""),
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
    else:
        if lift_real:
            lines += ["import RealFPMathlib.Predicates", "import RealFPMathlib.Pow"]
        else:
            lines += ["import Interval64.Ops"]
        lines += [
            "",
            f"namespace {ns}",
            *(["open Interval64 Interval64.KF RealFP"] if lift_real else []),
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

    if lift_real:
        lines.append("")
        real_body = _emit_real(tree, rvar_map)
        rparams_list = [f"({rvar_map[k]} : ℝ)" for k in iv_inputs]
        rparams = " ".join(rparams_list)
        rcall = "realExpr" + (" " + " ".join(rvar_map[k] for k in iv_inputs) if iv_inputs else "")
        lines.append(f"noncomputable def realExpr {rparams} : ℝ := {real_body}")

        pb = _RealProofBuilder(mode, var_map, rvar_map)
        final_h, _ = pb.build(tree)

        mem_hyps_list = []
        for k in iv_inputs:
            if mode == "kernel":
                mem_hyps_list.append(f"(h_{rvar_map[k]} : {rvar_map[k]} ∈ (toI {var_map[k]}).toSet)")
            else:
                mem_hyps_list.append(f"(h_{rvar_map[k]} : {rvar_map[k]} ∈ {var_map[k]}.toSet)")
        for sh_name, sh_prop in pb.side_hyps:
            mem_hyps_list.append(f"({sh_name} : {sh_prop})")
        hyps_str = (" " + " ".join(mem_hyps_list)) if mem_hyps_list else ""

        target_set = "(toI evalResult).toSet" if mode == "kernel" else "evalResult.toSet"
        lines.append(f"theorem real_enclosure {rparams}{hyps_str} :")
        lines.append(f"    {rcall} ∈ {target_set} := by")
        lines.append("  unfold realExpr evalResult")
        if mode == "kernel":
            for k in iv_inputs:
                lines.append(f"  have wf_{var_map[k]} : WF {var_map[k]} := ⟨by decide, by decide⟩")
        lines.extend(pb.lines)
        lines.append(f"  exact {final_h}")
        decls.append(f"{ns}.real_enclosure")

        if claim is not None:
            if mode == "kernel":
                lines.append("private theorem evalResult_wf : WF evalResult := by")
                lines.append("  have h : evalResult = expectedResult := of_decide_eq_true result_eq")
                lines.append("  rw [h]; exact ⟨by decide, by decide⟩")
            encl_args = [rvar_map[k] for k in iv_inputs] + [f"h_{rvar_map[k]}" for k in iv_inputs] + [n for n, _ in pb.side_hyps]
            encl_call = "real_enclosure" + (" " + " ".join(encl_args) if encl_args else "")
            rc_lines = _emit_real_claim_lines(
                claim, mode, "evalResult", rcall, rparams, hyps_str, encl_call, "evalResult_wf"
            )
            if rc_lines:
                lines.extend(rc_lines)
                decls.append(f"{ns}.real_claim")

    lines += ["", f"end {ns}", ""]
    stmt = f"{expr} -> {expected}" + (f" ({claim})" if claim else "")
    return EnclosureCertificate(
        name=ns,
        source="\n".join(lines),
        declarations=decls,
        native=(mode == "native"),
        statement=stmt,
        meta={"expr": expr, "mode": mode, "claim": claim, "lift_real": lift_real,
              "computed_bits": computed.to_bits(), "expected_bits": expected.to_bits()},
        result=expected,
        mode=mode,
        claim=claim,
        lift_real=lift_real,
    )


# ---------------------------------------------------------------------------
# Trace / tape certificates (Section 6 & Section 8 (2))
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class _TraceStep:
    idx: int
    op: str
    args: Tuple[int, ...]
    iv: Interval64
    name: Optional[str] = None
    const_val: Optional[Union[int, float, Fraction]] = None
    pow_n: Optional[int] = None


@dataclass
class TraceCertificate(LeanFile):
    """Step-by-step trace/tape certificate returned by :meth:`TraceRecorder.certificate`."""
    result: Interval64 = field(default_factory=Interval64.invalid)
    mode: str = "kernel"
    claim: Optional[str] = None
    lift_real: bool = False
    num_steps: int = 0

    def check(self, project: Optional[Project] = None, timeout: Optional[float] = None) -> Result:
        """Verify the trace certificate with Lean and return a :class:`~realfp.result.Result`."""
        return self.prove(project=project, timeout=timeout)


class TracedInterval:
    """An ``Interval64`` value bound to a :class:`TraceRecorder`."""
    __slots__ = ("_rec", "_idx", "iv")

    def __init__(self, rec: "TraceRecorder", idx: int, iv: Interval64):
        self._rec = rec
        self._idx = idx
        self.iv = iv

    def _coerce(self, other) -> "TracedInterval":
        if isinstance(other, TracedInterval):
            if other._rec is not self._rec:
                raise ValueError("cannot mix TracedIntervals from different TraceRecorders")
            return other
        return self._rec.const(other)

    def __add__(self, o):
        b = self._coerce(o)
        return self._rec._record("add", (self._idx, b._idx), self.iv + b.iv)

    def __radd__(self, o):
        a = self._coerce(o)
        return self._rec._record("add", (a._idx, self._idx), a.iv + self.iv)

    def __sub__(self, o):
        b = self._coerce(o)
        return self._rec._record("sub", (self._idx, b._idx), self.iv - b.iv)

    def __rsub__(self, o):
        a = self._coerce(o)
        return self._rec._record("sub", (a._idx, self._idx), a.iv - self.iv)

    def __mul__(self, o):
        b = self._coerce(o)
        return self._rec._record("mul", (self._idx, b._idx), self.iv * b.iv)

    def __rmul__(self, o):
        a = self._coerce(o)
        return self._rec._record("mul", (a._idx, self._idx), a.iv * self.iv)

    def __truediv__(self, o):
        b = self._coerce(o)
        return self._rec._record("div", (self._idx, b._idx), self.iv / b.iv)

    def __rtruediv__(self, o):
        a = self._coerce(o)
        return self._rec._record("div", (a._idx, self._idx), a.iv / self.iv)

    def __neg__(self):
        return self._rec._record("neg", (self._idx,), -self.iv)

    def __pos__(self):
        return self

    def __abs__(self):
        return self.abs()

    def abs(self):
        return self._rec._record("abs", (self._idx,), self.iv.abs())

    def sqr(self):
        return self._rec._record("sqr", (self._idx,), self.iv.sqr())

    def sqrt(self):
        return self._rec._record("sqrt", (self._idx,), self.iv.sqrt())

    def pown(self, n: int):
        if not isinstance(n, int) or isinstance(n, bool) or n < 0:
            raise ValueError("pown exponent must be a non-negative integer")
        return self._rec._record("pown", (self._idx,), self.iv.pown(n), pow_n=n)

    def __pow__(self, n: int):
        return self.pown(n)

    def __repr__(self) -> str:
        return f"TracedInterval(s_{self._idx}={self.iv})"


class TraceRecorder:
    """Records every intermediate ``Interval64`` step and emits a Lean 4 trace certificate."""

    def __init__(self, name: str = "TraceCert", *, mode: str = "kernel", lift_real: bool = False):
        if mode not in ("kernel", "native"):
            raise ValueError(f"mode must be 'kernel' or 'native', got {mode!r}")
        self.name = ident(name, "TraceCert")
        self.mode = mode
        self.lift_real = lift_real
        self.steps: List[_TraceStep] = []
        self._input_names: Dict[str, int] = {}

    def __enter__(self) -> "TraceRecorder":
        return self

    def __exit__(self, *exc) -> bool:
        return False

    def _record(
        self,
        op: str,
        args: Tuple[int, ...],
        iv: Interval64,
        *,
        name: Optional[str] = None,
        const_val: Optional[Union[int, float, Fraction]] = None,
        pow_n: Optional[int] = None,
    ) -> TracedInterval:
        idx = len(self.steps)
        self.steps.append(_TraceStep(idx=idx, op=op, args=args, iv=iv, name=name, const_val=const_val, pow_n=pow_n))
        return TracedInterval(self, idx, iv)

    def input(self, name: str, value) -> TracedInterval:
        if name in self._input_names:
            raise ValueError(f"duplicate input name {name!r}")
        iv = _to_iv(value)
        ti = self._record("input", (), iv, name=name)
        self._input_names[name] = ti._idx
        return ti

    def const(self, value) -> TracedInterval:
        if isinstance(value, Interval64):
            if value.lo == value.hi and not value.is_invalid:
                return self._record("const", (), value, const_val=Fraction(value.lo))
            return self._record("input", (), value, name=f"c{len(self.steps)}")
        if isinstance(value, (int, float, Fraction)) and not isinstance(value, bool):
            iv = Interval64(value)
            return self._record("const", (), iv, const_val=Fraction(value))
        raise ValueError(f"unsupported constant {value!r}")

    def certificate(
        self,
        output: Optional[TracedInterval] = None,
        *,
        claim: Optional[str] = None,
        name: Optional[str] = None,
        mode: Optional[str] = None,
        lift_real: Optional[bool] = None,
    ) -> TraceCertificate:
        if not self.steps:
            raise ValueError("cannot build a trace certificate from an empty trace")
        out_idx = self.steps[-1].idx if output is None else output._idx
        out_iv = self.steps[out_idx].iv
        ns = ident(name or self.name, "TraceCert")
        m = self.mode if mode is None else mode
        lr = self.lift_real if lift_real is None else lift_real
        if m not in ("kernel", "native"):
            raise ValueError(f"mode must be 'kernel' or 'native', got {m!r}")

        lines: List[str] = [f"-- Generated by realfp.certify.trace (mode={m}, lift_real={lr}, steps={len(self.steps)})"]
        decls: List[str] = []

        if lr:
            lines += ["import RealFPMathlib.Predicates", "import RealFPMathlib.Pow"]
        elif m == "kernel":
            lines += ["import Interval64.Kernel.Interval"]
        else:
            lines += ["import Interval64.Ops"]

        lines += [
            "",
            f"namespace {ns}",
            *(["open Interval64 Interval64.KF" + (" RealFP" if lr else "")] if (m == "kernel" or lr) else []),
            "",
        ]

        for st in self.steps:
            lb, hb = st.iv.to_bits()
            if m == "kernel":
                lines.append(f"def s_{st.idx} : KI := ⟨0x{lb:016x}, 0x{hb:016x}⟩")
            else:
                lines.append(f"def s_{st.idx} : Interval64 := ⟨Float.ofBits 0x{lb:016x}, Float.ofBits 0x{hb:016x}⟩")
        lines.append("")

        ki_ops = {"add": "KI.add", "sub": "KI.sub", "mul": "KI.mul", "div": "KI.div",
                  "neg": "KI.neg", "abs": "KI.abs", "sqr": "KI.square", "sqrt": "KI.sqrt"}
        iv_ops = {"add": "Interval64.add", "sub": "Interval64.sub", "mul": "Interval64.mul", "div": "Interval64.div",
                  "neg": "Interval64.neg", "abs": "Interval64.abs", "sqr": "Interval64.square", "sqrt": "Interval64.sqrt"}

        for st in self.steps:
            if st.op in ("input", "const"):
                continue
            if st.op == "pown":
                lhs = f"KI.pown s_{st.args[0]} {st.pow_n}" if m == "kernel" else f"Interval64.pown s_{st.args[0]} {st.pow_n}"
            elif len(st.args) == 1:
                op_name = ki_ops[st.op] if m == "kernel" else iv_ops[st.op]
                lhs = f"{op_name} s_{st.args[0]}"
            else:
                op_name = ki_ops[st.op] if m == "kernel" else iv_ops[st.op]
                lhs = f"{op_name} s_{st.args[0]} s_{st.args[1]}"

            if m == "kernel":
                lines.append(f"theorem step_{st.idx} : {lhs} = s_{st.idx} := by decide +kernel")
            else:
                lines.append(f"theorem step_{st.idx} : ({lhs} == s_{st.idx}) = true := by native_decide")
            decls.append(f"{ns}.step_{st.idx}")

        if claim is not None:
            if m == "kernel":
                lines.append(f"theorem claim_holds : {_claim_ki_expr(f's_{out_idx}', claim)} := by decide +kernel")
            else:
                lines.append(f"theorem claim_holds : {_claim_iv64_expr(f's_{out_idx}', claim)} := by native_decide")
            decls.append(f"{ns}.claim_holds")

        if lr:
            lines.append("")
            inputs = [st for st in self.steps if st.op == "input"]
            rvar_by_idx = {st.idx: ident(f"r_{st.name}", f"r{st.idx}") for st in inputs}
            real_expr_by_idx: Dict[int, str] = {}
            side_hyps: List[Tuple[str, str]] = []

            for st in self.steps:
                if st.op == "input":
                    real_expr_by_idx[st.idx] = rvar_by_idx[st.idx]
                elif st.op == "const":
                    real_expr_by_idx[st.idx] = _real_const_lean(st.const_val)
                elif st.op == "add":
                    real_expr_by_idx[st.idx] = f"({real_expr_by_idx[st.args[0]]} + {real_expr_by_idx[st.args[1]]})"
                elif st.op == "sub":
                    real_expr_by_idx[st.idx] = f"({real_expr_by_idx[st.args[0]]} - {real_expr_by_idx[st.args[1]]})"
                elif st.op == "mul":
                    real_expr_by_idx[st.idx] = f"({real_expr_by_idx[st.args[0]]} * {real_expr_by_idx[st.args[1]]})"
                elif st.op == "div":
                    real_expr_by_idx[st.idx] = f"({real_expr_by_idx[st.args[0]]} / {real_expr_by_idx[st.args[1]]})"
                    side_hyps.append((f"hne_{st.idx}", f"{real_expr_by_idx[st.args[1]]} ≠ 0"))
                elif st.op == "neg":
                    real_expr_by_idx[st.idx] = f"(-{real_expr_by_idx[st.args[0]]})"
                elif st.op == "abs":
                    real_expr_by_idx[st.idx] = f"|{real_expr_by_idx[st.args[0]]}|"
                elif st.op == "sqr":
                    real_expr_by_idx[st.idx] = f"({real_expr_by_idx[st.args[0]]} ^ 2)"
                elif st.op == "sqrt":
                    real_expr_by_idx[st.idx] = f"(Real.sqrt {real_expr_by_idx[st.args[0]]})"
                    side_hyps.append((f"hnn_{st.idx}", f"0 ≤ {real_expr_by_idx[st.args[0]]}"))
                elif st.op == "pown":
                    real_expr_by_idx[st.idx] = f"({real_expr_by_idx[st.args[0]]} ^ {st.pow_n})"

            rparams = " ".join(f"({rvar_by_idx[st.idx]} : ℝ)" for st in inputs)
            rcall = "realOutput" + (" " + " ".join(rvar_by_idx[st.idx] for st in inputs) if inputs else "")
            lines.append(f"noncomputable def realOutput {rparams} : ℝ := {real_expr_by_idx[out_idx]}")

            mem_hyps_list = []
            for st in inputs:
                rv = rvar_by_idx[st.idx]
                if m == "kernel":
                    mem_hyps_list.append(f"(h_{st.idx} : {rv} ∈ (toI s_{st.idx}).toSet)")
                else:
                    mem_hyps_list.append(f"(h_{st.idx} : {rv} ∈ s_{st.idx}.toSet)")
            for sh_name, sh_prop in side_hyps:
                mem_hyps_list.append(f"({sh_name} : {sh_prop})")
            hyps_str = (" " + " ".join(mem_hyps_list)) if mem_hyps_list else ""

            target_set = f"(toI s_{out_idx}).toSet" if m == "kernel" else f"s_{out_idx}.toSet"
            lines.append(f"theorem real_enclosure {rparams}{hyps_str} :")
            lines.append(f"    {rcall} ∈ {target_set} := by")
            lines.append("  unfold realOutput")
            if m == "kernel":
                for st in self.steps:
                    lines.append(f"  have wf_{st.idx} : WF s_{st.idx} := ⟨by decide, by decide⟩")

            for st in self.steps:
                if st.op == "input":
                    continue
                if st.op == "const":
                    q = _rat_lean(st.const_val)
                    r = _real_const_lean(st.const_val)
                    if m == "kernel":
                        lines.append(f"  have h_{st.idx} : {r} ∈ (toI s_{st.idx}).toSet := by")
                        lines.append(f"    have heq : KI.ofRat {q} = s_{st.idx} := by decide +kernel")
                        lines.append(f"    rw [← heq, (ofRat_toI {q}).1]; simpa using RealFP.mem_toSet_ofRat {q}")
                    else:
                        lb, hb = st.iv.to_bits()
                        lines.append(f"  have h_{st.idx} : {r} ∈ s_{st.idx}.toSet := by")
                        lines.append(f"    have heq : KI.ofRat {q} = ⟨0x{lb:016x}, 0x{hb:016x}⟩ := by decide +kernel")
                        lines.append(f"    have h1 := (ofRat_toI {q}).1; rw [heq] at h1")
                        lines.append(f"    have h2 : toI ⟨0x{lb:016x}, 0x{hb:016x}⟩ = s_{st.idx} := rfl")
                        lines.append(f"    rw [← h2, h1]; simpa using RealFP.mem_toSet_ofRat {q}")
                    continue

                if m == "kernel":
                    a = st.args[0]
                    if st.op == "add":
                        b = st.args[1]
                        lines.append(f"  have h_{st.idx} := step_{st.idx} ▸ ((add_toI wf_{a} wf_{b}).symm ▸ RealFP.add_mem_toSet h_{a} h_{b})")
                    elif st.op == "sub":
                        b = st.args[1]
                        lines.append(f"  have h_{st.idx} := step_{st.idx} ▸ ((sub_toI wf_{a} wf_{b}).symm ▸ RealFP.sub_mem_toSet h_{a} h_{b})")
                    elif st.op == "mul":
                        b = st.args[1]
                        lines.append(f"  have h_{st.idx} := step_{st.idx} ▸ ((mul_toI wf_{a} wf_{b}).symm ▸ RealFP.mem_toSet_mul h_{a} h_{b})")
                    elif st.op == "div":
                        b = st.args[1]
                        lines.append(f"  have h_{st.idx} := step_{st.idx} ▸ ((div_toI wf_{a} wf_{b}).symm ▸ RealFP.mem_toSet_div h_{a} h_{b} hne_{st.idx})")
                    elif st.op == "neg":
                        lines.append(f"  have h_{st.idx} := step_{st.idx} ▸ ((neg_toI wf_{a}).symm ▸ RealFP.mem_neg h_{a})")
                    elif st.op == "abs":
                        lines.append(f"  have h_{st.idx} := step_{st.idx} ▸ ((abs_toI wf_{a}).symm ▸ RealFP.mem_abs h_{a})")
                    elif st.op == "sqr":
                        lines.append(f"  have h_{st.idx} := step_{st.idx} ▸ ((square_toI wf_{a}).symm ▸ RealFP.mem_square h_{a})")
                    elif st.op == "sqrt":
                        lines.append(f"  have h_{st.idx} := step_{st.idx} ▸ ((sqrt_toI wf_{a}).symm ▸ RealFP.mem_toSet_sqrt h_{a} hnn_{st.idx})")
                    elif st.op == "pown":
                        lines.append(f"  have h_{st.idx} := step_{st.idx} ▸ ((pown_toI wf_{a} {st.pow_n}).1.symm ▸ RealFP.mem_pown h_{a} {st.pow_n})")
                else:
                    a = st.args[0]
                    if st.op == "add":
                        b = st.args[1]
                        lines.append(f"  have h_{st.idx} := RealFP.add_mem_toSet h_{a} h_{b}")
                    elif st.op == "sub":
                        b = st.args[1]
                        lines.append(f"  have h_{st.idx} := RealFP.sub_mem_toSet h_{a} h_{b}")
                    elif st.op == "mul":
                        b = st.args[1]
                        lines.append(f"  have h_{st.idx} := RealFP.mem_toSet_mul h_{a} h_{b}")
                    elif st.op == "div":
                        b = st.args[1]
                        lines.append(f"  have h_{st.idx} := RealFP.mem_toSet_div h_{a} h_{b} hne_{st.idx}")
                    elif st.op == "neg":
                        lines.append(f"  have h_{st.idx} := RealFP.mem_neg h_{a}")
                    elif st.op == "abs":
                        lines.append(f"  have h_{st.idx} := RealFP.mem_abs h_{a}")
                    elif st.op == "sqr":
                        lines.append(f"  have h_{st.idx} := RealFP.mem_square h_{a}")
                    elif st.op == "sqrt":
                        lines.append(f"  have h_{st.idx} := RealFP.mem_toSet_sqrt h_{a} hnn_{st.idx}")
                    elif st.op == "pown":
                        lines.append(f"  have h_{st.idx} := RealFP.mem_pown h_{a} {st.pow_n}")
                    if st.op == "pown":
                        op_lhs = f"Interval64.pown s_{st.args[0]} {st.pow_n}"
                    elif len(st.args) == 1:
                        op_lhs = f"{iv_ops[st.op]} s_{st.args[0]}"
                    else:
                        op_lhs = f"{iv_ops[st.op]} s_{st.args[0]} s_{st.args[1]}"
                    lines.append(f"  have hsub_{st.idx} : Interval64.subset ({op_lhs}) s_{st.idx} = true := by native_decide")
                    lines.append(f"  have h_{st.idx} := RealFP.toSet_subset_of_subset hsub_{st.idx} h_{st.idx}")

            lines.append(f"  exact h_{out_idx}")
            decls.append(f"{ns}.real_enclosure")

            if claim is not None:
                if m == "kernel":
                    lines.append(f"private theorem out_wf : WF s_{out_idx} := ⟨by decide, by decide⟩")
                encl_args = [rvar_by_idx[st.idx] for st in inputs] + [f"h_{st.idx}" for st in inputs] + [n for n, _ in side_hyps]
                encl_call = "real_enclosure" + (" " + " ".join(encl_args) if encl_args else "")
                rc_lines = _emit_real_claim_lines(
                    claim, m, f"s_{out_idx}", rcall, rparams, hyps_str, encl_call, "out_wf"
                )
                if rc_lines:
                    lines.extend(rc_lines)
                    decls.append(f"{ns}.real_claim")

        lines += ["", f"end {ns}", ""]
        stmt = f"trace({len(self.steps)} steps) -> {out_iv}" + (f" ({claim})" if claim else "")
        return TraceCertificate(
            name=ns,
            source="\n".join(lines),
            declarations=decls,
            native=(m == "native"),
            statement=stmt,
            meta={"mode": m, "claim": claim, "lift_real": lr, "num_steps": len(self.steps),
                  "output_idx": out_idx, "output_bits": out_iv.to_bits()},
            result=out_iv,
            mode=m,
            claim=claim,
            lift_real=lr,
            num_steps=len(self.steps),
        )


def trace(name: str = "TraceCert", *, mode: str = "kernel", lift_real: bool = False) -> TraceRecorder:
    """Create a :class:`TraceRecorder` context manager for trace/tape certificates (Section 8)."""
    return TraceRecorder(name, mode=mode, lift_real=lift_real)


tape = trace
