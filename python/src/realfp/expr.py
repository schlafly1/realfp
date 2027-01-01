"""A small, strict translator from Python expressions to Lean ``ℝ`` expressions.

Only the operations the realfp tactics understand are accepted; anything else raises
:class:`TranslationError` ("refuse rather than guess").  The result is *text for a Lean file*:
Lean then elaborates it and checks the claim, so a translation mistake can only produce a
different (but still Lean-checked) statement -- which is why the exact statement is always
returned and written into the generated file.

Accepted: numbers (exact: ``0.1`` means 1/10), names (variables), ``+ - * /``, ``**`` with a
non-negative integer literal exponent, unary ``-``/``+``, the functions ``exp log sqrt sin cos
tan atan (arctan) asin (arcsin) acos (arccos) sinh cosh tanh gamma lgamma zeta besselJ0 besselJ1 abs log2 log10``, ``pi``, and
comparisons ``<= < >= > ==`` (goals).  A ``math.``/``np.``/``numpy.`` prefix is ignored.
"""
from __future__ import annotations

import ast
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

from .lean import to_fraction


class TranslationError(ValueError):
    """The expression uses something the translator does not support."""


_FUNCS = {
    "exp": "Real.exp", "log": "Real.log", "ln": "Real.log", "sqrt": "Real.sqrt",
    "sin": "Real.sin", "cos": "Real.cos", "tan": "Real.tan",
    "atan": "Real.arctan", "arctan": "Real.arctan", "asin": "Real.arcsin", "arcsin": "Real.arcsin",
    "acos": "Real.arccos", "arccos": "Real.arccos",
    "sinh": "Real.sinh", "cosh": "Real.cosh", "tanh": "Real.tanh",
    "gamma": "Real.Gamma", "lgamma": "RealFP.lgamma",
    "zeta": "RealFP.zeta", "besselJ0": "RealFP.besselJ0", "besselJ1": "RealFP.besselJ1",
    "j0": "RealFP.besselJ0", "j1": "RealFP.besselJ1",
}
_SPECIAL = {"abs": None, "Abs": None, "log2": None, "log10": None}
_PREFIXES = {"math", "np", "numpy", "sympy", "sp"}
_CONSTS = {"pi": "Real.pi"}
POLY_FUNCS: set = set()          # no function is polynomial


def num_lit(q: Fraction) -> str:
    """Exact Lean ℝ numeral for a rational."""
    if q.denominator == 1:
        return f"({q.numerator} : ℝ)"
    return f"(({q.numerator} : ℝ) / {q.denominator})"


class _Tr:
    def __init__(self, variables: Optional[Sequence[str]], polynomial: bool,
                 index: Optional[str] = None, rename: Optional[Dict[str, str]] = None):
        self.src: Optional[str] = None       # source text of the parsed expression (exact decimals)
        self.rename = dict(rename or {})     # variable -> Lean term (e.g. `x` -> `(p.1)`)
        self.vars = list(variables) if variables is not None else None
        self.seen: List[str] = []
        self.poly = polynomial
        self.index = index          # summation index (finite sums): renders as `(i : ℝ)`

    def name(self, nid: str) -> str:
        if self.index is not None and nid == self.index:
            if nid not in self.seen:
                self.seen.append(nid)
            return f"({_lean_var(nid)} : ℝ)"
        if nid in _CONSTS:
            if self.poly:
                raise TranslationError("pi is not allowed in a polynomial goal")
            return _CONSTS[nid]
        if nid == "e":
            raise TranslationError("`e` is ambiguous: write exp(1)")
        if self.vars is not None and nid not in self.vars:
            raise TranslationError(f"unknown variable `{nid}` (declared: {', '.join(self.vars)})")
        if nid not in self.seen:
            self.seen.append(nid)
        if nid in self.rename:
            return self.rename[nid]
        return _lean_var(nid)

    def go(self, n: ast.AST) -> str:
        if isinstance(n, ast.Expression):
            return self.go(n.body)
        if isinstance(n, ast.Constant):
            v = n.value
            if isinstance(v, bool) or not isinstance(v, (int, float)):
                raise TranslationError(f"unsupported constant {v!r}")
            return num_lit(self._exact(n))
        if isinstance(n, ast.Name):
            return self.name(n.id)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.USub):
                return f"(-{self.go(n.operand)})"
            if isinstance(n.op, ast.UAdd):
                return self.go(n.operand)
            raise TranslationError("unsupported unary operator")
        if isinstance(n, ast.BinOp):
            if isinstance(n.op, ast.Pow):
                e = n.right
                if self.index is not None and isinstance(e, ast.Name) and e.id == self.index:
                    sub = _Tr(None, False, None)
                    sub.src = self.src
                    base = sub.go(n.left)       # no index inside the base
                    if self.index in _free_names(n.left):
                        raise TranslationError("the base of q**i must not contain the index")
                    if _free_names(n.left):
                        raise TranslationError("the base of q**i must be a rational constant")
                    return f"({base} ^ {_lean_var(self.index)})"
                if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
                    raise TranslationError("negative exponents are not supported: write 1/x**k")
                if not (isinstance(e, ast.Constant) and isinstance(e.value, int)
                        and not isinstance(e.value, bool) and e.value >= 0):
                    raise TranslationError("the exponent of ** must be a non-negative integer literal")
                return f"({self.go(n.left)} ^ {e.value})"
            ops = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/"}
            for t, s in ops.items():
                if isinstance(n.op, t):
                    return f"({self.go(n.left)} {s} {self.go(n.right)})"
            raise TranslationError(f"unsupported operator {type(n.op).__name__}")
        if isinstance(n, ast.Call):
            f = self._fname(n.func)
            if n.keywords or len(n.args) != 1:
                raise TranslationError(f"{f}() takes exactly one positional argument here")
            if self.poly:
                raise TranslationError(f"{f}() is not allowed in a polynomial goal")
            if f in ("factorial",) and self.index is not None:
                a0 = n.args[0]
                if isinstance(a0, ast.Name) and a0.id == self.index:
                    return f"(({_lean_var(self.index)}.factorial : ℕ) : ℝ)"
                raise TranslationError("factorial is supported only as factorial(<index>)")
            a = self.go(n.args[0])
            if f in _FUNCS:
                return f"({_FUNCS[f]} {a})"
            if f in ("abs", "Abs"):
                return f"|{a}|"
            if f == "log2":
                return f"(Real.logb 2 {a})"
            if f == "log10":
                return f"(Real.logb 10 {a})"
            raise TranslationError(f"unsupported function `{f}`")
        raise TranslationError(f"unsupported syntax: {type(n).__name__}")

    def _exact(self, n: ast.Constant) -> Fraction:
        import math
        if isinstance(n.value, int):
            return Fraction(n.value)
        if not math.isfinite(n.value):
            raise TranslationError("non-finite number")
        # The decimal exactly as written: 0.1 means 1/10, and 1.4142135623730950488 keeps all
        # its digits (repr of the parsed float would round to 17 significant digits).
        if self.src is not None and getattr(n, "end_lineno", None) == 1 == n.lineno:
            try:
                return Fraction(self.src.encode()[n.col_offset:n.end_col_offset].decode())
            except (ValueError, ZeroDivisionError):
                pass
        return Fraction(repr(n.value))

    @staticmethod
    def _fname(f: ast.AST) -> str:
        if isinstance(f, ast.Name):
            return f.id
        if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name) and f.value.id in _PREFIXES:
            return f.attr
        raise TranslationError("only plain function names (or math./np. prefixed) are supported")


def _free_names(n: ast.AST) -> set:
    return {x.id for x in ast.walk(n) if isinstance(x, ast.Name) and x.id not in _CONSTS}


def lean_var(name: str) -> str:
    """The Lean name used for the Python variable ``name``."""
    return _lean_var(name)


def _lean_var(name: str) -> str:
    # Lean identifiers: keep ASCII letters/digits/_ ; refuse anything that needs quoting
    import re
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
        raise TranslationError(f"bad variable name {name!r}")
    if name in {"fun", "at", "by", "do", "end", "from", "have", "show", "then", "else", "if",
                "let", "in", "open", "match", "with", "where", "theorem", "example", "instance",
                "def", "import", "namespace", "section", "universe", "variable", "local", "set",
                "inf", "sup"}:
        return name + "_"
    return name


def _as_text(e) -> str:
    if isinstance(e, str):
        return e
    if isinstance(e, (int, float, Fraction)):
        return str(e) if not isinstance(e, Fraction) else f"({e.numerator})/({e.denominator})"
    return str(e)  # sympy expression: str() gives Python syntax (x**2, sqrt(x), Rational as 1/3)


def translate(expr, variables: Optional[Sequence[str]] = None, polynomial: bool = False,
              index: Optional[str] = None,
              rename: Optional[Dict[str, str]] = None) -> Tuple[str, List[str]]:
    """Lean ``ℝ`` expression text for ``expr`` (str or sympy expression) and the list of variable
    names in order of first appearance.  Raises :class:`TranslationError` on unsupported input.
    ``rename`` maps a variable to the Lean term that stands for it (used for systems, where the
    unknowns are ``p.1``, ``p 0``, ...)."""
    text = _as_text(expr)
    if isinstance(expr, str):
        text = text.replace("^", "**")       # allow x^2 as a convenience (xor is not supported)
    try:
        tree = ast.parse(text.strip(), mode="eval")
    except SyntaxError as e:
        raise TranslationError(f"cannot parse {text!r}: {e.msg}") from None
    t = _Tr(variables, polynomial, index, rename)
    t.src = text.strip()
    return t.go(tree), t.seen


_REL = {ast.LtE: "≤", ast.Lt: "<", ast.GtE: "≥", ast.Gt: ">"}


def _parse_expr(expr) -> ast.AST:
    """Parse ``expr`` (str or sympy) as a Python expression, accepting ``^`` for ``**``."""
    text = _as_text(expr)
    if isinstance(expr, str):
        text = text.replace("^", "**")
    try:
        tree = ast.parse(text.strip(), mode="eval")
    except SyntaxError as e:
        raise TranslationError(f"cannot parse {text!r}: {e.msg}") from None
    tree.realfp_src = text.strip()          # type: ignore[attr-defined]
    return tree


def free_variables(expr) -> List[str]:
    """Variable names in ``expr``, in order of first appearance (not functions or ``pi``)."""
    tree = _parse_expr(expr)
    skip = set(_FUNCS) | set(_SPECIAL) | set(_PREFIXES) | set(_CONSTS) | {"factorial", "e"}
    # function names in calls (sin, foo, math.sqrt) are not variables
    for n in ast.walk(tree):
        if isinstance(n, ast.Call):
            f = n.func
            if isinstance(f, ast.Name):
                skip.add(f.id)
            elif isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name):
                skip.add(f.value.id)
    seen: List[str] = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Name) and n.id not in skip and n.id not in seen:
            seen.append(n.id)
    return seen


def translate_relation(rel, variables: Optional[Sequence[str]] = None, polynomial: bool = False,
                       index: Optional[str] = None) -> Tuple[str, List[str], str, str, str]:
    """Translate ``"lhs <= rhs"`` (also ``< >= >``).  Returns ``(lean_prop, vars, lhs, op, rhs)``.

    ``index``, if set, is a natural-number variable: it is rendered as ``(n : ℝ)``, may appear
    as the exponent of a rational constant (``2**n``), and ``factorial(n)`` is accepted."""
    tree = _parse_expr(rel if not isinstance(rel, str) else rel)
    b = tree.body
    if not (isinstance(b, ast.Compare) and len(b.ops) == 1 and type(b.ops[0]) in _REL):
        raise TranslationError("expected a single comparison  a <= b  (also <, >=, >)")
    t = _Tr(variables, polynomial, index)
    t.src = getattr(tree, "realfp_src", None)
    lhs, rhs = t.go(b.left), t.go(b.comparators[0])
    op = _REL[type(b.ops[0])]
    return f"{lhs} {op} {rhs}", t.seen, lhs, op, rhs
