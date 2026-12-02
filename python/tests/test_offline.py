"""Tests that do not run Lean."""
import json
import os
import stat
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

import realfp
from realfp import expr, lean, linalg, precheck
from realfp.result import judge, parse_json_output, parse_output

REPO = Path(__file__).resolve().parents[2]


# ---------------------------------------------------------------- literals
def test_float_is_exact_not_decimal():
    assert lean.to_fraction(0.1) == Fraction(3602879701896397, 36028797018963968)
    assert lean.to_fraction("0.1") == Fraction(1, 10)
    assert lean.rat(Fraction(-3, 7)) == "(-3 / 7 : ℚ)"
    assert lean.rat(4) == "(4 : ℚ)"
    with pytest.raises(ValueError):
        lean.to_fraction(float("nan"))
    with pytest.raises(ValueError):
        lean.to_fraction(float("inf"))


def test_bits_roundtrip():
    a = np.array([1.0, -0.0, 1e-300, np.pi])
    toks = lean.bits_string(a).split()
    back = np.array([int(t) for t in toks], dtype=np.uint64).view(np.float64)
    assert np.array_equal(a.view(np.uint64), back.view(np.uint64))


def test_ident_and_string():
    assert lean.ident("a-b c") == "a_b_c"
    assert lean.ident("1x").startswith("_")
    assert lean.lean_string('a"b\n') == '"a\\"b\\n"'


# ---------------------------------------------------------------- translator
def test_translate_ok():
    t, vs = expr.translate("exp(-x**2) + 0.1*sin(y)/3 - abs(x)")
    assert vs == ["x", "y"]
    assert "Real.exp" in t and "Real.sin" in t and "|x|" in t and "((1 : ℝ) / 10)" in t
    assert expr.translate("x^2 + 1")[0] == "((x ^ 2) + (1 : ℝ))"
    assert "Real.pi" in expr.translate("pi*x")[0]
    assert "Real.sqrt" in expr.translate("math.sqrt(x)")[0]


@pytest.mark.parametrize("bad", ["x**y", "x**-1", "x**0.5", "foo(x)", "x[0]", "1e400", "lambda x: x",
                                 "x if y else 1", "sqrt(x, 2)", "e*x", "x < y < 1", "'s'", "True",
                                 "x @ y", "f.g(x)", "x//2", "x%2", "1j"])
def test_translate_refuses(bad):
    with pytest.raises(expr.TranslationError):
        expr.translate(bad)


def test_translate_polynomial_mode_refuses_functions():
    with pytest.raises(expr.TranslationError):
        expr.translate("sin(x)", polynomial=True)
    with pytest.raises(expr.TranslationError):
        expr.translate("pi*x", polynomial=True)
    assert expr.translate("x**2 - y/3", polynomial=True)[1] == ["x", "y"]


def test_translate_relation():
    p, vs, lhs, op, rhs = expr.translate_relation("x**2 - x >= -1/4")
    assert op == "≥" and vs == ["x"]
    with pytest.raises(expr.TranslationError):
        expr.translate_relation("x == 1")
    with pytest.raises(expr.TranslationError):
        expr.translate_relation("x + 1")


def test_translate_sum_index():
    t, vs = expr.translate("(-1)**i/(i+1) + 2**i + factorial(i)", ["i"], index="i")
    assert "(i : ℝ)" in t and "^ i" in t and "i.factorial" in t
    with pytest.raises(expr.TranslationError):
        expr.translate("i**i", ["i"], index="i")
    with pytest.raises(expr.TranslationError):
        expr.translate("factorial(i+1)", ["i"], index="i")


def test_keyword_variable_renamed():
    assert expr.lean_var("fun") == "fun_"
    with pytest.raises(expr.TranslationError):
        expr.translate("x²")


# ---------------------------------------------------------------- result judging
def _msg(sev, data, line=5, f="/p/File.lean", kind="x"):
    return json.dumps({"severity": sev, "data": data, "fileName": f, "pos": {"line": line, "column": 0},
                       "endPos": {"line": line, "column": 1}, "kind": kind, "caption": "",
                       "isSilent": False, "keepFullRange": False})


STD = "[propext, Classical.choice, Quot.sound]"


def _run(lines, decls=("T",), source="theorem T : True := trivial\n#print axioms T\n", native=False, rc=0):
    text = "\n".join(lines)
    axiom_line = source.count("\n") - len(decls) + 1
    parsed = parse_json_output(text, "/p/File.lean", axiom_line) or ([], {}, {}, [])
    msgs, axioms, encl, info = parsed
    return judge(rc, msgs, axioms, list(decls), source, native), axioms, encl


def test_judge_proved_standard():
    (ok, why, trust), ax, _ = _run([_msg("information", f"'T' depends on axioms: {STD}", line=2)])
    assert ok and trust == "kernel" and ax["T"] == ["propext", "Classical.choice", "Quot.sound"]


def test_judge_no_axioms_line_is_not_proof():
    (ok, why, _), _, _ = _run([])
    assert not ok and "axioms" in why


def test_judge_sorry_and_extra_axiom():
    (ok, why, _), _, _ = _run([_msg("warning", "declaration uses `sorry`", line=1),
                               _msg("information", "'T' depends on axioms: [sorryAx]", line=2)])
    assert not ok and "sorry" in why
    (ok, why, _), _, _ = _run([_msg("information", "'T' depends on axioms: [propext, myAxiom]", line=2)])
    assert not ok and "myAxiom" in why


def test_judge_native_needs_permission():
    line = _msg("information", "'T' depends on axioms: [propext, T._native.native_decide.ax_1_1]", line=2)
    (ok, why, _), _, _ = _run([line], native=False)
    assert not ok and "native" in why
    (ok, why, trust), _, _ = _run([line], native=True)
    assert ok and trust == "native"
    (ok, why, trust), _, _ = _run([_msg("information", "'T' depends on axioms: [Lean.ofReduceBool]", line=2)], native=True)
    assert ok and trust == "native"


def test_judge_error_and_exit_status():
    (ok, _, _), _, _ = _run([_msg("error", "boom", line=1),
                             _msg("information", f"'T' depends on axioms: {STD}", line=2)])
    assert not ok
    (ok, _, _), _, _ = _run([_msg("information", f"'T' depends on axioms: {STD}", line=2)], rc=1)
    assert not ok


def test_judge_spoofed_axioms_in_source_output_ignored():
    # an `#eval` in the checked source (line 1) prints a fake axioms line; only lines at or after
    # the appended #print axioms (line 2) count
    (ok, why, _), ax, _ = _run([_msg("information", f"'T' depends on axioms: {STD}", line=1)])
    assert not ok and "axioms" in why


def test_judge_kernel_bypass_and_no_declarations():
    src = "set_option debug.skipKernelTC true\ntheorem T : False := sorry\n#print axioms T\n"
    (ok, why, _), _, _ = _run([_msg("information", f"'T' depends on axioms: {STD}", line=3)], source=src)
    assert not ok and "skipKernelTC" in why
    ok, why, _ = judge(0, [], {}, [], "", False)
    assert not ok


def test_other_files_messages_ignored_and_multiline_axioms():
    lines = [_msg("warning", "unused", f="/lib/Other.lean"),
             _msg("information", "'T' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]", line=2),
             "✔ [1/2] Built something", "REALFP not json"]
    (ok, _, trust), ax, _ = _run(lines)
    assert ok and len(ax["T"]) == 3


def test_enclosure_lines():
    (ok, _, _), _, encl = _run([_msg("information", "REALFP_ENCL a_0_1 11 22\nplain", line=1),
                                _msg("information", f"'T' depends on axioms: {STD}", line=2)])
    assert encl == {"a_0_1": "11 22"}


def test_text_fallback_parser():
    out = ("/p/File.lean:3:2: error(lean.unknownIdentifier): Unknown identifier `zz`\n"
           "⚠ [1/2] Replayed Lib\nwarning: Lib.lean:1:1: foo\n\nHint: x\n"
           "'T' depends on axioms: [propext]\n")
    msgs, ax, _, _ = parse_output(out, "/p/File.lean")
    assert msgs[0].severity == "error" and "zz" in msgs[0].text
    assert ax["T"] == ["propext"]


# ---------------------------------------------------------------- project helpers
def test_find_theorems_namespaces():
    src = """namespace A.B
theorem t1 : True := trivial
section
lemma t2 : True := trivial
end
private theorem hid : True := trivial
end A.B
@[simp] theorem _root_.top : True := trivial
theorem t3 (x : Nat) : x = x := rfl
"""
    assert realfp.find_theorems(src) == ["A.B.t1", "A.B.t2", "top", "t3"]


def test_name_examples():
    from realfp.project import name_examples
    s, names = name_examples("example : 1 = 1 := rfl\n@[simp] example : 2 = 2 := rfl\ntheorem x : True := trivial\n")
    assert names == ["realfpExample1", "realfpExample2"] and "theorem realfpExample2" in s


def test_init_scaffold(tmp_path):
    p = realfp.init(tmp_path / "proj", name="my proj")
    tc = (tmp_path / "proj" / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == realfp.LEAN_TOOLCHAIN
    # consistent with the repository's pinned versions
    assert (REPO / "lean-toolchain").read_text(encoding="utf-8").strip() == realfp.LEAN_TOOLCHAIN
    assert (REPO / "RealFPMathlib" / "lean-toolchain").read_text(encoding="utf-8").strip() == realfp.LEAN_TOOLCHAIN
    lf = (tmp_path / "proj" / "lakefile.toml").read_text(encoding="utf-8")
    assert 'name = "realfp_mathlib"' in lf and f'rev = "{realfp.REALFP_REV}"' in lf
    assert 'subDir = "RealFPMathlib"' in lf and 'name = "my_proj"' in lf
    assert p.kind == "mathlib"
    with pytest.raises(realfp.RealfpError):
        realfp.init(tmp_path / "proj")            # never overwrites silently
    realfp.init(tmp_path / "proj", overwrite=True)


def test_init_local_path(tmp_path):
    p = realfp.init(tmp_path / "p2", realfp_path=REPO)
    lf = (tmp_path / "p2" / "lakefile.toml").read_text(encoding="utf-8")
    assert "path = " in lf and "RealFPMathlib" in lf and "git" not in lf
    with pytest.raises(realfp.RealfpError):
        realfp.init(tmp_path / "p3", realfp_path=tmp_path)


def test_versions_match_repo():
    import re
    pp = (REPO / "python" / "pyproject.toml").read_text(encoding="utf-8")
    lake = (REPO / "lakefile.lean").read_text(encoding="utf-8")
    v = re.search(r'version := v!"([^"]+)"', lake).group(1)
    assert f'version = "{v}"' in pp and realfp.__version__ == v and realfp.REALFP_REV == "v" + v


def test_no_project_error(tmp_path, monkeypatch):
    monkeypatch.delenv("REALFP_PROJECT", raising=False)
    monkeypatch.chdir(tmp_path)
    with pytest.raises(realfp.RealfpError):
        realfp.Project()


# ---------------------------------------------------------------- emitters (text only)
def test_emit_solve_exact_data_and_statement():
    A = np.array([[0.1, 0.2], [0.3, 0.7]])
    f = linalg.emit_solve(A, None)
    assert "3602879701896397 / 36028797018963968" in f.source        # exact binary value of 0.1
    assert "native_decide" in f.source and f.native and "bounds_of_certWithin" in f.source
    assert f.declarations == ["RealfpGen.solve.invertible", "RealfpGen.solve.solution"]
    assert "sorry" not in f.source


def test_emit_solve_rationals_stay_exact():
    H = [[Fraction(1, i + j + 1) for j in range(3)] for i in range(3)]
    f = linalg.emit_solve(H, [1, 2, 3])
    assert "(1 / 3 : ℚ)" in f.source and "(1 / 5 : ℚ)" in f.source


def test_lin_certificate_well_conditioned():
    rng = np.random.default_rng(1)
    A = rng.standard_normal((8, 8)) + 8 * np.eye(8)
    R, Xt, D, alpha = linalg.lin_certificate(A, np.ones((8, 1)))
    assert alpha < 1e-10 and np.all(D > 0) and np.allclose(A @ Xt, 1)


def test_lin_certificate_ill_conditioned_flagged():
    n = 14
    H = np.array([[1 / (i + j + 1) for j in range(n)] for i in range(n)])
    *_, alpha = linalg.lin_certificate(H, np.ones((n, 1)))
    assert alpha >= 1                       # binary64 inverse too poor: refuse, do not claim


def test_emit_eig_requires_exact_symmetry():
    with pytest.raises(ValueError):
        linalg.emit_eig([[1, 2], [3, 1]])
    f = linalg.emit_eig([[2, 1], [1, 2]], [(0.5, 1.5), (2.5, 3.5)], pd=True)
    assert "posDef" in f.source and f.declarations[-1].endswith("posDef")
    with pytest.raises(ValueError):
        linalg.emit_eig([[2, 1], [1, 2]], [(-1, 1), (2, 3)], pd=True)   # lmin <= 0


def test_exact_ldl():
    assert linalg.exact_ldl_pivots([[2, 1], [1, 2]]) == [Fraction(2), Fraction(3, 2)]
    assert linalg.exact_ldl_pivots([[1, 2], [2, 1]]) is None
    assert "pos_def" in linalg.emit_pos_def([[2, 1], [1, 2]]).source


def test_emit_bounds_statements():
    from realfp import bounds
    f = bounds.emit_bound("exp(x)", lo="1 + x", hi="1 + x + x**2", domain={"x": (0, 1)})
    assert "∀ x ∈ Set.Icc (0 : ℝ) (1 : ℝ)" in f.source and "theorem lower" in f.source and "theorem upper" in f.source
    f = bounds.emit_bound("x*y", hi=1, domain={"x": (0, Fraction(1, 2)), "y": (0, 1)}, trust="native", depth=30)
    assert "(trust := native) (depth := 30)" in f.source and f.native
    with pytest.raises(ValueError):
        bounds.emit_bound("x*y", hi=1, domain={"x": (0, 1)})            # no domain for y
    with pytest.raises(ValueError):
        bounds.emit_bound("x", hi=1, domain={"x": (0, 1)}, evil=3)      # unknown option
    with pytest.raises(expr.TranslationError):
        bounds.emit_bound("x**y", hi=1, domain={"x": (0, 1), "y": (0, 1)})
    with pytest.raises(ValueError):
        bounds.emit_bound("x", hi=1, domain={"x": (2, 1)})


def test_emit_sum_and_integral():
    from realfp import bounds
    f = bounds.emit_sum("1/i**2", "i", 1, 100, lo="pi**2/6 - 1/100")
    assert "Finset.Icc (1 : ℕ) 100" in f.source and "sum_bound" in f.source
    f = bounds.emit_sum("1/(i+1)", "i", 0, 100, hi=6, kind="range")
    assert "Finset.range 100" in f.source
    f = bounds.emit_integral("exp(-x**2)", 0, 1, lo=0.74)
    assert "∫ x in (0 : ℝ)..(1 : ℝ)" in f.source and "integral_bound" in f.source
    with pytest.raises(ValueError):
        bounds.emit_sum("1/i", "i", -1, 3, lo=0)


# ---------------------------------------------------------------- prechecks
def test_precheck_bound():
    ok = precheck.precheck_bound("exp(x)", hi="1+x+x**2", domain={"x": (0, 1)})
    bad = precheck.precheck_bound("exp(x)", hi="1+x", domain={"x": (0, 1)})
    assert ok.looks_true and "proves nothing" in ok.detail
    assert not bad.looks_true and bad.counterexample is not None
    assert "NOT a proof" in ok.note


def test_precheck_without_mpmath(monkeypatch):
    monkeypatch.setattr(precheck, "_mp", None)
    assert precheck.precheck_bound("sin(x)", hi="x", domain={"x": (0, 1)}).looks_true
    assert not precheck.precheck_bound("sin(x)", lo="x", domain={"x": (0.1, 1)}).looks_true


def test_precheck_sum_integral_linear():
    pytest.importorskip("mpmath")
    assert precheck.precheck_sum("1/i**2", "i", 1, 100, hi="1.64").looks_true
    assert not precheck.precheck_sum("1/i**2", "i", 1, 100, hi="1.6").looks_true
    assert precheck.precheck_integral("exp(-x**2)", 0, 1, lo=0.74, hi=0.75).looks_true
    assert not precheck.precheck_linear([[1, 2], [2, 4]]).looks_true
    assert precheck.precheck_linear([[1, 2], [3, 4]]).looks_true
    assert precheck.precheck_posdef([[2, 1], [1, 2]]).looks_true


def test_cli_doctor_and_errors(capsys, tmp_path):
    from realfp import cli
    with pytest.raises(SystemExit) as e:
        cli.main(["--project", str(tmp_path), "doctor"])
    assert e.value.code == 2
    assert cli.main(["init", str(tmp_path / "x")]) == 0
    assert (tmp_path / "x" / "lakefile.toml").exists()
    assert cli.main(["--project", str(tmp_path / "x"), "bound", "x**y", "--hi", "1", "--var", "x=0:1"]) == 2


def test_unrunnable_lake_not_available(tmp_path):
    # A path that exists but cannot run (exit 1) is not Project.available().
    # On native Windows this is the Smart App Control case: the elan shim is
    # found, then lake --version fails because the toolchain is blocked.
    realfp.init(tmp_path / "proj")
    if os.name == "nt":
        fake = tmp_path / "lake.bat"
        fake.write_text("@echo off\r\nexit /b 1\r\n", encoding="utf-8")
    else:
        fake = tmp_path / "lake"
        fake.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
        fake.chmod(fake.stat().st_mode | stat.S_IEXEC)
    proj = realfp.Project(tmp_path / "proj", lake=str(fake))
    assert proj.lake is not None
    assert proj.lake_ok is False
    assert not proj.available()
    info = proj.info()
    assert info["lake_ok"] is False and info.get("lake_version")


def test_primed_declaration_names():
    (ok, _, _), ax, _ = _run([_msg("information", "'add_comm'' does not depend on any axioms", line=3)])
    assert ax == {"add_comm'": []}
