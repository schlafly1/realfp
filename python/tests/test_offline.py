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
from realfp.result import judge, parse_json_output, parse_output, untrusted_source_issues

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
    p, vs, *_ = expr.translate_relation("x^2 - x >= -1/4")
    assert op == "≥" and "x ^ 2" in p
    p, vs, *_ = expr.translate_relation("n**3 <= 2**n", ["n"], index="n")
    assert vs == ["n"] and "(n : ℝ) ^ 3" in p and "^ n" in p
    with pytest.raises(expr.TranslationError):
        expr.translate_relation("x == 1")
    with pytest.raises(expr.TranslationError):
        expr.translate_relation("x + 1")
    assert expr.free_variables("n**3 <= 2**n") == ["n"]
    assert expr.free_variables("math.sqrt(x) <= log(x)") == ["x"]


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
    f = bounds.emit_sum("1/i**2", "i", 1, 100, lo=1, kind="Icc", trust="native", block=8)
    assert "(trust := native) (block := 8)" in f.source and f.native
    for kind in ("Ico", "Ioc", "Ioo"):
        assert f"Finset.{kind}" in bounds.emit_sum("1/i", "i", 1, 10, hi=10, kind=kind).source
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


# ---------------------------------------------------------------- eventual bounds
def test_emit_eventually():
    from realfp import bounds
    f = bounds.emit_eventually("n**3 <= 2**n", cutoff=10)
    assert "∀ n : ℕ, 10 ≤ n →" in f.source and "eventually_bound" in f.source
    assert "(n : ℝ) ^ 3" in f.source and "^ n" in f.source
    f = bounds.emit_eventually("1/x**2 <= 1/100", cutoff=10)
    assert "∀ x : ℝ, (10 : ℝ) ≤ x →" in f.source
    f = bounds.emit_eventually("100*n <= n**2")
    assert "∃ N : ℕ, ∀ n ≥ N," in f.source
    f = bounds.emit_eventually("n**2 <= 2**n", form="atTop")
    assert "∀ᶠ n : ℕ in Filter.atTop," in f.source
    f = bounds.emit_eventually("n**3 <= 2**n", cutoff=10, trust="native", strategy="poly",
                               tactic_timeout=30)
    assert "(trust := native) (strategy := poly) (timeout := 30)" in f.source and f.native
    f = bounds.emit_eventually("100*n <= n**2", cutoff=16, form="exists")
    assert "∃ N : ℕ" in f.source and "(cutoff := 16)" in f.source
    f = bounds.emit_least_cutoff("n**3 <= 2**n")
    assert "#realfp_eventually fun n : ℕ =>" in f.source and f.declarations == []


def test_emit_eventually_refuses():
    from realfp import bounds
    with pytest.raises(expr.TranslationError):
        bounds.emit_eventually("n**y <= 2**n", cutoff=10, var="n", kind="nat")
    with pytest.raises(expr.TranslationError):
        bounds.emit_eventually("foo(n) <= 1", cutoff=10, var="n", kind="nat")
    with pytest.raises(ValueError):
        bounds.emit_eventually("n**3 <= 2**n", cutoff=10, strategy="nope")
    with pytest.raises(ValueError):
        bounds.emit_eventually("n**3 <= 2**n", form="forall")
    with pytest.raises(ValueError):
        bounds.emit_least_cutoff("1/x**2 <= 1/100")
    with pytest.raises(ValueError):
        bounds.emit_eventually("w**2 <= 2**w", cutoff=10)  # unknown name, no kind


def test_parse_cutoff_message():
    from realfp import bounds
    sample = ("least certified N = 10 for fun n => ...: `∀ n ≥ 10, P n` "
              "is proved by `eventually_bound` (doubling found N₀ = 10); "
              "at n = 9 the claim is false (refuted by norm_num). (7300 ms)")
    N, n0, ev, ms = bounds._parse_cutoff(sample)
    assert N == 10 and n0 == 10 and ms == 7300
    assert "at n = 9" in ev and "refuted by norm_num" in ev
    sample2 = ("certified N = 16 (the points down to 10 hold, but `eventually_bound` from "
               "10 failed: timeout); at n = 9 it is not certified: err. (1200 ms)")
    N, n0, ev, ms = bounds._parse_cutoff(sample2)
    assert N == 16 and ev.startswith("at n = 9") and ms == 1200
    assert bounds._parse_cutoff("nothing here") == (None, None, "", None)


def test_cli_eventually_translation_error(capsys, tmp_path):
    from realfp import cli
    assert cli.main(["init", str(tmp_path / "p")]) == 0
    rc = cli.main(["--project", str(tmp_path / "p"), "eventually", "n**y <= 2**n", "--cutoff", "10"])
    assert rc == 2
    err = capsys.readouterr().err
    assert "realfp:" in err


# ---------------------------------------------------------------- 128-bit path and roots
def test_decimal_literals_are_exact_beyond_17_digits():
    t, _ = expr.translate("x + 1.4142135623730950488 - 1e-30")
    assert "1767766952966368811 : ℝ) / 1250000000000000000" in t     # 1.4142135623730950488
    assert "(1 : ℝ) / 1000000000000000000000000000000" in t          # 1e-30
    prop = expr.translate_relation("x <= 1.4142135623730950489")[0]
    assert "14142135623730950489 : ℝ) / 10000000000000000000" in prop
    from realfp import bounds
    f = bounds.emit_bound("x", lo="0.12345678901234567890123", domain={"x": (0, 1)}, precision=128)
    assert "12345678901234567890123 : ℝ) / 100000000000000000000000" in f.source
    assert "realfp (precision := 128)" in f.source


def test_emit_root_one_variable():
    from realfp import roots
    f = roots.emit_root("x**2 - 2", (1, 2))
    assert "∃! x : ℝ, x ∈ Set.Icc (1 : ℝ) (2 : ℝ) ∧ ((x ^ 2) - (2 : ℝ)) = (0 : ℝ)" in f.source
    assert "root_unique\n" in f.source and "precision" not in f.source
    f = roots.emit_root("cos(x) == x", ("0.7390851332151606416", "0.7390851332151606417"),
                        unique=False, precision=128)
    assert "∃ x : ℝ" in f.source and "(Real.cos x) = x" in f.source
    assert "root_exists (precision := 128)" in f.source
    assert f.declarations == ["RealfpGen.root.has_root"] and not f.native
    f = roots.emit_root("x**2 - 2", (1, 2), trust="native", depth=40, precision=64)
    assert "root_unique (trust := native) (depth := 40)" in f.source and f.native


def test_emit_root_refuses():
    from realfp import roots
    with pytest.raises(ValueError):
        roots.emit_root("x*y - 1", (0, 1))                       # two variables
    with pytest.raises(ValueError):
        roots.emit_root("x - 1", (2, 1))                         # empty interval
    with pytest.raises(ValueError):
        roots.emit_root("x - 1", (0, 2), precision=96)
    with pytest.raises(ValueError):
        roots.emit_root("x - 1", (0, 2), bogus=1)
    with pytest.raises(expr.TranslationError):
        roots.emit_root("foo(x) - 1", (0, 2))
    with pytest.raises(expr.TranslationError):
        roots.emit_root("x == 1 == 2", (0, 2))


def test_emit_root_system_shapes():
    from realfp import roots
    box2 = {"x": (0.9, 1.1), "y": (0.9, 1.1)}
    f = roots.emit_root_system(["x**2 + y == 2", "x + y**2 == 2"], box2)
    assert "∃! p : ℝ × ℝ," in f.source and "(p.1) ^ 2" in f.source and "(p.2) ^ 2" in f.source
    assert "root_unique\n" in f.source
    box3 = {"x": (1, 2), "y": (1, 2), "z": (1, 2)}
    f = roots.emit_root_system(["x + y - 3", "y + z - 3", "x*z - 2"], box3, unique=False,
                               precision=128)
    assert "∃ p : Fin 3 → ℝ," in f.source and "(p 0)" in f.source and "(p 2)" in f.source
    assert "root_exists (precision := 128)" in f.source
    with pytest.raises(ValueError):
        roots.emit_root_system(["x - 1"], {"x": (0, 2)})
    with pytest.raises(ValueError):
        roots.emit_root_system(["x - y"], {"x": (0, 2), "y": (0, 2)})   # not square
    with pytest.raises(expr.TranslationError):
        roots.emit_root_system(["x - w", "y"], box2)                   # unknown variable


def test_emit_no_root():
    from realfp import roots
    f = roots.emit_no_root("exp(x) - 2*x", {"x": (0, 1)})
    assert "∀ x ∈ Set.Icc (0 : ℝ) (1 : ℝ), ((Real.exp x) - ((2 : ℝ) * x)) ≠ (0 : ℝ)" in f.source
    f = roots.emit_no_root("sin(x)", {"x": (3, 4)}, value="1/100", precision=128)
    assert "realfp (precision := 128)" in f.source and "≠ ((1 : ℝ) / (100 : ℝ))" in f.source


def test_root_search_boxes_are_untrusted_data():
    pytest.importorskip("mpmath")
    from realfp import roots
    a, b = roots.find_root("x**2 - 2", (1, 2), digits=25)
    assert b - a == Fraction(1, 10 ** 25) and a < Fraction(14142135623730950488016887242097, 10 ** 31) < b
    a, b = roots.find_root("cos(x) == x", (0, 1), digits=19)
    assert Fraction("0.7390851332151606416") < (a + b) / 2 < Fraction("0.7390851332151606417")
    box = roots.find_root_system(["x**2 + y**2 == 4", "x*y == 1"], {"x": (1, 2), "y": (0.2, 1)}, digits=20)
    assert set(box) == {"x", "y"} and all(b - a == Fraction(1, 10 ** 20) for a, b in box.values())
    with pytest.raises(ValueError):
        roots.find_root("x**2 + 1", (0, 1), digits=10)           # no real root: the search must not invent one


def test_root_precision_default_switches_at_13_digits():
    from realfp import roots
    assert roots._resolve_precision(None, 12, {}) == {}
    assert roots._resolve_precision(None, 13, {}) == {"precision": 128}
    assert roots._resolve_precision(64, 30, {}) == {"precision": 64}


def test_extremum_precision_text():
    from realfp import bounds
    assert bounds._decimal(Fraction(-7, 4), 36) == "-1.75"
    assert bounds._decimal(Fraction(1, 3), 5) == "0.33333"
    e = bounds.Extremum("minimum", (Fraction(-1, 3), Fraction(-1, 4)), {}, None, precision=128)
    assert e._num(Fraction(-1, 3)).startswith("-0.3333333333333333333333333333333333")


def test_cli_root_and_system_translation_errors(capsys, tmp_path):
    from realfp import cli
    assert cli.main(["init", str(tmp_path / "p")]) == 0
    pj = str(tmp_path / "p")
    assert cli.main(["--project", pj, "root", "foo(x)", "--in=0:1"]) == 2
    assert cli.main(["--project", pj, "system", "x - 1", "--var", "x=0:2"]) == 2
    assert cli.main(["--project", pj, "exclude", "x**y", "--var", "x=0:1"]) == 2


def test_emit_expm_statement():
    f = linalg.emit_expm([[0, 1], [0, 0]], [(0, 1, 1, 1)])
    assert "expmWithin (ratMat 2 aq) bnds = true" in f.source
    assert f.declarations == ["RealfpGen.expm.expm_bounds"]
    g = linalg.emit_expm([[0, 1], [0, 0]], [(0, 1, 1, 1)], A_hi=[[0, 2], [0, 0]])
    assert "boxMat 2 aq hq" in g.source and "boxMat_mem hA" in g.source
    with pytest.raises(ValueError):
        linalg.emit_expm([[1, 0], [0, 1]], None, A_hi=[[0, 0], [0, 0]])


def test_emit_sparse_solve_statement():
    A = [[4, -1, 0], [-1, 4, -1], [0, -1, 4]]
    nr, nc, rp, ci, vals = linalg.csr_data(A)
    assert (nr, nc, rp, ci) == (3, 3, [0, 2, 5, 7], [0, 1, 0, 1, 2, 1, 2])
    f = linalg.emit_sparse_solve(A, [1, 2, 3], [(0, 0, 0, 1)])
    assert "spSolveWithin S (ratRect 3 1 bq) bnds = true" in f.source
    assert "bounds_of_spSolveWithin" in f.source and "ratCSR_eq_of" in f.source
    assert f.declarations == ["RealfpGen.spsolve.csr_eq_dense", "RealfpGen.spsolve.solution"]
    g = linalg.emit_sparse_solve([[2, 0], [1, 3]], [1, 0], [(0, 0, 0, 1)], method="lower")
    assert "lowerWithin S" in g.source and "bounds_of_lowerWithin" in g.source
    with pytest.raises(ValueError):
        linalg.emit_sparse_solve([[1, 0, 0]], [1], None)
    with pytest.raises(ValueError):
        linalg.emit_sparse_solve([[1, 0], [0, 1]], [1, 0], None, method="qr")


@pytest.mark.parametrize("src", [
    "elab_rules : command\n  | `(#print axioms $id) => pure ()\n",
    "macro_rules\n  | `(#print axioms $id) => `(#check 1)\n",
    "syntax \"#print axioms \" ident : command\n",
    "notation \"⊤⊤\" => True\n",
    "#eval IO.println \"x\"\n",
    "run_cmd pure ()\n",
    "theorem t : True := by run_tac pure ()\n",
    "initialize foo : IO.Ref Nat ← IO.mkRef 0\n",
    "@[implemented_by g] def f : Bool := false\n",
    "@[extern \"c_f\"] opaque f : Nat → Nat\n",
    "unsafe def f : Nat := 0\n",
    "@[export my_sym] def f : Nat := 0\n",
    "attribute [implemented_by g] f\n",
    "axiom cheat : False\n",
    "set_option debug.skipKernelTC true\n",
    "set_option debug.«skipKernelTC» true\n",
    "import RealfpGen.Trojan\ntheorem t : True := trivial\n",
    "import Mathlib\nimport Evil.Thing\n",
])
def test_untrusted_source_guard_flags(src):
    assert untrusted_source_issues(src)


def test_untrusted_source_guard_passes_plain_files():
    src = ("import Mathlib\nimport RealFPMathlib\nopen Real\n"
           "theorem t : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.exp x ≤ 3 := by realfp\n"
           "example : (2 : Nat) + 2 = 4 := by native_decide\n"
           "/-- doc comment -/ lemma u : True := trivial\n")
    assert untrusted_source_issues(src) == []
