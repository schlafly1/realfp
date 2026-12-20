"""Tests for Interval64.min/max/of_rational, real-number lifting in certify.enclosure,
and trace/tape certificates (certify.trace / certify.tape).
"""
from __future__ import annotations

import os
import pytest

from realfp import certify
from realfp.interval import Interval64, available_backends, load_backend
from realfp.project import Project


def _project():
    return Project(os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "RealFPMathlib")))


# ---- Python conveniences: min, max, of_rational -----------------------------

@pytest.mark.parametrize("backend_name", available_backends())
def test_min_max_of_rational(backend_name):
    I = load_backend(backend_name).Interval64
    a = I(1.0, 5.0)
    b = I(2.0, 4.0)
    assert a.min(b).same_bits(I(1.0, 4.0))
    assert a.max(b).same_bits(I(2.0, 5.0))
    assert a.min(I.invalid()).is_invalid
    assert a.max(I.invalid()).is_invalid
    assert I.of_rational(1, 3).same_bits(I.from_rat(1, 3))
    assert I.of_rational(-22, 7).same_bits(I.from_rat(-22, 7))


# ---- certify.enclosure with lift_real=True ----------------------------------

def test_enclosure_lift_real_kernel_thirds():
    X = Interval64.from_rat(1, 3)
    # 3 * (1/3) is exact 1 in ℝ; take (1/3) + (1/3) + (1/3) - 2 < 0
    cert = certify.enclosure(
        expr="x + y + z - 2",
        inputs={"x": X, "y": X, "z": X},
        claim="hi < 0",
        mode="kernel",
        name="ThirdsLiftKernel",
        lift_real=True,
    )
    assert "theorem real_enclosure" in cert.source
    assert "theorem real_claim" in cert.source
    res = cert.check(project=_project())
    assert res.proved, res.stderr or res.stdout
    assert "sorryAx" not in res.axioms
    assert "Lean.ofReduceBool" not in res.axioms


def test_enclosure_lift_real_kernel_ops():
    X = Interval64(2.0, 3.0)
    Y = Interval64(-2.0, -1.0)
    cert = certify.enclosure(
        expr="sqr(x) + abs(y) + sqrt(x) - 1",
        inputs={"x": X, "y": Y},
        claim="lo > 0",
        mode="kernel",
        name="OpsLiftKernel",
        lift_real=True,
    )
    res = cert.check(project=_project())
    assert res.proved, res.stderr or res.stdout
    assert "sorryAx" not in res.axioms
    assert "Lean.ofReduceBool" not in res.axioms


def test_enclosure_lift_real_native_div():
    A = Interval64(1.0, 2.0)
    B = Interval64(2.0, 4.0)
    cert = certify.enclosure(
        expr="a / b",
        inputs={"a": A, "b": B},
        claim="lo >= 0",
        mode="native",
        name="DivLiftNative",
        lift_real=True,
    )
    res = cert.check(project=_project())
    assert res.proved, res.stderr or res.stdout
    assert "sorryAx" not in res.axioms


# ---- certify.trace / certify.tape -------------------------------------------

def test_trace_kernel_lift_real():
    assert certify.tape is certify.trace
    with certify.trace("SharedDagKernel", mode="kernel", lift_real=True) as tr:
        x = tr.input("x", Interval64(2.0, 3.0))
        y = tr.input("y", Interval64(1.0, 2.0))
        t = x * y + 1           # shared subexpression
        out = t.sqr() - t       # uses t twice without re-evaluating
    cert = tr.certificate(out, claim="lo > 0")
    assert cert.num_steps == len(tr.steps)
    assert "theorem real_enclosure" in cert.source
    assert "theorem real_claim" in cert.source
    res = cert.check(project=_project())
    assert res.proved, res.stderr or res.stdout
    assert "sorryAx" not in res.axioms
    assert "Lean.ofReduceBool" not in res.axioms


def test_trace_native_with_div():
    with certify.tape("DivTraceNative", mode="native", lift_real=True) as tr:
        a = tr.input("a", Interval64(1.0, 2.0))
        b = tr.input("b", Interval64(0.0, 4.0))
        q = a / b               # tight IEEE 1788: [0.25, +inf]
    cert = tr.certificate(q, claim="lo > 0")
    res = cert.check(project=_project())
    assert res.proved, res.stderr or res.stdout
    assert "sorryAx" not in res.axioms


def _std_axioms(res):
    """No sorryAx and no native_decide (Lean.ofReduceBool / Lean.ofReduceNat) in any declaration."""
    for decl, axs in res.axioms.items():
        for bad in ("sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat"):
            assert bad not in axs, (decl, axs)


def test_enclosure_lift_real_kernel_div():
    A = Interval64(1.0, 2.0)
    B = Interval64(2.0, 4.0)
    cert = certify.enclosure(
        expr="a / b + 1",
        inputs={"a": A, "b": B},
        claim="lo >= 0",
        mode="kernel",
        name="DivLiftKernel",
        lift_real=True,
    )
    assert "div_toI" in cert.source
    assert "theorem real_enclosure" in cert.source
    assert "theorem real_claim" in cert.source
    assert "(hne_" in cert.source
    res = cert.check(project=_project())
    assert res.proved, res.stderr or res.stdout
    _std_axioms(res)


def test_enclosure_lift_real_kernel_div_no_claim():
    A = Interval64(-3.0, 3.0)
    B = Interval64(-4.0, -1.0)
    cert = certify.enclosure(
        expr="(a + 1) / b",
        inputs={"a": A, "b": B},
        mode="kernel",
        name="DivLiftKernelNoClaim",
        lift_real=True,
    )
    assert "div_toI" in cert.source
    assert "theorem real_enclosure" in cert.source
    assert "theorem real_claim" not in cert.source
    res = cert.check(project=_project())
    assert res.proved, res.stderr or res.stdout
    _std_axioms(res)


def test_trace_kernel_lift_real_with_div():
    with certify.tape("DivTraceKernel", mode="kernel", lift_real=True) as tr:
        a = tr.input("a", Interval64(1.0, 2.0))
        b = tr.input("b", Interval64(0.0, 4.0))
        q = a / b               # tight IEEE 1788: [0.25, +inf]
    cert = tr.certificate(q, claim="lo > 0")
    assert "div_toI" in cert.source
    assert "theorem real_enclosure" in cert.source
    assert "theorem real_claim" in cert.source
    res = cert.check(project=_project())
    assert res.proved, res.stderr or res.stdout
    _std_axioms(res)


def test_trace_kernel_lift_real_shared_with_div():
    with certify.trace("SharedDivTraceKernel", mode="kernel", lift_real=True) as tr:
        a = tr.input("a", Interval64(1.0, 2.0))
        b = tr.input("b", Interval64(2.0, 4.0))
        t = a * b + 1           # shared subexpression
        out = t / b + t / a     # t used twice, two divisions
    cert = tr.certificate(out, claim="lo > 0")
    assert cert.source.count("div_toI") == 2
    assert "theorem real_claim" in cert.source
    res = cert.check(project=_project())
    assert res.proved, res.stderr or res.stdout
    _std_axioms(res)
