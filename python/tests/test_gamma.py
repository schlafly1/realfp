"""Python expression support for Gamma and log-Gamma."""
import pytest

from realfp import expr


@pytest.mark.parametrize("source, expected", [
    ("gamma(x)", "(Real.Gamma x)"),
    ("math.gamma(x)", "(Real.Gamma x)"),
    ("lgamma(x)", "(RealFP.lgamma x)"),
    ("gamma(gamma(x))", "(Real.Gamma (Real.Gamma x))"),
])
def test_gamma_translation(source, expected):
    assert expr.translate(source, ["x"]) == (expected, ["x"])


def test_gamma_polynomial_rejected():
    with pytest.raises(expr.TranslationError):
        expr.translate("gamma(x)", ["x"], polynomial=True)


def test_gamma_free_variables():
    assert expr.free_variables("gamma(x) + lgamma(y)") == ["x", "y"]

def test_gamma_precheck():
    from realfp import precheck
    assert precheck.precheck_bound("gamma(x)", lo=0.885, hi=1, domain={"x": (1, 2)}).looks_true
    assert not precheck.precheck_bound("gamma(x)", lo=0.9, hi=1, domain={"x": (1, 2)}).looks_true
    assert precheck.precheck_bound("lgamma(x)", lo=5905, hi=5906, domain={"x": (1000, 1000)}).looks_true
