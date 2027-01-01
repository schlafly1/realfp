"""Python expression support for Riemann zeta and Bessel J0/J1."""
import pytest

from realfp import expr


@pytest.mark.parametrize("source, expected", [
    ("zeta(x)", "(RealFP.zeta x)"),
    ("besselJ0(x)", "(RealFP.besselJ0 x)"),
    ("besselJ1(x)", "(RealFP.besselJ1 x)"),
    ("j0(x)", "(RealFP.besselJ0 x)"),
    ("j1(x)", "(RealFP.besselJ1 x)"),
    ("zeta(x) + besselJ0(y) - besselJ1(x)", "(((RealFP.zeta x) + (RealFP.besselJ0 y)) - (RealFP.besselJ1 x))"),
])
def test_zeta_bessel_translation(source, expected):
    assert expr.translate(source, ["x", "y"])[0] == expected


def test_zeta_bessel_polynomial_rejected():
    for fn in ("zeta(x)", "besselJ0(x)", "besselJ1(x)"):
        with pytest.raises(expr.TranslationError):
            expr.translate(fn, ["x"], polynomial=True)


def test_zeta_bessel_free_variables():
    assert sorted(expr.free_variables("zeta(s) + besselJ0(x) + besselJ1(y)")) == ["s", "x", "y"]


def test_zeta_bessel_precheck():
    from realfp import precheck
    assert precheck.precheck_bound("zeta(x)", lo=1.2, hi=1.65, domain={"x": (2, 3)}).looks_true
    assert not precheck.precheck_bound("zeta(x)", lo=2.0, hi=3.0, domain={"x": (2, 3)}).looks_true
    assert precheck.precheck_bound("besselJ0(x)", lo=0.76, hi=1.01, domain={"x": (0, 1)}).looks_true
    assert precheck.precheck_bound("besselJ1(x)", lo=0.0, hi=0.6, domain={"x": (0, 1)}).looks_true
