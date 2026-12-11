"""Two-sided min/max enclosures `sInf/sSup (f '' box) ∈ Set.Icc lo hi` (`realfp.enclose_min`,
docs/Optimization.md).  Lean tests need a realfp project with Mathlib; SOS needs cvxpy/clarabel."""
from fractions import Fraction

import pytest

import realfp
from realfp.nlopt import emit_enclosure


def test_emit_shapes():
    f = emit_enclosure("x**2 - x", {"x": (0, 1)}, "-0.2501", "-0.2499")
    assert "sInf ((fun x : ℝ =>" in f.source and "RealFP.NL.sInf_image_mem_Icc_of" in f.source
    g = emit_enclosure("x*y", {"x": (0, 1), "y": (-1, 1)}, -1, 0, maximize=True)
    assert "Set.univ.pi ![" in g.source and "sSup" in g.source and "fin_cases" in g.source
    with pytest.raises(ValueError):
        emit_enclosure("x", {"x": (0, 1)}, 1, 0)
    with pytest.raises(ValueError):
        emit_enclosure("x + y", {"x": (0, 1)}, 0, 2)


def test_enclose_min_1d(project):
    e = realfp.enclose_min("x**2 - x", {"x": (0, 1)}, digits=4)
    assert e.proved and e.lo <= Fraction(-1, 4) <= e.hi and e.width <= Fraction(2, 10**4)


def test_enclose_given_and_wrong(project):
    e = realfp.enclose_min("x**2 + y**2 - x*y + x", {"x": (-1, 1), "y": (-1, 1)},
                           lo=Fraction(-1, 2), hi=0)
    assert e.proved and e.estimate is None
    bad = realfp.enclose_min("x**2 - x", {"x": (0, 1)}, lo="-0.2", hi=0)   # min is -1/4 < -0.2
    assert not bad.proved


def test_enclose_max(project):
    e = realfp.enclose_max("x*exp(-x)", {"x": (0, 3)}, digits=5)
    assert e.proved and e.lo <= Fraction(36788, 100000) and e.hi >= Fraction(36787, 100000)


def test_enclose_sos(project):
    pytest.importorskip("cvxpy")
    e = realfp.enclose_min("x**4 - 3*x**2 + y**2 + x*y", {"x": (-2, 2), "y": (-2, 2)},
                           method="sos", digits=4)
    assert e.proved and e.method == "sos" and e.width < Fraction(1, 100)
