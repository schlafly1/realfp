"""Block-diagonal SDPs (``realfp.BlockSDP``, ``docs/SDP.md``)."""
import os
import subprocess
import sys
from fractions import Fraction

import pytest

import realfp
from realfp import _search

from conftest import REPO, sdp_search_ok

HAVE_TOOLS = _search.find_script("sdp") is not None
pytestmark = pytest.mark.skipif(not HAVE_TOOLS, reason="needs a realfp checkout (sdp/ tool)")

# max 2 X0[0,1] + X1/2  s.t.  tr X0 + X1 = 1,  X0[0,0] <= 3   (optimum 1, minimum -1)
B2 = realfp.BlockSDP.from_blocks(
    [[[0, 1], [1, 0]], [[0.5]]],
    [[[[1, 0], [0, 1]], [[1]]], [[[1, 0], [0, 0]], None]], [1, 3], ["eq", "le"])
B2_EXACT = "realfp-sdp-cert 1\nsense le\nbound 1.001\nlambda 1/2000\ny 1001/1000 0\n"
B2_FLOAT = "realfp-sdpf-cert 1\nsense le\nbound 1.001\nlambda 3f40624dd2f1a9fc\ny 3ff004189374bc6a 0000000000000000\n"


def test_block_text_roundtrip():
    t = B2.to_text()
    assert "blocks 2 1" in t and "obj 0:0:1:1 1:0:0:1/2" in t
    assert "row eq 1 0:0:0:1 0:1:1:1 1:0:0:1" in t and "row le 3 0:0:0:1" in t
    B = realfp.BlockSDP.from_text(t)
    assert B.sizes == [2, 1] and B.to_text() == t
    # one block from a single-block SDP
    s = realfp.SDP.maxcut(3, [(0, 1), (1, 2)])
    b = realfp.BlockSDP.from_sdp(s)
    assert b.sizes == [3] and b.m == 3
    assert realfp.BlockSDP.from_text(s.to_text()).to_text() == b.to_text()


def test_block_bad_input():
    with pytest.raises(ValueError):
        realfp.BlockSDP([2], [(1, 0, 0, 1)])          # no block 1
    with pytest.raises(ValueError):
        realfp.BlockSDP([2], [(0, 2, 0, 1)])          # outside block 0
    with pytest.raises(ValueError):
        realfp.BlockSDP([], [])


def test_block_verify():
    assert B2.verify(B2_EXACT, bound="1.001").ok
    assert B2.verify(B2_FLOAT, bound="1.001").ok
    assert not B2.verify(B2_EXACT, bound="1")
    assert B2.verify(B2_EXACT, sense="ge", bound="-1.001").ok
    # y = 0.9: block 0 indefinite
    r = B2.verify("realfp-sdp-cert 1\nlambda 0\ny 9/10 0\n")
    assert not r.ok and "block 0" in r.reason
    # y = 0.4: block 0 fine at λ = -1/2 ... but block 1 (0.4 - 0.5) is not
    r = B2.verify("realfp-sdp-cert 1\nlambda 0\ny 2 0\n")
    assert r.ok
    r = B2.verify("realfp-sdp-cert 1\nlambda 0\ny 2/5 0\n")
    assert not r.ok
    # λ < 0 needs μ with Σ μᵢ Aᵢ = I in every block
    assert B2.verify("realfp-sdp-cert 1\nlambda -1/100000\ny 1 0\nmu 1 0\n").ok
    assert not B2.verify("realfp-sdp-cert 1\nlambda -1/100000\ny 1 0\nmu 0 1\n").ok


def test_block_lean_snippet():
    src = B2.lean(B2_EXACT, name="b2")
    assert "def D : RatBSDP :=\n  { sizes := #[2, 1]," in src
    assert "∀ X : D.Mat, (∀ k, (X k).PosSemidef) → D.feasible X → D.objVal X ≤" in src
    src = B2.lean(B2_FLOAT, name="b2f")
    assert "parseB \"realfp-sdp-data 1" in src
    assert "¬ ∃ X : D.Mat, (∀ k, (X k).PosSemidef) ∧ D.feasible X" in B2.statement("inf")


@pytest.mark.skipif(not sdp_search_ok(), reason="needs numpy, cvxpy and clarabel for the SDP search")
@pytest.mark.parametrize("exact", [False, True])
def test_block_certificate(exact):
    c = B2.certificate(exact=exact)
    assert abs(float(c.bound) - 1) < 1e-6 and B2.verify(c).ok
    c = B2.certificate("ge", exact=exact)
    assert abs(float(c.bound) + 1) < 1e-6 and B2.verify(c).ok
    # three copies of the C5 max-cut relaxation
    s = realfp.SDP.maxcut(5, [(i, (i + 1) % 5) for i in range(5)])
    one = realfp.BlockSDP.from_sdp(s)
    three = realfp.BlockSDP([5, 5, 5], [(k, p, q, v) for k in range(3) for _, p, q, v in one.obj],
                            [(kd, b, [(k, p, q, v) for _, p, q, v in es]) for k in range(3) for kd, b, es in one.rows])
    c = three.certificate(exact=exact)
    assert abs(float(c.bound) - 3 * (25 / 8 + 5 * 5 ** 0.5 / 8)) < 1e-5 and three.verify(c).ok


@pytest.mark.skipif(not sdp_search_ok(), reason="needs numpy, cvxpy and clarabel for the SDP search")
def test_block_infeasible():
    B = realfp.BlockSDP([1, 1], [], [("eq", -1, [(0, 0, 0, 1), (1, 0, 0, 1)])])
    c = B.certificate("inf")
    assert B.verify(c, sense="inf").ok


def run_cli(*args):
    # The CLI writes UTF-8 (Lean source has \u2200, \u2192, ...); decode it as UTF-8 rather than the
    # locale encoding (cp1252 on Windows, where text=True otherwise fails to decode).
    env = dict(os.environ, PYTHONPATH=str(REPO / "python" / "src"), PYTHONIOENCODING="utf-8")
    return subprocess.run([sys.executable, "-m", "realfp", *args], capture_output=True, text=True,
                          encoding="utf-8", env=env)


def test_cli_block_check(tmp_path):
    (tmp_path / "b2.sdp").write_text(B2.to_text())
    (tmp_path / "b2.cert").write_text(B2_EXACT)
    r = run_cli("sdp", str(tmp_path / "b2.sdp"), "--check", str(tmp_path / "b2.cert"), "--lean")
    assert r.returncode == 0 and "re-check ok" in r.stderr and "RatBSDP" in r.stdout


def test_lean_block_handwritten(project):
    r = B2.prove(B2_EXACT, name="b2x", bound="1.001")
    assert r.proved and r.trust == "kernel"
    r = B2.prove(B2_FLOAT, name="b2f", bound="1.001")
    assert r.proved and r.trust == "native"
    r = B2.prove(B2_EXACT, name="b2t", bound="1", precheck=False)      # Lean itself rejects
    assert not r.proved
