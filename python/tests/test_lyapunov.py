"""Lyapunov / Stein stability certificates (`realfp.lyapunov`, docs/Optimization.md)."""
from fractions import Fraction

import pytest

import realfp
from realfp.lyapunov import certificate, emit_lyapunov, q_matrix
from realfp.linalg import exact_ldl_pivots

pytest.importorskip("scipy")


def test_certificate_offline():
    A = [[-1, 2], [0, -3]]
    P = certificate(A, "hurwitz")
    assert P and exact_ldl_pivots(P) and exact_ldl_pivots(q_matrix(A, P, "hurwitz"))
    assert certificate([[0, 1], [-1, 0]], "hurwitz") is None        # marginal: no certificate
    assert certificate([[2, 0], [0, 0.5]], "schur") is None           # |λ| = 2
    src = emit_lyapunov(A, P, "hurwitz").source
    assert "hurwitz_of_lyapunov" in src and "decide +kernel" in src


def test_lyapunov_lean(project):
    r = realfp.lyapunov([[0, 1, 0], [0, 0, 1], [-6, -11, -6]])
    assert r.proved and r.trust == "kernel"
    s = realfp.lyapunov([["0.5", "0.4"], ["-0.3", "0.6"]], kind="schur")
    assert s.proved
    # a wrong certificate is rejected by Lean (P not positive definite)
    bad = realfp.lyapunov([[-1, 0], [0, -1]], P=[[1, 0], [0, -1]])
    assert not bad.proved
