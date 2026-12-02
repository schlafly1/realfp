"""Linear algebra: numpy finds the certificate, Lean's linCheck / eigCheck / ... verify it."""
from fractions import Fraction

import numpy as np

import realfp
from _common import project, show

project()


def hilbert(n):
    return [[Fraction(1, i + j + 1) for j in range(n)] for i in range(n)]


# H_6 is invertible, with an enclosure of every entry of the inverse (rounded to 3 digits).
show("H6 invertible + inverse enclosure", realfp.solve(hilbert(6), None, digits=3))

# A x = b with exact rational data: every solution lies in the proved bounds.
show("A x = b", realfp.solve([[4, 1], [2, 3]], [1, 2], digits=8))

# Eigenvalue enclosures and positive definiteness of a symmetric matrix (Gershgorin of X^-1 A X).
show("H6 positive definite", realfp.eigenvalues(hilbert(6), pd=True, digits=12))

# Exact rational LDL^T congruence, kernel-checked (no native_decide).
show("H8 positive definite (pos_def)", realfp.pos_def(hilbert(8)))

# Singular values, least squares, nonsymmetric eigenvalues.
show("singular values of H5", realfp.singular_values(hilbert(5)))
t = np.arange(8) / 7
show("least-squares line", realfp.least_squares([[1, float(x)] for x in t],
                                                [1 + 2 * float(x) + (0.01 if k % 2 else -0.01) for k, x in enumerate(t)]))
show("Hurwitz stability", realfp.stability([[-1, 2, 0], [0, -2, 1], [-1, 0, -3]], "hurwitz"))
