"""Versions this package was written against (kept in step with the realfp repository)."""

__version__ = "0.1.1"

#: Lean toolchain realfp is pinned to (contents of the repository's ``lean-toolchain``).
LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"

#: realfp git tag used by :func:`realfp.init` when no local checkout is given.
REALFP_REV = "v0.1.1"

#: URL of the realfp repository.
REALFP_URL = "https://github.com/schlafly1/realfp"
