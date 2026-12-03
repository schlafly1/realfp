# Releasing `realfp` (Lean tag, GitHub release, PyPI)

The Python package is on PyPI: <https://pypi.org/project/realfp/>. Version 0.2.0 was the first
upload (3 December 2026). `pip install realfp==0.2.0` installs it. The wheel contains **only the
Python side**; users still need [elan](https://github.com/leanprover/elan) and a Lean project that
depends on realfp (`realfp.init` scaffolds one, pinned to the matching tag).

## Day to day: nothing is published

Work on `main` (or a branch) as usual: features, docs, README, paper. Pushes and new tags do **not**
publish anything. `main` may be ahead of the PyPI release; users who want unreleased changes install
from GitHub (`pip install "git+https://github.com/schlafly1/realfp.git#subdirectory=python"`).
Keep entries for the next release under `## Unreleased` in `CHANGELOG.md` as you go.

## Making a release (for example 0.2.1)

1. Rename `## Unreleased` in `CHANGELOG.md` to `## [0.2.1] — date`, and add a new empty `## Unreleased`.
2. Bump the version everywhere it appears: `version` in `python/pyproject.toml`,
   `__version__` in `python/src/realfp/_version.py`, the `@v0.2.0` pins in the lakefiles and docs
   (`rg "0\.2\.0"` finds them), and the default pin used by `realfp.init`.
3. Run the tests (Lean core and Mathlib builds, `interval64_tests`, `python -m pytest`,
   `realfp doctor`), and rebuild the paper.
4. Merge to `main`, then tag: `git tag -a v0.2.1 -m "realfp v0.2.1" && git push origin v0.2.1`.
5. On GitHub create a release from that tag (paste the CHANGELOG section as the notes).
   **Publishing the release starts the PyPI upload.** The workflow
   [`.github/workflows/pypi-release.yml`](../.github/workflows/pypi-release.yml)
   (a copy of [`pypi-release.yml.example`](pypi-release.yml.example)) builds from the tag, fails if
   `pyproject.toml` has a different version than the tag, runs `twine check`, and uploads with
   PyPI trusted publishing (no stored password or token).
6. Check: `pip install realfp==0.2.1` in a clean venv and `realfp --version`.

To republish or retry an existing tag, run the workflow by hand: Actions, "Publish Python package
to PyPI", Run workflow, `ref` = the tag, confirm = `publish`. PyPI versions are immutable: a version
can be yanked but never re-uploaded, so a broken release needs a new version number.

## PyPI setup (done once)

* Project `realfp` owned by the maintainer's PyPI account (2FA with a security key).
* Trusted publisher: owner `schlafly1`, repository `realfp`, workflow `pypi-release.yml`,
  environment `pypi`. The GitHub environment `pypi` is created by the first run.
* Changing `.github/workflows/` has to be pushed from a machine whose token has the `workflow`
  scope (the maintainer's cyber1; the assistant's token on the Linux box lacks it).

## Package metadata (`python/pyproject.toml`)

| field | value |
|---|---|
| `name` | `realfp` |
| `license` | Apache-2.0 |
| `readme` | `python/README.md` (the PyPI long description) |
| `requires-python` | `>=3.9` |
| `dependencies` | `numpy>=1.22`; extras `scipy`, `sos`, `mpmath`, `sympy`, `all`, `test` |
| package data | none: the package is pure Python and does not include Lean |

## Manual build check (no upload)

```bash
python -m venv /tmp/realfp-build && /tmp/realfp-build/bin/python -m pip install -U pip build twine
cd python && /tmp/realfp-build/bin/python -m build --outdir /tmp/realfp-dist
/tmp/realfp-build/bin/twine check /tmp/realfp-dist/*
```

Build output (`python/dist/`, `python/build/`) is gitignored and must not be committed.
