# Releasing `realfp` (Lean tag, GitHub release, PyPI)

The Python package is on PyPI: <https://pypi.org/project/realfp/>. Version 0.2.0 was the first
upload (3 December 2026). `pip install realfp==0.2.0` installs it. That release is **pure Python**.
The current release is 0.3.1 (tag `v0.3.1`, 24 December 2026). Pushing the tag does not publish
anything: 0.3.1 reaches PyPI only when its GitHub Release is published (step 5 below).
Since 0.2.0 the package gained an optional C extension, `realfp._iv64` (the `realfp.Interval64`
kernels): it is compiled at install time when a C compiler is available, and otherwise realfp falls
back to ctypes or exact pure Python (`realfp.backend()` says which). Either way the package does
**not** include Lean or Mathlib; certificate checking still needs [elan](https://github.com/leanprover/elan)
and a Lean project that depends on realfp (`realfp.init` scaffolds one, pinned to the matching tag).

## Day to day: nothing is published

Work on `main` (or a branch) as usual: features, docs, README, paper. Pushes and new tags do **not**
publish anything. `main` may be ahead of the PyPI release; users who want unreleased changes install
from GitHub (`pip install "git+https://github.com/schlafly1/realfp.git#subdirectory=python"`).
Keep entries for the next release under `## Unreleased` in `CHANGELOG.md` as you go.

## Making a release (for example 0.3.1)

1. Rename `## Unreleased` in `CHANGELOG.md` to `## [0.3.1] — date`, and add a new empty `## Unreleased`.
2. Bump the version everywhere it appears:
   * `python/pyproject.toml` (`version`),
   * `python/src/realfp/_version.py` (`__version__` and `REALFP_REV`, the tag `realfp.init` pins by default),
   * `lakefile.lean` (`version := v!"..."`),
   * `wasm/package.json` (`"version"`),
   * `CITATION.cff` (`version`; the frozen `paper/realfp-v0.2.0.*` file names stay as they are),
   * `README.md` (the release overview headings, the PyPI install lines, and the `@ "v0.3.1"` dependency pin),
   * `RealFPMathlib/lakefile.lean` and `docbuild/lakefile.toml` (package versions),
   * `CHANGELOG.md` (promote `## Unreleased`, step 1),
   * the other `@v0.3.1` pins in docs (`rg "0\.3\.0"` finds them).
3. Run the tests (Lean core and Mathlib builds, `interval64_tests`, `python -m pytest`,
   `realfp doctor`), and rebuild the paper.
4. Merge to `main`, then tag: `git tag -a v0.3.1 -m "realfp v0.3.1" && git push origin v0.3.1`.
   Tagging does not publish to PyPI.
5. On GitHub create a release from that tag (paste the CHANGELOG section as the notes).
   **Publishing the release starts the PyPI upload.** The workflow
   [`.github/workflows/pypi-release.yml`](../.github/workflows/pypi-release.yml)
   (the live release workflow) builds from the tag, fails if
   `pyproject.toml` has a different version than the tag, runs `twine check`, and uploads with
   PyPI trusted publishing (no stored password or token).
6. Check: `pip install realfp==0.3.1` in a clean venv and `realfp --version`.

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
| `dependencies` | none; extras `numpy`, `scipy`, `lp`, `sdp`, `sos`, `mpmath`, `sympy`, `all`, `test` |
| package data | `realfp/_csrc/*.h` (the vendored kernel headers for the C extension); Lean is not included |
| C extension | optional `realfp._iv64`, declared in `python/setup.py`; `REALFP_REQUIRE_EXT=1` makes a build failure fatal |

## Wheels for different platforms

Wheels are built on GitHub Actions. [`.github/workflows/wheels.yml`](../.github/workflows/wheels.yml)
("Wheels", started by hand with workflow_dispatch) runs `pypa/cibuildwheel` on six runners:
`ubuntu-latest` and `ubuntu-24.04-arm` (Linux x86_64 and aarch64, manylinux), `macos-15-intel` and
`macos-15` (macOS x86_64 and arm64; the earlier `macos-13` and `macos-14` runners are retired), and `windows-latest` and `windows-11-arm` (Windows x64 and ARM64). The
`[tool.cibuildwheel]` settings in `python/pyproject.toml` build CPython 3.9 to 3.13 wheels for
x86_64 and aarch64 on Linux, x86_64 and arm64 on macOS, and AMD64 and ARM64 on Windows (32-bit,
PyPy and musllinux are skipped).
In both workflows each runner builds only its native
architecture (`CIBW_ARCHS`: `ubuntu-latest` x86_64, `ubuntu-24.04-arm` aarch64, `macos-15-intel`
x86_64, `macos-15` arm64, `windows-latest` AMD64, `windows-11-arm` ARM64), and each wheel job has
`timeout-minutes: 60`. Builds use `REALFP_REQUIRE_EXT=1`, so a wheel without the compiled
extension fails the build; each wheel is tested with `tests/test_interval64.py`. A separate job
builds the sdist, which contains the C sources and vendored headers, so `pip install` from the
sdist compiles the extension where a compiler exists and otherwise installs the pure-Python
fallback. The wheels are uploaded as workflow artifacts; the workflow does not publish to PyPI.

**Publishing binary wheels to PyPI:** the live release workflow
[`.github/workflows/pypi-release.yml`](../.github/workflows/pypi-release.yml) builds the sdist and
the multi-platform wheels with `cibuildwheel` on the same six runners as `wheels.yml`, checks that
the package version matches the tag, collects the sdist and all wheels into `dist/` (each wheel is built by one
runner; if a same-named file appears twice, identical copies are merged and different contents
fail the job), runs `twine check`, and publishes `dist/*` with
`pypa/gh-action-pypi-publish@release/v1` using the `pypi` environment and `id-token: write`
(trusted publishing). A manual run without `confirm` = `publish` builds everything but does not
upload. Changing `.github/workflows/` needs a token with the `workflow` scope (see above).

## Manual build check (no upload)

```bash
python -m venv /tmp/realfp-build && /tmp/realfp-build/bin/python -m pip install -U pip build twine
cd python && /tmp/realfp-build/bin/python -m build --outdir /tmp/realfp-dist
/tmp/realfp-build/bin/twine check /tmp/realfp-dist/*
```

Build output (`python/dist/`, `python/build/`) is gitignored and must not be committed.
