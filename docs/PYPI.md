# Publishing `realfp` to PyPI (draft)

The Python package is **not on PyPI**. Install it from GitHub, as in the
[PYTHON.md Quickstart](PYTHON.md#quickstart): `git clone` and `pip install ./python`, or

```bash
pip install "git+https://github.com/schlafly1/realfp.git#subdirectory=python"
```

This page is a checklist for a future release. **Do not upload anything until the
maintainer explicitly asks to publish.** A draft GitHub Actions workflow lives at
[`pypi-release.yml.example`](pypi-release.yml.example) in this directory, *not* under
`.github/`, and is not active.

## What PyPI is

PyPI hosts the package *files* (a wheel and a source archive). It does not pull from
GitHub. Each version is uploaded once; after that the number is immutable. You can
*yank* a release (pip will not install it by default) but you cannot reuse the
version. Users would then run `pip install realfp`. Updating the package means
building and uploading a *new* version (for example 0.1.2), either by hand or from
a GitHub Action when a release is published.

The wheel contains **only the Python side**. Users still need
[elan](https://github.com/leanprover/elan) and a Lean project that depends on realfp
(`realfp.init` scaffolds one, then `lake update && lake exe cache get`). Lean itself
is not distributed through PyPI.

## Name

A read-only check of the PyPI JSON API on 2 December 2026 (America/Los_Angeles) returned
HTTP 404 for:

* `realfp` (`https://pypi.org/pypi/realfp/json` and `https://pypi.org/simple/realfp/`)
* `realfp-py`, `real-fp`, `realfp-lean`

So the name `realfp` appeared to be free at that time. Names can be taken at any
moment; check again immediately before the first upload. If `realfp` is taken,
`realfp-py` was also free then and could be used by changing `name` in
`python/pyproject.toml` (the import would stay `import realfp` only if the
distribution still exposes that package).

## Accounts and authentication

1. Create a free account at [pypi.org](https://pypi.org/account/register/) and, if
   you will do a dry run, also at [test.pypi.org](https://test.pypi.org/account/register/).
   Enable 2FA.
2. Two ways to upload:
   * **API token.** In account settings, create a token (scope it to the `realfp`
     project once the project exists; the first upload can use a whole-account
     token). Store it as `TWINE_USERNAME=__token__` and `TWINE_PASSWORD=pypi-...`.
     Do not commit the token.
   * **Trusted publishing** (preferred for GitHub). On PyPI, add a trusted
     publisher for the project: owner `schlafly1`, repository `realfp`, workflow
     file name (for example `pypi-release.yml`), and a GitHub environment such as
     `pypi`. The Action then uploads with an OpenID token; no stored password.
     The project must already exist on PyPI (the first upload is still done by
     hand, or with a first-time trusted-publisher setup as documented by PyPI).

## Metadata in `python/pyproject.toml` (current, v0.1.1)

Reviewed in place; nothing was uploaded and the version was not bumped.

| field | value | notes |
|---|---|---|
| `name` | `realfp` | must stay free, or be changed, before a first upload |
| `version` | `0.1.1` | must be unique on PyPI for each upload |
| `license` | Apache-2.0 | matches the repository |
| `readme` | `README.md` (under `python/`) | becomes the PyPI long description |
| `requires-python` | `>=3.9` | |
| `dependencies` | `numpy>=1.22` | extras: `scipy`, `sos`, `mpmath`, `sympy`, `all`, `test` |
| `urls` | Homepage only | before a release, add Documentation, Repository, Issues |
| `classifiers` | License, Python 3, Topic | could add Development Status, more Python versions, Intended Audience |
| authors / license files | not set | optional; the repo LICENSE is Apache-2.0 |
| package data | none | the package is pure Python; Lean is not included, which is intended |

## Manual commands (do not run the upload until asked)

Work from a scratch venv, not a checkout's development environment. Build
artifacts (`python/dist/`, `python/build/`) are gitignored and must not be
committed.

```bash
python -m venv /tmp/realfp-build
/tmp/realfp-build/bin/python -m pip install -U pip build twine
cd /path/to/realfp/python
# inspect metadata first
/tmp/realfp-build/bin/python -m build
/tmp/realfp-build/bin/twine check dist/*

# optional: install the wheel in a *second* fresh venv and run doctor
python -m venv /tmp/realfp-wheel
/tmp/realfp-wheel/bin/python -m pip install dist/realfp-0.1.1-py3-none-any.whl
/tmp/realfp-wheel/bin/python -m realfp doctor
# doctor will exit 2 unless lake and a Lean project are available; that is expected
# for a bare venv. `import realfp` and `python -m realfp --help` should work.

# dry run: TestPyPI first (a free testing index; versions are immutable there too)
# /tmp/realfp-build/bin/twine upload --repository testpypi dist/*
# pip install -i https://test.pypi.org/simple/ --extra-index-url https://pypi.org/simple/ realfp

# production (only when explicitly asked):
# /tmp/realfp-build/bin/twine upload dist/*
```

A GitHub Action can do the same when a GitHub Release is published. The draft
workflow in [`pypi-release.yml.example`](pypi-release.yml.example) builds from
`python/`, runs `twine check`, and publishes with trusted publishing. To use it,
copy it to `.github/workflows/pypi-release.yml` (that copy has to be pushed from a
machine whose token has the `workflow` scope), configure the trusted publisher on
PyPI, and add a `pypi` environment. It is not installed now.

## After a first upload

* Tag a version only when the maintainer asks; the Python `version` in
  `pyproject.toml` and `realfp._version` should match the Lean tag if they are
  released together.
* Yank, don't overwrite, if a broken wheel gets out.
* The GitHub install path in the Quickstart should stay documented even after
  PyPI exists, so users can pin a commit.
