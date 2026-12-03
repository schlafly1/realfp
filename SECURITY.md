# Security and soundness reports

realfp is a proof library, so its most serious bugs are **soundness bugs**: ways
to get Lean to accept a false theorem through realfp. Please report those
privately first, so a fix can be prepared before the problem is public.

## What counts as a soundness bug

- realfp (a tactic, a checker, or a soundness theorem) lets Lean accept a
  statement that is false.
- A theorem proved in **kernel mode** (the tactics' default) depends on an axiom
  other than `propext`, `Classical.choice` and `Quot.sound` (check with
  `#print axioms`), or on `sorryAx`.
- In **native mode** (`native_decide`; required for the verified linear algebra,
  see [docs/SOUNDNESS.md](docs/SOUNDNESS.md#which-features-the-kernel-checks)):
  a C, GPU, multithreaded or pure-Lean kernel that returns a different result
  from its Lean specification (`@[implemented_by]` / `@[iv64_by]` mismatch), on
  any input, backend (AVX-512, portable RN + error term, pure Lean) or platform.
- The Python package (`pip install realfp`) reports `proved = True` for a file
  or statement that Lean did not actually prove (for example a file that spoofs
  the `#print axioms` verdict). `Project.check_file` is not a sandbox: it runs
  the file's own code. Running untrusted code is not by itself a bug, but a
  file that passes its guard and still gets a wrong verdict is.

Ordinary bugs (a tactic fails on a true statement, slow checks, build problems,
wrong documentation) are welcome as normal
[GitHub issues](https://github.com/schlafly1/realfp/issues).

## How to report

Use GitHub's private vulnerability reporting: the **Security** tab of
<https://github.com/schlafly1/realfp>, then **Report a vulnerability**. If that
button is not available, email roger@darkbuzz.com with "realfp soundness" in the
subject.

Please include a minimal `.lean` file (or Python snippet), the output, the
realfp version or commit, `lean --version`, the backend (`lake build` prints
it; or `IV64_BACKEND`), and your platform.

## What to expect

realfp is maintained by one person, so there is no guaranteed response time.
Soundness reports get priority over all other work. The aim is to acknowledge a
report within about a week, and to publish a fix with a CHANGELOG entry and a
GitHub security advisory crediting the reporter (unless you prefer otherwise).

## Supported versions

Fixes go to `main` and into the next release. Only the latest release (currently
0.2.0, as published on PyPI) and `main` are supported; older tags are not
patched.
