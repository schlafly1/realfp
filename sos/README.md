# realfp-sos: the search tool for `realfp_sos`

An untrusted, standalone Python program. It finds exact rational sum-of-squares certificates
for `realfp_sos`; Lean re-checks every certificate exactly. See [docs/SOS.md](../docs/SOS.md)
for the certificate format, the trust base, and the workflow.

```
python3 -m venv ~/sosenv && ~/sosenv/bin/pip install -r sos/requirements.txt
export REALFP_SOS_PYTHON=~/sosenv/bin/python      # the tactic runs sos/realfp_sos.py with it
sos/realfp_sos.py PROBLEM [-o CERT] [--mult K] [--degree D] [--products K] [--squares]
                  [--zeros "1,1;-1,1"] [--no-zeros] [--no-newton] [--box B]
sos/realfp_sos.py PROBLEM --gram                  # Gram-matrix certificate (realfp-sos-gram 1)
sos/realfp_sos.py PROBLEM --lower [--digits 6]    # best lower bound g of p; certificate for p - g
sos/test_tool.sh                                  # smoke test: problems in sos/tests/ (exact and --gram), --lower
```

* **Problem files** are written by `realfp_sos (problem := "file")`, or by hand (format in
  docs/SOS.md and in the docstring of `realfp_sos.py`).
* **Exit status** 0 with a certificate on stdout (or in `-o`), 1 if none was found. Messages
  go to stderr.
* **Method:** Gram-matrix SDP (cvxpy + Clarabel, SCS fallback), Newton polytope, facial
  reduction at rational zeros and at rationalised Gram kernels, rounding to rationals, exact
  projection onto the coefficient equations, exact `LDLᵀ`. Every certificate is re-checked
  with exact arithmetic before it is written.
