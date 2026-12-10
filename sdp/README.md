# realfp-sdp

Untrusted certificate search for `realfp_sdp` (see [docs/SDP.md](../docs/SDP.md)). Lean re-checks
every certificate; nothing here is trusted.

    python realfp_sdp.py problem.sdp [--sense le|ge|inf] [--exact] [-o cert]

Block-diagonal problems (several PSD matrix variables) use a `blocks n0 n1 ...` line and entries
`k:p:q:v`; the certificate format is the same (docs/SDP.md, "Multi-block SDPs").

Needs numpy and cvxpy with Clarabel (SCS fallback): `pip install -r ../sos/requirements.txt`.
The tactic uses `$REALFP_SDP_PYTHON` (else `$REALFP_SOS_PYTHON`, else `python3`).

Tests: `./test_tool.sh [python]` (problems in `tests/`).
