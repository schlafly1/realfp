#!/usr/bin/env bash
# From a complete campaign directory to a Lean theorem: replay check, status, manifest, chain check,
# Lean generation (campaign_lean.py), `lake build` of the generated modules, `#print axioms`.
# Usage: campaign_to_lean.sh CAMPAIGN_DIR [MODULE=Pilot4c] [GROUP_JOBS=400]
# The generated Lean files go to RealFPMathlib/RealFPGridShowcase/MODULE/ (a library the default
# build does not touch; the directory is in .gitignore). They are large (59 MB for the widest
# pilot) and must not be committed. Env: REALFP_GRID = the realfp-grid tool.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
G=${REALFP_GRID:-$root/grid/build/realfp-grid}
C=$(cd "$1" && pwd); M=${2:-Pilot4c}; GJ=${3:-400}
OUT=$root/RealFPMathlib/RealFPGridShowcase/$M
MODNAME=RealFPGridShowcase.$M
t() { local s=$(date +%s); "$@"; echo "  [$(( $(date +%s) - s )) s]"; }
echo "== campaign check --replay"; t "$G" campaign check "$C" --replay | tail -3
echo "== status";   "$G" campaign status "$C" | tail -4
echo "== manifest"; "$G" campaign manifest "$C" | tail -1
echo "== chain check"; python3 "$root/grid/campaign_chain_check.py" "$C" --out "$C.chain.json" >/dev/null
head -c 400 "$C.chain.json"; echo
[ -e "$OUT" ] && { echo "campaign_to_lean.sh: $OUT exists; move it away first" >&2; exit 1; }
echo "== generate Lean"; t python3 "$root/grid/campaign_lean.py" "$C" "$OUT" "$MODNAME" --group-jobs "$GJ"
du -sh "$OUT"; ls "$OUT" | wc -l
printf 'import %s.Main\n#print axioms %s.holds\n' "$MODNAME" "$MODNAME" > "$OUT/Ax.lean"
cd "$root/RealFPMathlib"
echo "== lake build $MODNAME.Main"; t lake build "$MODNAME.Main" 2>&1 | grep -E "error|sorry|Build completed" || true
echo "== axioms"; lake lean "RealFPGridShowcase/$M/Ax.lean" 2>&1 | sed -n '/depends on axioms/,$p' | tr -d '\n' \
  | sed -E "s/ ?$MODNAME\.G[0-9]+\.ok\._native\.native_decide\.ax_1_[0-9]+,?/ G/g"; echo
