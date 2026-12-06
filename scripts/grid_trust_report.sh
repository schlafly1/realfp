#!/usr/bin/env bash
# grid_trust_report.sh [-C PROJECT_DIR] MODULE_PREFIX...
#
# Lists the theorems of the given modules (module-name prefixes, e.g. `MyFlyspeck` or
# `MyFlyspeck.Tame`) by trust level: standard axioms only / native_decide / the GPU axiom
# RealFP.Grid.gpu_check_trusted (listed by name) / sorry or other axioms. Run it in the Lake
# project that imports RealFPGrid, after `lake build` (it imports the built modules).
# See docs/Flyspeck.md. Environment: LAKE (default `lake`).
set -euo pipefail
dir=.
if [ "${1:-}" = "-C" ]; then dir=$2; shift 2; fi
if [ $# -eq 0 ]; then echo "usage: $0 [-C PROJECT_DIR] MODULE_PREFIX..." >&2; exit 2; fi
cd "$dir"
lake=${LAKE:-lake}
# the modules to import: every built module under the given prefixes (Module.Sub ↦ Module/Sub.lean)
mods=()
for p in "$@"; do
  f=${p//./\/}
  [ -f "$f.lean" ] && mods+=("$p")
  if [ -d "$f" ]; then
    while IFS= read -r g; do g=${g%.lean}; mods+=("${g//\//.}"); done < <(find "$f" -name '*.lean' | sort)
  fi
done
if [ ${#mods[@]} -eq 0 ]; then echo "$0: no Lean files for $* under $(pwd)" >&2; exit 2; fi
tmp=$(mktemp "${TMPDIR:-/tmp}/grid_trust_XXXXXX.lean")
trap 'rm -f "$tmp"' EXIT
{ echo "import RealFPGrid.Trust"; for m in "${mods[@]}"; do echo "import $m"; done
  echo "#grid_trust_report $*"; } > "$tmp"
"$lake" lean "$tmp" 2>&1 | awk '/grid trust report [(]modules/ { buf = ""; on = 1 } on { buf = buf $0 "\n" } END { printf "%s", buf }'
