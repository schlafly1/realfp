#!/usr/bin/env bash
# Four-squares pilot campaign (stage 4). Usage: run_pilot.sh DIR [JOBS] [extra init args...]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
G=${REALFP_GRID:-$here/../../grid/build/realfp-grid}
dir=$1; jobs=${2:-$(nproc)}; shift; [ $# -gt 0 ] && shift
[ -d "$dir" ] || "$G" campaign init "$dir" "$here/foursq.problem" "$@"
/usr/bin/time -v "$G" campaign run "$dir" --jobs "$jobs" 2>&1 | grep -v 'chunks (' 
"$G" campaign status "$dir"
