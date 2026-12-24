#!/usr/bin/env bash
# Tests of realfp-grid verify --depth/--count-subtrees/--begin/--end and grid/shard_lean.py
# usage: grid/tests/shard_verify_test.sh [realfp-grid]   (default grid/build/realfp-grid)
set -u
cd "$(dirname "$0")"
T=${1:-../build/realfp-grid}
case "$T" in /*) ;; *) T="$PWD/$T" ;; esac
W=$(mktemp -d "${TMPDIR:-/tmp}/rfg-shard-verify.XXXXXX")
pass=0; failn=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { failn=$((failn + 1)); echo "FAIL $1"; }
expect() { # expect CODE NAME cmd...
  local want=$1 name=$2; shift 2
  "$@" > "$W/out" 2>&1; local got=$?
  if [ "$got" = "$want" ]; then ok "$name"; else bad "$name (exit $got, want $want)"; sed "s/^/     /" "$W/out" | head -8; fi
}

# Generate monolithic certs: format 1-3 (nesbitt), format 4 (rosen, disj3, param_thin), format 4c (rosen widest)
expect 0 "prove nesbitt (fmt 1-3)" "$T" prove data/nesbitt.problem -o "$W/nesbitt.cert"
expect 0 "prove rosen (fmt 4)" "$T" prove data/rosen.problem -o "$W/rosen.cert" --par 1
expect 0 "prove disj3 (fmt 4)" "$T" prove data/disj3.problem -o "$W/disj3.cert" --par 1
expect 0 "prove param_thin mono (fmt 4 param)" "$T" prove data/param_thin.problem -o "$W/param_mono.cert" --engine cpu
expect 0 "prove param_thin no-mono (fmt 4 param)" "$T" prove data/param_thin.problem -o "$W/param.cert" --engine cpu --no-mono
sed "s/^d 3$/d 3\nsplitrule widest/" data/rosen.problem > "$W/rosen_w.problem"
cp data/rosen.problem.lean.txt "$W/rosen_w.problem.lean.txt"
expect 0 "prove rosen widest (fmt 4c)" "$T" prove "$W/rosen_w.problem" -o "$W/rosen_w.cert" --par 1

# --count-subtrees at depth 0 and depth 3
for pair in "nesbitt:data/nesbitt.problem" "rosen:data/rosen.problem" "disj3:data/disj3.problem" "param:data/param_thin.problem" "rosen_w:$W/rosen_w.problem"; do
  name=${pair%%:*}; prob=${pair#*:}; cert="$W/$name.cert"
  M0=$("$T" verify "$cert" --problem "$prob" --depth 0 --count-subtrees -q)
  [ "$M0" = "1" ] && ok "$name depth 0 -> 1 subtree" || bad "$name depth 0 -> $M0 (want 1)"
  M=$("$T" verify "$cert" --problem "$prob" --depth 3 --count-subtrees -q)
  [ -n "$M" ] && [ "$M" -ge 2 ] && ok "$name depth 3 -> $M subtrees" || bad "$name depth 3 -> $M"
  # verbose count-subtrees prints per-subtree sizes
  expect 0 "$name count-subtrees verbose" "$T" verify "$cert" --problem "$prob" --depth 3 --count-subtrees
  grep -q "subtree 0: depth" "$W/out" && ok "$name verbose lists subtree 0" || bad "$name verbose lists subtree 0"
  # full [0, M) vs partitioned [0, m) + [m, M)
  mid=$((M / 2))
  expect 0 "$name full [0,$M) --replay --sealed" "$T" verify "$cert" --problem "$prob" --depth 3 --begin 0 --end "$M" --replay --sealed
  expect 0 "$name slice [0,$mid) --replay --sealed" "$T" verify "$cert" --problem "$prob" --depth 3 --begin 0 --end "$mid" --replay --sealed
  expect 0 "$name slice [$mid,$M) --replay --sealed" "$T" verify "$cert" --problem "$prob" --depth 3 --begin "$mid" --end "$M" --replay --sealed
  # omitted --begin / --end defaults
  expect 0 "$name --end $mid only" "$T" verify "$cert" --problem "$prob" --depth 3 --end "$mid" --replay
  expect 0 "$name --begin $mid only" "$T" verify "$cert" --problem "$prob" --depth 3 --begin "$mid" --replay
done

# Root-level monotonicity node (param_mono) stays 1 subtree at any depth K >= 0
MPM=$("$T" verify "$W/param_mono.cert" --problem data/param_thin.problem --depth 3 --count-subtrees -q)
[ "$MPM" = "1" ] && ok "param_mono depth 3 -> 1 subtree (root mono)" || bad "param_mono depth 3 -> $MPM (want 1)"
expect 0 "param_mono [0,1) --replay" "$T" verify "$W/param_mono.cert" --problem data/param_thin.problem --depth 3 --begin 0 --end 1 --replay

# Sum of leaves across [0, mid) and [mid, M) equals full verify leaves
FULL_L=$("$T" verify "$W/rosen.cert" --problem data/rosen.problem --replay | grep -oE "[0-9]+ leaves" | awk "{print \$1}")
MR=$("$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3 --count-subtrees -q)
MIDR=$((MR / 2))
L1=$("$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3 --begin 0 --end "$MIDR" --replay | grep -oE "[0-9]+ leaves" | awk "{print \$1}")
L2=$("$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3 --begin "$MIDR" --end "$MR" --replay | grep -oE "[0-9]+ leaves" | awk "{print \$1}")
[ "$((L1 + L2))" = "$FULL_L" ] && ok "rosen slice leaves sum ($L1 + $L2 = $FULL_L)" || bad "rosen slice leaves sum ($L1 + $L2 != $FULL_L)"

# Invalid ranges and flag combinations rejected
expect 2 "reject --begin/--end without --depth" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --begin 0 --end 1
expect 2 "reject --count-subtrees without --depth" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --count-subtrees
expect 2 "reject --depth alone" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3
expect 2 "reject --depth -1" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth -1 --count-subtrees
expect 2 "reject --begin -1" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3 --begin -1 --end 1
expect 2 "reject --begin == --end" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3 --begin 2 --end 2
expect 2 "reject --begin > --end" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3 --begin 3 --end 1
expect 2 "reject --end 0" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3 --end 0
expect 2 "reject --count-subtrees with --begin" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3 --count-subtrees --begin 0 --end 1
expect 2 "reject --depth without --problem" "$T" verify "$W/rosen.cert" --depth 3 --count-subtrees
expect 3 "reject --end > M" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3 --begin 0 --end 99999
expect 3 "reject --begin >= M" "$T" verify "$W/rosen.cert" --problem data/rosen.problem --depth 3 --begin 99999 --end 100000
expect 0 "make split cert for rejection test" "$T" prove data/nesbitt.problem -o "$W/nes.split" --split 4
expect 3 "reject --depth on split cert" "$T" verify "$W/nes.split" --problem data/nesbitt.problem --depth 2 --count-subtrees

# 1-bit mutation inside slice 1 [mid, M) rejected by slice 1 while slice 0 [0, mid) still passes
python3 - "$W/rosen.cert" "$W/rosen_mut.cert" "$MIDR" << "PY"
import sys
sys.path.insert(0, "..")
import shard_lean
src, dst, mid = sys.argv[1], sys.argv[2], int(sys.argv[3])
raw_lines = [l for l in open(src).read().splitlines() if not l.startswith("# sha256 ")]
hex_idx = next(i for i, l in enumerate(raw_lines) if l and not l.startswith("#"))
hx = raw_lines[hex_idx].strip().lower()
toks = [t for l in open("data/rosen.problem") if not l.startswith("#") for t in l.split()]
n, d, sr, box, k = shard_lean.problem_head(toks)
_, subs = shard_lean.decompose_frontier(hx, d, sr, box, k, 3)
# Walk slice 1 subtree to find a nat/cen leaf and flip its atom index bit (0 <-> 1, valid k=2)
target = subs[mid]
bs = shard_lean.BitStream(hx)
for _ in range(target["start_bit"]): bs.bit()
wk, wd = shard_lean.width_of(k), shard_lean.width_of(d)
flip_pos = None
stk = [-1]
while stk:
    act = stk.pop()
    if bs.bit():
        stk.append(act); stk.append(act)
    else:
        b1 = bs.bit(); b2 = bs.bit()
        if act < 0:
            pos_j = bs.used
            j = bs.num(wk)
            if not b1 and flip_pos is None:
                flip_pos = pos_j
                break
        else:
            j = act
        if b1 and b2:
            bs.num(wd); bs.bit(); stk.append(j)
assert flip_pos is not None, "no free leaf found in target subtree"
nib = flip_pos // 4; bit_in_nib = 3 - (flip_pos % 4)
v = int(hx[nib], 16) ^ (1 << bit_in_nib)
hx2 = hx[:nib] + f"{v:x}" + hx[nib + 1:]
raw_lines[hex_idx] = hx2
open(dst, "w").write("\n".join(raw_lines) + "\n")
PY
expect 0 "mutated cert: slice 0 [0,$MIDR) still passes --replay" "$T" verify "$W/rosen_mut.cert" --problem data/rosen.problem --depth 3 --begin 0 --end "$MIDR" --replay
expect 3 "mutated cert: slice 1 [$MIDR,$MR) fails --replay" "$T" verify "$W/rosen_mut.cert" --problem data/rosen.problem --depth 3 --begin "$MIDR" --end "$MR" --replay
expect 3 "mutated cert: full --replay fails" "$T" verify "$W/rosen_mut.cert" --problem data/rosen.problem --replay

# shard_lean.py unit checks (generation, --shards, --ranges, --check c|iv|lean, error handling)
expect 0 "shard_lean.py --check c --shards 3" python3 ../shard_lean.py data/rosen.problem "$W/rosen.cert" "$W/lean_c" TestShardC --depth 3 --shards 3 --check c
[ -f "$W/lean_c/Problem.lean" ] && [ -f "$W/lean_c/S000.lean" ] && [ -f "$W/lean_c/Main.lean" ] && [ ! -f "$W/lean_c/Guard.lean" ] && ok "shard_lean --check c files" || bad "shard_lean --check c files"
expect 0 "shard_lean.py --check iv --ranges" python3 ../shard_lean.py data/rosen.problem "$W/rosen.cert" "$W/lean_iv" TestShardIV --depth 3 --ranges "0:$MIDR,$MIDR:$MR" --check iv
grep -q "VPure.proveCampaignRP" "$W/lean_iv/Main.lean" && ok "shard_lean --check iv uses VPure" || bad "shard_lean --check iv uses VPure"
expect 0 "shard_lean.py --check lean" python3 ../shard_lean.py data/rosen.problem "$W/rosen.cert" "$W/lean_pure" TestShardPure --depth 3 --shards 2 --check lean
[ -f "$W/lean_pure/Guard.lean" ] && grep -q "backendId ()) != 2" "$W/lean_pure/Guard.lean" && ok "shard_lean --check lean writes Guard.lean" || bad "shard_lean --check lean writes Guard.lean"
expect 0 "shard_lean.py format 4c widest" python3 ../shard_lean.py "$W/rosen_w.problem" "$W/rosen_w.cert" "$W/lean_w" TestShardW --depth 3 --shards 2 --check c
grep -q "proveCampaignR as bs d 1" "$W/lean_w/Main.lean" && ok "shard_lean widest uses proveCampaignR sr=1" || bad "shard_lean widest uses proveCampaignR sr=1"
expect 1 "shard_lean.py rejects non-contiguous ranges" python3 ../shard_lean.py data/rosen.problem "$W/rosen.cert" "$W/bad1" Bad --depth 3 --ranges "0:1,2:$MR"
expect 1 "shard_lean.py rejects incomplete ranges" python3 ../shard_lean.py data/rosen.problem "$W/rosen.cert" "$W/bad2" Bad --depth 3 --ranges "0:1"

echo "shard_verify_test: $pass passed, $failn failed ($W)"
[ "$failn" = 0 ] && rm -rf "$W"
[ "$failn" = 0 ]
