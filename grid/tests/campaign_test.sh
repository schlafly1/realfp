#!/usr/bin/env bash
# Tests of realfp-grid campaigns (docs/Campaign.md): run, check, manifest, determinism, resume
# after lost / torn / unsidecar'd chunk files and a torn journal line, kill -9 and resume, the
# single-writer lock, tampered chunks (rejected, moved to bad/, run again), shards, and the Lean
# generator (its output for the test campaign equals RealFPGridExamples/Campaign/).
# usage: grid/tests/campaign_test.sh [realfp-grid]   (default grid/build/realfp-grid)
set -u
cd "$(dirname "$0")"
T=${1:-../build/realfp-grid}
case "$T" in /*) ;; *) T="$PWD/$T" ;; esac
W=$(mktemp -d "${TMPDIR:-/tmp}/rfg-campaign.XXXXXX")
pass=0; failn=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { failn=$((failn + 1)); echo "FAIL $1"; }
expect() { # expect CODE NAME cmd...
  local want=$1 name=$2; shift 2
  "$@" > "$W/out" 2>&1; local got=$?
  if [ "$got" = "$want" ]; then ok "$name"; else bad "$name (exit $got, want $want)"; sed 's/^/     /' "$W/out" | head -8; fi
}
trees() { find "$1"/pass* -name '*.chunk' | sort | xargs cat | grep -v '^#' | sha256sum | cut -c1-64; }
total() { "$T" campaign status "$1" | grep '^total' | sed 's/ (.*//'; }
P=data/rosen.problem
OPTS="--depth0 2 --resplit 1 --caps 3,6,8,20 --par 1"
C=$W/rosen-campaign
expect 0 "init" "$T" campaign init "$C" $P $OPTS
expect 2 "init refuses an existing campaign" "$T" campaign init "$C" $P $OPTS
[ -f "$C/problem.problem.lean.txt" ] && ok "init copies the Lean source" || bad "init copies the Lean source"
expect 0 "run (3 passes)" "$T" campaign run "$C" --jobs 2
grep -q "complete after 3 passes" "$W/out" && ok "3 passes" || bad "3 passes"
expect 0 "check --replay" "$T" campaign check "$C" --replay
grep -q "CHAIN OK" "$W/out" && ok "CHAIN OK" || bad "CHAIN OK"
expect 0 "manifest" "$T" campaign manifest "$C"
(cd "$C" && sha256sum -c --quiet MANIFEST.sha256) && ok "sha256sum -c MANIFEST.sha256" || bad "sha256sum -c MANIFEST.sha256"
REF=$(trees "$C"); REFT=$(total "$C")
echo "     reference: $REFT"
# a chunk with open leaves verifies with exit code 1; the end counts are checked
expect 1 "verify open chunk (exit 1)" "$T" verify "$C/pass0/00000001.chunk" --problem $P --replay --sealed
cp "$C/pass0/00000001.chunk" "$W/e.chunk"
sed -i 's/^end 0 2$/end 0 3/; /^# sha256/d' "$W/e.chunk"
expect 3 "wrong end counts rejected" "$T" verify "$W/e.chunk" --problem $P
# determinism: one job at a time gives the same trees
C2=$W/c2
"$T" campaign init "$C2" $P $OPTS > /dev/null && "$T" campaign run "$C2" --jobs 1 > /dev/null 2>&1
[ "$(trees "$C2")" = "$REF" ] && ok "deterministic trees (--jobs 1 vs 2)" || bad "deterministic trees"
# reproducible bytes: chunk files hold no wall time, so the files and their SHA-256 are equal too
files() { (cd "$1" && find pass* -name '*.chunk' | sort | xargs sha256sum | sha256sum | cut -c1-64); }
[ "$(files "$C2")" = "$(files "$C")" ] && ok "byte-identical chunk files (no timing in the bytes)" || bad "byte-identical chunk files"
# a chunk written before that change (wall time in its '# engine' comment) still validates
python3 - "$C/pass2/00000000.chunk" "$W/old.chunk" <<'PY'
import sys, hashlib, re
raw = open(sys.argv[1], 'rb').read()
body = raw[:raw.rfind(b'\n# sha256 ', 0, len(raw) - 1) + 1]
body = re.sub(rb'(# engine [^\n]*)\n', rb'\1, 0.123 s\n', body, count=1)
out = body + b'# sha256 ' + hashlib.sha256(body).hexdigest().encode() + b'\n'
open(sys.argv[2], 'wb').write(out)
open(sys.argv[2] + '.sha256', 'w').write(hashlib.sha256(out).hexdigest() + '  old.chunk\n')
PY
grep -q ', 0.123 s$' "$W/old.chunk" && ok "old-style header written" || bad "old-style header written"
"$T" verify "$C/pass2/00000000.chunk" --problem $P --replay --sealed > /dev/null 2>&1; want=$?
expect $want "old-style chunk (timing comment) verifies" "$T" verify "$W/old.chunk" --problem $P --replay --sealed
# budget in tree nodes (face-search boxes not counted)
C4=$W/c4
expect 0 "init --budget nodes" "$T" campaign init "$C4" $P $OPTS --budget nodes
grep -q '^budget nodes$' "$C4/campaign.cfg" && ok "cfg records budget nodes" || bad "cfg records budget nodes"
grep -q '^budget' "$C/campaign.cfg" && bad "default cfg has no budget key" || ok "default cfg has no budget key"
expect 0 "run (budget nodes)" "$T" campaign run "$C4" --jobs 2
expect 0 "check --replay (budget nodes)" "$T" campaign check "$C4" --replay
grep -q 'max tree nodes' "$C4/pass0/00000000.chunk" && ok "chunk header says max tree nodes" || bad "chunk header says max tree nodes"
grep -q '"nodes":' "$C4/journal.jsonl" && ok "journal records tree nodes" || bad "journal records tree nodes"
# crash states: a lost chunk, a chunk without its sidecar, a stale tmp file, a torn journal line
rm "$C2/pass1/00000003.chunk" "$C2/pass1/00000003.chunk.sha256"
rm "$C2/pass1/00000005.chunk.sha256"
echo "garbage" > "$C2/pass1/00000006.chunk.tmp.999"
printf '{"pass":1,"index":7,"pa' >> "$C2/journal.jsonl"
expect 3 "status sees the missing and the invalid chunk" "$T" campaign status "$C2"
expect 0 "resume" "$T" campaign run "$C2" --jobs 2
grep -q "torn or corrupt" "$W/out" && ok "torn journal line detected" || bad "torn journal line detected"
ls "$C2/bad/" | grep -q "pass1_00000005" && ok "unsidecar'd chunk moved to bad/" || bad "unsidecar'd chunk moved to bad/"
[ "$(trees "$C2")" = "$REF" ] && ok "resumed trees = reference" || bad "resumed trees = reference"
[ "$(total "$C2")" = "$REFT" ] && ok "resumed totals = reference" || bad "resumed totals = reference"
# tampered chunk: check rejects it, run moves it to bad/ and runs it again
python3 - "$C2/pass2/00000000.chunk" <<'PY'
import sys
p = sys.argv[1]; s = open(p).read().replace('\ntop ', '\ntop f', 1); open(p, 'w').write(s)
PY
expect 3 "check rejects a tampered chunk" "$T" campaign check "$C2"
expect 0 "run repairs it" "$T" campaign run "$C2"
expect 0 "check after repair" "$T" campaign check "$C2" --replay
# the lock: a second writer fails
if command -v flock > /dev/null; then
  flock "$C2/LOCK" sleep 3 & sleep 0.5
  expect 2 "second writer refused (lock)" "$T" campaign run "$C2"
  wait
fi
# shards: 0/2 then 1/2 in one directory
C3=$W/c3
"$T" campaign init "$C3" $P $OPTS > /dev/null
expect 1 "shard 0/2 stops at an incomplete pass" "$T" campaign run "$C3" --shard 0/2
expect 1 "shard 1/2" "$T" campaign run "$C3" --shard 1/2
for k in 1 2 3 4 5 6; do "$T" campaign run "$C3" --shard 0/2 > /dev/null 2>&1; "$T" campaign run "$C3" --shard 1/2 > /dev/null 2>&1 && break; done
[ "$(trees "$C3")" = "$REF" ] && ok "sharded trees = reference" || bad "sharded trees = reference"
# kill -9 in the middle of a bigger campaign, then resume (needs the lse6 showcase problem)
L=../../RealFPMathlib/RealFPGridShowcase/problems/lse6_q2.problem
if [ -f "$L" ]; then
  { echo "realfp-grid-problem 4"; sed -n 2,8p $L; echo "atoms 1"; sed -n 9p $L; echo "ord 2"; sed -n '10,$p' $L; } > "$W/lse6.problem"
  K=$W/k; R=$W/kr
  for d in $K $R; do "$T" campaign init $d "$W/lse6.problem" --depth0 4 --resplit 2 --caps 2000,3000,1000000 > /dev/null; done
  "$T" campaign run $R --jobs 2 > /dev/null 2>&1
  "$T" campaign run $K --jobs 2 > /dev/null 2>&1 & pid=$!
  sleep 0.7; kill -9 $pid 2> /dev/null; wait $pid 2> /dev/null
  n=$(ls $K/pass1 2> /dev/null | grep -c 'chunk$')
  echo "     killed after $n pass-1 chunk files"
  expect 0 "resume after kill -9" "$T" campaign run $K --jobs 2
  [ "$(trees $K)" = "$(trees $R)" ] && ok "killed+resumed trees = uninterrupted" || bad "killed+resumed trees = uninterrupted"
  [ "$(total $K)" = "$(total $R)" ] && ok "killed+resumed totals = uninterrupted ($(total $R))" || bad "killed+resumed totals"
fi
# the independent geometric chain check and the seed unit tests
if command -v python3 > /dev/null; then
  expect 0 "campaign_chain_check.py (complete campaign)" python3 ../campaign_chain_check.py "$C"
  expect 0 "campaign_unit.py" python3 campaign_unit.py "$T"
  X=$W/x; cp -r "$C" $X
  rm $X/pass1/00000004.chunk $X/pass1/00000004.chunk.sha256
  expect 1 "chain check: a missing pass-1 chunk (open box not tiled)" python3 ../campaign_chain_check.py $X
  grep -q "not exactly tiled" "$W/out" && ok "  reported as not tiled" || bad "  reported as not tiled"
  X=$W/y; cp -r "$C" $X; rm -r $X/pass2
  expect 1 "chain check: open leaves after the last pass" python3 ../campaign_chain_check.py $X
  X=$W/z; cp -r "$C" $X
  sed -i 's/^# problem fnv .*/# problem fnv 0000000000000000/' $X/pass0/00000000.chunk
  expect 1 "chain check: a foreign or edited chunk" python3 ../campaign_chain_check.py $X
fi
# the Lean generator: same output as the committed example
if command -v python3 > /dev/null; then
  G=$W/gen
  expect 0 "campaign_lean.py" python3 ../campaign_lean.py "$C" "$G" RealFPGridExamples.Campaign --group-jobs 5
  rmdir "$G/hex" 2> /dev/null
  diff -r "$G" ../../RealFPMathlib/RealFPGridExamples/Campaign > "$W/diff" && ok "generated Lean = RealFPGridExamples/Campaign" || { bad "generated Lean = RealFPGridExamples/Campaign"; head "$W/diff"; }
fi
# format 4c (`splitrule widest`): the same campaign with the widest split rule; chunk roots,
# replay, chain check and the Lean generator (RealFPGridExamples/CampaignW/, leafOKR / proveCampaignR)
PW=$W/rosen_widest.problem
awk '{print} /^d [0-9]+$/ && !x {print "splitrule widest"; x=1}' $P > $PW
cp $P.lean.txt $PW.lean.txt
CW=$W/rosen-widest-campaign
expect 0 "4c: init" "$T" campaign init "$CW" $PW $OPTS
expect 0 "4c: run" "$T" campaign run "$CW" --jobs 2
grep -q "campaign complete" "$W/out" && ok "4c: complete" || bad "4c: complete"
expect 0 "4c: check --replay" "$T" campaign check "$CW" --replay
grep -q "CHAIN OK" "$W/out" && ok "4c: CHAIN OK" || bad "4c: CHAIN OK"
expect 0 "4c: manifest" "$T" campaign manifest "$CW"
expect 3 "4c: a 4c chunk against the rotate problem is rejected" "$T" verify "$CW/pass0/00000000.chunk" --problem $P --replay
if command -v python3 > /dev/null; then
  expect 0 "4c: chain check" python3 ../campaign_chain_check.py "$CW"
  G=$W/genw
  expect 0 "4c: campaign_lean.py" python3 ../campaign_lean.py "$CW" "$G" RealFPGridExamples.CampaignW --group-jobs 5
  rmdir "$G/hex" 2> /dev/null
  diff -r "$G" ../../RealFPMathlib/RealFPGridExamples/CampaignW > "$W/diff" && ok "4c: generated Lean = RealFPGridExamples/CampaignW" || { bad "4c: generated Lean = RealFPGridExamples/CampaignW"; head "$W/diff"; }
fi
echo "$pass passed, $failn failed"
rm -rf "$W"
[ $failn = 0 ]
