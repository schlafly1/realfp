#!/usr/bin/env bash
# Tests of the crash-safe file layer (docs/Campaign.md): sealed certificates, sidecars, verify,
# tampering and truncation, old (unsealed) certificates, batch --resume and --journal, manifest.
# usage: grid/tests/persist_test.sh [realfp-grid]   (default grid/build/realfp-grid)
set -u
cd "$(dirname "$0")"
T=${1:-../build/realfp-grid}
W=$(mktemp -d "${TMPDIR:-/tmp}/rfg-persist.XXXXXX")
pass=0; failn=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { failn=$((failn + 1)); echo "FAIL $1"; }
expect() { # expect CODE NAME cmd...
  local want=$1 name=$2; shift 2
  "$@" > "$W/out" 2>&1; local got=$?
  if [ "$got" = "$want" ]; then ok "$name"; else bad "$name (exit $got, want $want)"; sed 's/^/     /' "$W/out" | head -5; fi
}
for p in nesbitt disj3 flyspeck_dih; do
  o=""; [ $p = nesbitt ] || o="--par 2"
  expect 0 "prove $p" "$T" prove data/$p.problem -o "$W/$p.cert" $o
  expect 0 "verify --replay --sealed $p" "$T" verify "$W/$p.cert" --problem data/$p.problem --replay --sealed
  (cd "$W" && sha256sum -c --quiet "$p.cert.sha256") && ok "sha256sum -c sidecar $p" || bad "sha256sum -c sidecar $p"
done
# reproducible bytes: no timing in certificate files, so a second run gives the same file
for p in nesbitt disj3; do
  o=""; [ $p = nesbitt ] || o="--par 2"
  "$T" prove data/$p.problem -o "$W/$p.again.cert" $o > /dev/null 2>&1
  cmp -s "$W/$p.cert" "$W/$p.again.cert" && ok "re-run gives byte-identical $p.cert" || bad "re-run gives byte-identical $p.cert"
done
# the trailer is the SHA-256 of the bytes before it
body=$(head -n -1 "$W/nesbitt.cert" | sha256sum | cut -c1-64)
tr=$(tail -n 1 "$W/nesbitt.cert" | cut -c10-)
[ "$body" = "$tr" ] && ok "trailer = sha256 of the body" || bad "trailer = sha256 of the body"
# tampering: one hex digit changed (and the sidecar no longer matches)
cp "$W/nesbitt.cert" "$W/t.cert"; cp "$W/nesbitt.cert.sha256" "$W/t.cert.sha256"
python3 - "$W/t.cert" <<'PY'
import sys
p = sys.argv[1]; L = open(p).read().split('\n')
i = next(k for k, l in enumerate(L) if l and not l.startswith('#'))
L[i] = ('1' if L[i][0] != '1' else '2') + L[i][1:]
open(p, 'w').write('\n'.join(L))
PY
expect 3 "tampered certificate rejected" "$T" verify "$W/t.cert"
# truncation of a sealed file
head -c 2000 "$W/nesbitt.cert" > "$W/tr.cert"; cp "$W/nesbitt.cert.sha256" "$W/tr.cert.sha256"
expect 3 "truncated sealed certificate rejected" "$T" verify "$W/tr.cert"
# truncation of an old (unsealed) file: caught by the decoder (the tree runs past the end)
head -n -1 "$W/nesbitt.cert" | head -c 2000 > "$W/tru.cert"
expect 3 "truncated old certificate rejected (decoder)" "$T" verify "$W/tru.cert" --problem data/nesbitt.problem
# an old certificate (no trailer, no sidecar) still verifies, but not with --sealed
head -n -1 "$W/nesbitt.cert" > "$W/old.cert"
expect 0 "old certificate accepted" "$T" verify "$W/old.cert" --problem data/nesbitt.problem --replay
expect 3 "old certificate rejected with --sealed" "$T" verify "$W/old.cert" --sealed
# replay has teeth: the root made a leaf (an unsealed copy) decodes, but its leaf test fails
python3 - "$W/nesbitt.cert" "$W/leaf.cert" <<'PY'
import sys
L = open(sys.argv[1]).read().split('\n')[:-2]
i = next(k for k, l in enumerate(L) if l and not l.startswith('#'))
L[i] = '0' + L[i][1:]
open(sys.argv[2], 'w').write('\n'.join(L) + '\n')
PY
expect 0 "root-leaf certificate decodes" "$T" verify "$W/leaf.cert" --problem data/nesbitt.problem
expect 3 "root-leaf certificate fails the replay" "$T" verify "$W/leaf.cert" --problem data/nesbitt.problem --replay
# a certificate for another problem
expect 3 "wrong problem rejected" "$T" verify "$W/disj3.cert" --problem data/flyspeck_dih.problem
expect 0 "split certificate" "$T" prove data/nesbitt.problem -o "$W/nes.split" --split 6
expect 0 "verify split certificate" "$T" verify "$W/nes.split" --problem data/nesbitt.problem --replay --sealed
# batch --resume / --journal
printf 'data/nesbitt.problem %s/b1.cert\ndata/disj3.problem %s/b2.cert\n' "$W" "$W" > "$W/list"
expect 0 "batch" "$T" batch "$W/list" --journal "$W/j.jsonl"
expect 0 "batch --resume" "$T" batch "$W/list" --resume --journal "$W/j.jsonl"
grep -q "2 proved (2 already)" "$W/out" && ok "resume skipped both" || bad "resume skipped both"
[ "$(wc -l < "$W/j.jsonl")" = 2 ] && ok "journal has 2 lines" || bad "journal has 2 lines"
echo garbage >> "$W/b2.cert"
expect 0 "batch --resume after corruption" "$T" batch "$W/list" --resume
grep -q "not usable" "$W/out" && ok "corrupt certificate re-proved" || bad "corrupt certificate re-proved"
# manifest
expect 0 "manifest" "$T" manifest -o "$W/MANIFEST" "$W/b1.cert" "$W/b2.cert"
sha256sum -c --quiet "$W/MANIFEST" && ok "sha256sum -c manifest" || bad "sha256sum -c manifest"
# parameters (`split ds` line: interval_grid (param := x)): never split, certificates verify
for e in cpu cpu-bfs; do
  expect 0 "prove param_thin --engine $e" "$T" prove data/param_thin.problem -o "$W/param.$e.cert" --engine $e
  expect 0 "verify --replay param_thin ($e)" "$T" verify "$W/param.$e.cert" --problem data/param_thin.problem --replay
done
grep -v '^split' data/param_thin.problem > "$W/noparam.problem"
expect 0 "prove param_thin without the split line" "$T" prove "$W/noparam.problem" -o "$W/noparam.cert" --engine cpu
cmp -s <(grep -v '^#' "$W/param.cpu.cert") <(grep -v '^#' "$W/noparam.cert") && bad "parameter changes the tree" || ok "parameter changes the tree"
expect 3 "param certificate against the problem without split" "$T" verify "$W/param.cpu.cert" --problem "$W/noparam.problem"
sed 's/^split 2/split 4/' data/param_thin.problem > "$W/badsplit.problem"
expect 2 "split > d rejected" "$T" prove "$W/badsplit.problem" -o "$W/bad.cert"
# campaigns support problems with parameters (a split line): init, run, check --replay
expect 0 "campaign init accepts parameters" "$T" campaign init "$W/pcamp" data/param_thin.problem --caps 1000
expect 0 "campaign run with parameters" "$T" campaign run "$W/pcamp"
expect 0 "campaign check --replay with parameters" "$T" campaign check "$W/pcamp" --replay
grep -q "CHAIN OK" "$W/out" && ok "parameter campaign CHAIN OK" || bad "parameter campaign CHAIN OK"
grep -q '^maxdepth 60$' "$W/pcamp/campaign.cfg" && ok "default maxdepth is 30 * split (ds = 2)" || bad "default maxdepth is 30 * split (ds = 2)"
# the parameter is part of the problem: the campaign without the split line has different chunks
expect 0 "campaign init without the split line" "$T" campaign init "$W/ncamp" "$W/noparam.problem" --caps 1000
expect 0 "campaign run without the split line" "$T" campaign run "$W/ncamp"
[ "$(cat "$W/pcamp"/pass*/*.chunk | grep -v '^#' | sha256sum)" != "$(cat "$W/ncamp"/pass*/*.chunk | grep -v '^#' | sha256sum)" ] && ok "parameter changes the campaign chunks" || bad "parameter changes the campaign chunks"
cp "$W/ncamp/problem.problem" "$W/pcamp/problem.problem"
expect 3 "parameter campaign with the problem without split rejected" "$T" campaign check "$W/pcamp" --replay
# invalid split lines are still rejected by campaign init
expect 2 "campaign init rejects split > d" "$T" campaign init "$W/badcamp" "$W/badsplit.problem" --caps 1000
echo "persist_test: $pass passed, $failn failed ($W)"
[ "$failn" = 0 ] && rm -rf "$W"
[ "$failn" = 0 ]
