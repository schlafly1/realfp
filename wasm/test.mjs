// Tests for @realfp/interval (wasm/).  Run:  node wasm/test.mjs
// Builds nothing: run "sh wasm/build.sh" first.  The parity part compiles the
// native reference wasm/parity_native.c with cc/gcc (skipped if no C compiler).
// Copyright Roger Schlafly.  Apache-2.0.
import { RealFP, Interval64 } from "./index.mjs";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
let passed = 0, failed = 0;
function ok(cond, msg) { if (cond) passed++; else { failed++; console.log("FAIL: " + msg); } }
function eq(a, b, msg) { ok(Object.is(a, b), msg + " (got " + a + ", expected " + b + ")"); }

const buf = new ArrayBuffer(8), F = new Float64Array(buf), U = new BigUint64Array(buf);
const bits = (x) => { F[0] = x; return U[0]; };
const fromB = (b) => { U[0] = b; return F[0]; };
const hex = (x) => bits(x).toString(16).padStart(16, "0");
const ibits = (I) => hex(I.lo) + " " + hex(I.hi);

const m = await RealFP.load();
const I = (lo, hi) => hi === undefined ? new Interval64(lo) : new Interval64(lo, hi);

// ---------------------------------------------------------------- scalar
{
  ok(m.backend.startsWith("rn+err"), "backend string");
  const a = I(1, 2), b = I(3, 4);
  ok(a.add(b).sameBits(I(4, 6)), "add");
  ok(a.sub(b).sameBits(I(-3, -1)), "sub");
  ok(a.mul(b).sameBits(I(3, 8)), "mul");
  ok(I(1).add(2).sameBits(I(3)), "scalar number operand");
  const z = I(1).add(I(-1));
  ok(ibits(z) === "8000000000000000 0000000000000000", "signed zero of cancellation: " + ibits(z));
  const z2 = I(1).sub(I(1));
  ok(ibits(z2) === "8000000000000000 0000000000000000", "signed zero of 1-1: " + ibits(z2));
  ok(ibits(I(-0).add(I(-0))) === "8000000000000000 8000000000000000", "-0 + -0");
  ok(ibits(I(-0).mul(I(2))) === "8000000000000000 8000000000000000", "-0 * 2");
  ok(ibits(I(-0).sqrt()) === "8000000000000000 8000000000000000", "sqrt(-0)");
  ok(hex(I(-0).neg().lo) === "0000000000000000", "neg(-0) = +0");
  ok(I(-0).sameBits(I(-0)) && !I(-0).sameBits(I(0)), "sameBits distinguishes zeros");
  ok(I(NaN).sameBits(I(NaN)), "sameBits: NaNs equal");
  ok(Interval64.fromBits(0x8000000000000000n, 0n).sameBits(z), "fromBits");
  ok(I(NaN, 1).add(I(1)).isInvalid, "NaN operand -> invalid");
  ok(I(1, NaN).isInvalid, "isInvalid");
  ok(I(Infinity).sub(I(Infinity)).isInvalid, "inf - inf -> invalid");
  ok(I(-2, -1).sqrt().isInvalid, "sqrt of negative -> invalid");
  ok(I(-1, 4).sqrt().sameBits(I(0, 2)), "sqrt clips domain: " + I(-1, 4).sqrt());
  ok(Interval64.invalid.isInvalid && Interval64.whole.isWhole && Interval64.zero.sameBits(I(0)), "constants");
  // tight IEEE 1788 style division (Lean Interval64.div), enclosure of x / y for y != 0
  ok(I(1, 2).div(I(0, 4)).sameBits(I(0.25, Infinity)), "[1,2]/[0,4] = [0.25, inf] (tight)");
  ok(I(1, 2).div(I(-4, 0)).sameBits(I(-Infinity, -0.25)), "[1,2]/[-4,0] = [-inf, -0.25] (tight)");
  ok(I(-2, -1).div(I(0, 4)).sameBits(I(-Infinity, -0.25)), "[-2,-1]/[0,4] = [-inf, -0.25] (tight)");
  ok(I(-2, -1).div(I(-4, 0)).sameBits(I(0.25, Infinity)), "[-2,-1]/[-4,0] = [0.25, inf] (tight)");
  ok(I(0, 2).div(I(0, 4)).sameBits(I(0, Infinity)), "[0,2]/[0,4] = [0, inf] (tight)");
  ok(I(-1, 2).div(I(0, 4)).isWhole, "[-1,2]/[0,4] whole");
  ok(I(1, 2).div(I(0, 0)).isInvalid, "[1,2]/[0,0] invalid");
  ok(I(0, 0).div(I(0, 4)).sameBits(I(0, 0)), "[0,0]/[0,4] = [0, 0]");
  ok(I(1, Infinity).div(I(0, Infinity)).sameBits(I(0, Infinity)), "[1,inf]/[0,inf] = [0, inf]");
  ok(I(1, 2).div(I(-1, 1)).isWhole, "divisor straddling 0 -> whole");
  ok(I(1, 2).div(I(2, 4)).sameBits(I(0.25, 1)), "normal div");
  ok(I(1, 2).div(I(-4, -2)).sameBits(I(-1, -0.25)), "negative div");
  ok(I(0).mul(I(Infinity)).isWhole, "0 * inf -> whole");
  ok(I(0, 1).mul(I(1, Infinity)).sameBits(I(0, Infinity)), "[0,1]*[1,inf]");
  ok(I(Infinity).mul(I(2)).sameBits(I(Infinity)), "inf * 2");
  ok(I(-Infinity, 1).add(I(1)).lo === -Infinity, "-inf + 1");
  ok(I(-3, 2).sqr().sameBits(I(0, 9)), "sqr straddling");
  ok(I(-3, -2).sqr().sameBits(I(4, 9)), "sqr negative");
  ok(I(-3, 2).neg().sameBits(I(-2, 3)), "neg");
  ok(I(-3, 2).abs().sameBits(I(0, 3)), "abs");
  ok(I(-3, -2).abs().sameBits(I(2, 3)), "abs negative");
  const tiny = fromB(1n);
  const p = I(tiny).mul(I(tiny));
  ok(ibits(p) === "0000000000000000 0000000000000001", "min subnormal squared: " + ibits(p));
  const q = I(tiny).div(I(2));
  ok(ibits(q) === "0000000000000000 0000000000000001", "min subnormal / 2: " + ibits(q));
  ok(I(tiny).div(I(tiny)).sameBits(I(1)), "min subnormal / itself");
  ok(I(1, 2).contains(1.5) && I(1, 2).contains(1) && !I(1, 2).contains(2.5), "contains number");
  ok(I(1, 2).contains(I(1.2, 1.3)) && !I(1, 2).contains(I(1.2, 2.3)), "contains interval");
  ok(I(0, 1).contains(0n) && I(-1, 1).contains(-5n) === false, "contains bigint");
  ok(I(0.1, 0.1).contains(1n) === false, "contains bigint outside");
  ok(I(1, 2).overlaps(I(2, 3)) && !I(1, 2).overlaps(I(2.5, 3)), "overlaps");
  ok(!Interval64.invalid.overlaps(I(1)), "invalid overlaps false");
  eq(I(1, 2).width(), 1, "width");
  eq(I(0, tiny).width(), tiny, "width subnormal");
  ok(I(-Infinity, Infinity).width() === Infinity, "width whole");
  ok(I(1, 3).containsZero === false && I(-1, 3).containsZero && !Interval64.invalid.containsZero, "containsZero");
  eq(z.toString(), "[-0, 0]", "toString shows -0");
  ok(Object.isFrozen(a), "immutable");
  ok(I(1, 2).hull(I(5, 6)).sameBits(I(1, 6)), "hull");
  ok(I(1, 2).intersect(I(1.5, 6)).sameBits(I(1.5, 2)), "intersect");
  ok(I(1, 2).intersect(I(5, 6)).isInvalid, "empty intersect -> invalid");
  ok(ibits(Interval64.fromRational(1n, 10n)) === "3fb9999999999999 3fb999999999999a", "1/10: " + ibits(Interval64.fromRational(1n, 10n)));
  ok(ibits(Interval64.fromRational(1n, 3n)) === "3fd5555555555555 3fd5555555555556", "1/3");
  ok(ibits(Interval64.fromRational(-1n, 3n)) === "bfd5555555555556 bfd5555555555555", "-1/3");
  ok(Interval64.fromRational(2n, 4n).sameBits(I(0.5)), "2/4 exact");
  ok(ibits(Interval64.fromRational(0n, 7n)) === "0000000000000000 0000000000000000", "0/7 = [+0,+0]");
  ok(Interval64.fromRational(1n, -4n).sameBits(I(-0.25)), "negative denominator");
  ok(Interval64.fromRational(1, 8).sameBits(I(0.125)), "number args");
  ok(ibits(Interval64.fromRational(1n, 1n << 2000n)) === "0000000000000000 0000000000000001", "tiny rational");
  ok(Interval64.fromRational(1n << 2000n, 1n).lo === Number.MAX_VALUE && Interval64.fromRational(1n << 2000n, 1n).hi === Infinity, "huge rational");
  ok(Interval64.fromRational(-(1n << 2000n), 1n).lo === -Infinity, "huge negative rational");
  let threw = false; try { Interval64.fromRational(1n, 0n); } catch (e) { threw = e instanceof RangeError; }
  ok(threw, "zero denominator throws");
  const bytes = fs.readFileSync(path.join(HERE, "realfp.wasm"));
  const m2 = await RealFP.load(bytes);
  ok(m2.intervals(1).length === 1 && I(1).add(2).sameBits(I(3)), "load from bytes");
  const m3 = await RealFP.load(path.join(HERE, "realfp.wasm"));
  ok(m3.intervals(1).length === 1, "load from path");
}

// ---------------------------------------------------------------- batch
function fill(b, lo, hi) { b.lo.set(lo); b.hi.set(hi); return b; }
{
  const n = 5;
  const a = m.intervals(n), b = m.intervals(n), r = m.intervals(n);
  fill(a, [1, -1, 0, 1e-320, 1], [2, -0.5, 0, 1e-320, 2]);
  fill(b, [3, 1, -1, 1e-320, 0], [4, 2, 1, 1e-320, 4]);
  m.batch.add(a, b, r);
  for (let i = 0; i < n; i++) ok(r.get(i).sameBits(a.get(i).add(b.get(i))), "batch add " + i);
  m.batch.sub(a, b, r);
  for (let i = 0; i < n; i++) ok(r.get(i).sameBits(a.get(i).sub(b.get(i))), "batch sub " + i);
  m.batch.mul(a, b, r);
  for (let i = 0; i < n; i++) ok(r.get(i).sameBits(a.get(i).mul(b.get(i))), "batch mul " + i + " " + ibits(r.get(i)));
  m.batch.div(a, b, r);
  for (let i = 0; i < n; i++) ok(r.get(i).sameBits(a.get(i).div(b.get(i))), "batch div " + i);
  ok(r.get(4).sameBits(I(0.25, Infinity)), "batch [1,2] / [0,4] = [0.25, inf]");
  const u = m.intervals(n);
  fill(u, [0, 1, 4, -4, 2], [1, 2, 9, -1, 3]);
  m.batch.sqrt(u, r);
  for (let i = 0; i < n; i++) ok(r.get(i).sameBits(u.get(i).sqrt()), "batch sqrt " + i);
  m.batch.sqr(a, r);
  for (let i = 0; i < n; i++) ok(r.get(i).sameBits(a.get(i).sqr()), "batch sqr " + i);
  m.batch.neg(a, r);
  for (let i = 0; i < n; i++) ok(r.get(i).sameBits(a.get(i).neg()), "batch neg " + i);
  const c = m.intervals(n); fill(c, a.lo, a.hi);
  m.batch.add(c, b, c);
  for (let i = 0; i < n; i++) ok(c.get(i).sameBits(a.get(i).add(b.get(i))), "in-place batch add " + i);
  let threw = false; try { m.batch.add(a, b, {}); } catch (e) { threw = true; }
  ok(threw, "batch rejects non-buffer");
  for (const x of [a, b, r, u, c]) x.free();
  threw = false; try { a.lo; } catch (e) { threw = true; }
  ok(threw, "access after free throws");
}

// geometry
{
  const n = 3;
  const mk = (vals) => { const b = m.intervals(n); b.lo.set(vals.map(v => v[0])); b.hi.set(vals.map(v => v[1])); return b; };
  const ax = mk([[1, 1], [0.1, 0.1], [1, 2]]), ay = mk([[2, 2], [0.2, 0.2], [0, 1]]), az = mk([[3, 3], [0.3, 0.3], [-1, 1]]);
  const bx = mk([[4, 4], [3, 3], [1, 1]]), by = mk([[5, 5], [3, 3], [2, 2]]), bz = mk([[6, 6], [3, 3], [3, 3]]);
  const r = m.intervals(n);
  m.batch.dot3(ax, ay, az, bx, by, bz, r);
  for (let i = 0; i < n; i++) {
    const A = [ax, ay, az].map(v => v.get(i)), B = [bx, by, bz].map(v => v.get(i));
    const e = A[0].mul(B[0]).add(A[1].mul(B[1])).add(A[2].mul(B[2]));
    ok(r.get(i).sameBits(e), "dot3 " + i);
  }
  ok(r.get(0).sameBits(I(32)), "dot3 value");
  const rx = m.intervals(n), ry = m.intervals(n), rz = m.intervals(n);
  m.batch.cross3(ax, ay, az, bx, by, bz, rx, ry, rz);
  for (let i = 0; i < n; i++) {
    const A = [ax, ay, az].map(v => v.get(i)), B = [bx, by, bz].map(v => v.get(i));
    ok(rx.get(i).sameBits(A[1].mul(B[2]).sub(A[2].mul(B[1]))), "cross3 x " + i);
    ok(ry.get(i).sameBits(A[2].mul(B[0]).sub(A[0].mul(B[2]))), "cross3 y " + i);
    ok(rz.get(i).sameBits(A[0].mul(B[1]).sub(A[1].mul(B[0]))), "cross3 z " + i);
  }
  const plane = m.intervals(4); plane.lo.set([0, 0, 1, -1]); plane.hi.set([0, 0, 1, -1]);
  const k = 6;
  const X = m.intervals(k), Y = m.intervals(k), Z = m.intervals(k);
  Z.lo.set([2, 0, 1, 0.5, 1, NaN]); Z.hi.set([3, 0.5, 1, 1.5, 1, 1]);
  const pr = m.intervals(k), lab = m.labels(k);
  m.batch.plane(plane, X, Y, Z, pr);
  for (let i = 0; i < k; i++) {
    const e = plane.get(0).mul(X.get(i)).add(plane.get(1).mul(Y.get(i))).add(plane.get(2).mul(Z.get(i))).add(plane.get(3));
    ok(pr.get(i).sameBits(e), "plane " + i);
  }
  m.batch.classify(plane, X, Y, Z, lab);
  const L = Array.from(lab.values);
  ok(JSON.stringify(L) === JSON.stringify([1, -1, 1, 0, 1, 0]), "classify labels " + L);
  const plane2 = m.intervals(4); plane2.lo.set([1, -1, 0.5, 0]); plane2.hi.set([1.5, -0.5, 1, 0.25]);
  X.lo.fill(0.5); X.hi.fill(1); Y.lo.fill(-1); Y.hi.fill(1);
  m.batch.plane(plane2, X, Y, Z, pr);
  for (let i = 0; i < k; i++) {
    const e = plane2.get(0).mul(X.get(i)).add(plane2.get(1).mul(Y.get(i))).add(plane2.get(2).mul(Z.get(i))).add(plane2.get(3));
    ok(pr.get(i).sameBits(e), "plane interval coeffs " + i);
  }
  for (const x of [ax, ay, az, bx, by, bz, r, rx, ry, rz, plane, plane2, X, Y, Z, pr, lab]) x.free();
}

// ---------------------------------------------------------------- memory growth
{
  const before = m.memory.buffer.byteLength;
  const small = m.intervals(4);
  fill(small, [1, 2, 3, 4], [1, 2, 3, 4]);
  const oldView = small.lo;
  const big = m.intervals(4_000_000);
  ok(m.memory.buffer.byteLength > before, "memory grew");
  ok(oldView.length === 0, "held view detached after growth (documented)");
  ok(small.lo.length === 4 && small.lo[3] === 4, "fresh getter view valid after growth");
  big.lo.fill(1.5); big.hi.fill(2.5);
  m.batch.mul(big, big, big);
  ok(big.lo[3_999_999] === 2.25 && big.hi[0] === 6.25, "compute in grown memory");
  const r = m.intervals(4);
  m.batch.add(small, small, r);
  ok(r.get(3).sameBits(I(8)), "small buffer still valid after growth");
  ok(I(1).add(I(2)).sameBits(I(3)), "scalar after growth");
  big.free(); small.free(); r.free();
  let threw = false;
  try { const huge = m.intervals(2 ** 31); huge.free(); } catch (e) { threw = e instanceof RangeError; }
  ok(threw, "too-large allocation throws RangeError");
}

// ---------------------------------------------------------------- parity vs native C
function parity() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "realfp-wasm-parity-"));
  const exe = path.join(tmp, "parity_native");
  const root = path.join(HERE, "..");
  const compilers = [...new Set([process.env.CC, "cc", "gcc", "clang"].filter(Boolean))];
  let built = false;
  for (const cc of compilers) {
    try {
      execFileSync(cc, ["-O2", "-ffp-contract=off", "-frounding-math", "-fno-math-errno", "-I", path.join(root, "c"),
        path.join(HERE, "parity_native.c"), path.join(root, "c", "interval64.c"), "-lm", "-o", exe], { stdio: "pipe" });
      built = true; break;
    } catch (e) { /* try next */ }
  }
  if (!built) { console.log("parity: no C compiler, skipped"); fs.rmSync(tmp, { recursive: true, force: true }); return; }
  let s = 0x9e3779b97f4a7c15n;
  const M = (1n << 64n) - 1n;
  const rnd = () => { s = (s + 0x9e3779b97f4a7c15n) & M; let z = s; z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & M; z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & M; return z ^ (z >> 31n); };
  const specials = [0n, 0x8000000000000000n, 1n, 0x8000000000000001n, 0xfffffffffffffn, 0x800fffffffffffffn,
    0x10000000000000n, 0x8010000000000000n, 0x10000000000001n, 0x3ff0000000000000n, 0xbff0000000000000n,
    0x3ff0000000000001n, 0x3fe0000000000000n, 0xbfe0000000000000n, 0x4000000000000000n, 0x7fefffffffffffffn,
    0xffefffffffffffffn, 0x7ff0000000000000n, 0xfff0000000000000n, 0x7ff8000000000000n, 0xfff8000000000000n,
    0x7ff0000000000001n, 0x7ff8000000abcdefn, 0x1fffffn].map(fromB);
  const rexp = (lo, hi) => { const r = rnd(); const ex = BigInt(lo) + (r % BigInt(hi - lo + 1)); return fromB(((r >> 40n) & 1n) << 63n | ex << 52n | (rnd() & 0xfffffffffffffn)); };
  const recs = [];
  const S = (a, b) => recs.push({ kind: 0, v: [a, b] });
  const V = (a, b, c, d) => recs.push({ kind: 1, v: [a, b, c, d] });
  for (const a of specials) for (const b of specials) S(a, b);
  const ivsp = specials.filter(x => !Number.isNaN(x));
  let cnt = 0;
  for (const a of ivsp) for (const b of ivsp) { if (a <= b) for (const c of ivsp) for (const d of ivsp) if (c <= d && ((cnt++ & 7) === 0)) V(a, b, c, d); }
  const N = Number(process.env.PARITY_N || 150000);
  const ri = (n) => Number(rnd() % BigInt(n));
  for (let k = 0; k < N; k++) {
    S(fromB(rnd()), fromB(rnd()));
    { const ea = ri(1100); let eb = 1000 - ea + ri(40) - 20; eb = Math.max(0, Math.min(2045, eb)); S(rexp(ea, ea), rexp(eb, eb)); }
    { const eb = 1000 + ri(1045); let ea = eb - 1000 - ri(80); ea = Math.max(0, ea); S(rexp(ea, ea), rexp(eb, eb)); }
    S(rexp(0, 2045), rexp(0, 0));
    S(rexp(0, 60), rexp(0, 2045));
    { const ea = 1500 + ri(546); let eb = 2045 - (ea - 1023) + ri(8) - 4; eb = Math.max(0, Math.min(2045, eb)); S(rexp(ea, ea), rexp(eb, eb)); }
    { const ea = 1500 + ri(546); let eb = 1023 - (ea - 1023) + ri(8) - 4; eb = Math.max(0, Math.min(2045, eb)); S(rexp(ea, ea), rexp(eb, eb)); }
    S(rexp(0, 30), rexp(0, 30));
    { const a = fromB(rnd()); S(a, -a); }
    const mkiv = () => { let a = fromB(rnd()), b = fromB(rnd()); if (Number.isNaN(a)) a = 0; if (Number.isNaN(b)) b = 0; return a <= b ? [a, b] : [b, a]; };
    let [a, b] = mkiv(), [c, d] = mkiv();
    const t = ri(10);
    if (t === 0) { c = 0; }
    if (t === 1) { d = -0; c = -Math.abs(c); }
    if (t === 2) { a = 0; b = Infinity; c = 0; }
    if (t === 3) { a = -Math.abs(a); }
    if (t === 4) { a = rexp(0, 20); b = rexp(0, 20); if (a > b) [a, b] = [b, a]; c = rexp(0, 20); d = rexp(0, 20); if (c > d) [c, d] = [d, c]; }
    if (t === 5) { c = -0; d = 0; }
    V(a, b, c, d);
  }
  let size = 0; for (const r of recs) size += 4 + 8 * r.v.length;
  const inb = Buffer.alloc(size); let off = 0;
  for (const r of recs) { inb.writeUInt32LE(r.kind, off); off += 4; for (const x of r.v) { inb.writeDoubleLE(x, off); off += 8; } }
  const inf = path.join(tmp, "in.bin"), outf = path.join(tmp, "out.bin");
  fs.writeFileSync(inf, inb);
  execFileSync(exe, [inf, outf]);
  const nat = fs.readFileSync(outf);
  const ex = m.exports;
  const sp = ex.rf_alloc(48);
  let nres = 0, mism = 0, scalarRecs = 0, ivRecs = 0;
  const firstBad = [];
  const same = (w, n) => (Number.isNaN(w) && Number.isNaN(n)) || bits(w) === bits(n);
  off = 0;
  for (const r of recs) {
    const cnt2 = r.kind === 0 ? 10 : 16;
    const ref = []; for (let i = 0; i < cnt2; i++) { ref.push(nat.readDoubleLE(off)); off += 8; }
    let got;
    if (r.kind === 0) {
      scalarRecs++;
      const [a, b] = r.v;
      got = [ex.rf_add_down(a, b), ex.rf_add_up(a, b), ex.rf_sub_down(a, b), ex.rf_sub_up(a, b),
             ex.rf_mul_down(a, b), ex.rf_mul_up(a, b), ex.rf_div_down(a, b), ex.rf_div_up(a, b),
             ex.rf_sqrt_down(a), ex.rf_sqrt_up(a)];
    } else {
      ivRecs++;
      got = [];
      for (const op of [0, 1, 2, 3, 4, 5, 6, 7]) {
        let view = new Float64Array(ex.memory.buffer, sp, 6);
        view[0] = r.v[0]; view[1] = r.v[1]; view[2] = r.v[2]; view[3] = r.v[3];
        ex.rf_iop(op, sp);
        view = new Float64Array(ex.memory.buffer, sp, 6);
        got.push(view[4], view[5]);
      }
    }
    for (let i = 0; i < cnt2; i++) {
      nres++;
      if (!same(got[i], ref[i])) {
        mism++;
        if (firstBad.length < 10) firstBad.push({ kind: r.kind, v: r.v.map(hex), i, wasm: hex(got[i]), native: hex(ref[i]) });
      }
    }
  }
  ex.rf_free(sp);
  {
    const ivr = recs.filter(r => r.kind === 1);
    const n = ivr.length;
    const A = m.intervals(n), B = m.intervals(n), R = m.intervals(n);
    A.lo.set(ivr.map(r => r.v[0])); A.hi.set(ivr.map(r => r.v[1]));
    B.lo.set(ivr.map(r => r.v[2])); B.hi.set(ivr.map(r => r.v[3]));
    const natIv = []; let o2 = 0;
    for (const r of recs) { const c = r.kind === 0 ? 10 : 16; if (r.kind === 1) { const arr = []; for (let i = 0; i < 16; i++) arr.push(nat.readDoubleLE(o2 + 8 * i)); natIv.push(arr); } o2 += 8 * c; }
    let bm = 0, bn = 0;
    for (const [nm, idx] of [["add", 0], ["sub", 2], ["mul", 4], ["div", 6]]) {
      m.batch[nm](A, B, R);
      const lo = R.lo, hi = R.hi;
      for (let i = 0; i < n; i++) { bn += 2; if (!same(lo[i], natIv[i][idx])) bm++; if (!same(hi[i], natIv[i][idx + 1])) bm++; }
    }
    for (const [nm, idx] of [["sqr", 10], ["sqrt", 12], ["neg", 8]]) {
      m.batch[nm](A, R);
      const lo = R.lo, hi = R.hi;
      for (let i = 0; i < n; i++) { bn += 2; if (!same(lo[i], natIv[i][idx])) bm++; if (!same(hi[i], natIv[i][idx + 1])) bm++; }
    }
    for (const x of [A, B, R]) x.free();
    console.log("parity batch: records=" + n + " endpoint results=" + bn + " mismatches=" + bm);
    mism += bm; nres += bn;
  }
  fs.rmSync(tmp, { recursive: true, force: true });
  console.log("parity: scalar records=" + scalarRecs + " interval records=" + ivRecs +
              " endpoint results=" + nres + " mismatches=" + mism);
  if (firstBad.length) console.log(firstBad);
  ok(mism === 0, "bit-for-bit parity with native rn+err");
}

// ---- 7. String endpoints, min/max, loadSync --------------------------------
{
  const a = new Interval64("0.1");
  const r = Interval64.fromRational(1n, 10n);
  ok(a.sameBits(r), 'new Interval64("0.1") == fromRational(1, 10)');
  ok(a.lo < a.hi, '0.1 is not exact binary64');
  ok(Interval64.fromString("1/3").sameBits(Interval64.fromRational(1n, 3n)), 'fromString("1/3")');
  ok(Interval64.fromString("-22/7").sameBits(Interval64.fromRational(-22n, 7n)), 'fromString("-22/7")');
  ok(Interval64.fromString("1.5e-1").sameBits(Interval64.fromRational(15n, 100n)), 'fromString("1.5e-1")');
  const rng = new Interval64("0.1", "0.2");
  ok(rng.lo === Interval64.fromRational(1n, 10n).lo && rng.hi === Interval64.fromRational(2n, 10n).hi,
     'new Interval64("0.1", "0.2") outward');
  ok(new Interval64("-inf", "inf").isWhole, 'string whole');
  ok(new Interval64("NaN").isInvalid, 'string NaN');
  let threw = false;
  try { new Interval64("not_a_number"); } catch (e) { threw = true; }
  ok(threw, 'invalid string throws');

  ok(I(1, 5).min(I(2, 4)).sameBits(I(1, 4)), "min");
  ok(I(1, 5).max(I(2, 4)).sameBits(I(2, 5)), "max");
  ok(I(1, 5).min(Interval64.invalid).isInvalid, "min invalid");
  ok(I(1, 5).max(Interval64.invalid).isInvalid, "max invalid");

  const wasmBytes = fs.readFileSync(path.join(HERE, "realfp.wasm"));
  const msync = RealFP.loadSync(wasmBytes);
  ok(msync.Interval64.point(2).add(3).sameBits(I(5)), "loadSync works");
}

// ---- 8. Geometric predicates (scalar, interval, batch) ---------------------
{
  // orient2d
  ok(m.orient2d([0, 0], [1, 0], [0, 1]) === 1, "orient2d CCW");
  ok(m.orient2d([0, 0], [0, 1], [1, 0]) === -1, "orient2d CW");
  ok(m.orient2d([0, 0], [1, 1], [2, 2]) === 0, "orient2d collinear");
  // exact fallback: collinear perturbed by 1 ulp
  const eps = 2 * Number.EPSILON;
  ok(m.orient2d([0, 0], [1, 1], [2, 2 + eps]) === 1, "orient2d 1-ulp exact");
  ok(m.orient2d([0, 0], [1, 1], [2, 2 - eps]) === -1, "orient2d -1-ulp exact");
  // extreme exponents (overflow/underflow in filter -> exact fallback)
  ok(m.orient2d([0, 0], [1e-200, 0], [0, 1e-200]) === 1, "orient2d underflow exact");
  ok(m.orient2d([0, 0], [1e200, 0], [0, 1e200]) === 1, "orient2d overflow exact");

  // orient3d
  ok(m.orient3d([1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 0, 0]) === 1, "orient3d pos");
  ok(m.orient3d([0, 1, 0], [1, 0, 0], [0, 0, 1], [0, 0, 0]) === -1, "orient3d neg");
  ok(m.orient3d([0, 0, 0], [1, 0, 0], [0, 1, 0], [2, 3, 0]) === 0, "orient3d coplanar");
  ok(m.orient3d([0, 0, 0], [1, 0, 0], [0, 1, 0], [2, 3, 1e-300]) === -1, "orient3d tiny z exact");

  // incircle: unit circle through (1,0), (0,1), (-1,0) (CCW)
  ok(m.incircle([1, 0], [0, 1], [-1, 0], [0, 0]) === 1, "incircle inside");
  ok(m.incircle([1, 0], [0, 1], [-1, 0], [2, 0]) === -1, "incircle outside");
  ok(m.incircle([1, 0], [0, 1], [-1, 0], [0, -1]) === 0, "incircle on circle");

  // insphere: unit sphere through (1,0,0), (0,1,0), (0,0,1), (-1,0,0)
  // orient3d((1,0,0),(0,1,0),(0,0,1),(-1,0,0)) > 0
  ok(m.orient3d([1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, 0, 0]) === 1, "insphere ref orient3d > 0");
  ok(m.insphere([1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, 0, 0], [0, 0, 0]) === 1, "insphere inside");
  ok(m.insphere([1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, 0, 0], [2, 0, 0]) === -1, "insphere outside");
  ok(m.insphere([1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, 0, 0], [0, -1, 0]) === 0, "insphere cospherical");

  // planeSide
  ok(m.planeSide([1, 0, 0, -1], [2, 0, 0]) === 1, "planeSide pos");
  ok(m.planeSide([1, 0, 0, -1], [0, 0, 0]) === -1, "planeSide neg");
  ok(m.planeSide([1, 0, 0, -1], [1, 5, -3]) === 0, "planeSide on plane");

  // non-finite throws
  let nfThrew = false;
  try { m.orient2d([NaN, 0], [1, 0], [0, 1]); } catch (e) { nfThrew = true; }
  ok(nfThrew, "orient2d NaN throws");

  // interval predicates
  const r1 = m.orient2dIv([[0, 0], [0, 0]], [[1, 1], [0, 0]], [[0, 0], [1, 1]]);
  ok(r1.sign === 1 && !r1.uncertain, "orient2dIv certain +1");
  const r2 = m.orient2dIv([[0, 0], [0, 0]], [[1, 1], [1, 1]], [[2, 2], [1.9, 2.1]]);
  ok(r2.uncertain === true, "orient2dIv uncertain");
  const r3 = m.orient3dIv([[1, 1], [0, 0], [0, 0]], [[0, 0], [1, 1], [0, 0]], [[0, 0], [0, 0], [1, 1]], [[0, 0], [0, 0], [0, 0]]);
  ok(r3.sign === 1 && !r3.uncertain, "orient3dIv certain +1");
  const r4 = m.incircleIv([[1, 1], [0, 0]], [[0, 0], [1, 1]], [[-1, -1], [0, 0]], [[0, 0], [0, 0]]);
  ok(r4.sign === 1 && !r4.uncertain, "incircleIv certain +1");
  const r5 = m.insphereIv([[1, 1], [0, 0], [0, 0]], [[0, 0], [1, 1], [0, 0]], [[0, 0], [0, 0], [1, 1]], [[-1, -1], [0, 0], [0, 0]], [[0, 0], [0, 0], [0, 0]]);
  ok(r5.sign === 1 && !r5.uncertain, "insphereIv certain +1");
  const r6 = m.planeSideIv([I(1), I(0), I(0), I(-1)], [I(2), I(0), I(0)]);
  ok(r6.sign === 1 && !r6.uncertain, "planeSideIv certain +1");

  // batch predicates (including broadcast of single point)
  const b2 = m.orient2dBatch(
    new Float64Array([0, 0]),
    new Float64Array([1, 0]),
    new Float64Array([0, 1, 0, -1, 2, 0])
  );
  ok(JSON.stringify(Array.from(b2)) === JSON.stringify([1, -1, 0]), "orient2dBatch " + b2);

  const b3 = m.orient3dBatch(
    new Float64Array([1, 0, 0]),
    new Float64Array([0, 1, 0]),
    new Float64Array([0, 0, 1]),
    new Float64Array([0, 0, 0, 1, 1, 1, 0.5, 0.5, 0])
  );
  ok(JSON.stringify(Array.from(b3)) === JSON.stringify([1, -1, 0]), "orient3dBatch " + b3);

  const bic = m.incircleBatch(
    new Float64Array([1, 0]),
    new Float64Array([0, 1]),
    new Float64Array([-1, 0]),
    new Float64Array([0, 0, 2, 0, 0, -1])
  );
  ok(JSON.stringify(Array.from(bic)) === JSON.stringify([1, -1, 0]), "incircleBatch " + bic);

  const bis = m.insphereBatch(
    new Float64Array([1, 0, 0]),
    new Float64Array([0, 1, 0]),
    new Float64Array([0, 0, 1]),
    new Float64Array([-1, 0, 0]),
    new Float64Array([0, 0, 0, 2, 0, 0, 0, -1, 0])
  );
  ok(JSON.stringify(Array.from(bis)) === JSON.stringify([1, -1, 0]), "insphereBatch " + bis);

  const b3iv = m.orient3dIvBatch(
    new Float64Array([1, 0, 0]), new Float64Array([1, 0, 0]),
    new Float64Array([0, 1, 0]), new Float64Array([0, 1, 0]),
    new Float64Array([0, 0, 1]), new Float64Array([0, 0, 1]),
    new Float64Array([0, 0, 0, -1, -1, -1]), new Float64Array([0, 0, 0, 2, 2, 2])
  );
  ok(JSON.stringify(Array.from(b3iv)) === JSON.stringify([1, 2]), "orient3dIvBatch " + b3iv);
}

// ---- 9. Shared Lean golden-file parity (python/tests/data/iv64_lean_golden.txt.gz) ----
{
  const zlib = await import("node:zlib");
  const goldenPath = path.join(HERE, "..", "python", "tests", "data", "iv64_lean_golden.txt.gz");
  const text = zlib.gunzipSync(fs.readFileSync(goldenPath)).toString("utf8");
  const lines = text.split("\n");
  let checked = 0, bad = 0;
  const firstBad = [];
  for (const line of lines) {
    if (!line) continue;
    const t = line.split(" ");
    const op = t[0];
    if (op === "ofrat") {
      const n = BigInt(t[1]), d = BigInt(t[2]);
      const r = Interval64.fromRational(n, d);
      const [lo, hi] = r.bits;
      const wlo = BigInt("0x" + t[5]), whi = BigInt("0x" + t[6]);
      checked++;
      if (lo !== wlo || hi !== whi) { bad++; if (firstBad.length < 5) firstBad.push(line); }
      continue;
    }
    if (!["add", "sub", "mul", "div", "hull", "intersect", "sqrt", "sqr", "abs", "neg", "width"].includes(op)) continue;
    const a = Interval64.fromBits(BigInt("0x" + t[1]), BigInt("0x" + t[2]));
    const b = t[3] !== "-" ? Interval64.fromBits(BigInt("0x" + t[3]), BigInt("0x" + t[4])) : null;
    checked++;
    if (op === "width") {
      const got = a.width();
      const want = Interval64.fromBits(BigInt("0x" + t[5]), 0n).lo;
      if (!I(got).sameBits(I(want))) { bad++; if (firstBad.length < 5) firstBad.push(line); }
      continue;
    }
    const r = b ? a[op](b) : a[op]();
    const want = Interval64.fromBits(BigInt("0x" + t[5]), BigInt("0x" + t[6]));
    if (!((r.isInvalid && want.isInvalid) || r.sameBits(want))) { bad++; if (firstBad.length < 5) firstBad.push({ line, got: r.bits.map(x => x.toString(16)) }); }
  }
  console.log("lean golden parity: checked=" + checked + " mismatches=" + bad);
  if (firstBad.length) console.log(firstBad);
  ok(checked > 20000 && bad === 0, "bit-for-bit parity with Lean golden file");
}

if (!process.argv.includes("--no-parity")) parity();

console.log("wasm tests: " + passed + " passed, " + failed + " failed");
process.exit(failed ? 1 : 0);
