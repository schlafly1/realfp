// @realfp/interval: binary64 interval arithmetic (outward directed rounding)
// and exact geometric predicates from the realfp C kernels compiled to
// WebAssembly.  See docs/WASM.md.
//
// Semantics follow Lean's Interval64 bit for bit (including signed zeros):
// any NaN endpoint -> invalid [NaN, NaN]; div is tight IEEE 1788 style when the
// divisor contains 0 ([1,2]/[0,4] = [0.25, inf]; [0,0] divisor -> invalid);
// sqrt of hi < 0 -> invalid; sqrt with lo < 0 <= hi clips the domain to +0;
// 0 * inf corners of mul are skipped (all skipped -> whole).
// Copyright Roger Schlafly.  Apache-2.0.

const OP = { add: 0, sub: 1, mul: 2, div: 3, neg: 4, sqr: 5, sqrt: 6, abs: 7, hull: 8, intersect: 9, min: 10, max: 11 };

const scratch = new ArrayBuffer(8);
const f64 = new Float64Array(scratch);
const u64 = new BigUint64Array(scratch);
function bitsOf(x) { f64[0] = x; return u64[0]; }
function fromBits64(b) { u64[0] = BigInt.asUintN(64, BigInt(b)); return f64[0]; }

function wasiStubs() {
  // The module imports a few WASI fd_* functions from wasi-libc (abort paths).
  // They are never called in normal operation; stub them so no WASI runtime is needed.
  const ok = () => 0;
  return { fd_close: ok, fd_seek: ok, fd_write: ok, fd_read: ok, fd_fdstat_get: ok,
           proc_exit: () => { throw new Error("realfp.wasm: abort"); } };
}

async function defaultBytes() {
  if (typeof process !== "undefined" && process.versions && process.versions.node) {
    const fs = await import("node:fs/promises");
    const url = await import("node:url");
    return fs.readFile(url.fileURLToPath(new URL("./realfp.wasm", import.meta.url)));
  }
  const res = await fetch(new URL("./realfp.wasm", import.meta.url));
  if (!res.ok) throw new Error("realfp.wasm: fetch failed: " + res.status);
  return res.arrayBuffer();
}

async function instantiate(source) {
  const imports = { wasi_snapshot_preview1: wasiStubs() };
  if (source === undefined) source = await defaultBytes();
  if (typeof Response !== "undefined" && source instanceof Response) {
    if (WebAssembly.instantiateStreaming) {
      try { return (await WebAssembly.instantiateStreaming(source, imports)).instance; }
      catch (e) { source = await source.arrayBuffer(); }
    } else source = await source.arrayBuffer();
  }
  if (typeof URL !== "undefined" && (source instanceof URL || typeof source === "string")) {
    const s = String(source);
    if (typeof process !== "undefined" && process.versions && process.versions.node && !/^(https?|file):/.test(s)) {
      const fs = await import("node:fs/promises");
      source = await fs.readFile(s.startsWith("file:") ? (await import("node:url")).fileURLToPath(s) : s);
    } else {
      const res = await fetch(source);
      if (!res.ok) throw new Error("realfp.wasm: fetch failed: " + res.status);
      if (WebAssembly.instantiateStreaming) {
        try { return (await WebAssembly.instantiateStreaming(res, imports)).instance; }
        catch (e) { source = await res.arrayBuffer(); }
      } else source = await res.arrayBuffer();
    }
  }
  if (ArrayBuffer.isView(source)) source = source.buffer.slice(source.byteOffset, source.byteOffset + source.byteLength);
  return (await WebAssembly.instantiate(source, imports)).instance;
}

// ---------------------------------------------------------------------------
// Exact rational & decimal string -> binary64 directed rounding (BigInt).
// ---------------------------------------------------------------------------
function floorLog2Ratio(n, d) {
  // floor(log2(n / d)) for positive BigInts n, d
  let k = n.toString(2).length - d.toString(2).length;
  const ge = (k) => k >= 0 ? n >= (d << BigInt(k)) : (n << BigInt(-k)) >= d;
  if (!ge(k)) k--;
  return k;
}
function roundRational(n, d, up) {
  // n / d, d > 0, directed.  Returns a Number.
  if (n === 0n) return 0;
  const neg = n < 0n;
  if (neg) n = -n;
  const away = up ? !neg : neg;        // round away from zero?
  const k = floorLog2Ratio(n, d);
  // target unit exponent
  let e = k >= -1022 ? k - 52 : -1074;
  // m = floor(n / d / 2^e), r = remainder
  let m, r;
  const sh = -e;
  if (sh >= 0) { const N = n << BigInt(sh); m = N / d; r = N % d; }
  else { const D = d << BigInt(-sh); m = n / D; r = n % D; }
  if (r !== 0n && away) m += 1n;
  const sign = neg ? 0x8000000000000000n : 0n;
  if (k < -1022) {
    if (m >= (1n << 52n)) return fromBits64(sign | (1n << 52n));   // rounded up to the smallest normal
    return fromBits64(sign | m);                                    // subnormal or zero
  }
  let ex = k;
  if (m === (1n << 53n)) { m >>= 1n; ex += 1; }
  if (ex > 1023) {
    const toInf = away;
    return fromBits64(sign | (toInf ? 0x7ff0000000000000n : 0x7fefffffffffffffn));
  }
  return fromBits64(sign | (BigInt(ex + 1023) << 52n) | (m & 0xfffffffffffffn));
}

function parseExactString(raw) {
  const s = raw.trim();
  if (!s) throw new SyntaxError("Interval64: empty string");
  const low = s.toLowerCase();
  if (low === "inf" || low === "+inf" || low === "infinity" || low === "+infinity") return { special: Infinity };
  if (low === "-inf" || low === "-infinity") return { special: -Infinity };
  if (low === "nan" || low === "+nan" || low === "-nan") return { special: NaN };
  const slash = s.indexOf("/");
  if (slash !== -1) {
    const left = s.slice(0, slash).trim(), right = s.slice(slash + 1).trim();
    if (!/^[+-]?\d+$/.test(left) || !/^[+-]?\d+$/.test(right))
      throw new SyntaxError("Interval64: invalid rational string: " + raw);
    let n = BigInt(left), d = BigInt(right);
    if (d === 0n) throw new RangeError("Interval64: zero denominator in string: " + raw);
    if (d < 0n) { n = -n; d = -d; }
    return { n, d };
  }
  const m = /^([+-]?)(?:(\d+)(?:\.(\d*))?|\.(\d+))(?:[eE]([+-]?\d+))?$/.exec(s);
  if (!m) throw new SyntaxError("Interval64: invalid numeric string: " + raw);
  const sign = m[1] === "-" ? -1n : 1n;
  const intPart = m[2] || "";
  const fracPart = m[3] !== undefined ? m[3] : (m[4] || "");
  const exp10 = m[5] !== undefined ? parseInt(m[5], 10) : 0;
  if (!Number.isSafeInteger(exp10)) throw new RangeError("Interval64: exponent out of range: " + raw);
  const digits = BigInt((intPart + fracPart) || "0");
  if (digits === 0n) return { n: 0n, d: 1n };
  const pow = exp10 - fracPart.length;
  if (pow >= 0) return { n: sign * digits * (10n ** BigInt(pow)), d: 1n };
  return { n: sign * digits, d: 10n ** BigInt(-pow) };
}

function endpointFromString(raw, up) {
  const p = parseExactString(raw);
  if (p.special !== undefined) return p.special;
  return roundRational(p.n, p.d, up);
}

function toBigIntExact(x, what) {
  if (typeof x === "bigint") return x;
  if (typeof x === "number" && Number.isSafeInteger(x)) return BigInt(x);
  throw new TypeError(what + " must be a bigint or a safe integer");
}

/** An immutable binary64 interval [lo, hi]. */
export class Interval64 {
  constructor(lo, hi) {
    if (hi === undefined) {
      if (typeof lo === "string") {
        const p = parseExactString(lo);
        if (p.special !== undefined) { this._lo = p.special; this._hi = p.special; }
        else { this._lo = roundRational(p.n, p.d, false); this._hi = roundRational(p.n, p.d, true); }
        Object.freeze(this);
        return;
      }
      hi = lo;
    }
    this._lo = typeof lo === "string" ? endpointFromString(lo, false) : Number(lo);
    this._hi = typeof hi === "string" ? endpointFromString(hi, true) : Number(hi);
    Object.freeze(this);
  }
  static point(x) { const v = Number(x); return new Interval64(v, v); }
  static fromBits(lo, hi) { return new Interval64(fromBits64(lo), fromBits64(hi)); }
  /** Tightest interval containing the exact decimal or rational string s. */
  static fromString(s) {
    if (typeof s !== "string") throw new TypeError("fromString: expected a string");
    return new Interval64(s);
  }
  /** Tightest interval containing num / den (Lean Interval64.ofRat). den must be nonzero. */
  static fromRational(num, den = 1n) {
    let n = toBigIntExact(num, "numerator"), d = toBigIntExact(den, "denominator");
    if (d === 0n) throw new RangeError("fromRational: zero denominator");
    if (d < 0n) { n = -n; d = -d; }
    return new Interval64(roundRational(n, d, false), roundRational(n, d, true));
  }
  static get whole() { return WHOLE; }
  static get invalid() { return INVALID; }
  static get zero() { return ZERO; }

  get lo() { return this._lo; }
  get hi() { return this._hi; }
  get bits() { return [bitsOf(this._lo), bitsOf(this._hi)]; }

  _other(o) { return o instanceof Interval64 ? o : (typeof o === "string" ? new Interval64(o) : Interval64.point(o)); }
  _bin(op, o) { return RF._iop(op, this, this._other(o)); }
  add(o) { return this._bin(OP.add, o); }
  sub(o) { return this._bin(OP.sub, o); }
  mul(o) { return this._bin(OP.mul, o); }
  /** Lean Interval64.div: tight IEEE 1788 style when the divisor contains 0. */
  div(o) { return this._bin(OP.div, o); }
  hull(o) { return this._bin(OP.hull, o); }
  intersect(o) { return this._bin(OP.intersect, o); }
  min(o) { return this._bin(OP.min, o); }
  max(o) { return this._bin(OP.max, o); }
  _un(op) { return RF._iop(op, this, this); }
  neg() { return this._un(OP.neg); }
  sqr() { return this._un(OP.sqr); }
  sqrt() { return this._un(OP.sqrt); }
  abs() { return this._un(OP.abs); }

  get isInvalid() { return Number.isNaN(this._lo) || Number.isNaN(this._hi); }
  get isWhole() { return this._lo === -Infinity && this._hi === Infinity; }
  get containsZero() { return !this.isInvalid && this._lo <= 0 && 0 <= this._hi; }
  /** hi - lo, rounded up. */
  width() { return RF.exports.rf_sub_up(this._hi, this._lo); }

  /** Membership of a Number (exact binary64), bigint, or Interval64. */
  contains(x) {
    if (this.isInvalid) return false;
    if (x instanceof Interval64) return !x.isInvalid && this._lo <= x._lo && x._hi <= this._hi;
    if (typeof x === "bigint") {
      return cmpRatDouble(x, 1n, this._lo) >= 0 && cmpRatDouble(x, 1n, this._hi) <= 0 && !Number.isNaN(this._lo);
    }
    const v = Number(x);
    return v >= this._lo && v <= this._hi;
  }
  overlaps(o) {
    o = this._other(o);
    if (this.isInvalid || o.isInvalid) return false;
    return this._lo <= o._hi && o._lo <= this._hi;
  }
  /** Bit equality of both endpoints; all NaNs compare equal (Lean BEq / sameBitsOrNaN). */
  sameBits(o) {
    o = this._other(o);
    const eq = (a, b) => (Number.isNaN(a) && Number.isNaN(b)) || bitsOf(a) === bitsOf(b);
    return eq(this._lo, o._lo) && eq(this._hi, o._hi);
  }
  toString() { return "[" + fmt(this._lo) + ", " + fmt(this._hi) + "]"; }
}
const WHOLE = new Interval64(-Infinity, Infinity);
const INVALID = new Interval64(NaN, NaN);
const ZERO = new Interval64(0, 0);

function fmt(x) {
  if (Object.is(x, -0)) return "-0";
  return String(x);
}

// compare n/d (d > 0) with a double v: -1, 0, 1
function cmpRatDouble(n, d, v) {
  if (Number.isNaN(v)) return NaN;
  if (v === Infinity) return -1;
  if (v === -Infinity) return 1;
  const b = bitsOf(v);
  const neg = (b >> 63n) === 1n;
  const ex = Number((b >> 52n) & 0x7ffn);
  let m = b & 0xfffffffffffffn;
  let e;
  if (ex === 0) e = -1074; else { m |= 1n << 52n; e = ex - 1075; }
  let vn = neg ? -m : m;
  let lhs = n, rhs = vn * d;
  if (e >= 0) rhs <<= BigInt(e); else lhs <<= BigInt(-e);
  return lhs < rhs ? -1 : lhs > rhs ? 1 : 0;
}

// ---------------------------------------------------------------------------
// Buffers in WASM linear memory
// ---------------------------------------------------------------------------
class IntervalBuffer {
  constructor(mod, n, ptr) { this._m = mod; this.length = n; this.ptr = ptr; this._freed = false; }
  _check() { if (this._freed) throw new Error("IntervalBuffer: already freed"); }
  /** Fresh view of the lower endpoints (re-created on every access, so memory growth is safe). */
  get lo() { this._check(); return new Float64Array(this._m.memory.buffer, this.ptr, this.length); }
  /** Fresh view of the upper endpoints. */
  get hi() { this._check(); return new Float64Array(this._m.memory.buffer, this.ptr + 8 * this.length, this.length); }
  get byteLength() { return 16 * this.length; }
  /** Copy endpoints in from arrays (lo, hi) or from an array of Interval64. */
  set(lo, hi) {
    if (hi === undefined && lo.length !== undefined && lo[0] instanceof Interval64) {
      const L = this.lo, H = this.hi;
      for (let i = 0; i < this.length; i++) { L[i] = lo[i].lo; H[i] = lo[i].hi; }
      return this;
    }
    this.lo.set(lo); this.hi.set(hi); return this;
  }
  /** Copy out as two new Float64Arrays [lo, hi] (independent of WASM memory). */
  toArrays() { return [this.lo.slice(), this.hi.slice()]; }
  get(i) { return new Interval64(this.lo[i], this.hi[i]); }
  free() { if (!this._freed) { this._m.exports.rf_free(this.ptr); this._freed = true; } }
}

class LabelBuffer {
  constructor(mod, n, ptr) { this._m = mod; this.length = n; this.ptr = ptr; this._freed = false; }
  /** Fresh Int8Array view: +1 IN, -1 OUT, 0 UNCERTAIN. */
  get values() { if (this._freed) throw new Error("LabelBuffer: already freed"); return new Int8Array(this._m.memory.buffer, this.ptr, this.length); }
  toArray() { return this.values.slice(); }
  free() { if (!this._freed) { this._m.exports.rf_free(this.ptr); this._freed = true; } }
}

let RF = null;

function checkBuf(b, n, name) {
  if (!(b instanceof IntervalBuffer)) throw new TypeError(name + " must be an IntervalBuffer");
  b._check();
  if (b.length < n) throw new RangeError(name + " is too short");
}

function checkPoint(p, dim, name) {
  if (!p || p.length !== dim) throw new RangeError(name + " must have length " + dim);
  const out = new Array(dim);
  for (let i = 0; i < dim; i++) {
    const v = Number(p[i]);
    if (!Number.isFinite(v)) throw new RangeError(name + "[" + i + "] must be finite");
    out[i] = v;
  }
  return out;
}

function toIvCoord(x) {
  if (x instanceof Interval64) return x;
  if (Array.isArray(x) && x.length === 2) return new Interval64(x[0], x[1]);
  return new Interval64(x);
}

function packIvPoints(pts, dim) {
  const out = new Float64Array(pts.length * 2 * dim);
  let off = 0;
  for (let p = 0; p < pts.length; p++) {
    const pt = pts[p];
    if (!pt || pt.length !== dim) throw new RangeError("point must have length " + dim);
    for (let i = 0; i < dim; i++) {
      const iv = toIvCoord(pt[i]);
      out[off + i] = iv.lo;
      out[off + dim + i] = iv.hi;
    }
    off += 2 * dim;
  }
  return out;
}

function decodeIvSign(s) {
  if (s === 2) return { sign: 0, uncertain: true };
  return { sign: s, uncertain: false };
}

function inferBatchCount(arrs, dim) {
  let n = 0;
  for (const a of arrs) {
    if (!a || typeof a.length !== "number") throw new TypeError("batch input must be array-like");
    if (a.length % dim !== 0) throw new RangeError("batch input length must be a multiple of " + dim);
    const m = a.length / dim;
    if (m !== 1) {
      if (n === 0) n = m;
      else if (n !== m) throw new RangeError("batch input lengths mismatch");
    }
  }
  return n === 0 ? 1 : n;
}

function copyBatchPoint(ex, arr, dim, n) {
  const ptr = ex.rf_alloc(8 * dim * n);
  if (ptr === 0) throw new RangeError("out of WASM memory");
  const view = new Float64Array(ex.memory.buffer, ptr, dim * n);
  if (arr.length === dim) {
    for (let i = 0; i < n; i++) {
      for (let k = 0; k < dim; k++) view[i * dim + k] = Number(arr[k]);
    }
  } else {
    view.set(arr);
  }
  return ptr;
}

function makeModule(instance) {
  const ex = instance.exports;
  const mod = {
    instance, exports: ex, memory: ex.memory,
    backend: "rn+err (wasm, software tiny mul/div slow path)",
    /** Allocate n intervals (16n bytes) in WASM memory.  Release with free(). */
    intervals(n) {
      n = Number(n);
      if (!Number.isInteger(n) || n < 0) throw new RangeError("intervals(n): n must be a nonnegative integer");
      if (n > 0xfffffff) throw new RangeError("intervals(n): n too large");
      const p = ex.rf_alloc(16 * n);
      if (p === 0) throw new RangeError("intervals(n): out of WASM memory");
      return new IntervalBuffer(mod, n, p);
    },
    /** Allocate n int8 labels for classify. */
    labels(n) {
      n = Number(n);
      if (!Number.isInteger(n) || n < 0) throw new RangeError("labels(n): n must be a nonnegative integer");
      if (n > 0x7fffffff) throw new RangeError("labels(n): n too large");
      const p = ex.rf_alloc(n);
      if (p === 0) throw new RangeError("labels(n): out of WASM memory");
      return new LabelBuffer(mod, n, p);
    },
    _scratch: 0,
    _predScratch: 0,
    _iop(op, a, b) {
      if (!mod._scratch) mod._scratch = ex.rf_alloc(48);
      const p = mod._scratch;
      let v = new Float64Array(ex.memory.buffer, p, 6);
      v[0] = a.lo; v[1] = a.hi; v[2] = b.lo; v[3] = b.hi;
      ex.rf_iop(op, p);
      v = new Float64Array(ex.memory.buffer, p, 6);
      return new Interval64(v[4], v[5]);
    },
    _callPredIv(fnName, data) {
      if (!mod._predScratch) mod._predScratch = ex.rf_alloc(256); // 32 doubles
      const p = mod._predScratch;
      new Float64Array(ex.memory.buffer, p, data.length).set(data);
      return decodeIvSign(ex[fnName](p));
    },
  };
  const bin = (fname) => (a, b, r) => {
    const n = r.length;
    checkBuf(a, n, "a"); checkBuf(b, n, "b"); checkBuf(r, n, "r");
    ex[fname](a.ptr, a.ptr + 8 * a.length, b.ptr, b.ptr + 8 * b.length, r.ptr, r.ptr + 8 * r.length, n);
    return r;
  };
  const un = (fname) => (a, r) => {
    const n = r.length;
    checkBuf(a, n, "a"); checkBuf(r, n, "r");
    ex[fname](a.ptr, a.ptr + 8 * a.length, r.ptr, r.ptr + 8 * r.length, n);
    return r;
  };
  const P = (x) => x.ptr, L = (x) => x.length;
  mod.batch = {
    add: bin("batch_add"), sub: bin("batch_sub"), mul: bin("batch_mul"),
    /** Lean division: tight IEEE 1788 style when the divisor contains 0. */
    div: bin("batch_div"),
    sqrt: un("batch_sqrt"), sqr: un("batch_sqr"), neg: un("batch_neg"),
    /** (ax*bx + ay*by) + az*bz */
    dot3(ax, ay, az, bx, by, bz, r) {
      const n = r.length;
      for (const [x, nm] of [[ax, "ax"], [ay, "ay"], [az, "az"], [bx, "bx"], [by, "by"], [bz, "bz"], [r, "r"]]) checkBuf(x, n, nm);
      ex.batch_dot3(P(ax), P(ax) + 8 * L(ax), P(ay), P(ay) + 8 * L(ay), P(az), P(az) + 8 * L(az),
                    P(bx), P(bx) + 8 * L(bx), P(by), P(by) + 8 * L(by), P(bz), P(bz) + 8 * L(bz),
                    P(r), P(r) + 8 * L(r), n);
      return r;
    },
    /** rx = ay*bz - az*by, ry = az*bx - ax*bz, rz = ax*by - ay*bx */
    cross3(ax, ay, az, bx, by, bz, rx, ry, rz) {
      const n = rx.length;
      for (const [x, nm] of [[ax, "ax"], [ay, "ay"], [az, "az"], [bx, "bx"], [by, "by"], [bz, "bz"], [rx, "rx"], [ry, "ry"], [rz, "rz"]]) checkBuf(x, n, nm);
      const hl = (x) => P(x) + 8 * L(x);
      ex.batch_cross3(P(ax), hl(ax), P(ay), hl(ay), P(az), hl(az), P(bx), hl(bx), P(by), hl(by), P(bz), hl(bz),
                      P(rx), hl(rx), P(ry), hl(ry), P(rz), hl(rz), n);
      return [rx, ry, rz];
    },
    /** ((a*x + b*y) + c*z) + d.  plane: IntervalBuffer of length >= 4 holding [a, b, c, d]. */
    plane(plane, x, y, z, r) {
      const n = r.length;
      checkBuf(plane, 4, "plane");
      for (const [q, nm] of [[x, "x"], [y, "y"], [z, "z"], [r, "r"]]) checkBuf(q, n, nm);
      ex.batch_plane(P(plane), P(plane) + 8 * L(plane), P(x), P(x) + 8 * L(x), P(y), P(y) + 8 * L(y),
                     P(z), P(z) + 8 * L(z), P(r), P(r) + 8 * L(r), n);
      return r;
    },
    /** Labels: +1 if lo >= 0 (IN), -1 if hi < 0 (OUT), 0 otherwise (UNCERTAIN; also invalid). */
    classify(plane, x, y, z, labels) {
      const n = labels.length;
      if (!(labels instanceof LabelBuffer)) throw new TypeError("labels must be a LabelBuffer (m.labels(n))");
      checkBuf(plane, 4, "plane");
      for (const [q, nm] of [[x, "x"], [y, "y"], [z, "z"]]) checkBuf(q, n, nm);
      ex.batch_classify(P(plane), P(plane) + 8 * L(plane), P(x), P(x) + 8 * L(x), P(y), P(y) + 8 * L(y),
                        P(z), P(z) + 8 * L(z), labels.ptr, n);
      return labels;
    },
  };

  function runBatchPred(fnName, arrs, dim) {
    const n = inferBatchCount(arrs, dim);
    const ptrs = [];
    let outPtr = 0;
    try {
      for (const a of arrs) ptrs.push(copyBatchPoint(ex, a, dim, n));
      outPtr = ex.rf_alloc(n);
      if (outPtr === 0) throw new RangeError("out of WASM memory");
      ex[fnName](...ptrs, outPtr, n);
      return new Int8Array(ex.memory.buffer, outPtr, n).slice();
    } finally {
      for (const p of ptrs) ex.rf_free(p);
      if (outPtr) ex.rf_free(outPtr);
    }
  }

  const preds = {
    orient2d(a, b, c) {
      const A = checkPoint(a, 2, "a"), B = checkPoint(b, 2, "b"), C = checkPoint(c, 2, "c");
      return ex.rf_orient2d(A[0], A[1], B[0], B[1], C[0], C[1]);
    },
    orient3d(a, b, c, d) {
      const A = checkPoint(a, 3, "a"), B = checkPoint(b, 3, "b"), C = checkPoint(c, 3, "c"), D = checkPoint(d, 3, "d");
      return ex.rf_orient3d(A[0], A[1], A[2], B[0], B[1], B[2], C[0], C[1], C[2], D[0], D[1], D[2]);
    },
    incircle(a, b, c, d) {
      const A = checkPoint(a, 2, "a"), B = checkPoint(b, 2, "b"), C = checkPoint(c, 2, "c"), D = checkPoint(d, 2, "d");
      return ex.rf_incircle(A[0], A[1], B[0], B[1], C[0], C[1], D[0], D[1]);
    },
    insphere(a, b, c, d, e) {
      const A = checkPoint(a, 3, "a"), B = checkPoint(b, 3, "b"), C = checkPoint(c, 3, "c"),
            D = checkPoint(d, 3, "d"), E = checkPoint(e, 3, "e");
      return ex.rf_insphere(A[0], A[1], A[2], B[0], B[1], B[2], C[0], C[1], C[2],
                            D[0], D[1], D[2], E[0], E[1], E[2]);
    },
    planeSide(plane, pt) {
      const P4 = checkPoint(plane, 4, "plane"), X = checkPoint(pt, 3, "pt");
      return ex.rf_plane_side(P4[0], P4[1], P4[2], P4[3], X[0], X[1], X[2]);
    },
    orient2dIv(a, b, c) { return mod._callPredIv("rf_orient2d_iv", packIvPoints([a, b, c], 2)); },
    orient3dIv(a, b, c, d) { return mod._callPredIv("rf_orient3d_iv", packIvPoints([a, b, c, d], 3)); },
    incircleIv(a, b, c, d) { return mod._callPredIv("rf_incircle_iv", packIvPoints([a, b, c, d], 2)); },
    insphereIv(a, b, c, d, e) { return mod._callPredIv("rf_insphere_iv", packIvPoints([a, b, c, d, e], 3)); },
    planeSideIv(plane, pt) {
      if (!plane || plane.length !== 4) throw new RangeError("plane must have length 4");
      if (!pt || pt.length !== 3) throw new RangeError("pt must have length 3");
      const data = new Float64Array(14);
      for (let i = 0; i < 4; i++) { const iv = toIvCoord(plane[i]); data[i] = iv.lo; data[4 + i] = iv.hi; }
      for (let i = 0; i < 3; i++) { const iv = toIvCoord(pt[i]); data[8 + i] = iv.lo; data[11 + i] = iv.hi; }
      return mod._callPredIv("rf_plane_side_iv", data);
    },
    orient2dBatch(a, b, c) { return runBatchPred("rf_orient2d_batch", [a, b, c], 2); },
    orient3dBatch(a, b, c, d) { return runBatchPred("rf_orient3d_batch", [a, b, c, d], 3); },
    incircleBatch(a, b, c, d) { return runBatchPred("rf_incircle_batch", [a, b, c, d], 2); },
    insphereBatch(a, b, c, d, e) { return runBatchPred("rf_insphere_batch", [a, b, c, d, e], 3); },
    orient2dIvBatch(alo, ahi, blo, bhi, clo, chi) {
      return runBatchPred("rf_orient2d_iv_batch", [alo, ahi, blo, bhi, clo, chi], 2);
    },
    orient3dIvBatch(alo, ahi, blo, bhi, clo, chi, dlo, dhi) {
      return runBatchPred("rf_orient3d_iv_batch", [alo, ahi, blo, bhi, clo, chi, dlo, dhi], 3);
    },
    incircleIvBatch(alo, ahi, blo, bhi, clo, chi, dlo, dhi) {
      return runBatchPred("rf_incircle_iv_batch", [alo, ahi, blo, bhi, clo, chi, dlo, dhi], 2);
    },
    insphereIvBatch(alo, ahi, blo, bhi, clo, chi, dlo, dhi, elo, ehi) {
      return runBatchPred("rf_insphere_iv_batch", [alo, ahi, blo, bhi, clo, chi, dlo, dhi, elo, ehi], 3);
    },
  };

  mod.predicates = preds;
  Object.assign(mod, preds);
  mod.Interval64 = Interval64;
  return mod;
}

export const RealFP = {
  /**
   * Load and instantiate realfp.wasm asynchronously.
   * source: undefined (realfp.wasm next to this module), a URL or path string,
   * a Response, ArrayBuffer, typed array, or WebAssembly.Module.
   */
  async load(source) {
    let instance;
    if (typeof WebAssembly.Module !== "undefined" && source instanceof WebAssembly.Module) {
      instance = await WebAssembly.instantiate(source, { wasi_snapshot_preview1: wasiStubs() });
    } else instance = await instantiate(source);
    const m = makeModule(instance);
    RF = m;
    return m;
  },
  /**
   * Instantiate realfp.wasm synchronously from bytes (ArrayBuffer / TypedArray)
   * or a compiled WebAssembly.Module (for Web Workers and Node).
   */
  loadSync(source) {
    const modObj = source instanceof WebAssembly.Module ? source : new WebAssembly.Module(source);
    const instance = new WebAssembly.Instance(modObj, { wasi_snapshot_preview1: wasiStubs() });
    const m = makeModule(instance);
    RF = m;
    return m;
  },
};

export { IntervalBuffer, LabelBuffer };
export default RealFP;
