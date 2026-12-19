// Type declarations for @realfp/interval.  Copyright Roger Schlafly.  Apache-2.0.

/** An immutable binary64 interval [lo, hi], with Lean's Interval64 semantics. */
export class Interval64 {
  /** One argument: point interval [x, x].  Two arguments: endpoints (floats, exact). */
  constructor(lo: number, hi?: number);
  static point(x: number): Interval64;
  /** Endpoints given as uint64 bit patterns. */
  static fromBits(lo: bigint, hi: bigint): Interval64;
  /** Tightest interval containing num / den (Lean Interval64.ofRat). */
  static fromRational(num: bigint | number, den: bigint | number): Interval64;
  static readonly whole: Interval64;
  static readonly invalid: Interval64;
  static readonly zero: Interval64;

  readonly lo: number;
  readonly hi: number;
  /** [lo, hi] as uint64 bit patterns. */
  readonly bits: [bigint, bigint];

  add(o: Interval64 | number): Interval64;
  sub(o: Interval64 | number): Interval64;
  mul(o: Interval64 | number): Interval64;
  /** Lean Interval64.div: tight IEEE 1788 style when the divisor contains 0. */
  div(o: Interval64 | number): Interval64;
  neg(): Interval64;
  abs(): Interval64;
  sqr(): Interval64;
  sqrt(): Interval64;
  hull(o: Interval64 | number): Interval64;
  intersect(o: Interval64 | number): Interval64;

  readonly isInvalid: boolean;
  readonly isWhole: boolean;
  readonly containsZero: boolean;
  contains(x: number | bigint | Interval64): boolean;
  overlaps(o: Interval64 | number): boolean;
  /** hi - lo, rounded up. */
  width(): number;
  /** Bit equality; all NaNs compare equal (Lean BEq). */
  sameBits(o: Interval64 | number): boolean;
  toString(): string;
}

/** n intervals in WASM linear memory, structure of arrays: lo[0..n), hi[0..n). */
export class IntervalBuffer {
  readonly length: number;
  readonly ptr: number;
  /** Fresh Float64Array view of the lower endpoints (safe across memory growth). */
  readonly lo: Float64Array;
  /** Fresh Float64Array view of the upper endpoints (safe across memory growth). */
  readonly hi: Float64Array;
  readonly byteLength: number;
  set(lo: ArrayLike<number> | Interval64[], hi?: ArrayLike<number>): this;
  toArrays(): [Float64Array, Float64Array];
  get(i: number): Interval64;
  free(): void;
}

/** n int8 labels in WASM linear memory. */
export class LabelBuffer {
  readonly length: number;
  readonly ptr: number;
  /** Fresh Int8Array view: +1 IN, -1 OUT, 0 UNCERTAIN. */
  readonly values: Int8Array;
  toArray(): Int8Array;
  free(): void;
}

export interface BatchKernels {
  add(a: IntervalBuffer, b: IntervalBuffer, r: IntervalBuffer): IntervalBuffer;
  sub(a: IntervalBuffer, b: IntervalBuffer, r: IntervalBuffer): IntervalBuffer;
  mul(a: IntervalBuffer, b: IntervalBuffer, r: IntervalBuffer): IntervalBuffer;
  /** Lean division: tight IEEE 1788 style when the divisor contains 0. */
  div(a: IntervalBuffer, b: IntervalBuffer, r: IntervalBuffer): IntervalBuffer;
  sqrt(a: IntervalBuffer, r: IntervalBuffer): IntervalBuffer;
  sqr(a: IntervalBuffer, r: IntervalBuffer): IntervalBuffer;
  neg(a: IntervalBuffer, r: IntervalBuffer): IntervalBuffer;
  /** (ax*bx + ay*by) + az*bz */
  dot3(ax: IntervalBuffer, ay: IntervalBuffer, az: IntervalBuffer,
       bx: IntervalBuffer, by: IntervalBuffer, bz: IntervalBuffer, r: IntervalBuffer): IntervalBuffer;
  /** rx = ay*bz - az*by, ry = az*bx - ax*bz, rz = ax*by - ay*bx */
  cross3(ax: IntervalBuffer, ay: IntervalBuffer, az: IntervalBuffer,
         bx: IntervalBuffer, by: IntervalBuffer, bz: IntervalBuffer,
         rx: IntervalBuffer, ry: IntervalBuffer, rz: IntervalBuffer): [IntervalBuffer, IntervalBuffer, IntervalBuffer];
  /** ((a*x + b*y) + c*z) + d; plane has length >= 4: [a, b, c, d]. */
  plane(plane: IntervalBuffer, x: IntervalBuffer, y: IntervalBuffer, z: IntervalBuffer, r: IntervalBuffer): IntervalBuffer;
  classify(plane: IntervalBuffer, x: IntervalBuffer, y: IntervalBuffer, z: IntervalBuffer, labels: LabelBuffer): LabelBuffer;
}

export interface RealFPModule {
  readonly instance: WebAssembly.Instance;
  readonly exports: WebAssembly.Exports;
  readonly memory: WebAssembly.Memory;
  readonly backend: string;
  readonly batch: BatchKernels;
  readonly Interval64: typeof Interval64;
  intervals(n: number): IntervalBuffer;
  labels(n: number): LabelBuffer;
}

export declare const RealFP: {
  /** source: undefined (realfp.wasm beside this module), URL/path string, Response, bytes, or Module. */
  load(source?: string | URL | Response | ArrayBuffer | ArrayBufferView | WebAssembly.Module): Promise<RealFPModule>;
};

export default RealFP;
