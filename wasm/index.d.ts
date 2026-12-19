// Type declarations for @realfp/interval.  Copyright Roger Schlafly.  Apache-2.0.

export type Sign = -1 | 0 | 1;
export type Point2 = readonly [number, number] | Float64Array;
export type Point3 = readonly [number, number, number] | Float64Array;
export type Plane3 = readonly [number, number, number, number] | Float64Array;
export type IvCoord = Interval64 | number | string | readonly [number | string, number | string];
export type IvPoint2 = readonly [IvCoord, IvCoord];
export type IvPoint3 = readonly [IvCoord, IvCoord, IvCoord];
export type IvPlane3 = readonly [IvCoord, IvCoord, IvCoord, IvCoord];
export interface IvSignResult { readonly sign: Sign; readonly uncertain: boolean; }

/** An immutable binary64 interval [lo, hi], with Lean's Interval64 semantics. */
export class Interval64 {
  /** One argument: point interval [x, x] (or exact enclosure of a decimal/rational string).
   *  Two arguments: endpoints (floats exact; strings rounded down for lo, up for hi). */
  constructor(lo: number | string, hi?: number | string);
  static point(x: number): Interval64;
  /** Endpoints given as uint64 bit patterns. */
  static fromBits(lo: bigint, hi: bigint): Interval64;
  /** Tightest interval containing the exact decimal or rational string s. */
  static fromString(s: string): Interval64;
  /** Tightest interval containing num / den (Lean Interval64.ofRat). */
  static fromRational(num: bigint | number, den?: bigint | number): Interval64;
  static readonly whole: Interval64;
  static readonly invalid: Interval64;
  static readonly zero: Interval64;

  readonly lo: number;
  readonly hi: number;
  /** [lo, hi] as uint64 bit patterns. */
  readonly bits: [bigint, bigint];

  add(o: Interval64 | number | string): Interval64;
  sub(o: Interval64 | number | string): Interval64;
  mul(o: Interval64 | number | string): Interval64;
  /** Lean Interval64.div: tight IEEE 1788 style when the divisor contains 0. */
  div(o: Interval64 | number | string): Interval64;
  neg(): Interval64;
  abs(): Interval64;
  sqr(): Interval64;
  sqrt(): Interval64;
  hull(o: Interval64 | number | string): Interval64;
  intersect(o: Interval64 | number | string): Interval64;
  min(o: Interval64 | number | string): Interval64;
  max(o: Interval64 | number | string): Interval64;

  readonly isInvalid: boolean;
  readonly isWhole: boolean;
  readonly containsZero: boolean;
  contains(x: number | bigint | Interval64): boolean;
  overlaps(o: Interval64 | number | string): boolean;
  /** hi - lo, rounded up. */
  width(): number;
  /** Bit equality; all NaNs compare equal (Lean BEq). */
  sameBits(o: Interval64 | number | string): boolean;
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

export interface GeometricPredicates {
  /** Exact sign of det([a - c, b - c]); > 0 iff (a, b, c) are counterclockwise. */
  orient2d(a: Point2, b: Point2, c: Point2): Sign;
  /** Exact sign of det([a - d, b - d, c - d]). */
  orient3d(a: Point3, b: Point3, c: Point3, d: Point3): Sign;
  /** Exact sign of 3x3 incircle determinant; > 0 iff d is inside circle(a,b,c) when orient2d(a,b,c) > 0. */
  incircle(a: Point2, b: Point2, c: Point2, d: Point2): Sign;
  /** Exact sign of 4x4 insphere determinant; > 0 iff e is inside sphere(a,b,c,d) when orient3d(a,b,c,d) > 0. */
  insphere(a: Point3, b: Point3, c: Point3, d: Point3, e: Point3): Sign;
  /** Exact sign of ((a*x + b*y) + c*z) + d. */
  planeSide(plane: Plane3, pt: Point3): Sign;

  orient2dIv(a: IvPoint2, b: IvPoint2, c: IvPoint2): IvSignResult;
  orient3dIv(a: IvPoint3, b: IvPoint3, c: IvPoint3, d: IvPoint3): IvSignResult;
  incircleIv(a: IvPoint2, b: IvPoint2, c: IvPoint2, d: IvPoint2): IvSignResult;
  insphereIv(a: IvPoint3, b: IvPoint3, c: IvPoint3, d: IvPoint3, e: IvPoint3): IvSignResult;
  planeSideIv(plane: IvPlane3, pt: IvPoint3): IvSignResult;

  orient2dBatch(a: ArrayLike<number>, b: ArrayLike<number>, c: ArrayLike<number>): Int8Array;
  orient3dBatch(a: ArrayLike<number>, b: ArrayLike<number>, c: ArrayLike<number>, d: ArrayLike<number>): Int8Array;
  incircleBatch(a: ArrayLike<number>, b: ArrayLike<number>, c: ArrayLike<number>, d: ArrayLike<number>): Int8Array;
  insphereBatch(a: ArrayLike<number>, b: ArrayLike<number>, c: ArrayLike<number>, d: ArrayLike<number>, e: ArrayLike<number>): Int8Array;

  orient2dIvBatch(alo: ArrayLike<number>, ahi: ArrayLike<number>, blo: ArrayLike<number>, bhi: ArrayLike<number>,
                  clo: ArrayLike<number>, chi: ArrayLike<number>): Int8Array;
  orient3dIvBatch(alo: ArrayLike<number>, ahi: ArrayLike<number>, blo: ArrayLike<number>, bhi: ArrayLike<number>,
                  clo: ArrayLike<number>, chi: ArrayLike<number>, dlo: ArrayLike<number>, dhi: ArrayLike<number>): Int8Array;
  incircleIvBatch(alo: ArrayLike<number>, ahi: ArrayLike<number>, blo: ArrayLike<number>, bhi: ArrayLike<number>,
                  clo: ArrayLike<number>, chi: ArrayLike<number>, dlo: ArrayLike<number>, dhi: ArrayLike<number>): Int8Array;
  insphereIvBatch(alo: ArrayLike<number>, ahi: ArrayLike<number>, blo: ArrayLike<number>, bhi: ArrayLike<number>,
                  clo: ArrayLike<number>, chi: ArrayLike<number>, dlo: ArrayLike<number>, dhi: ArrayLike<number>,
                  elo: ArrayLike<number>, ehi: ArrayLike<number>): Int8Array;
}

export interface RealFPModule extends GeometricPredicates {
  readonly instance: WebAssembly.Instance;
  readonly exports: WebAssembly.Exports;
  readonly memory: WebAssembly.Memory;
  readonly backend: string;
  readonly batch: BatchKernels;
  readonly predicates: GeometricPredicates;
  readonly Interval64: typeof Interval64;
  intervals(n: number): IntervalBuffer;
  labels(n: number): LabelBuffer;
}

export declare const RealFP: {
  /** source: undefined (realfp.wasm beside this module), URL/path string, Response, bytes, or Module. */
  load(source?: string | URL | Response | ArrayBuffer | ArrayBufferView | WebAssembly.Module): Promise<RealFPModule>;
  /** Synchronous instantiation from bytes or a compiled WebAssembly.Module (for Workers and Node). */
  loadSync(source: ArrayBuffer | ArrayBufferView | WebAssembly.Module): RealFPModule;
};

export default RealFP;
