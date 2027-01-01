import Interval64
import Interval64CSpec
import Interval64.LinSolve128
import Interval64.LinEig128
import Interval64.LinEigNs128
import Interval64.LinGpu128
import Interval64.LinLsq128

open Interval64 Interval64.Directed

def hex64 (x : Float) : String :=
  let n := x.toBits.toNat
  let rec go (v : Nat) (k : Nat) (acc : String) : String :=
    if k = 0 then acc
    else
      let d := v % 16
      let ch := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)
      go (v / 16) (k-1) (String.singleton ch ++ acc)
  "0x" ++ go n 16 ""

def showF (x : Float) : String :=
  if x.isNaN then "NaN" else s!"{x} [{hex64 x}]"

/-- Special bit patterns used in the C self-test. -/
def specials : Array UInt64 := #[
  0x0000000000000000, 0x8000000000000000,
  0x0000000000000001, 0x8000000000000001,
  0x000fffffffffffff, 0x800fffffffffffff,
  0x0010000000000000, 0x8010000000000000,
  0x3ff0000000000000, 0xbff0000000000000,
  0x3ff0000000000001, 0x3fe0000000000000,
  0x4000000000000000, 0x3fd5555555555555,
  0x7fefffffffffffff, 0xffefffffffffffff,
  0x7ff0000000000000, 0xfff0000000000000,
  0x7ff8000000000000, 0x7ff0000000000001,
  0xfff8000000000000, 0x0000000000000002,
  0x3fc0000000000000, 0xc000000000000000
]

structure Fail where
  op : String
  a : Float
  b : Float
  left : Float
  right : Float

def check2 (op : String) (a b left right : Float) (acc : Array Fail) : Array Fail :=
  if sameBitsOrNaN left right then acc else acc.push { op, a, b, left, right }

def failToString (f : Fail) : String :=
  s!"  {f.op} a={showF f.a} b={showF f.b} left={showF f.left} right={showF f.right}"

def xorshift (s : UInt64) : UInt64 :=
  let z0 := s + 0x9e3779b97f4a7c15
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  z2 ^^^ (z2 >>> 31)


/-! ## Transcendentals: C (CORE-MATH under RD/RU) vs Lean Ziv spec -/

structure ZivStats where
  n : Nat := 0
  /-- `steps[k]` = number of results whose Ziv loop converged at precision
      `128 * 2^k` (constant-result special cases are counted at `k = 0`). -/
  steps : Array Nat := #[0, 0, 0, 0, 0]
  fallbacks : Nat := 0
  fails : Array String := #[]

def checkT (name : String) (impl : Float → Float) (specD : UInt64 → UInt64 × Nat × Bool)
    (x : Float) (st : ZivStats) : ZivStats :=
  let (b, k, ok) := specD x.toBits
  let sp := Float.ofBits b
  let c := impl x
  let st := { st with n := st.n + 1 }
  let st := if ok then { st with steps := st.steps.modify k (· + 1) }
    else { st with fallbacks := st.fallbacks + 1 }
  if sameBitsOrNaN c sp then st
  else { st with fails := st.fails.push s!"{name} x={showF x} C={showF c} spec={showF sp}" }

def checkExp (x : Float) (st : ZivStats) : ZivStats :=
  let st := checkT "exp.down" expDown (fun b => Transc.expBitsD b false) x st
  checkT "exp.up" expUp (fun b => Transc.expBitsD b true) x st

def checkLog (x : Float) (st : ZivStats) : ZivStats :=
  let st := checkT "log.down" logDown (fun b => Transc.logBitsD b false) x st
  checkT "log.up" logUp (fun b => Transc.logBitsD b true) x st

def checkSin (x : Float) (st : ZivStats) : ZivStats :=
  let st := checkT "sin.down" sinDown (fun b => Trig.sinBitsD b false) x st
  checkT "sin.up" sinUp (fun b => Trig.sinBitsD b true) x st

def checkCos (x : Float) (st : ZivStats) : ZivStats :=
  let st := checkT "cos.down" cosDown (fun b => Trig.cosBitsD b false) x st
  checkT "cos.up" cosUp (fun b => Trig.cosBitsD b true) x st

def hexVal (s : String) : UInt64 :=
  s.foldl (fun acc c =>
    let d : UInt64 := if '0' ≤ c && c ≤ '9' then (c.toNat - 48).toUInt64
      else if 'a' ≤ c && c ≤ 'f' then (c.toNat - 87).toUInt64
      else if 'A' ≤ c && c ≤ 'F' then (c.toNat - 55).toUInt64 else 0
    acc * 16 + d) 0

/-- Float in `[0, 1)` from random bits. -/
def unitF (u : UInt64) : Float := Float.ofNat (u >>> 11).toNat / 9007199254740992.0

def transcTests : IO Nat := do
  let t0 ← IO.monoMsNow
  let extra : Array Float := #[709.78, 709.7827128933840, 709.79, 710.0, 710.5, -745.13,
    -745.1332191019411, -745.14, -746.0, -746.5, 1.0e-300, 0.5, 1.5, 0.75, 2.0, 10.0, 1.0e10,
    1.0e-10, Float.ofBits 0x3FEFFFFFFFFFFFFF, Float.ofBits 0x3FF0000000000001,
    0.6931471805599453, 2.718281828459045]
  let mut e : ZivStats := {}
  let mut l : ZivStats := {}
  let mut sn : ZivStats := {}
  let mut cs : ZivStats := {}
  let trigExtra : Array Float := #[0.75, 0.7500000000000001, 0.7853981633974483, 1.5707963267948966,
    3.141592653589793, 4.71238898038469, 6.283185307179586, 355.0, 103993.0, 1.0e22, 1.0e300,
    1.7976931348623157e308, Float.ofBits 0x6CF0000000000000, 1.0e-300, 1.0e-10, 1073741824.0,
    1073741823.9999999]
  for hb in specials do
    e := checkExp (Float.ofBits hb) e; l := checkLog (Float.ofBits hb) l
    sn := checkSin (Float.ofBits hb) sn; cs := checkCos (Float.ofBits hb) cs
  for x in extra ++ trigExtra do
    e := checkExp x e; l := checkLog x l
    e := checkExp (-x) e; l := checkLog (-x) l
    sn := checkSin x sn; cs := checkCos x cs; sn := checkSin (-x) sn; cs := checkCos (-x) cs
  let mut s : UInt64 := 0x5EED
  for _ in [0:2000] do
    s := xorshift s; let x := Float.ofBits s
    e := checkExp x e; l := checkLog x l; l := checkLog x.abs l
    s := xorshift s; e := checkExp (unitF s * 1500.0 - 750.0) e
    s := xorshift s
    let y := (unitF s * 2.0 - 1.0) * Float.exp2 (Float.ofNat ((s % 64).toNat)) / 1.0e9
    e := checkExp y e
    s := xorshift s; l := checkLog (unitF s * 4.0) l
    s := xorshift s; l := checkLog (1.0 + (unitF s - 0.5) * 1.0e-6) l
    s := xorshift s; let z := Float.ofBits s
    sn := checkSin z sn; cs := checkCos z cs
    s := xorshift s; let w := unitF s * 20.0 - 10.0
    sn := checkSin w sn; cs := checkCos w cs
    s := xorshift s; let v := (unitF s * 2.0 - 1.0) * Float.exp2 (Float.ofNat ((s % 80).toNat) - 70.0)
    sn := checkSin v sn; cs := checkCos v cs
  -- CORE-MATH hard-to-round cases
  let hard ← (do let c ← IO.FS.readFile "tests/transc_hard.txt"; pure (c.splitOn "\n"))
  let mut nHard := 0
  for line in hard do
    match line.splitOn " " with
    | [fn, hx] =>
      let x := Float.ofBits (hexVal hx)
      if fn == "exp" then
        e := checkExp x e; nHard := nHard + 1
      else if fn == "log" then
        l := checkLog x l; nHard := nHard + 1
      else if fn == "sin" then
        sn := checkSin x sn; nHard := nHard + 1
      else if fn == "cos" then
        cs := checkCos x cs; nHard := nHard + 1
    | _ => pure ()
  let t1 ← IO.monoMsNow
  IO.println s!"exp: {e.n} checks (down+up); Ziv converged at step k (prec 128*2^k): {e.steps}; fallback hits: {e.fallbacks}; mismatches: {e.fails.size}"
  IO.println s!"log: {l.n} checks (down+up); Ziv converged at step k (prec 128*2^k): {l.steps}; fallback hits: {l.fallbacks}; mismatches: {l.fails.size}"
  IO.println s!"sin: {sn.n} checks (down+up); Ziv converged at step k (prec 128*2^k): {sn.steps}; fallback hits: {sn.fallbacks}; mismatches: {sn.fails.size}"
  IO.println s!"cos: {cs.n} checks (down+up); Ziv converged at step k (prec 128*2^k): {cs.steps}; fallback hits: {cs.fallbacks}; mismatches: {cs.fails.size}"
  IO.println s!"  (includes {nHard} CORE-MATH hard-to-round inputs; {t1 - t0} ms)"
  for f in (e.fails ++ l.fails ++ sn.fails ++ cs.fails)[:16] do IO.println s!"  {f}"
  -- interval policies
  let mut ivF := 0
  let ie := Interval64.exp ⟨-1.0, 1.0⟩
  if !(ie.lo.toBits == (expDown (-1.0)).toBits && ie.hi.toBits == (expUp 1.0).toBits) then ivF := ivF + 1
  if !(decide (ie.lo < 0.36788) && decide (0.36787 < ie.lo) && decide (2.71828 < ie.hi) && decide (ie.hi < 2.71829)) then ivF := ivF + 1
  let il := Interval64.log ⟨-1.0, 2.0⟩
  if !(il.lo.isInf && decide (il.lo < 0) && il.hi.toBits == (logUp 2.0).toBits) then ivF := ivF + 1
  if !(isInvalid (Interval64.log ⟨-2.0, -1.0⟩)) then ivF := ivF + 1
  let iz := Interval64.log ⟨0.0, 0.0⟩
  if !(iz.lo.isInf && iz.hi.isInf && decide (iz.hi < 0)) then ivF := ivF + 1
  if !(isInvalid (Interval64.exp ⟨Float.nan, 1.0⟩)) then ivF := ivF + 1
  -- π certificates: every cached enclosure must be certified (not the [3, 3.15] fallback)
  let mut piBad := 0
  for k in [0:5] do
    for big in [false, true] do
      let pb := Trig.piBounds (Transc.zivPrec k) big
      if !(decide (pb.2 - pb.1 < 1 / 2 ^ (Transc.zivPrec k + 100)) && decide (pb.1 < pb.2)) then piBad := piBad + 1
  IO.println s!"pi enclosures (10 cached precisions) not certified at full width: {piBad}"
  ivF := ivF + piBad
  -- sin / cos intervals
  let is1 := Interval64.sin ⟨0.0, 3.0⟩          -- contains the max π/2, no min
  if !(is1.hi.toBits == plusOne.toBits && is1.lo.toBits == (fmin (sinDown 0.0) (sinDown 3.0)).toBits) then ivF := ivF + 1
  let is2 := Interval64.sin ⟨4.0, 5.0⟩          -- contains the min 3π/2
  if !(is2.lo.toBits == minusOne.toBits) then ivF := ivF + 1
  let is3 := Interval64.sin ⟨0.1, 0.2⟩          -- monotone
  if !(is3.lo.toBits == (sinDown 0.1).toBits && is3.hi.toBits == (sinUp 0.2).toBits) then ivF := ivF + 1
  let ic1 := Interval64.cos ⟨-1.0, 1.0⟩         -- contains max 0
  if !(ic1.hi.toBits == plusOne.toBits && ic1.lo.toBits == (cosDown 1.0).toBits) then ivF := ivF + 1
  let ic2 := Interval64.cos ⟨3.0, 3.2⟩          -- contains min π
  if !(ic2.lo.toBits == minusOne.toBits) then ivF := ivF + 1
  let iw := Interval64.sin ⟨-Float.inf, 0.0⟩
  if !(iw.lo.toBits == minusOne.toBits && iw.hi.toBits == plusOne.toBits) then ivF := ivF + 1
  if !(isInvalid (Interval64.cos ⟨Float.nan, 1.0⟩)) then ivF := ivF + 1
  -- random intervals: sampled points (RN libm, then checked against directed C at the point) inside
  let mut nIv := 0
  let mut nSharp := 0
  for _ in [0:3000] do
    s := xorshift s; let c := (unitF s * 2.0 - 1.0) * Float.exp2 (Float.ofNat ((s % 40).toNat) - 10.0)
    s := xorshift s; let r := unitF s * Float.exp2 (Float.ofNat ((s % 12).toNat) - 9.0)
    let X : Interval64 := ⟨c - r, c + r⟩
    let S := Interval64.sin X
    let C := Interval64.cos X
    if S.lo.toBits != minusOne.toBits && S.hi.toBits != plusOne.toBits then nSharp := nSharp + 1
    for i in [0:9] do
      let t := X.lo + (X.hi - X.lo) * (Float.ofNat i / 8.0)
      if !(decide (t ≥ X.lo) && decide (t ≤ X.hi)) then continue
      nIv := nIv + 1
      if !(decide (S.lo ≤ sinDown t) && decide (sinUp t ≤ S.hi)) then ivF := ivF + 1
      if !(decide (C.lo ≤ cosDown t) && decide (cosUp t ≤ C.hi)) then ivF := ivF + 1
  IO.println s!"sin/cos random intervals: {nIv} sample points checked ({nSharp}/3000 sin results not clamped to ±1)"
  IO.println s!"exp/log/sin/cos interval policy failures: {ivF}"
  return e.fails.size + l.fails.size + sn.fails.size + cs.fails.size + e.fallbacks + l.fallbacks +
    sn.fallbacks + cs.fallbacks + ivF

/-! ## More functions (atan, atan2, ...): C vs Lean spec vs mpmath oracle -/

def checkT2 (name : String) (impl : Float → Float → Float)
    (specD : UInt64 → UInt64 → UInt64 × Nat × Bool) (y x : Float) (st : ZivStats) : ZivStats :=
  let (b, k, ok) := specD y.toBits x.toBits
  let sp := Float.ofBits b
  let c := impl y x
  let st := { st with n := st.n + 1 }
  let st := if ok then { st with steps := st.steps.modify k (· + 1) }
    else { st with fallbacks := st.fallbacks + 1 }
  if sameBitsOrNaN c sp then st
  else { st with fails := st.fails.push s!"{name} y={showF y} x={showF x} C={showF c} spec={showF sp}" }

def checkAtan (x : Float) (st : ZivStats) : ZivStats :=
  let st := checkT "atan.down" atanDown (fun b => InvTrig.atanBitsD b false) x st
  checkT "atan.up" atanUp (fun b => InvTrig.atanBitsD b true) x st

def checkAtan2 (y x : Float) (st : ZivStats) : ZivStats :=
  let st := checkT2 "atan2.down" atan2Down (fun a b => InvTrig.atan2BitsD a b false) y x st
  checkT2 "atan2.up" atan2Up (fun a b => InvTrig.atan2BitsD a b true) y x st

def oracleSame (got : Float) (want : String) : Bool :=
  if want == "nan" then got.isNaN else got.toBits == hexVal want

def funcTests : IO Nat := do
  let t0 ← IO.monoMsNow
  let mut at1 : ZivStats := {}
  let mut at2 : ZivStats := {}
  let mut orc := 0
  let mut orcBad : Array String := #[]
  -- mpmath oracle: C must match the oracle, and the spec must match C (checkT)
  let lines ← (do let c ← IO.FS.readFile "tests/func_oracle.txt"; pure (c.splitOn "\n"))
  for line in lines do
    match line.splitOn " " with
    | ["atan", hx, d, u] =>
      let x := Float.ofBits (hexVal hx)
      at1 := checkAtan x at1; orc := orc + 1
      if !(oracleSame (atanDown x) d && oracleSame (atanUp x) u) then orcBad := orcBad.push line
    | ["atan2", hy, hx, d, u] =>
      let y := Float.ofBits (hexVal hy); let x := Float.ofBits (hexVal hx)
      at2 := checkAtan2 y x at2; orc := orc + 1
      if !(oracleSame (atan2Down y x) d && oracleSame (atan2Up y x) u) then orcBad := orcBad.push line
    | _ => pure ()
  let mut s : UInt64 := 0xA7A2
  for hb in specials do
    at1 := checkAtan (Float.ofBits hb) at1
    for hb2 in specials do at2 := checkAtan2 (Float.ofBits hb) (Float.ofBits hb2) at2
  for _ in [0:1000] do
    s := xorshift s; let x := Float.ofBits s
    at1 := checkAtan x at1
    s := xorshift s; let w := unitF s * 20.0 - 10.0
    at1 := checkAtan w at1
    s := xorshift s; let y := Float.ofBits s
    at2 := checkAtan2 y x at2
    s := xorshift s; let v := unitF s * 20.0 - 10.0
    at2 := checkAtan2 v w at2; at2 := checkAtan2 (-v) (-w) at2
  let t1 ← IO.monoMsNow
  IO.println s!"atan: {at1.n} checks (down+up); Ziv converged at step k: {at1.steps}; fallback hits: {at1.fallbacks}; mismatches: {at1.fails.size}"
  IO.println s!"atan2: {at2.n} checks (down+up); Ziv converged at step k: {at2.steps}; fallback hits: {at2.fallbacks}; mismatches: {at2.fails.size}"
  IO.println s!"  mpmath oracle (tests/func_oracle.txt): {orc} inputs, C mismatches: {orcBad.size}; {t1 - t0} ms"
  for f in (at1.fails ++ at2.fails ++ orcBad)[:16] do IO.println s!"  {f}"
  -- constants and interval policies
  let mut ivF := 0
  if !(Interval64.pi.lo.toBits == 0x400921FB54442D18 && Interval64.pi.hi.toBits == 0x400921FB54442D19) then
    ivF := ivF + 1
  if !(halfPi.lo.toBits == 0x3FF921FB54442D18 && halfPi.hi.toBits == 0x3FF921FB54442D19) then ivF := ivF + 1
  if !(argHull.lo.toBits == 0xC00921FB54442D19 && argHull.hi.toBits == 0x400921FB54442D19) then ivF := ivF + 1
  if !(isInvalid (Interval64.atan ⟨Float.nan, 1.0⟩)) then ivF := ivF + 1
  if !(isInvalid (Interval64.atan2 ⟨0.0, 1.0⟩ ⟨Float.nan, 1.0⟩)) then ivF := ivF + 1
  -- boxes meeting the branch cut / origin give the hull
  if !(Interval64.atan2 ⟨-1.0, 1.0⟩ ⟨-2.0, -1.0⟩ == argHull) then ivF := ivF + 1
  if !(Interval64.atan2 ⟨0.0, 1.0⟩ ⟨-2.0, -1.0⟩ == argHull) then ivF := ivF + 1
  if !(Interval64.atan2 ⟨-1.0, 1.0⟩ ⟨0.0, 1.0⟩ == argHull) then ivF := ivF + 1
  -- random boxes: pointwise directed atan2 at sample points must lie inside
  let mut nIv := 0
  for _ in [0:3000] do
    s := xorshift s; let cy := unitF s * 8.0 - 4.0
    s := xorshift s; let cx := unitF s * 8.0 - 4.0
    s := xorshift s; let r := unitF s * Float.exp2 (Float.ofNat ((s % 12).toNat) - 9.0)
    let Y : Interval64 := ⟨cy - r, cy + r⟩
    let X : Interval64 := ⟨cx - r / 2.0, cx + r⟩
    let A := Interval64.atan2 Y X
    let T := Interval64.atan X
    for i in [0:5] do
      for j in [0:5] do
        let y := Y.lo + (Y.hi - Y.lo) * (Float.ofNat i / 4.0)
        let x := X.lo + (X.hi - X.lo) * (Float.ofNat j / 4.0)
        if !(decide (y ≥ Y.lo) && decide (y ≤ Y.hi) && decide (x ≥ X.lo) && decide (x ≤ X.hi)) then continue
        if y == 0.0 && decide (x ≤ 0.0) then continue  -- IEEE signed-zero convention differs from arg
        nIv := nIv + 1
        if !(decide (A.lo ≤ atan2Down y x) && decide (atan2Up y x ≤ A.hi)) then ivF := ivF + 1
        if !(decide (T.lo ≤ atanDown x) && decide (atanUp x ≤ T.hi)) then ivF := ivF + 1
  IO.println s!"atan/atan2 random boxes: {nIv} sample points checked; interval policy failures: {ivF}"
  return at1.fails.size + at2.fails.size + at1.fallbacks + at2.fallbacks + orcBad.size + ivF

/-! ## One-argument functions: generic C vs spec vs oracle -/

structure Fn1 where
  name : String
  down : Float → Float
  up : Float → Float
  spec : UInt64 → Bool → UInt64 × Nat × Bool

def fns1 : Array Fn1 := #[
  ⟨"sinh", sinhDown, sinhUp, Hyp.sinhBitsD⟩,
  ⟨"cosh", coshDown, coshUp, Hyp.coshBitsD⟩,
  ⟨"tanh", tanhDown, tanhUp, Hyp.tanhBitsD⟩,
  ⟨"log2", log2Down, log2Up, Hyp.logBBitsD false⟩,
  ⟨"log10", log10Down, log10Up, Hyp.logBBitsD true⟩,
  ⟨"tan", tanDown, tanUp, Tan.tanBitsD⟩,
  ⟨"asin", asinDown, asinUp, Asin.asinBitsD⟩,
  ⟨"acos", acosDown, acosUp, Asin.acosBitsD⟩]

def checkFn1 (f : Fn1) (x : Float) (st : ZivStats) : ZivStats :=
  let st := checkT (f.name ++ ".down") f.down (fun b => f.spec b false) x st
  checkT (f.name ++ ".up") f.up (fun b => f.spec b true) x st

/-- The exact-rational `tan` spec needs a full-width `π` reduction per Ziv step for huge
    arguments (seconds each); spec-check those on a sample only (the C result is still
    compared with the mpmath oracle for every input). -/
def specSample (f : Fn1) (x : Float) (k : Nat) : Bool :=
  f.name != "tan" || x.abs < 1.0e6 || k % 64 == 0

def fn1Tests : IO Nat := do
  let t0 ← IO.monoMsNow
  let lines ← (do let c ← IO.FS.readFile "tests/func_oracle.txt"; pure (c.splitOn "\n"))
  let mut total := 0
  for f in fns1 do
    let mut st : ZivStats := {}
    let mut orc := 0
    let mut bad : Array String := #[]
    for line in lines do
      match line.splitOn " " with
      | [fn, hx, d, u] =>
        if fn == f.name then
          let x := Float.ofBits (hexVal hx)
          if specSample f x orc then st := checkFn1 f x st
          orc := orc + 1
          if !(oracleSame (f.down x) d && oracleSame (f.up x) u) then bad := bad.push line
      | _ => pure ()
    for hb in specials do st := checkFn1 f (Float.ofBits hb) st
    let mut s : UInt64 := 0xF00D
    for k in [0:500] do
      s := xorshift s
      if specSample f (Float.ofBits s) k then st := checkFn1 f (Float.ofBits s) st
      s := xorshift s; st := checkFn1 f (unitF s * 40.0 - 20.0) st
      s := xorshift s
      st := checkFn1 f ((unitF s * 2.0 - 1.0) * Float.exp2 (Float.ofNat ((s % 80).toNat) - 70.0)) st
    IO.println s!"{f.name}: {st.n} checks; Ziv converged at step k: {st.steps}; fallback hits: {st.fallbacks}; mismatches: {st.fails.size}; oracle {orc} inputs, C mismatches {bad.size}"
    for x in (st.fails ++ bad)[:6] do IO.println s!"  {x}"
    total := total + st.fails.size + st.fallbacks + bad.size
  -- intervals: sample points inside
  let mut ivF := 0
  let mut nIv := 0
  let mut s : UInt64 := 0xBEEF
  for _ in [0:2000] do
    s := xorshift s; let c := (unitF s * 2.0 - 1.0) * Float.exp2 (Float.ofNat ((s % 16).toNat) - 8.0)
    s := xorshift s; let r := unitF s * Float.exp2 (Float.ofNat ((s % 12).toNat) - 9.0)
    let X : Interval64 := ⟨c - r, c + r⟩
    let P : Interval64 := ⟨c.abs, c.abs + r⟩
    let (S, C, T, L2, L10) := (Interval64.sinh X, Interval64.cosh X, Interval64.tanh X,
      Interval64.log2 P, Interval64.log10 P)
    for i in [0:9] do
      let t := X.lo + (X.hi - X.lo) * (Float.ofNat i / 8.0)
      let u := P.lo + (P.hi - P.lo) * (Float.ofNat i / 8.0)
      if !(decide (t ≥ X.lo) && decide (t ≤ X.hi) && decide (u ≥ P.lo) && decide (u ≤ P.hi)) then continue
      nIv := nIv + 1
      if !(decide (S.lo ≤ sinhDown t) && decide (sinhUp t ≤ S.hi)) then ivF := ivF + 1
      if !(decide (C.lo ≤ coshDown t) && decide (coshUp t ≤ C.hi)) then ivF := ivF + 1
      if !(decide (T.lo ≤ tanhDown t) && decide (tanhUp t ≤ T.hi)) then ivF := ivF + 1
      if !(decide (L2.lo ≤ log2Down u) && decide (log2Up u ≤ L2.hi)) then ivF := ivF + 1
      if !(decide (L10.lo ≤ log10Down u) && decide (log10Up u ≤ L10.hi)) then ivF := ivF + 1
  let t1 ← IO.monoMsNow
  IO.println s!"sinh/cosh/tanh/log2/log10 random intervals: {nIv} sample points; failures: {ivF}; {t1 - t0} ms"
  return total + ivF

/-- Does `I` enclose the rational `q` (endpoints compared exactly)? -/
def enclQ (I : Interval64) (q : Rat) : Bool :=
  let loOk := match Spec.bitsToRat? I.lo.toBits with
    | some l => decide (l ≤ q)
    | none => I.lo.isInf && decide (I.lo < 0)
  let hiOk := match Spec.bitsToRat? I.hi.toBits with
    | some h => decide (q ≤ h)
    | none => I.hi.isInf && decide (I.hi > 0)
  loOk && hiOk


/-! ## Gamma and log-Gamma: C directed hooks vs Lean Stirling spec -/

def gammaTests : IO Nat := do
  let t0 ← IO.monoMsNow
  let mut fails := 0
  let mut nChecks := 0
  let mut bad : Array String := #[]
  let checkPair := fun (name : String) (x : Float)
      (cLo cHi sLo sHi : Float) (fails : Nat) (bad : Array String) =>
    let close := fun (a b : Float) =>
      a == b || (a.isFinite && b.isFinite &&
        (a - b).abs <= 1.0e-11 * max 1.0 (max a.abs b.abs) + 1.0e-300)
    let ok :=
      if sLo.isNaN || sHi.isNaN then cLo.isNaN && cHi.isNaN
      else !cLo.isNaN && !cHi.isNaN && cLo <= sHi && sLo <= cHi && cLo <= cHi &&
        close cLo sLo && close cHi sHi
    if ok then (fails, bad)
    else (fails + 1, bad.push s!"{name}({x}): C=[{showF cLo}, {showF cHi}] spec=[{showF sLo}, {showF sHi}]")
  let checkPt := fun (x : Float) (fails : Nat) (bad : Array String) =>
    let b := x.toBits
    let (fails, bad) := checkPair "lgamma" x
      (Float.ofBits (Gamma.lgammaDownBits b)) (Float.ofBits (Gamma.lgammaUpBits b))
      (Float.ofBits (Gamma.lgammaDownBitsSpec b))
      (Float.ofBits (Gamma.lgammaUpBitsSpec b)) fails bad
    checkPair "gamma" x
      (Float.ofBits (Gamma.gammaDownBits b)) (Float.ofBits (Gamma.gammaUpBits b))
      (Float.ofBits (Gamma.gammaDownBitsSpec b))
      (Float.ofBits (Gamma.gammaUpBitsSpec b)) fails bad
  let fixedPts : Array Float := #[
    0.5, 1.0, 1.4616321449683623, 2.0, 3.0, 5.0, 10.0, 16.0, 50.0,
    170.0, 171.5, 172.0, 1000.0,
    -0.5, -1.5, -2.5, -10.25, -50.5, 0.0, -0.0, -1.0, -2.0, -172.0,
    Float.ofBits 0x7ff0000000000000, Float.ofBits 0xfff0000000000000,
    Float.ofBits 0x7ff8000000000000
  ]
  for x in fixedPts do
    let (f', b') := checkPt x fails bad
    fails := f'; bad := b'; nChecks := nChecks + 2
  -- Randomized positive, near-minimum, large, and negative non-integer inputs
  let mut s : UInt64 := 0x6A33A1
  for _ in [0:120] do
    s := xorshift s
    let x1 := 0.05 + unitF s * 25.0
    let (f', b') := checkPt x1 fails bad
    fails := f'; bad := b'; nChecks := nChecks + 2
    s := xorshift s
    let x2 := 25.0 + unitF s * 145.0
    let (f', b') := checkPt x2 fails bad
    fails := f'; bad := b'; nChecks := nChecks + 2
    s := xorshift s
    let x3 := -(0.05 + unitF s * 20.0)
    let (f', b') := checkPt x3 fails bad
    fails := f'; bad := b'; nChecks := nChecks + 2
  -- Interval soundness checks on positive, minimum-straddling, negative non-integer, and pole intervals
  let ivSamples : Array Interval64 := #[
    ⟨0.5, 0.5⟩, ⟨0.5, 1.0⟩, ⟨1.0, 2.0⟩, ⟨1.45, 1.47⟩, ⟨2.0, 3.0⟩, ⟨-1.75, -1.25⟩, ⟨-0.75, -0.25⟩
  ]
  for X in ivSamples do
    let G := Interval64.gamma X
    let m := (X.lo + X.hi) * 0.5
    let gmLo := gammaDown m
    let gmHi := gammaUp m
    if G.lo.isNaN || G.hi.isNaN || !(G.lo <= gmHi && gmLo <= G.hi) then
      fails := fails + 1
      bad := bad.push s!"gamma({X.lo}..{X.hi})=[{G.lo},{G.hi}] missed mid {m} [{gmLo},{gmHi}]"
  -- Pole-containing intervals must return whole [-inf, +inf]
  for X in (#[⟨-0.5, 0.5⟩, ⟨-1.5, -0.5⟩, ⟨0.0, 1.0⟩] : Array Interval64) do
    let G := Interval64.gamma X
    if !isWhole G then
      fails := fails + 1
      bad := bad.push s!"gamma({X.lo}..{X.hi}) expected whole, got [{G.lo},{G.hi}]"
  let dt := (← IO.monoMsNow) - t0
  IO.println s!"gamma / lgamma: {nChecks} point checks + {ivSamples.size + 3} interval checks; mismatches: {fails} ({dt} ms)"
  for m in bad[:6] do IO.println s!"  {m}"
  return fails

/-- Extended division: case table and random sampling (exact rational quotients). -/
def splitTests : IO Nat := do
  let mut bad := 0
  let r (x : Float) : Option Rat := Spec.bitsToRat? x.toBits
  -- 5 / [-2, 3] = [-inf, -5/2] ∪ [5/3, +inf]
  match divSplit 5 (ofRatInterval (-2) 3) with
  | .two u l => if !(r u == some (-5/2) && l.toBits == (divDown 5.0 3.0).toBits) then bad := bad + 1
  | _ => bad := bad + 1
  match divSplit 5 (ofRatInterval 0 3) with
  | .one I => if !(I.lo.toBits == (divDown 5.0 3.0).toBits && I.hi.isInf) then bad := bad + 1
  | _ => bad := bad + 1
  match divSplit 5 (ofRatInterval (-2) 0) with
  | .one I => if !(r I.hi == some (-5/2) && I.lo.isInf) then bad := bad + 1
  | _ => bad := bad + 1
  match divSplit (ofRatInterval (-1) 1) (ofRatInterval (-2) 3) with
  | .one I => if !(I.lo.isInf && I.hi.isInf && decide (I.lo < 0)) then bad := bad + 1
  | _ => bad := bad + 1
  match divSplit 5 0 with
  | .empty => pure ()
  | _ => bad := bad + 1
  match divSplit 5 (ofRatInterval 2 3) with
  | .one I => if !(I == (5 : Interval64) / ofRatInterval 2 3) then bad := bad + 1
  | _ => bad := bad + 1
  match divSplit ⟨Float.nan, 1.0⟩ (ofRatInterval (-2) 3) with
  | .one I => if !(isInvalid I) then bad := bad + 1
  | _ => bad := bad + 1
  -- random: A, B with 0 sometimes inside / on an endpoint; points x ∈ A, y ∈ B \ {0}
  let mut s : UInt64 := 0x5EED5EED
  let mut pts := 0
  for _ in [0:4000] do
    s := xorshift s; let a0 := (unitF s * 2.0 - 1.0) * 10.0
    s := xorshift s; let a1 := a0 + unitF s * 5.0
    s := xorshift s; let k := s % 4
    s := xorshift s; let b0 := if k == 0 then 0.0 else -(unitF s * 4.0)
    s := xorshift s; let b1 := if k == 1 then 0.0 else unitF s * 4.0
    let A : Interval64 := ⟨a0, a1⟩
    let B : Interval64 := if k == 3 then ⟨b0 - 5.0, b0 - 1.0⟩ else ⟨b0, b1⟩
    let P := divSplit A B
    for i in [0:5] do
      for j in [0:5] do
        let x := A.lo + (A.hi - A.lo) * (Float.ofNat i / 4.0)
        let y := B.lo + (B.hi - B.lo) * (Float.ofNat j / 4.0)
        if !(decide (A.lo ≤ x) && decide (x ≤ A.hi) && decide (B.lo ≤ y) && decide (y ≤ B.hi)) then continue
        match r x, r y with
        | some qx, some qy =>
          if qy == 0 then continue
          pts := pts + 1
          if !(P.toList.any (fun I => enclQ I (qx / qy))) then bad := bad + 1
          if !(enclQ (P : Interval64) (qx / qy)) then bad := bad + 1
        | _, _ => pure ()
  IO.println s!"divSplit: case table + {pts} random quotient points (exact rationals) checked; failures: {bad}"
  return bad

/-- `q ≤ f` (exact; `f = +∞` always, NaN never). -/
def leQF (q : Rat) (f : Float) : Bool :=
  match Spec.bitsToRat? f.toBits with
  | some r => decide (q ≤ r)
  | none => f.isInf && decide (f > 0)

/-- `f ≤ q` (exact; `f = -∞` always, NaN never). -/
def leFQ (f : Float) (q : Rat) : Bool :=
  match Spec.bitsToRat? f.toBits with
  | some r => decide (r ≤ q)
  | none => f.isInf && decide (f < 0)

def ratAbs (q : Rat) : Rat := if q < 0 then -q else q

/-- Unbounded `mul` / `div` / `divSplit` / `sqrt` (half-lines, `whole`, `0`) and the
    `Interval64.Ops` operations, all checked against exact rationals at sample points. -/
def opsTests : IO Nat := do
  let mut bad := 0
  let mut n := 0
  let inf := Float.inf
  let r (x : Float) : Option Rat := Spec.bitsToRat? x.toBits
  -- regression: ∞/∞ corners used to make `div` return `invalid`
  let one_inf : Interval64 := ⟨1.0, inf⟩
  for (nm, q) in [("div", Interval64.div one_inf one_inf), ("feDiv", Interval64.feDiv one_inf one_inf)] do
    if !(q.lo.toBits == (0.0 : Float).toBits && q.hi == inf) then
      IO.println s!"FAIL: {nm} [1,inf]/[1,inf] = {repr q}, expected [0, inf]"; bad := bad + 1
  for (nm, q) in [("div", Interval64.div whole one_inf), ("feDiv", Interval64.feDiv whole one_inf)] do
    if !isWhole q then
      IO.println s!"FAIL: {nm} whole/[1,inf] = {repr q}, expected whole"; bad := bad + 1
  let q := Interval64.div ⟨-inf, -1.0⟩ ⟨-inf, -2.0⟩
  if !(q.lo.toBits == (0.0 : Float).toBits && q.hi == inf) then
    IO.println s!"FAIL: div [-inf,-1]/[-inf,-2] = {repr q}"; bad := bad + 1
  -- square tightening
  let sq := square ⟨-1.0, 2.0⟩
  if !(r sq.lo == some 0 && r sq.hi == some 4) then
    IO.println s!"FAIL: square [-1,2] = {repr sq}"; bad := bad + 1
  -- random intervals with infinite / zero / finite endpoints
  let ends (k : UInt64) (u : Float) : Float :=
    match k % 8 with
    | 0 => -inf | 1 => inf | 2 => 0.0 | 3 => -0.0
    | 4 => (u - 0.5) * 1.0e-3 | _ => (u - 0.5) * 20.0
  let mut s : UInt64 := 0x0B5E55ED
  for _ in [0:6000] do
    s := xorshift s; let k1 := s; s := xorshift s; let e1 := ends k1 (unitF s)
    s := xorshift s; let k2 := s; s := xorshift s; let e2 := ends k2 (unitF s)
    s := xorshift s; let k3 := s; s := xorshift s; let e3 := ends k3 (unitF s)
    s := xorshift s; let k4 := s; s := xorshift s; let e4 := ends k4 (unitF s)
    -- nonempty intervals only (`[+∞, +∞]` and `[-∞, -∞]` contain no real)
    let fix (I : Interval64) : Interval64 :=
      if I.lo == inf then ⟨0.0, inf⟩ else if I.hi == -inf then ⟨-inf, 0.0⟩ else I
    let A : Interval64 := fix (if decide (e2 < e1) then ⟨e2, e1⟩ else ⟨e1, e2⟩)
    let B : Interval64 := fix (if decide (e4 < e3) then ⟨e4, e3⟩ else ⟨e3, e4⟩)
    let pick (I : Interval64) (u : Float) : Float :=
      let lo := if I.lo.isInf then (if decide (I.hi < -1.0e6) then I.hi - 1.0e6 else -1.0e6) else I.lo
      let hi := if I.hi.isInf then (if decide (I.lo > 1.0e6) then I.lo + 1.0e6 else 1.0e6) else I.hi
      let x := lo + (hi - lo) * u
      if decide (x < lo) then lo else if decide (x > hi) then hi else x
    let M := A * B; let D := A / B; let DF := Interval64.feDiv A B; let MF := Interval64.feMul A B
    let SQ := square A; let SR := Interval64.sqrt A; let IV := inv A
    let MN := Interval64.min A B; let MX := Interval64.max A B
    let IS := intersect A B; let HU := hull A B; let NG := -A; let AB := Interval64.abs A
    let P := divSplit A B
    let md := mid A; let bs := bisect A; let wd := width A; let mg := mag A; let mi := mig A
    let pw := (List.range 8).map (pown A)
    -- mid / width / bisect sanity (A is nonempty)
    if !(contains A md && (r md).isSome) then
      if bad < 20 then IO.println s!"FAIL: mid {repr A} = {md}"
      bad := bad + 1
    match r A.lo, r A.hi with
    | some l, some h => if !leQF (h - l) wd then bad := bad + 1
    | _, _ => if !(wd.isInf && decide (wd > 0)) then bad := bad + 1
    if !(subset bs.1 A && subset bs.2 A) then bad := bad + 1
    for _i in [0:6] do
      s := xorshift s; let x := pick A (unitF s)
      s := xorshift s; let y := pick B (unitF s)
      match r x, r y with
      | some qx, some qy =>
        n := n + 1
        let chk (idx : Nat) (ok : Bool) (msg : String) : StateT Nat IO Unit := do
          if !ok then
            modify (· + 1)
            if (← get) ≤ 20 then IO.println s!"FAIL[{idx}] {msg}: A={repr A} B={repr B} x={x} y={y}"
        let ((), b) ← (do
          chk 0 (enclQ M (qx * qy)) "mul"
          chk 1 (enclQ MF (qx * qy)) "feMul"
          if qy != 0 then
            chk 2 (enclQ D (qx / qy)) "div"
            chk 3 (enclQ DF (qx / qy)) "feDiv"
            chk 4 (P.toList.any (fun I => enclQ I (qx / qy))) "divSplit"
          if qx ≥ 0 then
            -- sqrt: lo² ≤ x ≤ hi² (lo ≤ 0 or lo finite; hi = +∞ or finite)
            let loOk := match r SR.lo with
              | some l => decide (l ≤ 0) || decide (l * l ≤ qx) | none => false
            let hiOk := match r SR.hi with
              | some h => decide (h ≥ 0) && decide (qx ≤ h * h) | none => SR.hi == inf
            chk 5 (loOk && hiOk) "sqrt"
          chk 6 (enclQ SQ (qx * qx)) "square"
          chk 7 (enclQ NG (-qx)) "neg"
          chk 8 (enclQ AB (ratAbs qx)) "abs"
          chk 9 (enclQ MN (min qx qy)) "min"
          chk 10 (enclQ MX (max qx qy)) "max"
          -- tight IEEE 1788 inv: an enclosure of {1/x : x in A, x != 0}
          chk 11 (if qx == 0 then true else enclQ IV (1 / qx)) "inv"
          chk 17 (if containsZero A then isWhole (invTotal A) else true) "invTotal"
          chk 12 (enclQ HU qx && enclQ HU qy) "hull"
          chk 13 (if enclQ B qx then enclQ IS qx else true) "intersect"
          chk 14 (leQF (ratAbs qx) mg && leFQ mi (ratAbs qx)) "mag/mig"
          chk 15 (enclQ bs.1 qx || enclQ bs.2 qx) "bisect"
          chk 16 (contains A x && subset ⟨x, x⟩ A) "contains/subset"
          for k in [0:8] do
            chk (100 + k) (enclQ (pw.getD k invalid) (qx ^ k)) s!"pown {k}"
          ).run 0
        bad := bad + b
      | _, _ => pure ()
    -- intersect is exact: if invalid, no common point at the endpoints
    if isInvalid IS then
      if enclQ B 0 && enclQ A 0 then bad := bad + 1
  IO.println s!"unbounded mul/div/divSplit/sqrt + Ops (neg abs square pown0-7 min max inv intersect hull mid width mag mig bisect subset contains): {n} random point pairs (exact rationals), failures: {bad}"
  return bad

/-! ## Navier–Stokes features: PD certificates, polynomials, quadrature -/

/-- `q ∈ I`, checked with exact rationals (infinite endpoints are unbounded). -/
def ivContains (I : Interval64) (q : Rat) : Bool :=
  let okLo := match Spec.bitsToRat? I.lo.toBits with
    | some a => decide (a ≤ q)
    | none => I.lo == -Float.inf
  let okHi := match Spec.bitsToRat? I.hi.toBits with
    | some b => decide (q ≤ b)
    | none => I.hi == Float.inf
  okLo && okHi

def randFloat (s : UInt64) (special : Bool) : Float :=
  if special && s % 13 == 0 then Float.ofBits specials[(s >>> 8).toNat % specials.size]!
  else Float.ofInt (Int.ofNat ((s >>> 11).toNat % 2001) - 1000) / 256.0

def nsTests : IO Nat := do
  let mut fails := 0
  -- 1. pdMargins: C vs Lean spec, bit-exact.
  let mut s : UInt64 := 0xFEEDFACE
  let mut nCases := 0
  for n in [0, 1, 2, 3, 4, 5, 7, 8, 13, 31] do
    for rep in [0:6] do
      let special := rep % 2 == 1
      let mut lo : Array Float := #[]
      let mut hi : Array Float := #[]
      for _ in [0:n*n] do
        s := xorshift s; let a := randFloat s special
        s := xorshift s; let b := randFloat s special
        lo := lo.push (min a b); hi := hi.push (max a b)
      let M : IMat := ⟨n, ⟨lo⟩, ⟨hi⟩⟩
      let mut xs : Array Float := #[]
      for _ in [0:n*n] do
        s := xorshift s; xs := xs.push (randFloat s special)
      for X in [FloatArray.mk xs, Mat.approxX M] do
        let c := Mat.pdMargins M X
        let r := Mat.pdMarginsSpec M X
        nCases := nCases + 1
        if c.size != r.size then fails := fails + 1
        else
          for k in [0:c.size] do
            if !sameBitsOrNaN c[k]! r[k]! then fails := fails + 1
  IO.println s!"pdMargins C vs spec: {nCases} matrices, {fails} mismatches"
  -- 2. PD decisions.
  let hilb := fun n => IMat.ofFn n fun i j => ofRat (1 / (i + j + 1 : Rat))
  let mut pdFails := 0
  for n in [1:13] do
    if !Mat.isPD (hilb n) then pdFails := pdFails + 1
  let bad := IMat.ofFn 2 fun i j => if i = j then ofRat 1 else ofRat 2
  let sing := IMat.ofFn 2 fun _ _ => ofRat 1
  if Mat.isPD bad then pdFails := pdFails + 1
  if Mat.isPD sing then pdFails := pdFails + 1
  if !Mat.lamMinGt (hilb 5) 3.2e-6 then pdFails := pdFails + 1
  if Mat.lamMinGt (hilb 5) 3.3e-6 then pdFails := pdFails + 1
  if !Mat.isGt (hilb 3) (IMat.ofFn 3 fun i j => if i = j then ofRat (1/1000) else ofRat 0) then
    pdFails := pdFails + 1
  IO.println s!"PD certificates (Hilbert 1..12, indefinite, singular, λ_min, Loewner): {pdFails} failures"
  fails := fails + pdFails
  -- 3. Polynomials vs exact rationals.
  let mut polyFails := 0
  let mut r : UInt64 := 0xABCDEF
  let qeval := fun (c : Array Rat) (x : Rat) => c.foldr (fun a acc => a + x * acc) 0
  let qmul := fun (a b : Array Rat) => Id.run do
    let mut out := Array.replicate (a.size + b.size - 1) (0 : Rat)
    for i in [0:a.size] do
      for j in [0:b.size] do
        out := out.set! (i+j) (out[i+j]! + a[i]! * b[j]!)
    return out
  let qder := fun (a : Array Rat) => (Array.range (a.size - 1)).map fun (k : Nat) => ((k : Rat) + 1) * a[k+1]!
  let qint := fun (a : Array Rat) => #[(0 : Rat)] ++ (Array.range a.size).map fun (k : Nat) => a[k]! / ((k : Rat) + 1)
  for _ in [0:300] do
    r := xorshift r; let d1 := (r % 6).toNat + 1
    r := xorshift r; let d2 := (r % 5).toNat + 1
    let mut a : Array Rat := #[]
    for _ in [0:d1] do
      r := xorshift r; a := a.push ((((r % 2001).toNat : Int) - 1000 : Rat) / 7)
    let mut b : Array Rat := #[]
    for _ in [0:d2] do
      r := xorshift r; b := b.push ((((r % 2001).toNat : Int) - 1000 : Rat) / 3)
    r := xorshift r; let x : Rat := (((r % 2001).toNat : Int) - 1000 : Rat) / 333
    r := xorshift r; let t : Rat := (((r % 201).toNat : Int) - 100 : Rat) / 17
    let A : IPoly := a.map ofRat
    let B : IPoly := b.map ofRat
    let X := ofRat x
    let checks : List (IPoly × Rat) := [
      (A, qeval a x), (A.add B, qeval a x + qeval b x), (A.sub B, qeval a x - qeval b x),
      (A.mul B, qeval (qmul a b) x), (A.deriv, qeval (qder a) x), (A.integ, qeval (qint a) x),
      (A.comp B, qeval a (qeval b x)), (A.shift (ofRat t), qeval a (x + t))]
    for (P, v) in checks do
      if !ivContains (P.eval X) v then polyFails := polyFails + 1
      if !ivContains (P.evalMV P.deriv X) v then polyFails := polyFails + 1
    -- range enclosure on [x, x + 1] contains the value at the midpoint rational
    if !ivContains (A.range (ofRatInterval x (x + 1)) 4) (qeval a (x + 1/2)) then
      polyFails := polyFails + 1
    -- exact integral ∫_x^{x+t} a
    let ex := qeval (qint a) (x + t) - qeval (qint a) x
    if !ivContains (Quad.polyIntegral A X (ofRat (x + t))) ex then polyFails := polyFails + 1
  -- sign certificates
  let e4 : IPoly := #[ofRat 1, ofRat (-1), ofRat (1/2), ofRat (-1/6), ofRat (1/24)]
  if !e4.checkGt 0 (ofRatInterval 0 4) 20 then polyFails := polyFails + 1
  let sq : IPoly := #[ofRat 0, ofRat 0, ofRat 1]   -- x² ≥ 0 but not > 0 on [-1, 1]
  if !sq.checkGe 0 (ofRatInterval (-1) 1) 20 then polyFails := polyFails + 1
  if sq.checkGt 0 (ofRatInterval (-1) 1) 20 then polyFails := polyFails + 1
  IO.println s!"polynomials vs exact rationals (300 random × 18 checks + sign certs): {polyFails} failures"
  fails := fails + polyFails
  -- 4. Quadrature.
  let mut qFails := 0
  let g : KF.IExpr := .exp (.neg (.mul (.var 0) (.var 0)))
  -- ∫₀¹ e^{-x²} = 0.74682413281242702539946743613185300535449968681...
  let gv : Rat := 74682413281242702539946743613185 / 100000000000000000000000000000000
  let gLo : Rat := gv - 1 / 10^30
  let gHi : Rat := gv + 1 / 10^30
  let R0 := Quad.integrateE0 g 0 1 1e-4 16
  let R1 := Quad.integrateE1 g 0 1 1e-10 12
  for R in [R0, R1] do
    if !(ivContains R gLo && ivContains R gHi) then qFails := qFails + 1
  if !(R1.hi - R1.lo < 1e-7) then qFails := qFails + 1
  let x2 : KF.IExpr := .mul (.var 0) (.var 0)
  if !ivContains (Quad.integrateE1 x2 0 1 1e-8 12) (1/3) then qFails := qFails + 1
  -- ∫_0^2 x³ = 4, exact interval polynomial
  if !ivContains (Quad.polyIntegral (#[(0 : Rat), 0, 0, 1].map ofRat) (ofRat 0) (ofRat 2)) 4 then
    qFails := qFails + 1
  if (Quad.integrate (fun _ _ => ofRat 0) 1 0 1e-3 3).lo != -Float.inf then qFails := qFails + 1
  IO.println s!"quadrature: ∫₀¹e^(-x²) ∈ [{R1.lo}, {R1.hi}] (width {R1.hi - R1.lo}); {qFails} failures"
  fails := fails + qFails
  -- 5. Kernel fast path (KF/KI bit patterns): PD certificates and Taylor quadrature.
  let mut kFails := 0
  let hq := fun (i j : Nat) => (1 / ((i : Rat) + j + 1) : Rat)
  for n in [1:14] do
    let A := KF.KM.ofRatFn n hq
    let l := KF.KM.pdCheckL n A (KF.KM.mkCert n A)
    if l != Mat.isPD (hilb n) then kFails := kFails + 1
    if l != KF.KM.pdCheckK n A (KF.KM.approxXK n A) then kFails := kFails + 1
    if !KF.KM.ratMatOK n A hq then kFails := kFails + 1
  for n in [1:11] do
    if !KF.KM.pdCheckL n (KF.KM.ofRatFn n hq) (KF.KM.mkCert n (KF.KM.ofRatFn n hq)) then
      kFails := kFails + 1
  let badK := KF.KM.ofRatFn 2 fun i j => if i = j then 1 else 2
  let singK := KF.KM.ofRatFn 2 fun _ _ => 1
  if KF.KM.pdCheckL 2 badK (KF.KM.mkCert 2 badK) then kFails := kFails + 1
  if KF.KM.pdCheckL 2 singK (KF.KM.mkCert 2 singK) then kFails := kFails + 1
  if KF.KM.ratMatOK 2 badK fun _ _ => 3 then kFails := kFails + 1
  let toIv := fun (R : KF.KI) => (⟨KF.KQ.toFl R.lo, KF.KQ.toFl R.hi⟩ : Interval64)
  let b0 := KF.KQ.bitsOf 0
  let b1 := KF.KQ.bitsOf 1
  for (K, N) in [(2, 32), (4, 8), (6, 8), (8, 4), (8, 16)] do
    match KF.KQ.quadK g K b0 b1 (KF.KQ.uniformCells 0 1 N) with
    | some R => if !(ivContains (toIv R) gLo && ivContains (toIv R) gHi) then kFails := kFails + 1
    | none => kFails := kFails + 1
  for K in [0, 3] do
    if (KF.KQ.quadK g K b0 b1 (KF.KQ.uniformCells 0 1 4)).isSome then kFails := kFails + 1
  -- broken chain: cells for [0, 1] but claimed [0, 2]
  if (KF.KQ.quadK g 4 b0 (KF.KQ.bitsOf 2) (KF.KQ.uniformCells 0 1 4)).isSome then kFails := kFails + 1
  match KF.KQ.quadK x2 2 b0 b1 (KF.KQ.uniformCells 0 1 3) with
  | some R => if !ivContains (toIv R) (1/3) then kFails := kFails + 1
  | none => kFails := kFails + 1
  let cs4 := KF.KQ.uniformCells 0 1 4
  if !KF.KQ.quadBound g 4 b0 b1 cs4 0 1 (7468/10000) (7469/10000) then kFails := kFails + 1
  if KF.KQ.quadBound g 4 b0 b1 cs4 0 1 (7469/10000) (7470/10000) then kFails := kFails + 1
  if KF.KQ.quadBound g 4 b0 b1 cs4 0 (1/2) (7468/10000) (7469/10000) then kFails := kFails + 1
  let w8 := match KF.KQ.quadK g 8 b0 b1 (KF.KQ.uniformCells 0 1 16) with
    | some R => KF.KQ.toFl R.hi - KF.KQ.toFl R.lo
    | none => Float.inf
  IO.println s!"kernel fast path (pdCheckL/pdCheckK vs isPD, Hilbert 1..13; Taylor quadrature K=2..8): {kFails} failures; K=8, 16 cells width {w8}"
  fails := fails + kFails
  -- 6. Bernstein enclosures (1D and 2D) vs exact rationals.
  let mut bFails := 0
  let mut rb : UInt64 := 0x5EED
  for _ in [0:200] do
    rb := xorshift rb; let d := (rb % 7).toNat + 1
    let mut a : Array Rat := #[]
    for _ in [0:d] do
      rb := xorshift rb; a := a.push ((((rb % 2001).toNat : Int) - 1000 : Rat) / 7)
    rb := xorshift rb; let lo : Rat := (((rb % 2001).toNat : Int) - 1000 : Rat) / 500
    rb := xorshift rb; let w : Rat := ((rb % 1000).toNat : Rat) / 300
    let X := ofRatInterval lo (lo + w)
    let A : IPoly := a.map ofRat
    for (n, fuel) in [(0, 0), (d + 3, 0), (d, 2)] do
      let R := A.bernRange n fuel X
      for k in [0:5] do
        let x := lo + w * (k : Rat) / 4
        if !ivContains R (qeval a x) then bFails := bFails + 1
  -- 2D: p(x, y) = Σ_j a_j(x) y^j
  for _ in [0:100] do
    let mut P2 : Array (Array Rat) := #[]
    for _ in [0:3] do
      let mut row : Array Rat := #[]
      for _ in [0:3] do
        rb := xorshift rb; row := row.push ((((rb % 201).toNat : Int) - 100 : Rat) / 9)
      P2 := P2.push row
    rb := xorshift rb; let x0 : Rat := (((rb % 201).toNat : Int) - 100 : Rat) / 50
    rb := xorshift rb; let y0 : Rat := (((rb % 201).toNat : Int) - 100 : Rat) / 50
    let X := ofRatInterval x0 (x0 + 1/2)
    let Y := ofRatInterval y0 (y0 + 1/3)
    let R := IPoly2.bern2On (P2.map fun r => r.map ofRat) X Y 3 3
    for (i, j) in [(0, 0), (1, 2), (2, 1), (2, 2)] do
      let x := x0 + (i : Rat) / 4
      let y := y0 + (j : Rat) / 6
      let v := (List.range 3).foldl (fun acc jj => acc + qeval (P2[jj]!) x * y ^ jj) 0
      if !ivContains R v then bFails := bFails + 1
  if !e4.checkGtB 0 (ofRatInterval 0 4) 6 4 then bFails := bFails + 1
  if sq.checkGtB 0 (ofRatInterval (-1) 1) 4 6 then bFails := bFails + 1
  let Rb := e4.bernOn (ofRatInterval 0 4) 12
  let Rh := e4.eval (ofRatInterval 0 4)
  IO.println s!"Bernstein (200 random 1D × 15 points, 100 random 2D × 4 points, sign certs): {bFails} failures; e4 on [0,4]: Bernstein deg 12 [{Rb.lo}, {Rb.hi}] vs Horner [{Rh.lo}, {Rh.hi}]"
  fails := fails + bFails
  -- 7. 2D quadrature over rectangles.
  let mut q2Fails := 0
  let g2 : KF.IExpr := .exp (.neg (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
  -- (∫₀¹ e^{-x²})² = 0.557746285351033...
  let g2v : Rat := 557746285351033 / 1000000000000000
  let S0 := Quad.integrate2E0 g2 0 1 0 1 1e-3 6
  let S1 := Quad.integrate2E1 g2 0 1 0 1 1e-4 7
  for S in [S0, S1] do
    if !(ivContains S (g2v - 1/10^14) && ivContains S (g2v + 1/10^14)) then q2Fails := q2Fails + 1
  let xyE : KF.IExpr := .mul (.var 0) (.var 1)
  if !ivContains (Quad.integrate2E0 xyE 0 2 (-1) 3 1e-3 6) 8 then q2Fails := q2Fails + 1
  if !ivContains (Quad.integrate2E1 xyE 0 2 (-1) 3 1e-3 6) 8 then q2Fails := q2Fails + 1
  IO.println s!"2D quadrature (∫∫ e^(-x²-y²) on [0,1]², ∫∫ xy): {q2Fails} failures; E0 [{S0.lo}, {S0.hi}], E1 [{S1.lo}, {S1.hi}]"
  fails := fails + q2Fails
  return fails



def sameIv (a b : Interval64) : Bool := a == b

def cTests : IO Nat := do
  let mut fails := 0
  let mut r : UInt64 := 0xC0FFEE
  let rnd := fun (s : UInt64) (den : Nat) => (((s % 2001).toNat : Int) - 1000 : Rat) / den
  -- polynomials
  for _ in [0:400] do
    r := xorshift r; let d := (r % 9).toNat
    let mut a : IPoly := #[]
    for _ in [0:d] do
      r := xorshift r; a := a.push (ofRatInterval (rnd r 7) (rnd r 7 + 1/1000))
    r := xorshift r; let lo := rnd r 300
    r := xorshift r; let w := ((r % 1000).toNat : Rat) / 400
    let X := ofRatInterval lo (lo + w)
    let specialX := [X, whole, ⟨-Float.inf, 1⟩, ⟨0, Float.inf⟩, invalid, ⟨1, 1⟩]
    for Y in specialX do
      if !sameIv (a.eval Y) (CSpec.evalS a Y) then fails := fails + 1
      if !sameIv (a.evalMV a.deriv Y) (CSpec.evalMVS a a.deriv Y) then fails := fails + 1
    if !sameIv (a.range X 3) (CSpec.rangeAuxS a a.deriv 3 X) then fails := fails + 1
    r := xorshift r; let c := Float.ofScientific ((r % 2000).toNat) true 2 - 10
    if a.checkGe c X 5 != CSpec.checkS 0 a c X 5 then fails := fails + 1
    if a.checkGt c X 5 != CSpec.checkS 1 a c X 5 then fails := fails + 1
    if a.checkLe c X 5 != CSpec.checkS 2 a c X 5 then fails := fails + 1
    if a.checkLt c X 5 != CSpec.checkS 3 a c X 5 then fails := fails + 1
    -- Bernstein
    for (n, fuel) in [(0, 0), (d + 3, 0), (d, 2), (12, 1)] do
      if !sameIv (a.bernOn X n) (CSpec.bernOnS a X n) then fails := fails + 1
      if !sameIv (a.bernRange n fuel X) (CSpec.bernRangeS a n fuel X) then fails := fails + 1
      if a.checkGtB c X n fuel != (!c.isNaN && !c.isInf && CSpec.checkAuxBS a n (CSpec.goal 1 c) fuel X) then
        fails := fails + 1
      if a.checkGeB c X n fuel != (!c.isNaN && !c.isInf && CSpec.checkAuxBS a n (CSpec.goal 0 c) fuel X) then
        fails := fails + 1
    for Y in specialX do
      if !sameIv (a.bernOn Y 4) (CSpec.bernOnS a Y 4) then fails := fails + 1
  -- bivariate
  for _ in [0:150] do
    r := xorshift r; let ny := (r % 4).toNat
    let mut P : IPoly2 := #[]
    for _ in [0:ny] do
      r := xorshift r; let nx := (r % 4).toNat
      let mut row : IPoly := #[]
      for _ in [0:nx] do
        r := xorshift r; row := row.push (ofRat (rnd r 9))
      P := P.push row
    r := xorshift r; let x0 := rnd r 400
    r := xorshift r; let y0 := rnd r 400
    let X := ofRatInterval x0 (x0 + 1/2)
    let Y := ofRatInterval y0 (y0 + 1/3)
    r := xorshift r; let c := Float.ofScientific ((r % 2000).toNat) true 2 - 10
    for (X', Y') in [(X, Y), (whole, Y), (X, whole), (invalid, Y)] do
      if !sameIv (P.eval2 X' Y') (CSpec.eval2S P X' Y') then fails := fails + 1
      if !sameIv (P.bern2On X' Y' 3 2) (CSpec.bern2OnS P X' Y' 3 2) then fails := fails + 1
    if P.checkGe2 c X Y 4 != (!c.isNaN && !c.isInf && CSpec.checkAux2S P (CSpec.goal 0 c) 4 X Y) then fails := fails + 1
    if P.checkGt2 c X Y 4 != (!c.isNaN && !c.isInf && CSpec.checkAux2S P (CSpec.goal 1 c) 4 X Y) then fails := fails + 1
    if P.checkGt2B c X Y 2 2 2 != (!c.isNaN && !c.isInf && CSpec.checkAux2BS P 2 2 (CSpec.goal 1 c) 2 X Y) then
      fails := fails + 1
  let polyFails := fails
  IO.println s!"C poly/Bernstein kernels vs Lean spec (400 random 1D, 150 random 2D, specials): {polyFails} mismatches"
  -- tapes: random expressions, evalI vs C tape evaluator
  let mut tFails := 0
  let mut rt : UInt64 := 0x7A9E
  for _ in [0:600] do
    rt := xorshift rt
    let (e, s) := CSpec.randExpr 2 rt ((rt % 6).toNat + 1)
    rt := s
    rt := xorshift rt; let x0 := rnd rt 400
    rt := xorshift rt; let y0 := rnd rt 400
    rt := xorshift rt; let w := ((rt % 100).toNat : Rat) / 64
    for env in [[ofRatInterval x0 (x0 + w), ofRatInterval y0 (y0 + w)], [ofRat x0, ofRat y0], [whole, ofRat y0],
        [ofRat x0]] do
      if !sameIv (KF.Tape.evalTape env e) (KF.evalI env e) then tFails := tFails + 1
  IO.println s!"C tape evaluator vs evalI (600 random expressions × 4 boxes): {tFails} mismatches"
  fails := fails + tFails
  -- quadrature
  let mut qFails := 0
  let g : KF.IExpr := .exp (.neg (.mul (.var 0) (.var 0)))
  let exprs : List KF.IExpr := [g, .mul (.var 0) (.var 0), .sin (.mul (.rat 3) (.var 0)), .inv (.add (.var 0) (.rat 1)),
    .sqrt (.var 0), .div (.rat 1) (.var 0), .atan2 (.var 0) (.rat 1)]
  for e in exprs do
    for (a, b, tol, fuel) in [((0 : Float), (1 : Float), (1e-3 : Float), 6), (0.5, 2, 1e-6, 8), (1, 0, 1e-3, 3),
        (0, Float.inf, 1e-3, 3), (-1, 1, 1e-2, 5)] do
      if !sameIv (Quad.integrateE0 e a b tol fuel) (CSpec.integrateE0S e a b tol fuel) then qFails := qFails + 1
      if !sameIv (Quad.integrateE1 e a b tol fuel) (CSpec.integrateE1S e a b tol fuel) then qFails := qFails + 1
  let g2 : KF.IExpr := .exp (.neg (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
  for e in [g2, .mul (.var 0) (.var 1), .sin (.add (.var 0) (.mul (.rat 2) (.var 1)))] do
    for (a, b, c, d) in [((0 : Float), (1 : Float), (0 : Float), (1 : Float)), (0, 2, -1, 3), (1, 0, 0, 1)] do
      if !sameIv (Quad.integrate2E0 e a b c d 1e-2 4) (CSpec.integrate2E0S e a b c d 1e-2 4) then qFails := qFails + 1
      if !sameIv (Quad.integrate2E1 e a b c d 1e-2 4) (CSpec.integrate2E1S e a b c d 1e-2 4) then qFails := qFails + 1
  -- Taylor cells: C (quadF) vs Lean (quadFSpec) vs kernel bit patterns (quadK)
  let toIv := fun (R : KF.KI) => (⟨KF.KQ.toFl R.lo, KF.KQ.toFl R.hi⟩ : Interval64)
  for e in exprs.take 6 do
    for (K, N) in [(2, 3), (4, 8), (6, 4), (8, 2)] do
      let a : Float := if e matches .sqrt _ || e matches .div .. then 0.5 else 0
      let csB := KF.KQ.uniformCells a 2 N
      let cs := csB.map fun c => (KF.KQ.toFl c.1, KF.KQ.toFl c.2.1, KF.KQ.toFl c.2.2)
      let F := KF.KQ.quadF e K cs
      if !sameIv F (KF.KQ.quadFSpec e K cs) then qFails := qFails + 1
      match KF.KQ.quadK e K (KF.KQ.bitsOf a) (KF.KQ.bitsOf 2) csB with
      | some R => if !sameIv F (toIv R) then qFails := qFails + 1
      | none => qFails := qFails + 1
  -- 2D Taylor rule: C (taylor2) vs Lean (t2Sum)
  let t2spec := fun (e : KF.IExpr) (K : Nat) (a b c d : Float) xs ys =>
    if Quad.t2OK K a b c d xs ys then Quad.t2Sum e K xs ys else whole
  for (e, Ks) in [(g2, [2, 4, 6]), (.mul (.var 0) (.var 1), [2, 4, 6]),
      (.sin (.add (.var 0) (.mul (.rat 2) (.var 1))), [2, 4]),
      (.div (.rat 1) (.add (.rat 1) (.add (.var 0) (.var 1))), [2])] do
    for (K, N, M) in ((Ks.map fun K => [(K, 1, 1), (K, 3, 2)]).flatten ++ [(0, 2, 2), (3, 2, 2)]) do
      for (a, b, c, d) in [((0 : Float), (1 : Float), (0 : Float), (1 : Float)), (0, 2, -1, 3), (1, 0, 0, 1)] do
        let xs := Quad.ucells a b N
        let ys := Quad.ucells c d M
        if !sameIv (Quad.taylor2 e K a b c d xs ys) (t2spec e K a b c d xs ys) then qFails := qFails + 1
  let g2v : Rat := 557746285351033 / 1000000000000000
  for (K, N) in [(2, 4), (4, 2), (4, 4), (6, 2)] do
    let cs := Quad.ucells 0 1 N
    let T := Quad.taylor2 g2 K 0 1 0 1 cs cs
    if !(ivContains T (g2v - 1/10^14) && ivContains T (g2v + 1/10^14)) then qFails := qFails + 1
  IO.println s!"C quadrature vs Lean spec (integrateE0/E1, integrate2E0/E1, Taylor quadF vs quadFSpec vs quadK, taylor2 vs t2Sum): {qFails} mismatches"
  fails := fails + qFails
  return fails



/-! ## Verified linear algebra (`Interval64.Lin`) -/

/-- Exact rational Gauss–Jordan: solves `A X = B` (`n × n`, `n × m`); `none` if singular. -/
def ratSolve (n m : Nat) (A : Array (Array Rat)) (B : Array (Array Rat)) :
    Option (Array (Array Rat)) := Id.run do
  let mut W : Array (Array Rat) := (Array.range n).map fun i => A[i]! ++ B[i]!
  for c in [0:n] do
    let mut p := n
    for i in [c:n] do
      if p == n && W[i]![c]! != 0 then p := i
    if p == n then return none
    let rp := W[p]!
    W := W.set! p W[c]!
    W := W.set! c rp
    let piv := W[c]![c]!
    W := W.set! c (W[c]!.map (· / piv))
    for i in [0:n] do
      if i != c then
        let f := W[i]![c]!
        if f != 0 then
          W := W.set! i ((Array.range (n + m)).map fun j => W[i]![j]! - f * W[c]![j]!)
  return some ((Array.range n).map fun i => (W[i]!.extract n (n + m)))

/-- Exact rational determinant (fraction-free elimination over `Rat`). -/
def ratDet (n : Nat) (A : Array (Array Rat)) : Rat := Id.run do
  let mut W := A
  let mut d : Rat := 1
  for c in [0:n] do
    let mut p := n
    for i in [c:n] do
      if p == n && W[i]![c]! != 0 then p := i
    if p == n then return 0
    if p != c then
      let rp := W[p]!
      W := W.set! p W[c]!
      W := W.set! c rp
      d := -d
    let piv := W[c]![c]!
    d := d * piv
    for i in [c+1:n] do
      let f := W[i]![c]! / piv
      if f != 0 then
        W := W.set! i ((Array.range n).map fun j => W[i]![j]! - f * W[c]![j]!)
  return d

def linTests : IO Nat := do
  let mut fails := 0
  -- 1. linOut / detRho: C vs Lean spec, bit-exact (random data, specials, real certificates).
  let mut s : UInt64 := 0x1234ABCD
  let mut nCases := 0
  let mut bad := 0
  for n in [0, 1, 2, 3, 5, 8, 13] do
    for m in [1, 2, 3] do
      for rep in [0:4] do
        let special := rep % 2 == 1
        let mut lo : Array Float := #[]
        let mut hi : Array Float := #[]
        for _ in [0:n*n] do
          s := xorshift s; let a := randFloat s special
          s := xorshift s; let b := randFloat s special
          lo := lo.push (min a b); hi := hi.push (max a b)
        let A : IMat := ⟨n, ⟨lo⟩, ⟨hi⟩⟩
        let mut blo : Array Float := #[]
        let mut bhi : Array Float := #[]
        for _ in [0:n*m] do
          s := xorshift s; let a := randFloat s special
          s := xorshift s; let b := randFloat s special
          blo := blo.push (min a b); bhi := bhi.push (max a b)
        let B : IRect := ⟨n, m, ⟨blo⟩, ⟨bhi⟩⟩
        let rnd := fun (s0 : UInt64) (len : Nat) => Id.run do
          let mut s1 := s0
          let mut v : Array Float := #[]
          for _ in [0:len] do
            s1 := xorshift s1; v := v.push (randFloat s1 special)
          return (s1, FloatArray.mk v)
        let (s1, R) := rnd s (n*n); let (s2, Xt) := rnd s1 (n*m); let (s3, D) := rnd s2 m
        let (s4, XL) := rnd s3 (n*n); let (s5, XU) := rnd s4 (n*n)
        s := s5
        let c := Lin.mkLinCert A B
        for (R', Xt', D') in [(R, Xt, D), (c.R, c.Xt, c.D)] do
          let x := Lin.linOut A B R' Xt' D'
          let y := Lin.linSpec A B R' Xt' D'
          nCases := nCases + 1
          if x.size != y.size then bad := bad + 1
          else for k in [0:x.size] do
            if !sameBitsOrNaN x[k]! y[k]! then bad := bad + 1
        let dc := Lin.mkDetCert A
        let sw := (List.range n).map fun k => (k, (k * 7 + n) % (n + 1))
        for (p, XL', XU') in [(Lin.permArr n sw, XL, XU), (Lin.permArr n dc.sw, dc.XL, dc.XU)] do
          let x := Lin.detRho A p XL' XU'
          let y := Lin.detRhoSpec A p XL' XU'
          nCases := nCases + 1
          if x.size != y.size then bad := bad + 1
          else for k in [0:x.size] do
            if !sameBitsOrNaN x[k]! y[k]! then bad := bad + 1
  IO.println s!"linOut / detRho C vs spec: {nCases} cases, {bad} mismatches"
  fails := fails + bad
  -- 2. Exact rational systems: the exact solution, inverse and determinant lie in the enclosures.
  let mut r : UInt64 := 0x5EED
  let mut exFails := 0
  let mut nSys := 0
  let mut nPass := 0
  for n in [1, 2, 3, 4, 6, 9, 12, 20] do
    for _ in [0:8] do
      let mut A : Array (Array Rat) := #[]
      for _ in [0:n] do
        let mut row : Array Rat := #[]
        for _ in [0:n] do
          r := xorshift r; row := row.push ((((r % 2001).toNat : Int) - 1000 : Rat) / 7)
        A := A.push row
      let mut B : Array (Array Rat) := #[]
      for _ in [0:n] do
        r := xorshift r; B := B.push #[(((r % 201).toNat : Int) - 100 : Rat) / 3]
      let AI := IMat.ofFn n fun i j => ofRat A[i]![j]!
      let BI := IRect.ofFn n 1 fun i _ => ofRat B[i]![0]!
      nSys := nSys + 1
      match ratSolve n 1 A B with
      | none => if Lin.solveCheck AI BI then exFails := exFails + 1
      | some X =>
        if Lin.solveCheck AI BI then
          nPass := nPass + 1
          let E := Lin.solveEncl AI BI
          for i in [0:n] do
            if !ivContains E[i]! X[i]![0]! then exFails := exFails + 1
          -- inverse
          let Id : Array (Array Rat) := (Array.range n).map fun i => (Array.range n).map fun j => if i == j then 1 else 0
          match ratSolve n n A Id with
          | none => exFails := exFails + 1
          | some Y =>
            if !Lin.solveCheck AI (IRect.eye n) then exFails := exFails + 1
            let EI := Lin.solveEncl AI (IRect.eye n)
            for i in [0:n] do
              for j in [0:n] do
                if !ivContains EI[i * n + j]! Y[i]![j]! then exFails := exFails + 1
          -- determinant
          if !Lin.detOK AI then exFails := exFails + 1
          else if !ivContains (Lin.detI AI) (ratDet n A) then exFails := exFails + 1
        else exFails := exFails + 1
  -- singular and nearly singular matrices must be rejected
  let sing := IMat.ofFn 3 fun i j => ofRat ((i + 1) * (j + 1) : Rat)
  if Lin.solveCheck sing (IRect.ofFn 3 1 fun _ _ => ofRat 1) then exFails := exFails + 1
  if Lin.detOK sing then exFails := exFails + 1
  let hilb := fun n => IMat.ofFn n fun i j => ofRat (1 / (i + j + 1 : Rat))
  for n in [1:12] do
    if !Lin.solveCheck (hilb n) (IRect.eye n) then exFails := exFails + 1
  IO.println s!"linear systems vs exact rationals ({nSys} random systems, {nPass} certified; inverses, dets, singular, Hilbert 1..11): {exFails} failures"
  fails := fails + exFails
  return fails


def countTests : IO Nat := do
  -- Verified eigenvalue counting (no new C kernel: reuses mulXP).
  let mut f := 0
  let A2 := IMat.ofFn 2 fun i j => ofRat (if i == j then 2 else 1 : Rat)
  if Lin.countsAt A2 (Lin.eigX A2) [0, 2, 4, 1/2, 7/2] != [some 0, some 1, some 2, some 0, some 2] then
    f := f + 1
  let D := IMat.ofFn 4 fun i j => ofRat (if i == j then (i + 1 : Rat) else 0)
  if Lin.countsAt D (Lin.eigX D) [1/2, 3/2, 5/2, 7/2, 9/2] !=
      [some 0, some 1, some 2, some 3, some 4] then f := f + 1
  let C3 := IMat.ofFn 3 fun i j => ofRat
    (if i == j then (if i < 2 then 2 else 3) else if i + j == 1 then 1 else 0 : Rat)
  if !Lin.eigCountIn C3 2 4 2 || !Lin.eigCountIn C3 0 2 1 then f := f + 1
  if Lin.eigCountIn C3 2 4 1 then f := f + 1          -- wrong count rejected
  if Lin.countsOK C3 (Lin.eigX C3) [(3, Lin.onesF 3, 1)] then f := f + 1  -- threshold on λ: rejected
  let Z : FloatArray := FloatArray.ofFn 4 fun _ => 0
  if Lin.countsOK A2 Z [(0, Lin.onesF 2, 0)] then f := f + 1               -- X = 0 rejected
  let hilb := fun n : Nat => IMat.ofFn n fun i j => ofRat (1 / ((i + j + 1 : Nat) : Rat))
  for n in [1:13] do
    if !Lin.eigSeparated (hilb n) then f := f + 1
  match Lin.eigBnds A2 with
  | some [(l0, h0), (l1, h1)] =>
    if !(l0 < 1 && 1 < h0 && l1 < 3 && 3 < h1 && h0 - l0 < 1/10^12 && h1 - l1 < 1/10^12) then
      f := f + 1
  | _ => f := f + 1
  let c := Lin.mkEigVec A2 1
  if !Lin.eigVecCertOK A2 (Lin.eigX A2) c || c.e > 1/10^12 then f := f + 1
  if !Lin.eigMinGt A2 (99/100) || Lin.eigMinGt A2 (101/100) || !Lin.eigMaxLt A2 (301/100) then
    f := f + 1
  -- Singular values (Jordan–Wielandt): σ(!![2,1;0,2]) = (√17 ± 1)/2 ≈ 1.5616, 2.5616.
  let B2 := IMat.ofFn 2 fun i j => ofRat (if i == j then 2 else if i == 0 && j == 1 then 1 else 0 : Rat)
  if !Lin.svMaxLt B2 (257/100) || Lin.svMaxLt B2 (256/100) then f := f + 1
  if !Lin.svMinGt B2 (156/100) || Lin.svMinGt B2 (157/100) then f := f + 1
  if !Lin.cond2Le B2 (156/100) (257/100) (165/100) || Lin.cond2Le B2 (156/100) (257/100) (164/100) then
    f := f + 1
  let S := IMat.ofFn 2 fun _ _ => ofRat (1 : Rat)                           -- singular
  if Lin.svMinGt S (1/1000) || !Lin.svMaxLt S (201/100) then f := f + 1
  let J := Lin.jwI B2
  if !(J.n == 4 && (J.get 0 3).lo == 1 && (J.get 3 0).lo == 1 && (J.get 2 1).lo == 0 &&
      (J.get 1 2).lo == 0 && (J.get 0 0).lo == 0) then f := f + 1
  let R := IMat.ofFn 12 fun i j => ofRat (((i * i * 3 + j * 5 + i * j * j + 1) % 19 : Nat) - 9 : Rat)
  let sv := Lin.svApprox R
  match Lin.svBounds R with
  | some (lo, hi) =>
    if !(0 < lo && Float.ofInt lo.num / Float.ofNat lo.den < sv.get! 0 &&
        sv.get! 11 < Float.ofInt hi.num / Float.ofNat hi.den) then f := f + 1
  | none => f := f + 1
  IO.println s!"eigenvalue counting / tight bounds / eigenvectors / singular values: {f} failures"
  return f

/-- xorshift step (test data only). -/
def nsNext (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- A uniform float in `[-1, 1)` from the state. -/
def nsUnif (s : UInt64) : Float := (s >>> 11).toFloat / 4503599627370496.0 - 1.0

def eigNsTests : IO Nat := do
  -- Nonsymmetric / complex eigenvalue enclosures (`Interval64/LinEigNs.lean`).
  let mut f := 0
  let bitsEq (a b : FloatArray) : Bool :=
    a.size == b.size && (List.range a.size).all fun k => (a.get! k).toBits == (b.get! k).toBits
  -- 1. C kernels vs Lean spec on the embedded problem (bit-exact), point and box matrices.
  let mut st : UInt64 := 0x9E3779B97F4A7C15
  let mut nCases := 0
  let mut bad := 0
  for n in [1, 2, 3, 5, 8, 11] do
    for rep in [0:3] do
      let r : Float := if rep == 0 then 0 else if rep == 1 then 1e-9 else 1e-3
      let mut lo : Array Float := #[]
      let mut hi : Array Float := #[]
      for _ in [0:n * n] do
        st := nsNext st
        let a := nsUnif st
        lo := lo.push (a - r)
        hi := hi.push (a + r)
      let A : IMat := ⟨n, FloatArray.mk lo, FloatArray.mk hi⟩
      let c := Lin.mkNsCert A
      let Xh := Lin.embX n c.Xr c.Xi
      let M := IMat.ofFloats (2 * n) Xh
      let B := Lin.nsB A c.Xr c.Xi
      nCases := nCases + 1
      if !bitsEq (Lin.nsOut A c) (Lin.linSpec M B c.R c.Xt c.D) then bad := bad + 1
      -- the embedding has the block shape [[Xr, -Xi], [Xi, Xr]]
      let ok := (List.range n).all fun i => (List.range n).all fun j =>
        fget Xh (i * (2 * n) + j) == fget c.Xr (i * n + j) &&
        fget Xh (i * (2 * n) + n + j) == -(fget c.Xi (i * n + j)) &&
        fget Xh ((n + i) * (2 * n) + j) == fget c.Xi (i * n + j) &&
        fget Xh ((n + i) * (2 * n) + n + j) == fget c.Xr (i * n + j)
      if !ok then bad := bad + 1
  if bad != 0 then f := f + 1
  IO.println s!"  nsCheck C vs spec, {nCases} cases: {bad} mismatches"
  -- 2. Known spectra. Rotation by 0.5: eigenvalues cos 0.5 ± i sin 0.5.
  let rot := IMat.ofFn 2 fun i j =>
    let c := Float.cos 0.5; let s := Float.sin 0.5
    let v := if i == 0 && j == 1 then -s else if i == 1 && j == 0 then s else c
    ⟨v, v⟩
  let cr := Lin.mkNsCert rot
  if !Lin.nsCheck rot cr then f := f + 1
  let ds := Lin.nsDisks rot cr
  let near (d : Lin.NsDisk) (x y : Float) : Bool :=
    Float.sqrt ((d.re.lo - x) * (d.re.lo - x) + (d.im.lo - y) * (d.im.lo - y)) ≤ d.r + 1e-12
  if !(ds.any fun d => near d (Float.cos 0.5) (Float.sin 0.5)) ||
     !(ds.any fun d => near d (Float.cos 0.5) (-(Float.sin 0.5))) then f := f + 1
  -- spectral radius / stability of 0.9 · rotation
  let rot9 := IMat.ofFn 2 fun i j => let e := rot.get i j; ⟨0.9 * e.lo, 0.9 * e.hi⟩
  if !Lin.rhoLe rot9 (91/100) || Lin.rhoLe rot9 (89/100) then f := f + 1
  if !Lin.schurCheck rot9 || Lin.schurCheck rot then f := f + 1
  if Lin.hurwitzCheck rot9 then f := f + 1
  -- companion matrix of (x+1)(x+2)(x+3) = x³ + 6x² + 11x + 6: Hurwitz, not Schur.
  let comp := IMat.ofFn 3 fun i j =>
    let v : Float := if i == 0 && j == 1 then 1 else if i == 1 && j == 2 then 1
      else if i == 2 then (if j == 0 then -6 else if j == 1 then -11 else -6) else 0
    ⟨v, v⟩
  if !Lin.hurwitzCheck comp || Lin.schurCheck comp || !Lin.reLe comp (-9/10) || Lin.reLe comp (-11/10)
    then f := f + 1
  if !Lin.rhoLe comp (31/10) || Lin.rhoLe comp (29/10) then f := f + 1
  -- unstable: x² - x + 1 has eigenvalues (1 ± i√3)/2 (Re > 0, |λ| = 1)
  let unst := IMat.ofFn 2 fun i j =>
    let v : Float := if i == 0 && j == 1 then 1 else if i == 1 && j == 0 then -1 else if i == 1 then 1 else 0
    ⟨v, v⟩
  if Lin.hurwitzCheck unst || Lin.schurCheck unst || !Lin.rhoLe unst (1001/1000) then f := f + 1
  -- 3. Bad certificates are rejected.
  let z4 : FloatArray := FloatArray.mk #[0, 0, 0, 0]
  if Lin.nsCheck rot { cr with Xr := z4, Xi := z4 } then f := f + 1
  let one2 : FloatArray := FloatArray.mk #[1, 1, 0, 0]       -- X = [[1,1],[0,0]] singular
  if Lin.nsCheck rot { cr with Xr := one2, Xi := z4 } then f := f + 1
  if Lin.nsCheck rot { cr with Xr := FloatArray.mk #[1, 0, 0, Float.ofScientific 1 false 0 / 0], Xi := z4 } then
    f := f + 1                                                  -- NaN in X
  -- 4. Monte-Carlo containment: random A' in a box of radius 1e-3 (n = 6).
  let n := 6
  let mut lo : Array Float := #[]
  let mut hi : Array Float := #[]
  let mut mid : Array Float := #[]
  for _ in [0:n * n] do
    st := nsNext st
    let a := nsUnif st
    mid := mid.push a; lo := lo.push (a - 1e-3); hi := hi.push (a + 1e-3)
  let Ab : IMat := ⟨n, FloatArray.mk lo, FloatArray.mk hi⟩
  let cb := Lin.mkNsCert Ab
  if !Lin.nsCheck Ab cb then f := f + 1
  let dsb := Lin.nsDisks Ab cb
  let mut outside := 0
  for _ in [0:200] do
    let mut a : Array Float := #[]
    for k in [0:n * n] do
      st := nsNext st
      let t := (nsUnif st + 1) / 2
      a := a.push (lo[k]! + t * (hi[k]! - lo[k]!))
    let raw := Lin.approxEigNsF n (FloatArray.mk a)
    for k in [0:n] do
      let lr := raw.get! (2 * k)
      let li := raw.get! (2 * k + 1)
      let inside := dsb.any fun d =>
        let dx := max (max (d.re.lo - lr) (lr - d.re.hi)) (0 : Float)
        let dy := max (max (d.im.lo - li) (li - d.im.hi)) (0 : Float)
        Float.sqrt (dx * dx + dy * dy) ≤ d.r + 1e-12
      if !inside then outside := outside + 1
  if outside != 0 then f := f + 1
  IO.println s!"  Monte-Carlo (200 samples x 6 eigenvalues): {outside} outside the disks"
  -- 5. A defective matrix in a box is not claimed to be tight: Jordan block, box radius 1e-9,
  --    perturbation moves the eigenvalues by about 1e-3, so a passing check must have radius >= 1e-4.
  let jb := IMat.ofFn 3 fun i j =>
    let v : Float := if i == j then 0.5 else if j == i + 1 then 1 else 0
    ⟨v - 1e-9, v + 1e-9⟩
  let cj := Lin.mkNsCert jb
  if Lin.nsCheck jb cj then
    if (Lin.nsDisks jb cj).any fun d => d.r < 1e-4 then f := f + 1
  -- 6. Double-double residual variant: C kernel vs Lean spec on the embedded problem; known spectra.
  let mut bad128 := 0
  let mut n128 := 0
  for n in [1, 2, 4, 7] do
    for rep in [0:2] do
      let r : Float := if rep == 0 then 0 else 1e-9
      let mut lo2 : Array Float := #[]
      let mut hi2 : Array Float := #[]
      for _ in [0:n * n] do
        st := nsNext st
        let a := nsUnif st
        lo2 := lo2.push (a - r)
        hi2 := hi2.push (a + r)
      let A : IMat := ⟨n, FloatArray.mk lo2, FloatArray.mk hi2⟩
      let A2 := IMat128.ofIMat A
      let c := Lin.mkNsCert128 A2
      let M := IMat128.ofDD (2 * n) (Lin.embDD n c.Xr c.Xi)
      let B := Lin.nsB128 A2 c.Xr c.Xi
      n128 := n128 + 1
      if !bitsEq (Lin.linOut128C M B c.R c.Xt c.D) (Lin.nsOut128 A2 c) then bad128 := bad128 + 1
      if !Lin.nsCheck128 A2 c then bad128 := bad128 + 1
  if bad128 != 0 then f := f + 1
  IO.println s!"  nsCheck128 C vs spec, {n128} cases: {bad128} mismatches"
  let rot9' := IMat128.ofIMat rot9
  if !Lin.schurCheck128 rot9' || Lin.hurwitzCheck128 rot9' || !Lin.rhoLe128 rot9' (91/100) ||
      Lin.rhoLe128 rot9' (89/100) then f := f + 1
  let comp' := IMat128.ofIMat comp
  if !Lin.hurwitzCheck128 comp' || Lin.schurCheck128 comp' || !Lin.reLe128 comp' (-9/10) then f := f + 1
  IO.println s!"nonsymmetric / complex eigenvalue enclosures: {f} failures"
  return f

def eigTests : IO Nat := do
  let mut fails := 0
  -- 1. mulXP C vs Lean spec, bit-exact.
  let mut s : UInt64 := 0x1234ABCD
  let mut nCases := 0
  let mut bad := 0
  for n in [0, 1, 2, 3, 5, 8, 13] do
    for rep in [0:4] do
      let special := rep % 2 == 1
      let mut lo : Array Float := #[]
      let mut hi : Array Float := #[]
      let mut x : Array Float := #[]
      for _ in [0:n*n] do
        s := xorshift s; let a := randFloat s special
        s := xorshift s; let b := randFloat s special
        lo := lo.push (min a b); hi := hi.push (max a b)
        s := xorshift s; x := x.push (randFloat s special)
      let A : IMat := ⟨n, ⟨lo⟩, ⟨hi⟩⟩
      let X := FloatArray.mk x
      let u := Lin.mulXPOut A X
      let v := Lin.mulXPSpec A X
      nCases := nCases + 1
      if u.size != v.size then bad := bad + 1
      else for k in [0:u.size] do
        if !sameBitsOrNaN u[k]! v[k]! then bad := bad + 1
  IO.println s!"mulXP C vs spec: {nCases} cases, {bad} mismatches"
  fails := fails + bad
  -- 2. Exact eigenvalues lie in the enclosures; Hilbert 1..11 is PD; singular certs fail.
  let mut evFails := 0
  let A2 := IMat.ofFn 2 fun i j => ofRat (if i == j then 2 else 1 : Rat)
  if !Lin.eigOK A2 then evFails := evFails + 1
  let g2 := Lin.eigI A2
  if !Lin.eigDisjoint g2 then evFails := evFails + 1
  if !ivContains (g2.getD 0 ⟨0,0⟩) 1 then evFails := evFails + 1
  if !ivContains (g2.getD 1 ⟨0,0⟩) 3 then evFails := evFails + 1
  if !Lin.eigIsPD A2 then evFails := evFails + 1
  let D := IMat.ofFn 4 fun i j => ofRat (if i == j then (i + 1 : Rat) else 0)
  if !Lin.eigOK D then evFails := evFails + 1
  let gD := Lin.eigI D
  for i in [0:4] do
    if !ivContains (gD.getD i ⟨0,0⟩) (i + 1 : Rat) then evFails := evFails + 1
  -- I + J (all-ones): evs 1 (mult 2) and 4.
  let AJ := IMat.ofFn 3 fun i j => ofRat (if i == j then 2 else 1 : Rat)
  if !Lin.eigOK AJ then evFails := evFails + 1
  let gJ := Lin.eigI AJ
  let mut hit1 := 0; let mut hit4 := 0
  for i in [0:3] do
    if ivContains (gJ.getD i ⟨0,0⟩) 1 then hit1 := hit1 + 1
    if ivContains (gJ.getD i ⟨0,0⟩) 4 then hit4 := hit4 + 1
  if hit1 < 2 || hit4 < 1 then evFails := evFails + 1
  let hilb := fun n => IMat.ofFn n fun i j => ofRat (1 / (i + j + 1 : Rat))
  for n in [1:12] do
    if !Lin.eigIsPD (hilb n) then evFails := evFails + 1
  if !Lin.eigOK (hilb 20) then evFails := evFails + 1
  -- a zero "eigenvector matrix" must be rejected
  let Z := FloatArray.ofFn 4 fun _ => (0 : Float)
  if Lin.eigCheck A2 ⟨Z, Z, Z, FloatArray.ofFn 2 fun _ => 1⟩ then evFails := evFails + 1
  -- interval box around [[2,1],[1,2]]
  let B := IMat.ofFn 2 fun i j =>
    let q : Rat := if i == j then 2 else 1
    let r : Rat := 1 / 1000000
    ⟨(q - r : Interval64).lo, (q + r : Interval64).hi⟩
  if !Lin.eigOK B then evFails := evFails + 1
  let gB := Lin.eigI B
  if !ivContains (gB.getD 0 ⟨0,0⟩) 1 then evFails := evFails + 1
  if !ivContains (gB.getD 1 ⟨0,0⟩) 3 then evFails := evFails + 1
  IO.println s!"eigenvalue enclosures (2x2, diagonal, I+J, Hilbert 1..11 PD, H20, rejected X=0, box): {evFails} failures"
  fails := fails + evFails
  return fails


def linTests128 : IO Nat := do
  let mut fails := 0
  -- 1. linOut128 / mulXPOut128: C vs Lean spec, bit-exact.
  let mut s : UInt64 := 0x1234ABCD
  let mut nCases := 0
  let mut bad := 0
  for n in [0, 1, 2, 3, 5, 8] do
    for m in [1, 2] do
      for rep in [0:3] do
        let special := rep % 2 == 1
        let mut lh : Array Float := #[]
        let mut ll : Array Float := #[]
        let mut uh : Array Float := #[]
        let mut ul : Array Float := #[]
        for _ in [0:n*n] do
          s := xorshift s; let a := randFloat s special
          s := xorshift s; let b := randFloat s special
          lh := lh.push (min a b); ll := ll.push 0
          uh := uh.push (max a b); ul := ul.push 0
        let A : IMat128 := ⟨n, ⟨lh⟩, ⟨ll⟩, ⟨uh⟩, ⟨ul⟩⟩
        let mut blh : Array Float := #[]
        let mut bll : Array Float := #[]
        let mut buh : Array Float := #[]
        let mut bul : Array Float := #[]
        for _ in [0:n*m] do
          s := xorshift s; let a := randFloat s special
          s := xorshift s; let b := randFloat s special
          blh := blh.push (min a b); bll := bll.push 0
          buh := buh.push (max a b); bul := bul.push 0
        let B : IRect128 := ⟨n, m, ⟨blh⟩, ⟨bll⟩, ⟨buh⟩, ⟨bul⟩⟩
        let mut sR := s
        let mut Rhi : Array Float := #[]
        let mut Rlo : Array Float := #[]
        for _ in [0:n*n] do
          sR := xorshift sR; Rhi := Rhi.push (randFloat sR special)
          sR := xorshift sR; Rlo := Rlo.push (randFloat sR special)
        let R : DDRect := ⟨n, n, ⟨Rhi⟩, ⟨Rlo⟩⟩
        let mut Xthi : Array Float := #[]
        let mut Xtlo : Array Float := #[]
        for _ in [0:n*m] do
          sR := xorshift sR; Xthi := Xthi.push (randFloat sR special)
          sR := xorshift sR; Xtlo := Xtlo.push (randFloat sR special)
        let Xt : DDRect := ⟨n, m, ⟨Xthi⟩, ⟨Xtlo⟩⟩
        let mut Dv : Array Float := #[]
        for _ in [0:m] do
          sR := xorshift sR; Dv := Dv.push (randFloat sR special)
        s := sR
        let D := FloatArray.mk Dv
        let c := Lin.mkLinCert128 A B
        for (R', Xt', D') in [(R, Xt, D), (c.R, c.Xt, c.D)] do
          let x := Lin.linOut128C A B R' Xt' D'
          let y := Lin.linSpec128 A B R' Xt' D'
          nCases := nCases + 1
          if x.size != y.size then bad := bad + 1
          else for k in [0:x.size] do
            if !sameBitsOrNaN x[k]! y[k]! then bad := bad + 1
  IO.println s!"linOut128C C vs spec: {nCases} cases, {bad} mismatches"
  fails := fails + bad
  -- 2. Hilbert invertibility: binary64 through n=11, double-double through n=20.
  let hilb64 := fun n => IMat.ofFn n fun i j => ofRat (1 / (i + j + 1 : Rat))
  let hilb128 := fun n => Lin.ratMat128 n fun i j => 1 / (i + j + 1 : Rat)
  let mut hFails := 0
  for n in [1:12] do
    if !Lin.solveCheck (hilb64 n) (IRect.eye n) then hFails := hFails + 1
    if !Lin.solveCheck128 (hilb128 n) (IRect128.eye n) then hFails := hFails + 1
  for n in [12:21] do
    if Lin.solveCheck (hilb64 n) (IRect.eye n) then hFails := hFails + 1
    if !Lin.solveCheck128 (hilb128 n) (IRect128.eye n) then hFails := hFails + 1
  IO.println s!"Hilbert solveCheck128 (true 1..20; solveCheck false from 12): {hFails} failures"
  fails := fails + hFails
  return fails

def eigTests128 : IO Nat := do
  let mut fails := 0
  -- 1. mulXPOut128 C vs Lean spec, bit-exact.
  let mut s : UInt64 := 0x1234ABCD
  let mut nCases := 0
  let mut bad := 0
  for n in [0, 1, 2, 3, 5, 8] do
    for rep in [0:3] do
      let special := rep % 2 == 1
      let mut lh : Array Float := #[]
      let mut ll : Array Float := #[]
      let mut uh : Array Float := #[]
      let mut ul : Array Float := #[]
      let mut xh : Array Float := #[]
      let mut xl : Array Float := #[]
      for _ in [0:n*n] do
        s := xorshift s; let a := randFloat s special
        s := xorshift s; let b := randFloat s special
        lh := lh.push (min a b); ll := ll.push 0
        uh := uh.push (max a b); ul := ul.push 0
        s := xorshift s; xh := xh.push (randFloat s special)
        s := xorshift s; xl := xl.push (randFloat s special)
      let A : IMat128 := ⟨n, ⟨lh⟩, ⟨ll⟩, ⟨uh⟩, ⟨ul⟩⟩
      let X : DDRect := ⟨n, n, ⟨xh⟩, ⟨xl⟩⟩
      let u := Lin.mulXPOut128C A X
      let v := Lin.mulXPSpec128 A X
      nCases := nCases + 1
      if u.size != v.size then bad := bad + 1
      else for k in [0:u.size] do
        if !sameBitsOrNaN u[k]! v[k]! then bad := bad + 1
  IO.println s!"mulXPOut128C C vs spec: {nCases} cases, {bad} mismatches"
  fails := fails + bad
  -- 2. Hilbert PD: binary64 through n=11, double-double through n=20.
  let hilb64 := fun n => IMat.ofFn n fun i j => ofRat (1 / (i + j + 1 : Rat))
  let hilb128 := fun n => Lin.ratMat128 n fun i j => 1 / (i + j + 1 : Rat)
  let mut evFails := 0
  for n in [1:12] do
    if !Lin.eigIsPD (hilb64 n) then evFails := evFails + 1
    if !Lin.eigIsPD128 (hilb128 n) then evFails := evFails + 1
  for n in [12:21] do
    if Lin.eigIsPD (hilb64 n) then evFails := evFails + 1
    if !Lin.eigIsPD128 (hilb128 n) then evFails := evFails + 1
  -- rejected zero X
  let A2 := Lin.ratMat128 2 fun i j => if i == j then 2 else 1
  let Z : DDRect := ⟨2, 2, FloatArray.ofFn 4 fun _ => 0, FloatArray.ofFn 4 fun _ => 0⟩
  if Lin.eigCheck128 A2 ⟨Z, Z, Z, FloatArray.ofFn 2 fun _ => 1⟩ then evFails := evFails + 1
  IO.println s!"eigIsPD128 (Hilbert PD 1..20; eigIsPD false from 12; rejected X=0): {evFails} failures"
  fails := fails + evFails
  return fails

/-- Random flat array (special values when `special`); returns the new seed. -/
def rndArr (s0 : UInt64) (len : Nat) (special : Bool) (scale : Float := 1) : UInt64 × FloatArray := Id.run do
  let mut s := s0
  let mut v : Array Float := #[]
  for _ in [0:len] do
    s := xorshift s; v := v.push (scale * randFloat s special)
  return (s, FloatArray.mk v)

/-- Opt-in GPU path (`Interval64.LinGpu`, `LinGpu128`): GPU kernel vs C kernel vs Lean spec,
    bit-exact, and the GPU checks agree with the CPU checks. Without a usable GPU the GPU entry
    points run the CPU kernel, and the comparisons still run. -/
def gpuTests : IO Nat := do
  let st ← Lin.gpuStatus
  IO.println s!"GPU path: {st}"
  let mut fails := 0
  let mut s : UInt64 := 0x6A09E667
  let mut nCases := 0
  let mut bad := 0
  let mut used := 0
  -- 1. binary64: linOutGpu / mulXPOutGpu vs linOut / mulXPOut (C) vs the spec.
  for n in [0, 1, 2, 3, 5, 8, 13, 40] do
    for m in [1, 3, n] do
      for rep in [0:4] do
        let special := rep % 2 == 1
        let (s1, a) := rndArr s (n*n) special
        let (s2, b) := rndArr s1 (n*n) special
        let A : IMat := ⟨n, FloatArray.ofFn (n*n) fun k => min (fget a k) (fget b k),
                            FloatArray.ofFn (n*n) fun k => max (fget a k) (fget b k)⟩
        let (s3, c) := rndArr s2 (n*m) special
        let (s4, d) := rndArr s3 (n*m) special
        let B : IRect := ⟨n, m, FloatArray.ofFn (n*m) fun k => min (fget c k) (fget d k),
                               FloatArray.ofFn (n*m) fun k => max (fget c k) (fget d k)⟩
        let (s5, R) := rndArr s4 (n*n) special
        let (s6, Xt) := rndArr s5 (n*m) special
        let (s7, D) := rndArr s6 m special
        let (s8, X) := rndArr s7 (n*n) special
        s := s8
        let cert := Lin.mkLinCertGpu A B
        for (R', Xt', D') in [(R, Xt, D), (cert.R, cert.Xt, cert.D)] do
          let g := Lin.linOutGpu A B R' Xt' D'
          if ← Lin.gpuLastUsed then used := used + 1
          let x := Lin.linOut A B R' Xt' D'
          let y := if n ≤ 13 then Lin.linSpec A B R' Xt' D' else x
          nCases := nCases + 1
          if g.size != x.size || g.size != y.size then bad := bad + 1
          else for k in [0:g.size] do
            if !sameBitsOrNaN g[k]! x[k]! || !sameBitsOrNaN g[k]! y[k]! then bad := bad + 1
        let g := Lin.mulXPOutGpu A X
        if ← Lin.gpuLastUsed then used := used + 1
        let x := Lin.mulXPOut A X
        let y := if n ≤ 13 then Lin.mulXPSpec A X else x
        nCases := nCases + 1
        if g.size != x.size || g.size != y.size then bad := bad + 1
        else for k in [0:g.size] do
          if !sameBitsOrNaN g[k]! x[k]! || !sameBitsOrNaN g[k]! y[k]! then bad := bad + 1
  IO.println s!"linOutGpu / mulXPOutGpu vs C vs spec: {nCases} cases ({used} ran on the GPU), {bad} mismatches"
  fails := fails + bad
  -- 2. double-double: linOut128Gpu / mulXPOut128Gpu vs C vs the spec.
  let mut nCases2 := 0
  let mut bad2 := 0
  let mut used2 := 0
  for n in [0, 1, 2, 3, 5, 8, 24] do
    for m in [1, 2, n] do
      for rep in [0:3] do
        let special := rep % 2 == 1
        let (s1, a) := rndArr s (n*n) special
        let (s2, b) := rndArr s1 (n*n) special
        let (s3, al) := rndArr s2 (n*n) special (2.0 ^ (-60 : Float))
        let A : IMat128 := ⟨n, FloatArray.ofFn (n*n) fun k => min (fget a k) (fget b k), al,
                               FloatArray.ofFn (n*n) fun k => max (fget a k) (fget b k), al⟩
        let (s4, c) := rndArr s3 (n*m) special
        let (s5, d) := rndArr s4 (n*m) special
        let B : IRect128 := ⟨n, m, FloatArray.ofFn (n*m) fun k => min (fget c k) (fget d k),
                                 FloatArray.ofFn (n*m) fun _ => 0,
                                 FloatArray.ofFn (n*m) fun k => max (fget c k) (fget d k),
                                 FloatArray.ofFn (n*m) fun _ => 0⟩
        let (s6, Rh) := rndArr s5 (n*n) special
        let (s7, Rl) := rndArr s6 (n*n) special (2.0 ^ (-58 : Float))
        let (s8, Xh) := rndArr s7 (n*m) special
        let (s9, Xl) := rndArr s8 (n*m) special (2.0 ^ (-58 : Float))
        let (s10, D) := rndArr s9 m special
        s := s10
        let R : DDRect := ⟨n, n, Rh, Rl⟩
        let Xt : DDRect := ⟨n, m, Xh, Xl⟩
        let cert := Lin.mkLinCert128Gpu A B
        for (R', Xt', D') in [(R, Xt, D), (cert.R, cert.Xt, cert.D)] do
          let g := Lin.linOut128Gpu A B R' Xt' D'
          if ← Lin.gpuLastUsed then used2 := used2 + 1
          let x := Lin.linOut128C A B R' Xt' D'
          let y := if n ≤ 8 then Lin.linSpec128 A B R' Xt' D' else x
          nCases2 := nCases2 + 1
          if g.size != x.size || g.size != y.size then bad2 := bad2 + 1
          else for k in [0:g.size] do
            if !sameBitsOrNaN g[k]! x[k]! || !sameBitsOrNaN g[k]! y[k]! then bad2 := bad2 + 1
        let XX : DDRect := ⟨n, n, Rh, Rl⟩
        let g := Lin.mulXPOut128Gpu A XX
        if ← Lin.gpuLastUsed then used2 := used2 + 1
        let x := Lin.mulXPOut128C A XX
        let y := if n ≤ 8 then Lin.mulXPSpec128 A XX else x
        nCases2 := nCases2 + 1
        if g.size != x.size || g.size != y.size then bad2 := bad2 + 1
        else for k in [0:g.size] do
          if !sameBitsOrNaN g[k]! x[k]! || !sameBitsOrNaN g[k]! y[k]! then bad2 := bad2 + 1
  IO.println s!"linOut128Gpu / mulXPOut128Gpu vs C vs spec: {nCases2} cases ({used2} ran on the GPU), {bad2} mismatches"
  fails := fails + bad2
  -- 3. The GPU checks give the CPU answers (Hilbert, random symmetric).
  let hilb64 := fun n => IMat.ofFn n fun i j => ofRat (1 / (i + j + 1 : Rat))
  let hilb128 := fun n => Lin.ratMat128 n fun i j => 1 / (i + j + 1 : Rat)
  let mut hFails := 0
  for n in [1:15] do
    if Lin.solveCheckGpu (hilb64 n) (IRect.eye n) != Lin.solveCheck (hilb64 n) (IRect.eye n) then
      hFails := hFails + 1
    if Lin.eigIsPDGpu (hilb64 n) != Lin.eigIsPD (hilb64 n) then hFails := hFails + 1
  for n in [1:24] do
    let ok := Lin.solveCheck128Gpu (hilb128 n) (IRect128.eye n)
    if ok != decide (n ≤ 22) then hFails := hFails + 1
  for n in [10, 20, 21, 22] do
    if Lin.eigIsPD128Gpu (hilb128 n) != decide (n ≤ 21) then hFails := hFails + 1
  for n in [5, 30, 60] do
    let (s1, a) := rndArr s (n*n) false
    s := s1
    let A := IMat.ofFn n fun i j =>
      let v := fget a (min i j * n + max i j) + (if i == j then 4 else 0)
      ⟨v, v⟩
    if Lin.eigOKGpu A != Lin.eigOK A then hFails := hFails + 1
    if !Lin.eigOKGpu A then hFails := hFails + 1
    let gs := Lin.eigIGpu A
    let gc := Lin.eigI A
    for i in [0:n] do
      -- same checks, possibly different (untrusted) certificates: both must be valid enclosures
      if (gs.getD i ⟨0, 0⟩).lo.isNaN || (gc.getD i ⟨0, 0⟩).lo.isNaN then hFails := hFails + 1
  IO.println s!"GPU checks vs CPU checks (Hilbert 1..14 solve/PD, solveCheck128Gpu 1..23, eigIsPD128Gpu, random symmetric): {hFails} failures"
  fails := fails + hFails
  return fails

/-- GPU paths of `Interval64.LinGpu2` (counting, singular values, nonsymmetric, least squares):
    the new kernels (`countRowsOutGpu`, `gramOutGpu`, untrusted `tightDataOutGpu`) vs their Lean
    specifications bit for bit (random, special values, short / padded arrays), and every GPU
    check / search against its CPU counterpart. Without a GPU the multithreaded C kernels run. -/
def gpu2Tests : IO Nat := do
  let mut s : UInt64 := 0x3C6EF372
  let mut nCases := 0
  let mut bad := 0
  let mut used := 0
  let mut entries := 0
  let same (g y : FloatArray) : Bool :=
    g.size == y.size && (List.range g.size).all fun k => sameBitsOrNaN g[k]! y[k]!
  -- 1. kernels vs specifications
  for n in [0, 1, 2, 3, 5, 8, 13, 30] do
    for rep in [0:4] do
      let special := rep % 2 == 1
      let short := rep == 3   -- arrays shorter than the spec reads (read as 0)
      let cols := if rep == 2 then n + 1 else n
      let len := if short then n * cols / 2 else n * cols
      let (s1, a) := rndArr s len special
      let (s2, b) := rndArr s1 len special
      let (s3, c) := rndArr s2 len special
      let (s4, d) := rndArr s3 len special
      let M : IRect := ⟨n, cols, FloatArray.ofFn len fun k => min (fget a k) (fget b k),
                                 FloatArray.ofFn len fun k => max (fget a k) (fget b k)⟩
      let G : IRect := ⟨n, cols, FloatArray.ofFn len fun k => min (fget c k) (fget d k),
                                 FloatArray.ofFn len fun k => max (fget c k) (fget d k)⟩
      let cd : Lin.CongrData := ⟨n, M, G⟩
      for Q in [1, 2, 5] do
        let (s5, ql) := rndArr s4 Q special
        let (s6, qh) := rndArr s5 Q special
        let (s7, D) := rndArr s6 (if short then Q * n / 2 else Q * n) special
        s := s7
        let qlo := FloatArray.ofFn Q fun t => min (fget ql t) (fget qh t)
        let qhi := FloatArray.ofFn Q fun t => max (fget ql t) (fget qh t)
        let g := Lin.countRowsOutGpu cd Q qlo qhi D
        if ← Lin.gpuLastUsed then used := used + 1
        nCases := nCases + 1; entries := entries + g.size
        if !same g (Lin.countRowsSpec cd Q qlo qhi D) then bad := bad + 1
      let (s5, ql) := rndArr s n special
      let (s6, qh) := rndArr s5 n special
      s := s6
      let qlo := FloatArray.ofFn n fun t => min (fget ql t) (fget qh t)
      let qhi := FloatArray.ofFn n fun t => max (fget ql t) (fget qh t)
      let g := Lin.tightDataOutGpu cd qlo qhi
      if ← Lin.gpuLastUsed then used := used + 1
      nCases := nCases + 1; entries := entries + g.size
      if !same g (Lin.tightDataSpec cd qlo qhi) then bad := bad + 1
      for m in [0, 1, n, 2 * n + 3] do
        let len := if short then m * n / 2 else m * n
        let (s7, e) := rndArr s len special
        let (s8, f) := rndArr s7 len special
        s := s8
        let A : IRect := ⟨m, n, FloatArray.ofFn len fun k => min (fget e k) (fget f k),
                                FloatArray.ofFn len fun k => max (fget e k) (fget f k)⟩
        let g := Lin.gramOutGpu A
        if ← Lin.gpuLastUsed then used := used + 1
        nCases := nCases + 1; entries := entries + g.size
        if !same g (Lin.gramSpec A) then bad := bad + 1
  IO.println s!"countRowsOutGpu / tightDataOutGpu / gramOutGpu vs spec: {nCases} cases ({used} ran on the GPU), {entries} entries, {bad} mismatches"
  let mut fails := bad
  -- 2. GPU checks and searches vs CPU
  let hilb := fun n => IMat.ofFn n fun i j => ofRat (1 / (i + j + 1 : Rat))
  let mut hf := 0
  let mut nChk := 0
  let mkSym := fun (n : Nat) (a : FloatArray) (r : Float) => IMat.ofFn n fun i j =>
    let v := fget a (min i j * n + max i j) + (if i == j then (i.toFloat - n.toFloat / 2) else 0)
    (⟨v - r, v + r⟩ : Interval64)
  let mkGen := fun (n : Nat) (a : FloatArray) (r : Float) => IMat.ofFn n fun i j =>
    let v := fget a (i * n + j) / 64 + (if i == j then -(1 + i.toFloat / 4) else 0)
    (⟨v - r, v + r⟩ : Interval64)
  let nanM := fun (A : IMat) => ({ A with lo := A.lo.set! 1 (0.0 / 0.0) } : IMat)
  for n in [1, 2, 4, 7, 12, 25] do
    for r in [0, 1e-9] do
      let (s1, a) := rndArr s (n * n) false
      s := s1
      for A in [mkSym n a r, hilb n, nanM (mkSym n a r)] do
        let X := Lin.eigX A
        let mu := Lin.eigMu A
        let ts := Lin.sepPoints A.n mu
        let qs : List Lin.CountQ := (Lin.sepQueries A.n ts) ++ [(0, Lin.onesF n, 1), (1/3, Lin.onesF n, n)]
        nChk := nChk + 8
        if Lin.countsOKGpu A X qs != Lin.countsOK A X qs then hf := hf + 1
        if Lin.eigSeparatedGpu A != Lin.eigSeparated A then hf := hf + 1
        if Lin.eigBndsGpu A != Lin.eigBnds A then hf := hf + 1
        if Lin.eigCountInGpu A (-1/2) 3 2 != Lin.eigCountIn A (-1/2) 3 2 then hf := hf + 1
        if Lin.eigMinGtGpu A (-1) != Lin.eigMinGt A (-1) then hf := hf + 1
        if Lin.eigMaxLtGpu A 5 != Lin.eigMaxLt A 5 then hf := hf + 1
        if Lin.eigCountPDGpu A != Lin.eigCountPD A then hf := hf + 1
        let ev := Lin.mkEigVec A 0
        if Lin.eigVecCertOKGpu A X ev != Lin.eigVecCertOK A X ev then hf := hf + 1
        -- singular values and nonsymmetric eigenvalues on general matrices
        let (s2, g) := rndArr s (n * n) false
        s := s2
        for B in [mkGen n g r, hilb n, nanM (mkGen n g r)] do
          nChk := nChk + 9
          if Lin.svBoundsGpu B != Lin.svBounds B then hf := hf + 1
          if Lin.svMinGtGpu B (1/1000) != Lin.svMinGt B (1/1000) then hf := hf + 1
          if Lin.svMaxLtGpu B 4 != Lin.svMaxLt B 4 then hf := hf + 1
          if Lin.cond2LeGpu B (1/1000) 4 4000 != Lin.cond2Le B (1/1000) 4 4000 then hf := hf + 1
          let c := Lin.mkNsCert B
          if Lin.nsCheckGpu B c != Lin.nsCheck B c then hf := hf + 1
          if !same (Lin.nsOutGpu B c) (Lin.nsOut B c) then hf := hf + 1
          if Lin.nsOKGpu B != Lin.nsOK B then hf := hf + 1
          if Lin.hurwitzCheckGpu B != Lin.hurwitzCheck B then hf := hf + 1
          if Lin.schurCheckGpu B != Lin.schurCheck B then hf := hf + 1
  -- least squares, minimum norm, σ_min (rectangular, incl. ill-conditioned Vandermonde)
  for (m, n) in [(3, 2), (8, 3), (20, 5), (40, 12)] do
    for r in [0, 1e-9] do
      let (s1, a) := rndArr s (m * n) false
      s := s1
      let A : IRect := IRect.ofFn m n fun i j => let v := fget a (i * n + j) / 64; ⟨v - r, v + r⟩
      let V : IRect := IRect.ofFn m n fun i j =>
        let x := (i.toFloat + 1) / m.toFloat; let v := x ^ j.toFloat; ⟨v - r, v + r⟩
      let b : IRect := IRect.ofFn m 1 fun i _ => ⟨i.toFloat - r, i.toFloat + r⟩
      for A in [A, V, { A with lo := A.lo.set! 0 (0.0 / 0.0) }] do
        nChk := nChk + 7
        let c := Lin.lsqCert 1 A (Lin.lsRhs A.rows A.cols b)
        if Lin.lsqCheckGpu 1 A b c.R c.Xt c.D != Lin.lsqCheck 1 A b c.R c.Xt c.D then hf := hf + 1
        if (Lin.lsqSolveGpu A b).ok != (Lin.lsqSolve A b).ok then hf := hf + 1
        if (Lin.mnSolveGpu A.transpose b).ok != (Lin.mnSolve A.transpose b).ok then hf := hf + 1
        if Lin.fullColRankCheckGpu A != Lin.fullColRankCheck A then hf := hf + 1
        if Lin.sigMinGtGpu A (1/100) != Lin.sigMinGt A (1/100) then hf := hf + 1
        if Lin.sigMinGtTGpu A.transpose (1/100) != Lin.sigMinGtT A.transpose (1/100) then hf := hf + 1
        let gi := Lin.gramIGpu A
        let gc := Lin.gramI A
        if gi.n != gc.n || !same gi.lo gc.lo || !same gi.hi gc.hi then hf := hf + 1
  IO.println s!"GPU checks vs CPU checks (counting, eigBnds, svBounds, nonsymmetric, least squares; random, Hilbert, Vandermonde, NaN): {nChk} comparisons, {hf} failures"
  fails := fails + hf
  return fails

/-! ## Least squares / minimum norm (`Interval64.Lin`, `LinLsq`, `LinLsq128`)

No new C kernel: the trusted check is `linCheck` / `linCheck128` on the augmented system, whose
C-vs-Lean agreement is tested in `linTests` / `linTests128`. Here: exact-rational reference
(normal equations over `ℚ`), certificate rejection, rank deficiency, 64 vs 128 bit, `σ_min`. -/

def ratTr (A : Array (Array Rat)) (m n : Nat) : Array (Array Rat) :=
  (Array.range n).map fun j => (Array.range m).map fun i => A[i]![j]!

def ratMul (A B : Array (Array Rat)) (m k n : Nat) : Array (Array Rat) :=
  (Array.range m).map fun i => (Array.range n).map fun j =>
    (List.range k).foldl (fun acc l => acc + A[i]![l]! * B[l]![j]!) 0

def inEnc (e : Interval64) (q : Rat) : Bool :=
  match Spec.bitsToRat? e.lo.toBits, Spec.bitsToRat? e.hi.toBits with
  | some l, some h => l ≤ q && q ≤ h
  | _, _ => false

def encW (e : Interval64) : Float := e.hi - e.lo

/-- Exact least squares `(x, r)` of `A x ≈ b` via the normal equations; `none` if rank-deficient. -/
def exactLsq (A : Array (Array Rat)) (b : Array Rat) (m n : Nat) :
    Option (Array Rat × Array Rat) :=
  let At := ratTr A m n
  let bc : Array (Array Rat) := b.map fun v => #[v]
  match ratSolve n 1 (ratMul At A n m n) (ratMul At bc n m 1) with
  | none => none
  | some x =>
    let xv := x.map fun r => r[0]!
    let Ax := ratMul A x m n 1
    some (xv, (Array.range m).map fun i => b[i]! - Ax[i]![0]!)

/-- Exact minimum-norm solution `Aᵀ (A Aᵀ)⁻¹ b` (`m < n`); `none` if rank-deficient. -/
def exactMn (A : Array (Array Rat)) (b : Array Rat) (m n : Nat) : Option (Array Rat) :=
  let At := ratTr A m n
  let bc : Array (Array Rat) := b.map fun v => #[v]
  match ratSolve m 1 (ratMul A At m n m) bc with
  | none => none
  | some y => some ((ratMul At y n m 1).map fun r => r[0]!)

def lsqTests : IO Nat := do
  let mut fails := 0
  let mut s : UInt64 := 0x51ED270B
  let rv : UInt64 → Rat := fun s => (Rat.ofInt ((s % 25).toNat : Int) - 12) / 4
  -- 1. random point systems vs exact rational reference (64-bit and 128-bit)
  let mut nLs := 0; let mut nMn := 0; let mut bad := 0; let mut singular := 0
  let mut bad128 := 0; let mut n128 := 0; let mut wider := 0
  for (m, n) in [(3, 2), (5, 3), (8, 4), (12, 6), (20, 5), (30, 10), (40, 12)] do
    for _ in [0:8] do
      let mut A : Array (Array Rat) := #[]
      for _ in [0:m] do
        let mut row : Array Rat := #[]
        for _ in [0:n] do
          s := xorshift s; row := row.push (rv s)
        A := A.push row
      let mut b : Array Rat := #[]
      for _ in [0:m] do
        s := xorshift s; b := b.push (rv s)
      let AI := Lin.ratRect m n fun i j => A[i]![j]!
      let bI := Lin.ratRect m 1 fun i _ => b[i]!
      match exactLsq A b m n with
      | none =>
        singular := singular + 1
        if (Lin.lsqSolve AI bI).ok || Lin.fullColRankCheck AI then bad := bad + 1
      | some (x, r) =>
        nLs := nLs + 1
        let res := Lin.lsqSolve AI bI
        if !res.ok then bad := bad + 1
        else
          for j in [0:n] do
            if !inEnc (res.x.getD j ⟨0, 0⟩) x[j]! then bad := bad + 1
          for i in [0:m] do
            if !inEnc (res.r.getD i ⟨0, 0⟩) r[i]! then bad := bad + 1
        let r128 := Lin.lsqSolve128 (IRect128.ofIRect AI) (IRect128.ofIRect bI)
        n128 := n128 + 1
        if !r128.ok then bad128 := bad128 + 1
        else
          for j in [0:n] do
            let e := r128.x.getD j ⟨0, 0⟩
            if !inEnc e x[j]! then bad128 := bad128 + 1
            if res.ok && encW e > encW (res.x.getD j ⟨0, 0⟩) then wider := wider + 1
        -- rank check
        if !Lin.fullColRankCheck AI then bad := bad + 1
      -- minimum norm for the wide matrix Aᵀ (n × m, n < m is false here, so use rows = n < m)
      let W := ratTr A m n    -- n × m, wide
      let bw : Array Rat := b.extract 0 n
      let WI := Lin.ratRect n m fun i j => W[i]![j]!
      let bwI := Lin.ratRect n 1 fun i _ => bw[i]!
      match exactMn W bw n m with
      | none =>
        singular := singular + 1
        if (Lin.mnSolve WI bwI).ok || Lin.fullRowRankCheck WI then bad := bad + 1
      | some z =>
        nMn := nMn + 1
        let res := Lin.mnSolve WI bwI
        if !res.ok then bad := bad + 1
        else
          for j in [0:m] do
            if !inEnc (res.x.getD j ⟨0, 0⟩) z[j]! then bad := bad + 1
        let r128 := Lin.mnSolve128 (IRect128.ofIRect WI) (IRect128.ofIRect bwI)
        n128 := n128 + 1
        if !r128.ok then bad128 := bad128 + 1
        else
          for j in [0:m] do
            if !inEnc (r128.x.getD j ⟨0, 0⟩) z[j]! then bad128 := bad128 + 1
        if !Lin.fullRowRankCheck WI then bad := bad + 1
  IO.println s!"lsq/mn point systems vs exact ℚ: {nLs} LS + {nMn} MN ({singular} singular), {bad} failures; 128-bit {n128} cases {bad128} failures, {wider} wider-than-64"
  fails := fails + bad + bad128 + wider
  -- 2. interval boxes: every sampled point matrix inside the box has its exact solution enclosed
  let mut nBox := 0; let mut nSamp := 0; let mut badB := 0; let mut uncert := 0
  for (m, n) in [(4, 2), (8, 3), (15, 5), (25, 8)] do
    for _ in [0:6] do
      let mut A : Array (Array Rat) := #[]
      for _ in [0:m] do
        let mut row : Array Rat := #[]
        for _ in [0:n] do
          s := xorshift s; row := row.push (rv s)
        A := A.push row
      let mut b : Array Rat := #[]
      for _ in [0:m] do
        s := xorshift s; b := b.push (rv s)
      let rad : Rat := 1 / 64
      let ABox := IRect.ofFn m n fun i j => (⟨(Float.ofInt ((A[i]![j]! * 4).num) / 4) - 1 / 64,
                                              (Float.ofInt ((A[i]![j]! * 4).num) / 4) + 1 / 64⟩ : Interval64)
      let bBox := IRect.ofFn m 1 fun i _ => (⟨(Float.ofInt ((b[i]! * 4).num) / 4) - 1 / 8,
                                              (Float.ofInt ((b[i]! * 4).num) / 4) + 1 / 8⟩ : Interval64)
      let res := Lin.lsqSolve ABox bBox
      if !res.ok then uncert := uncert + 1
      else
        nBox := nBox + 1
        for _ in [0:5] do
          let mut Ap : Array (Array Rat) := #[]
          for i in [0:m] do
            let mut row : Array Rat := #[]
            for j in [0:n] do
              s := xorshift s; row := row.push (A[i]![j]! + (Rat.ofInt ((s % 9).toNat : Int) - 4) / 256)
            Ap := Ap.push row
          let mut bp : Array Rat := #[]
          for i in [0:m] do
            s := xorshift s; bp := bp.push (b[i]! + (Rat.ofInt ((s % 9).toNat : Int) - 4) / 32)
          match exactLsq Ap bp m n with
          | none => badB := badB + 1   -- certified full rank contradicted
          | some (x, r) =>
            nSamp := nSamp + 1
            for j in [0:n] do
              if !inEnc (res.x.getD j ⟨0, 0⟩) x[j]! then badB := badB + 1
            for i in [0:m] do
              if !inEnc (res.r.getD i ⟨0, 0⟩) r[i]! then badB := badB + 1
  IO.println s!"lsq interval boxes: {nBox} certified ({uncert} uncertified), {nSamp} samples, {badB} failures"
  fails := fails + badB + (if nBox < 12 then 1 else 0)
  -- 3. rejection of bad certificates / bad scales
  let A3 := Lin.ratRect 6 3 fun i j => (Rat.ofInt (((i + 1) ^ j : Nat) : Int)) / 2
  let b3 := Lin.ratRect 6 1 fun i _ => (Rat.ofInt (i : Int)) - 2
  let alpha := Lin.chooseAlpha A3
  let c := Lin.lsqCert alpha A3 (Lin.lsRhs 6 3 b3)
  let good := Lin.lsqCheck alpha A3 b3 c.R c.Xt c.D
  let nn := (6 + 3) * (6 + 3)
  let zerosN := FloatArray.ofFn nn fun _ => 0
  let rej : List (String × Bool) := [
    ("alpha = 0", Lin.lsqCheck 0 A3 b3 c.R c.Xt c.D),
    ("alpha = NaN", Lin.lsqCheck (0.0 / 0.0) A3 b3 c.R c.Xt c.D),
    ("alpha = inf", Lin.lsqCheck (1.0 / 0.0) A3 b3 c.R c.Xt c.D),
    ("alpha = -1", Lin.lsqCheck (-1) A3 b3 c.R c.Xt c.D),
    ("R = 0", Lin.lsqCheck alpha A3 b3 zerosN c.Xt c.D),
    ("R scaled 1.5", Lin.lsqCheck alpha A3 b3 (FloatArray.ofFn nn fun k => 1.5 * fget c.R k) c.Xt c.D),
    ("R NaN", Lin.lsqCheck alpha A3 b3 (FloatArray.ofFn nn fun k => if k == 4 then 0.0 / 0.0 else fget c.R k) c.Xt c.D)]
  let mut badRej := 0
  for (nm, v) in rej do
    if v then
      badRej := badRej + 1
      IO.println s!"  ACCEPTED bad certificate: {nm}"
  if !good then badRej := badRej + 1
  -- rank-deficient inputs
  let dup := Lin.ratRect 6 3 fun i j => if j == 2 then (Rat.ofInt ((i * 3 + 1 : Nat) : Int)) / 2 else (Rat.ofInt ((i * 3 + j * j + 1 : Nat) : Int)) / 2
  let wideDef := Lin.ratRect 2 4 fun i j => if i == 1 then (Rat.ofInt (j : Int)) else (Rat.ofInt (2 * j : Int))
  let boxDef : IRect := IRect.ofFn 4 2 fun i j =>
    let v : Float := if j == 0 then Float.ofNat (i + 1) else Float.ofNat (i + 1) + (if i == 0 then 1.0 / 128 else 0)
    ⟨v - 1.0 / 64, v + 1.0 / 64⟩   -- contains the rank-1 matrix (i+1, i+1)
  let defRej := [
    ("dup column LS", (Lin.lsqSolve dup b3).ok || Lin.fullColRankCheck dup),
    ("dup row MN", (Lin.mnSolve wideDef (Lin.ratRect 2 1 fun _ _ => 1)).ok || Lin.fullRowRankCheck wideDef),
    ("box containing rank-1", Lin.fullColRankCheck boxDef || (Lin.lsqSolve boxDef (Lin.ratRect 4 1 fun _ _ => 1)).ok),
    ("sigMinGt rank-deficient", Lin.sigMinGt dup (1 / 1000000))]
  for (nm, v) in defRej do
    if v then
      badRej := badRej + 1
      IO.println s!"  ACCEPTED rank-deficient input: {nm}"
  IO.println s!"bad-certificate / rank-deficient rejection: {badRej} failures"
  fails := fails + badRej
  -- 4. sigma_min bound vs sampled Rayleigh quotients (exact rational), and a known case
  let D := Lin.ratRect 3 2 fun i j => if i == j then (if i == 0 then 3 else 4) else 0
  let Dw := Lin.ratRect 2 3 fun i j => if i == j then (if i == 0 then 3 else 4) else 0
  let mut badS := 0
  if !(Lin.sigMinGt D (29 / 10)) || Lin.sigMinGt D (31 / 10) then badS := badS + 1
  if !(Lin.sigMinGtT Dw (29 / 10)) || Lin.sigMinGtT Dw (31 / 10) then badS := badS + 1
  let mut nS := 0
  for (m, n) in [(5, 3), (10, 4), (20, 6)] do
    for _ in [0:6] do
      let mut A : Array (Array Rat) := #[]
      for _ in [0:m] do
        let mut row : Array Rat := #[]
        for _ in [0:n] do
          s := xorshift s; row := row.push (rv s)
        A := A.push row
      let AI := Lin.ratRect m n fun i j => A[i]![j]!
      -- largest certified s among powers of two
      let mut sv : Rat := 1 / 4096
      for k in [0:14] do
        let t : Rat := (1 : Rat) / (2 : Rat) ^ (13 - k)
        if Lin.sigMinGt AI t then sv := t; break
      if !(Lin.sigMinGt AI sv) then continue
      nS := nS + 1
      for _ in [0:40] do
        let mut v : Array Rat := #[]
        for _ in [0:n] do
          s := xorshift s; v := v.push (rv s)
        if v.all (· == 0) then continue
        let Av := ratMul A (v.map fun q => #[q]) m n 1
        let nAv := (Av.toList.map fun r => r[0]! * r[0]!).foldl (· + ·) 0
        let nv := (v.toList.map fun q => q * q).foldl (· + ·) 0
        if sv * sv * nv > nAv then badS := badS + 1
  IO.println s!"sigMinGt: {nS} random matrices, {badS} failures"
  fails := fails + badS
  return fails

/-- `v ∈ e` for a rational `v` (exact endpoint comparison). -/
def ratIn (e : Interval64) (v : Rat) : Bool :=
  match Spec.bitsToRat? e.lo.toBits, Spec.bitsToRat? e.hi.toBits with
  | some a, some b => decide (a ≤ v) && decide (v ≤ b)
  | _, _ => false

def expmTests : IO Nat := do
  let mut fails := 0
  -- 1. mulII (interval × interval product): C vs Lean spec, bit-exact, incl. size mismatch.
  let mut s : UInt64 := 0xE59E59
  let mut nCases := 0
  let mut bad := 0
  for n in [0, 1, 2, 3, 5, 8, 13, 31, 150] do
    for rep in [0:(if n > 100 then 1 else 4)] do
      let special := rep % 2 == 1
      let qn := if rep == 2 then n + 1 else if rep == 3 && n > 0 then n - 1 else n
      let mk (m : Nat) (s0 : UInt64) : IMat × UInt64 := Id.run do
        let mut s := s0
        let mut lo : Array Float := #[]
        let mut hi : Array Float := #[]
        for _ in [0:m*m] do
          s := xorshift s; let a := randFloat s special
          s := xorshift s; let b := randFloat s special
          lo := lo.push (min a b); hi := hi.push (max a b)
        return (⟨m, ⟨lo⟩, ⟨hi⟩⟩, s)
      let (P, s1) := mk n s
      let (Q, s2) := mk qn s1
      s := s2
      let u := Lin.mulIIOut P Q
      let v := Lin.mulIISpec P Q
      nCases := nCases + 1
      if u.size != v.size then bad := bad + 1
      else for k in [0:u.size] do
        if !sameBitsOrNaN u[k]! v[k]! then bad := bad + 1
  IO.println s!"mulII C vs spec: {nCases} cases, {bad} mismatches"
  fails := fails + bad
  -- 2. exact cases: exp 0 = I; nilpotent N: exp N = I + N + N²/2; box containing N.
  let mut ex := 0
  let Z := IMat.ofFn 3 fun _ _ => ⟨0, 0⟩
  match Lin.expm? Z with
  | some (_, _, _, E) =>
    for i in [0:3] do for j in [0:3] do
      let e := E.get i j
      let v : Rat := if i == j then 1 else 0
      if !ratIn e v then ex := ex + 1
  | none => ex := ex + 1
  let nq : List (List Rat) := [[0, 1, 2], [0, 0, 3], [0, 0, 0]]
  let ev : List (List Rat) := [[1, 1, 7/2], [0, 1, 3], [0, 0, 1]]
  let N := Lin.ratMat 3 fun i j => (nq.getD i []).getD j 0
  let NB := Lin.boxMat 3 (fun i j => (nq.getD i []).getD j 0 - 1/1000)
    (fun i j => (nq.getD i []).getD j 0 + 1/1000)
  for M in [N, NB] do
    match Lin.expm? M with
    | some (_, _, _, E) =>
      for i in [0:3] do for j in [0:3] do
        let e := E.get i j
        let v := (ev.getD i []).getD j 0
        if !ratIn e v then ex := ex + 1
    | none => ex := ex + 1
  -- 3. the check rejects a too-small norm bound and N = 0.
  if Lin.expmCheck N 0 20 (1/100) then ex := ex + 1
  if Lin.expmCheck N 5 0 1 then ex := ex + 1
  if !Lin.expmCheck N 5 20 1 then ex := ex + 1
  IO.println s!"expm exact / rejection cases: {ex} failures"
  fails := fails + ex
  return fails

/-- Random CSR matrix. `mode`: 0 random pattern, 1 tridiagonal, 2 lower triangular (diagonal
    last), 3 upper triangular (diagonal first), 4 malformed layout (garbage rowPtr / colIdx,
    duplicate / unsorted / out-of-range columns, short arrays). -/
def spGen (s0 : UInt64) (nr nc mode : Nat) (special : Bool) : ISparse × UInt64 := Id.run do
  let mut s := s0
  let mut rp : Array Nat := #[0]
  let mut ci : Array Nat := #[]
  let mut lo : Array Float := #[]
  let mut hi : Array Float := #[]
  if mode == 4 then
    for _ in [0:nr + 1 + (s % 3).toNat] do
      s := xorshift s; rp := rp.push ((s >>> 7).toNat % (2 * nr + 3))
    let len := (s % (4 * nr + 5).toUInt64).toNat
    for _ in [0:len] do
      s := xorshift s; ci := ci.push ((s >>> 9).toNat % (nc + 3))
    s := xorshift s
    let vl := (s >>> 5).toNat % (len + 4)
    for _ in [0:vl] do
      s := xorshift s; let a := randFloat s special
      s := xorshift s; let b := randFloat s special
      lo := lo.push (min a b); hi := hi.push (max a b)
    return (⟨nr, nc, rp, ci, ⟨lo⟩, ⟨hi⟩⟩, s)
  for i in [0:nr] do
    for j in [0:nc] do
      s := xorshift s
      let keep : Bool := match mode with
        | 0 => decide (s % 10 < 3)
        | 1 => decide (j + 1 ≥ i) && decide (j ≤ i + 1)
        | 2 => decide (j ≤ i) && (j == i || decide (s % 10 < 4))
        | _ => decide (j ≥ i) && (j == i || decide (s % 10 < 4))
      if keep then
        s := xorshift s; let a := randFloat s special
        s := xorshift s; let b := randFloat s special
        let (a, b) := if (mode == 2 || mode == 3 || mode == 1) && i == j && !special then
          (min a b + 8, max a b + 8) else (min a b, max a b)
        ci := ci.push j; lo := lo.push a; hi := hi.push b
    rp := rp.push ci.size
  return (⟨nr, nc, rp, ci, ⟨lo⟩, ⟨hi⟩⟩, s)

def rectGen (s0 : UInt64) (r c extra : Nat) (special : Bool) : IRect × UInt64 := Id.run do
  let mut s := s0
  let mut lo : Array Float := #[]
  let mut hi : Array Float := #[]
  for _ in [0:r * c + extra] do
    s := xorshift s; let a := randFloat s special
    s := xorshift s; let b := randFloat s special
    lo := lo.push (min a b); hi := hi.push (max a b)
  return (⟨r, c, ⟨lo⟩, ⟨hi⟩⟩, s)

def faGen (s0 : UInt64) (len : Nat) (special : Bool) (scale : Float := 1) : FloatArray × UInt64 := Id.run do
  let mut s := s0
  let mut a : Array Float := #[]
  for _ in [0:len] do
    s := xorshift s; a := a.push (scale * randFloat s special)
  return (⟨a⟩, s)

def bitsEq (u v : FloatArray) : Bool :=
  u.size == v.size && (List.range u.size).all fun k => sameBitsOrNaN u[k]! v[k]!

def valEq (u v : FloatArray) : Bool :=
  u.size == v.size && (List.range u.size).all fun k => u[k]! == v[k]!

def sparseTests : IO Nat := do
  let mut fails := 0
  -- 1. C vs Lean spec, bit-exact, all four kernels, valid and malformed inputs.
  let mut s : UInt64 := 0x5BA45E
  let mut nCases := 0
  let mut bad := 0
  for n in [0, 1, 2, 3, 5, 8, 13, 40] do
    for mode in [0:5] do
      for rep in [0:4] do
        let special := rep % 2 == 1
        let nc := if mode == 0 && rep == 2 then n + 2 else n
        let (S, s1) := spGen s n nc mode special
        let m := (s1 % 3).toNat + 1
        let (X, s2) := rectGen s1 (nc + rep % 2) m (if rep == 3 then 2 else 0) special
        let (B, s3) := rectGen s2 n m (if rep == 2 then 3 else 0) special
        let (R, s4) := faGen s3 (n * n + rep) special (1 / 16)
        let (Xt, s5) := faGen s4 (n * m + 2 * rep) special
        let (D, s6) := faGen s5 (m + rep % 2) special (1 / 64)
        s := s6
        nCases := nCases + 1
        if !bitsEq (Lin.spmvOut S X) (Lin.spmvSpec S X) then bad := bad + 1
        if !bitsEq (Lin.lowerOut S B) (Lin.lowerSpec S B) then bad := bad + 1
        if !bitsEq (Lin.upperOut S B) (Lin.upperSpec S B) then bad := bad + 1
        if !bitsEq (Lin.spLinOut S B R Xt D) (Lin.spLinSpec S B R Xt D) then bad := bad + 1
  IO.println s!"sparse C vs spec (spmv, lower, upper, spLin): {nCases} cases × 4, {bad} mismatches"
  fails := fails + bad
  -- 2. sparse vs dense (finite data): same values (== , so the sign of zero may differ).
  let mut dCases := 0
  let mut dBad := 0
  for n in [1, 2, 3, 6, 11, 30, 64] do
    for mode in [0:4] do
      let (S, s1) := spGen s n n mode false
      let m := (s1 % 3).toNat + 1
      let (X, s2) := rectGen s1 n m 0 false
      let (R, s3) := faGen s2 (n * n) false (1 / 16)
      let (Xt, s4) := faGen s3 (n * m) false
      let (D, s5) := faGen s4 m false (1 / 64)
      s := s5
      dCases := dCases + 1
      let A := S.toIMat
      let dense : FloatArray := FloatArray.ofFn (2 * (n * m)) fun k =>
        let p := k / 2
        let e := Mat.idot (fun j => A.get (p / m) j) (fun j => X.get j (p % m)) n
        if k % 2 = 0 then e.lo else e.hi
      if !valEq (Lin.spmvOut S X) dense then dBad := dBad + 1
      if !valEq (Lin.spLinOut S X R Xt D) (Lin.linOut A X R Xt D) then dBad := dBad + 1
      if Lin.spLinCheck S X R Xt D != Lin.linCheck A X R Xt D then dBad := dBad + 1
      if (S.wf && Lin.spSolveCheck S X) != Lin.solveCheck A X then dBad := dBad + 1
      if !S.wf then dBad := dBad + 1
      if (ISparse.ofIMat A).toIMat.lo.data != A.lo.data then dBad := dBad + 1
  IO.println s!"sparse vs dense: {dCases} cases, {dBad} mismatches"
  fails := fails + dBad
  -- 3. exact rational triangular systems and a sparse solve: enclosures contain the solution.
  let mut ex := 0
  for n in [1, 4, 9, 25] do
    for upper in [false, true] do
      let q : Nat → Nat → Rat := fun i j =>
        if i == j then (((i * 7) % 5 : Nat) : Rat) + 2
        else if (if upper then i < j else j < i) && (i * 3 + j) % 4 == 0 then
          (((i + 2 * j) % 7 : Nat) : Rat) / 3 - 1
        else 0
      let x : Nat → Rat := fun i => ((i * 5 % 11 : Nat) : Rat) / 4 - 1
      let b : Nat → Rat := fun i => (List.range n).foldl (fun acc j => acc + q i j * x j) 0
      let S := ISparse.ofIMat (Lin.ratMat n q)
      let B := Lin.ratRect n 1 fun i _ => b i
      let ok := if upper then Lin.upperOK S else Lin.lowerOK S
      if !ok then ex := ex + 1
      let Y := if upper then Lin.upperSolve S B else Lin.lowerSolve S B
      for i in [0:n] do
        if !ratIn (Y.get i 0) (x i) then ex := ex + 1
      if !Lin.spSolveCheck S B then ex := ex + 1
      else
        let c := Lin.mkSpLinCert S B
        let out := Lin.spLinOut S B c.R c.Xt c.D
        for i in [0:n] do
          if !ratIn (Lin.enclOf 1 out i 0) (x i) then ex := ex + 1
      -- a matrix that is not upper (lower) triangular is rejected (n > 4 has off-diagonal entries)
      if (if upper then Lin.lowerOK S else Lin.upperOK S) && n > 4 then ex := ex + 1
  -- a zero diagonal is rejected
  let Z := ISparse.diag 3 fun i => if i == 1 then ⟨0, 0⟩ else ⟨1, 1⟩
  if Lin.lowerOK Z || Lin.upperOK Z then ex := ex + 1
  IO.println s!"sparse exact / rejection cases: {ex} failures"
  fails := fails + ex
  return fails


/-! ## Riemann zeta and Bessel J_0, J_1: C directed hooks vs Lean specs -/

def zetaBesselTests : IO Nat := do
  let t0 ← IO.monoMsNow
  let mut fails := 0
  let mut nChecks := 0
  let mut bad : Array String := #[]
  let checkPair := fun (name : String) (x : Float)
      (cLo cHi sLo sHi : Float) (fails : Nat) (bad : Array String) =>
    let close := fun (a b : Float) =>
      a == b || (a.isFinite && b.isFinite &&
        (a - b).abs <= 1.0e-11 * max 1.0 (max a.abs b.abs) + 1.0e-300)
    let ok :=
      if sLo.isNaN || sHi.isNaN then cLo.isNaN && cHi.isNaN
      else !cLo.isNaN && !cHi.isNaN && cLo <= sHi && sLo <= cHi && cLo <= cHi &&
        close cLo sLo && close cHi sHi
    if ok then (fails, bad)
    else (fails + 1, bad.push s!"{name}({x}): C=[{showF cLo}, {showF cHi}] spec=[{showF sLo}, {showF sHi}]")
  -- Zeta fixed + randomized points
  let zetaPts : Array Float := #[
    1.0001, 1.01, 1.5, 2.0, 3.0, 4.0, 10.0, 24.5, 25.0, 40.0, 64.0, 100.0,
    1.0, 0.5, 0.0, -1.0,
    Float.ofBits 0x7ff0000000000000, Float.ofBits 0xfff0000000000000,
    Float.ofBits 0x7ff8000000000000
  ]
  for x in zetaPts do
    let b := x.toBits
    let (f', b') := checkPair "zeta" x
      (Float.ofBits (Zeta.zetaDownBits b)) (Float.ofBits (Zeta.zetaUpBits b))
      (Float.ofBits (Zeta.zetaDownBitsSpec b)) (Float.ofBits (Zeta.zetaUpBitsSpec b)) fails bad
    fails := f'; bad := b'; nChecks := nChecks + 1
  let mut s : UInt64 := 0x2E7AB5
  for _ in [0:60] do
    s := xorshift s
    let x1 := 1.001 + unitF s * 24.0
    let b1 := x1.toBits
    let (f', b') := checkPair "zeta" x1
      (Float.ofBits (Zeta.zetaDownBits b1)) (Float.ofBits (Zeta.zetaUpBits b1))
      (Float.ofBits (Zeta.zetaDownBitsSpec b1)) (Float.ofBits (Zeta.zetaUpBitsSpec b1)) fails bad
    fails := f'; bad := b'; nChecks := nChecks + 1
    s := xorshift s
    let x2 := 25.0 + unitF s * 45.0
    let b2 := x2.toBits
    let (f2, b2') := checkPair "zeta" x2
      (Float.ofBits (Zeta.zetaDownBits b2)) (Float.ofBits (Zeta.zetaUpBits b2))
      (Float.ofBits (Zeta.zetaDownBitsSpec b2)) (Float.ofBits (Zeta.zetaUpBitsSpec b2)) fails bad
    fails := f2; bad := b2'; nChecks := nChecks + 1
  -- Bessel J_0, J_1 fixed + randomized points
  let besselPts : Array Float := #[
    0.0, -0.0, 0.5, 1.0, 2.404, 2.405, 3.8317, 5.0, 10.0, 20.0, 31.5, 32.0, 33.0, 100.0,
    -0.5, -2.4048, -10.0, -32.0, -40.0,
    Float.ofBits 0x7ff0000000000000, Float.ofBits 0xfff0000000000000,
    Float.ofBits 0x7ff8000000000000
  ]
  for x in besselPts do
    let b := x.toBits
    let (f0, b0) := checkPair "besselJ0" x
      (Float.ofBits (Bessel.besselJ0DownBits b)) (Float.ofBits (Bessel.besselJ0UpBits b))
      (Float.ofBits (Bessel.besselJ0DownBitsSpec b)) (Float.ofBits (Bessel.besselJ0UpBitsSpec b)) fails bad
    let (f1, b1) := checkPair "besselJ1" x
      (Float.ofBits (Bessel.besselJ1DownBits b)) (Float.ofBits (Bessel.besselJ1UpBits b))
      (Float.ofBits (Bessel.besselJ1DownBitsSpec b)) (Float.ofBits (Bessel.besselJ1UpBitsSpec b)) f0 b0
    fails := f1; bad := b1; nChecks := nChecks + 2
  for _ in [0:80] do
    s := xorshift s
    let x := (unitF s * 2.0 - 1.0) * 32.0
    let b := x.toBits
    let (f0, b0) := checkPair "besselJ0" x
      (Float.ofBits (Bessel.besselJ0DownBits b)) (Float.ofBits (Bessel.besselJ0UpBits b))
      (Float.ofBits (Bessel.besselJ0DownBitsSpec b)) (Float.ofBits (Bessel.besselJ0UpBitsSpec b)) fails bad
    let (f1, b1) := checkPair "besselJ1" x
      (Float.ofBits (Bessel.besselJ1DownBits b)) (Float.ofBits (Bessel.besselJ1UpBits b))
      (Float.ofBits (Bessel.besselJ1DownBitsSpec b)) (Float.ofBits (Bessel.besselJ1UpBitsSpec b)) f0 b0
    fails := f1; bad := b1; nChecks := nChecks + 2
  -- Interval soundness checks for zeta, besselJ0, besselJ1
  for X in (#[⟨1.5, 2.5⟩, ⟨2.0, 2.0⟩, ⟨3.0, 4.0⟩, ⟨24.0, 26.0⟩] : Array Interval64) do
    let Z := Interval64.zeta X
    let m := (X.lo + X.hi) * 0.5
    let zmLo := zetaDown m
    let zmHi := zetaUp m
    if Z.lo.isNaN || Z.hi.isNaN || !(Z.lo <= zmHi && zmLo <= Z.hi) then
      fails := fails + 1
      bad := bad.push s!"zeta({X.lo}..{X.hi})=[{Z.lo},{Z.hi}] missed mid {m}"
  for X in (#[⟨0.5, 1.5⟩, ⟨1.0, 2.0⟩, ⟨-1.0, 0.5⟩] : Array Interval64) do
    let Z := Interval64.zeta X
    if !(Z.lo.isInf && Z.lo < 0.0 && Z.hi.isInf && Z.hi > 0.0) then
      fails := fails + 1
      bad := bad.push s!"zeta pole interval({X.lo}..{X.hi}) returned [{Z.lo},{Z.hi}]"
  for X in (#[⟨0.0, 1.0⟩, ⟨2.4, 2.41⟩, ⟨-3.0, 3.0⟩, ⟨30.0, 35.0⟩] : Array Interval64) do
    let J0 := Interval64.besselJ0 X
    let J1 := Interval64.besselJ1 X
    let m := (X.lo + X.hi) * 0.5
    if J0.lo.isNaN || J0.hi.isNaN || !(J0.lo <= besselJ0Up m && besselJ0Down m <= J0.hi) then
      fails := fails + 1
      bad := bad.push s!"besselJ0({X.lo}..{X.hi})=[{J0.lo},{J0.hi}] missed mid {m}"
    if J1.lo.isNaN || J1.hi.isNaN || !(J1.lo <= besselJ1Up m && besselJ1Down m <= J1.hi) then
      fails := fails + 1
      bad := bad.push s!"besselJ1({X.lo}..{X.hi})=[{J1.lo},{J1.hi}] missed mid {m}"
  -- Smallest subnormals: 0 < J_1(2^-1074) < 2^-1074, and J_1 is odd.
  let tiny : Float := Float.ofBits 1
  for (lo, hi, wantLo, wantHi) in [
      (Float.ofBits (Bessel.besselJ1DownBits tiny.toBits), Float.ofBits (Bessel.besselJ1UpBits tiny.toBits), (0.0 : Float), tiny),
      (Float.ofBits (Bessel.besselJ1DownBits (-tiny).toBits), Float.ofBits (Bessel.besselJ1UpBits (-tiny).toBits), -tiny, (0.0 : Float))] do
    nChecks := nChecks + 1
    if !(lo == wantLo && hi == wantHi) then
      fails := fails + 1
      bad := bad.push s!"besselJ1 subnormal: [{showF lo}, {showF hi}], expected [{showF wantLo}, {showF wantHi}]"
  let dt := (← IO.monoMsNow) - t0
  IO.println s!"zeta/bessel C vs Lean spec: {nChecks} point checks + 15 intervals, fails={fails} ({dt} ms)"
  for msg in bad.toList.take 10 do
    IO.println s!"  FAIL: {msg}"
  return fails

def main : IO UInt32 := do
  IO.println "Interval64 tests (Lean 4.37, compiled exe)"
  IO.println s!"C backend: {← backendName}"
  IO.println s!"AVX-512F available: {← avx512fAvailable}"
  if !(← backendOk ()) then
    IO.println "ERROR: compiled backend needs AVX-512F, which is not available at runtime"
    return 1

  -- C self-test report (AVX vs FE vs software oracles)
  IO.println "----- C self-test -----"
  let cFails ← selftestReport ()
  IO.println s!"C selftest recorded failures (includes soft-oracle mismatches): {cFails}"

  -- Lean-side AVX vs fesetround over specials
  let mut fails : Array Fail := #[]
  for ha in specials do
    for hb in specials do
      let a := Float.ofBits ha
      let b := Float.ofBits hb
      fails := check2 "add.down" a b (avxAddDown a b) (feAddDown a b) fails
      fails := check2 "add.up"   a b (avxAddUp a b)   (feAddUp a b)   fails
      fails := check2 "sub.down" a b (avxSubDown a b) (feSubDown a b) fails
      fails := check2 "sub.up"   a b (avxSubUp a b)   (feSubUp a b)   fails
      fails := check2 "mul.down" a b (avxMulDown a b) (feMulDown a b) fails
      fails := check2 "mul.up"   a b (avxMulUp a b)   (feMulUp a b)   fails
      fails := check2 "div.down" a b (avxDivDown a b) (feDivDown a b) fails
      fails := check2 "div.up"   a b (avxDivUp a b)   (feDivUp a b)   fails
    let a := Float.ofBits ha
    fails := check2 "sqrt.down" a 0 (avxSqrtDown a) (feSqrtDown a) fails
    fails := check2 "sqrt.up"   a 0 (avxSqrtUp a)   (feSqrtUp a)   fails

  -- Classic cases
  let one := 1.0
  let halfUlp := Float.ofBits 0x3ca0000000000000 -- 2^-53
  fails := check2 "add.down 1+2^-53" one halfUlp (avxAddDown one halfUlp) (feAddDown one halfUlp) fails
  fails := check2 "add.up 1+2^-53"   one halfUlp (avxAddUp one halfUlp)   (feAddUp one halfUlp)   fails
  fails := check2 "div.down 1/3" one 3.0 (avxDivDown one 3.0) (feDivDown one 3.0) fails
  fails := check2 "div.up 1/3"   one 3.0 (avxDivUp one 3.0)   (feDivUp one 3.0)   fails
  fails := check2 "sqrt.down 2" 2.0 0 (avxSqrtDown 2.0) (feSqrtDown 2.0) fails
  fails := check2 "sqrt.up 2"   2.0 0 (avxSqrtUp 2.0)   (feSqrtUp 2.0)   fails
  -- signed zero of exact cancellation
  let zDown := avxAddDown 1.0 (-1.0)
  let zUp   := avxAddUp   1.0 (-1.0)
  if zDown.toBits != 0x8000000000000000 then
    fails := fails.push { op := "1+(-1) down should be -0", a := 1.0, b := -1.0, left := zDown, right := feAddDown 1.0 (-1.0) }
  if zUp.toBits != 0 then
    fails := fails.push { op := "1+(-1) up should be +0", a := 1.0, b := -1.0, left := zUp, right := feAddUp 1.0 (-1.0) }
  let sm := avxSqrtDown (Float.ofBits 0x8000000000000000)
  if sm.toBits != 0x8000000000000000 then
    fails := fails.push { op := "sqrt(-0) should be -0", a := Float.ofBits 0x8000000000000000, b := 0, left := sm, right := feSqrtDown (Float.ofBits 0x8000000000000000) }

  IO.println s!"Lean backend vs FE specials: {fails.size} mismatches"
  for f in fails[:12] do
    IO.println (failToString f)

  -- Interval policies
  let mut ivFails : Nat := 0
  let d01 : Interval64 := ⟨1.0, 2.0⟩
  let dZ  : Interval64 := ⟨-1.0, 1.0⟩
  let q := Interval64.div d01 dZ
  if !isWhole q then
    IO.println s!"FAIL: [1,2]/[-1,1] should be whole, got {repr q}"
    ivFails := ivFails + 1
  let bad := Interval64.sqrt ⟨-2.0, -1.0⟩
  if !isInvalid bad then
    IO.println s!"FAIL: sqrt[-2,-1] should be invalid, got {repr bad}"
    ivFails := ivFails + 1
  let s := Interval64.sqrt ⟨-1.0, 4.0⟩
  if !(s.lo == 0.0 && s.lo.toBits == 0 && s.hi == 2.0) then
    IO.println s!"FAIL: sqrt[-1,4] expected [+0, 2], got lo={showF s.lo} hi={showF s.hi}"
    ivFails := ivFails + 1
  let ziv := Interval64.sqrt ⟨Float.ofBits 0x8000000000000000, 0.0⟩
  if !(ziv.lo == 0.0 && ziv.hi == 0.0 && ziv.lo.toBits == 0x8000000000000000 && ziv.hi.toBits == 0) then
    IO.println s!"note: sqrt[-0,+0] = lo={showF ziv.lo} hi={showF ziv.hi} (expected -0, +0)"
    if !(ziv.lo == 0.0 && ziv.hi == 0.0) then ivFails := ivFails + 1

  -- Lean interval vs FE interval on a handful of finite intervals
  let samples : Array (Interval64 × Interval64) := #[
    (⟨1.0, 2.0⟩, ⟨3.0, 4.0⟩),
    (⟨-2.0, -1.0⟩, ⟨-4.0, -3.0⟩),
    (⟨-1.0, 2.0⟩, ⟨-3.0, 4.0⟩),
    (⟨0.0, 1.0⟩, ⟨-0.5, 2.0⟩),
    (⟨1.0, 1.0⟩, ⟨3.0, 3.0⟩)
  ]
  for (a, b) in samples do
    let xa := a + b
    let xf := Interval64.feAdd a b
    if xa != xf then
      IO.println s!"FAIL add {repr a}+{repr b}: avx={repr xa} fe={repr xf}"
      ivFails := ivFails + 1
    let ya := a * b
    let yf := Interval64.feMul a b
    if ya != yf then
      IO.println s!"FAIL mul {repr a}*{repr b}: avx={repr ya} fe={repr yf}"
      ivFails := ivFails + 1

  -- Directed 1/3 bounds
  let lo := avxDivDown 1.0 3.0
  let hi := avxDivUp 1.0 3.0
  IO.println s!"1/3 down={showF lo} up={showF hi}"
  if lo.toBits == hi.toBits then
    IO.println "FAIL: 1/3 down and up should differ"
    ivFails := ivFails + 1
  if !decide (lo < hi) then
    IO.println "FAIL: 1/3 down should be < up"
    ivFails := ivFails + 1

  -------------------------------------------------------------------------
  -- Differential: compiled C runtime (`addDown`, etc.) vs Lean software spec
  -------------------------------------------------------------------------
  IO.println "----- C runtime vs Lean Spec -----"
  let mut specFails : Array Fail := #[]
  for ha in specials do
    for hb in specials do
      let a := Float.ofBits ha
      let b := Float.ofBits hb
      specFails := check2 "spec add.down" a b (addDown a b) (addDownSpec a b) specFails
      specFails := check2 "spec add.up"   a b (addUp a b)   (addUpSpec a b)   specFails
      specFails := check2 "spec sub.down" a b (subDown a b) (subDownSpec a b) specFails
      specFails := check2 "spec sub.up"   a b (subUp a b)   (subUpSpec a b)   specFails
      specFails := check2 "spec mul.down" a b (mulDown a b) (mulDownSpec a b) specFails
      specFails := check2 "spec mul.up"   a b (mulUp a b)   (mulUpSpec a b)   specFails
      specFails := check2 "spec div.down" a b (divDown a b) (divDownSpec a b) specFails
      specFails := check2 "spec div.up"   a b (divUp a b)   (divUpSpec a b)   specFails
    let a := Float.ofBits ha
    specFails := check2 "spec sqrt.down" a 0 (sqrtDown a) (sqrtDownSpec a) specFails
    specFails := check2 "spec sqrt.up"   a 0 (sqrtUp a)   (sqrtUpSpec a)   specFails
    specFails := check2 "spec nextUp"    a 0 (nextUp a)   (Interval64.Pure.nextUp a)   specFails
    specFails := check2 "spec nextDown"  a 0 (nextDown a) (Interval64.Pure.nextDown a) specFails
  -- IEEE nextUp / nextDown at both signed zeros, against fixed bit patterns
  for hz in [(0x0000000000000000 : UInt64), 0x8000000000000000] do
    let z := Float.ofBits hz
    specFails := check2 "nextUp(±0) = min subnormal" z 0 (nextUp z) (Float.ofBits 1) specFails
    specFails := check2 "nextDown(±0) = -min subnormal" z 0 (nextDown z)
      (Float.ofBits 0x8000000000000001) specFails

  -- Random bit patterns (including NaN / Inf / subnormals).
  -- 100000 independent pairs per binary op (and 100000 sqrt inputs), not a Cartesian product.
  let nRand : Nat := 100000
  IO.println s!"C vs Lean spec: {nRand} random cases per op ..."
  let mut s := (0xC0FFEE : UInt64)
  let mut nAdd := 0; let mut nSub := 0; let mut nMul := 0; let mut nDiv := 0; let mut nSqrt := 0
  for _ in [0:nRand] do
    s := xorshift s; let a := Float.ofBits s
    s := xorshift s; let b := Float.ofBits s
    specFails := check2 "specR add.down" a b (addDown a b) (addDownSpec a b) specFails
    specFails := check2 "specR add.up"   a b (addUp a b)   (addUpSpec a b)   specFails
    nAdd := nAdd + 2
    specFails := check2 "specR sub.down" a b (subDown a b) (subDownSpec a b) specFails
    specFails := check2 "specR sub.up"   a b (subUp a b)   (subUpSpec a b)   specFails
    nSub := nSub + 2
    specFails := check2 "specR mul.down" a b (mulDown a b) (mulDownSpec a b) specFails
    specFails := check2 "specR mul.up"   a b (mulUp a b)   (mulUpSpec a b)   specFails
    nMul := nMul + 2
    specFails := check2 "specR div.down" a b (divDown a b) (divDownSpec a b) specFails
    specFails := check2 "specR div.up"   a b (divUp a b)   (divUpSpec a b)   specFails
    nDiv := nDiv + 2
    specFails := check2 "specR sqrt.down" a 0 (sqrtDown a) (sqrtDownSpec a) specFails
    specFails := check2 "specR sqrt.up"   a 0 (sqrtUp a)   (sqrtUpSpec a)   specFails
    specFails := check2 "specR nextUp"    a 0 (nextUp a)   (Interval64.Pure.nextUp a)   specFails
    specFails := check2 "specR nextDown"  a 0 (nextDown a) (Interval64.Pure.nextDown a) specFails
    nSqrt := nSqrt + 2
  IO.println s!"  random cases: add={nAdd} sub={nSub} mul={nMul} div={nDiv} sqrt={nSqrt}"

  -- ofRat consistency: directed ops agree (by value) with ofRatDown/ofRatUp of the
  -- exact rational result, and every finite float is representable.
  let mut ratFails := 0
  let mut nRat := 0
  let mut r := (0xBADC0DE : UInt64)
  for _ in [0:400] do
    r := xorshift r; let a := Float.ofBits r
    r := xorshift r; let b := Float.ofBits r
    match Spec.bitsToRat? a.toBits, Spec.bitsToRat? b.toBits with
    | some qa, some qb =>
      nRat := nRat + 1
      let v := fun (f : Float) => Spec.bitsToRat? f.toBits
      let vb := fun (u : UInt64) => Spec.bitsToRat? u
      if !(Spec.isRepresentable qa) then ratFails := ratFails + 1
      if v (addDown a b) != vb (Spec.ofRatDown (qa + qb)) then ratFails := ratFails + 1
      if v (addUp a b) != vb (Spec.ofRatUp (qa + qb)) then ratFails := ratFails + 1
      if v (subDown a b) != vb (Spec.ofRatDown (qa - qb)) then ratFails := ratFails + 1
      if v (subUp a b) != vb (Spec.ofRatUp (qa - qb)) then ratFails := ratFails + 1
      if v (mulDown a b) != vb (Spec.ofRatDown (qa * qb)) then ratFails := ratFails + 1
      if v (mulUp a b) != vb (Spec.ofRatUp (qa * qb)) then ratFails := ratFails + 1
      if qb != 0 then
        if v (divDown a b) != vb (Spec.ofRatDown (qa / qb)) then ratFails := ratFails + 1
        if v (divUp a b) != vb (Spec.ofRatUp (qa / qb)) then ratFails := ratFails + 1
    | _, _ => pure ()
  if Spec.isRepresentable (1/10 : Rat) then ratFails := ratFails + 1
  if !(Spec.isRepresentable (3/4 : Rat)) then ratFails := ratFails + 1
  IO.println s!"ofRat vs directed ops (value level): {nRat} finite pairs, {ratFails} mismatches"

  IO.println s!"C runtime vs Lean spec: {specFails.size} mismatches"
  for f in specFails[:16] do
    IO.println (failToString f)

  IO.println "----- exp / log / sin / cos -----"
  let transcFails ← transcTests
  let funcFails ← funcTests
  let fn1Fails ← fn1Tests
  let gammaFails ← gammaTests
  let zbFails ← zetaBesselTests
  let splitFails ← splitTests
  let opsFails ← opsTests
  IO.println "----- PD / polynomials / quadrature -----"
  let nsFails ← nsTests
  IO.println "----- verified linear algebra -----"
  let linFails ← linTests
  let eigFails ← eigTests
  let cntFails ← countTests
  let eigNsFails ← eigNsTests
  let lin128Fails ← linTests128
  let eig128Fails ← eigTests128
  let lsqFails ← lsqTests
  let expmFails ← expmTests
  let spFails ← sparseTests
  IO.println "----- opt-in GPU path -----"
  let gpuFails ← gpuTests
  let gpu2Fails ← gpu2Tests
  IO.println "----- C poly / Bernstein / quadrature kernels -----"
  let cFails2 ← cTests
  let leanFails := fails.size + ivFails + specFails.size + ratFails + transcFails + funcFails + fn1Fails + gammaFails + zbFails + splitFails + opsFails + nsFails + cFails2 + linFails + eigFails + cntFails + eigNsFails + lin128Fails + eig128Fails + gpuFails + gpu2Fails + lsqFails + expmFails + spFails
  if leanFails == 0 then
    IO.println "ALL LEAN DIFFERENTIAL / POLICY TESTS PASSED"
    IO.println "  (backend vs fesetround, and C runtime vs Lean Spec, bit-identical on specials+randoms)"
    return 0
  else
    IO.println s!"FAILED leanFails={leanFails} avxVsFe={fails.size} policy={ivFails} vsSpec={specFails.size} transc={transcFails} func={funcFails} fn1={fn1Fails} gamma={gammaFails} zb={zbFails} split={splitFails} ops={opsFails} ns={nsFails} lin={linFails} eig={eigFails} cnt={cntFails} eigns={eigNsFails} lin128={lin128Fails} eig128={eig128Fails} lsq={lsqFails} expm={expmFails} sparse={spFails} gpu={gpuFails} gpu2={gpu2Fails} ckern={cFails2}"
    return 1
