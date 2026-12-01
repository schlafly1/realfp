/-
Pure-Lean versions of the *untrusted* numerical helpers that have C kernels
(`c/iv64_matrix.h`, `c/iv64_eigns.h`): approximate inverse and LU inverse, Jacobi
eigensolver (binary64 and double-double), Gauss-Jordan in double-double, the complex
Hessenberg + shifted QR eigensolver, and the double-double products.

They are ports of the C code (same algorithms and iteration limits, round-to-nearest
`Float` arithmetic; the C code uses `fma` in `two_prod`, here it is Dekker's product, which is
exact in the same range), so their results agree with the C results up to
rounding in the last place of untrusted intermediates. Their outputs are only ever inputs to the
trusted checks (`linCheck`, `eigCheck`, `nsCheck`, ...): a poorer approximation can make a check
fail, never pass wrongly. No theorem mentions these functions.
-/
import Interval64.Pure

namespace Interval64.PureK

open Interval64.Pure

@[inline] def get (a : FloatArray) (k : Nat) : Float := a.get! k
@[inline] def set (a : FloatArray) (k : Nat) (x : Float) : FloatArray := a.set! k x

/-- `n` zeros. -/
def zeros (n : Nat) : FloatArray := Id.run do
  let mut r : FloatArray := FloatArray.emptyWithCapacity n
  for _ in [0:n] do r := r.push 0.0
  return r

/-- Copy of the first `n` entries of `a` (missing entries `0`). -/
def prefixCopy (a : FloatArray) (n : Nat) : FloatArray := Id.run do
  let mut r : FloatArray := FloatArray.emptyWithCapacity n
  for k in [0:n] do r := r.push (if k < a.size then a.get! k else 0.0)
  return r

@[inline] def isFin (x : Float) : Bool := !x.isNaN && !x.isInf

def nanArray (n : Nat) : FloatArray := Id.run do
  let mut r : FloatArray := FloatArray.emptyWithCapacity n
  for _ in [0:n] do r := r.push (0.0 / 0.0)
  return r

/-! ### Gauss-Jordan inverse (`iv64m_approx_inv`) -/

def approxInv (n : Nat) (a : FloatArray) : FloatArray := Id.run do
  let nn := n * n
  let mut w := prefixCopy a nn
  let mut inv := zeros nn
  for i in [0:n] do inv := set inv (i * n + i) 1.0
  for c in [0:n] do
    let mut p := c
    let mut best := Float.abs (get w (c * n + c))
    for i in [c + 1:n] do
      let v := Float.abs (get w (i * n + c))
      if v > best then
        best := v
        p := i
    if !(best > 0.0) then return nanArray nn
    if p != c then
      for j in [0:n] do
        let t := get w (c * n + j)
        w := set w (c * n + j) (get w (p * n + j))
        w := set w (p * n + j) t
        let t := get inv (c * n + j)
        inv := set inv (c * n + j) (get inv (p * n + j))
        inv := set inv (p * n + j) t
    let piv := get w (c * n + c)
    for j in [0:n] do
      w := set w (c * n + j) (get w (c * n + j) / piv)
      inv := set inv (c * n + j) (get inv (c * n + j) / piv)
    for i in [0:n] do
      if i != c then
        let f := get w (i * n + c)
        if f != 0.0 then
          for j in [0:n] do
            w := set w (i * n + j) (get w (i * n + j) - f * get w (c * n + j))
            inv := set inv (i * n + j) (get inv (i * n + j) - f * get inv (c * n + j))
  return inv

/-! ### LU inverse (`iv64m_lu_inv`): `[piv (n), XL (n²), XU (n²)]` -/

def luInv (n : Nat) (a : FloatArray) : FloatArray := Id.run do
  let nn := n * n
  let mut w := prefixCopy a nn
  let mut piv := zeros n
  for k in [0:n] do
    let mut p := k
    let mut best := Float.abs (get w (k * n + k))
    for i in [k + 1:n] do
      let v := Float.abs (get w (i * n + k))
      if v > best then
        best := v
        p := i
    piv := set piv k p.toFloat
    if p != k then
      for j in [0:n] do
        let t := get w (k * n + j)
        w := set w (k * n + j) (get w (p * n + j))
        w := set w (p * n + j) t
    let d := get w (k * n + k)
    if d != 0.0 then
      for i in [k + 1:n] do
        let l := get w (i * n + k) / d
        w := set w (i * n + k) l
        if l != 0.0 then
          for j in [k + 1:n] do
            w := set w (i * n + j) (get w (i * n + j) - l * get w (k * n + j))
  let mut XL := zeros nn
  let mut XU := zeros nn
  for j in [0:n] do
    XL := set XL (j * n + j) 1.0
    for i in [j + 1:n] do
      let mut s := 0.0
      for k in [j:i] do s := s + get w (i * n + k) * get XL (k * n + j)
      XL := set XL (i * n + j) (-s)
  for t in [0:n] do
    let jj := n - 1 - t
    XU := set XU (jj * n + jj) (1.0 / get w (jj * n + jj))
    for t2 in [0:jj] do
      let ii := jj - 1 - t2
      let mut s := 0.0
      for k in [ii + 1:jj + 1] do s := s + get w (ii * n + k) * get XU (k * n + jj)
      XU := set XU (ii * n + jj) (-s / get w (ii * n + ii))
  let mut bad := false
  for k in [0:nn] do
    if !isFin (get XU k) || !isFin (get XL k) then bad := true
  if bad then XU := nanArray nn
  let mut out := FloatArray.emptyWithCapacity (n + 2 * nn)
  for k in [0:n] do out := out.push (get piv k)
  for k in [0:nn] do out := out.push (get XL k)
  for k in [0:nn] do out := out.push (get XU k)
  return out

/-! ### Cyclic Jacobi eigensolver (`iv64m_approx_eig`) -/

@[inline] def copysign1 (x : Float) : Float := if x < 0.0 || (x == 0.0 && 1.0 / x < 0.0) then -1.0 else 1.0

/-- Eigenvalues ascending (`n`), then eigenvectors (`n × n`, row-major; column `j` for
    eigenvalue `j`) of the symmetrised input. -/
def approxEig (n : Nat) (a : FloatArray) : FloatArray := Id.run do
  if n == 0 then return FloatArray.emptyWithCapacity 0
  let nn := n * n
  let a := prefixCopy a nn
  let mut A := zeros nn
  for i in [0:n] do
    for j in [0:n] do
      A := set A (i * n + j) (0.5 * (get a (i * n + j) + get a (j * n + i)))
  let mut V := zeros nn
  for i in [0:n] do V := set V (i * n + i) 1.0
  let eps := 1.1102230246251565e-16
  for _ in [0:64] do
    let mut off := 0.0
    let mut ad := 0.0
    for i in [0:n] do
      ad := ad + Float.abs (get A (i * n + i))
      for j in [i + 1:n] do
        let v := get A (i * n + j)
        off := off + v * v
    off := Float.sqrt off
    if off <= eps * (1.0 + ad) then break
    for p in [0:n - 1] do
      for q in [p + 1:n] do
        let app := get A (p * n + p)
        let aqq := get A (q * n + q)
        let apq := get A (p * n + q)
        let scale := Float.abs app + Float.abs aqq
        if apq == 0.0 || Float.abs apq <= eps * scale then
          A := set A (p * n + q) 0.0
          A := set A (q * n + p) 0.0
        else
          let tau := (aqq - app) / (2.0 * apq)
          let t :=
            if !isFin tau || Float.abs tau > 1.0e18 then 1.0 / (2.0 * tau)
            else copysign1 tau / (Float.abs tau + Float.sqrt (1.0 + tau * tau))
          if isFin t then
            let c := 1.0 / Float.sqrt (1.0 + t * t)
            let s := t * c
            if isFin c && isFin s then
              for k in [0:n] do
                if k != p && k != q then
                  let akp := get A (k * n + p)
                  let akq := get A (k * n + q)
                  let nkp := c * akp - s * akq
                  let nkq := s * akp + c * akq
                  A := set A (k * n + p) nkp
                  A := set A (p * n + k) nkp
                  A := set A (k * n + q) nkq
                  A := set A (q * n + k) nkq
              A := set A (p * n + p) (c * c * app - 2.0 * s * c * apq + s * s * aqq)
              A := set A (q * n + q) (s * s * app + 2.0 * s * c * apq + c * c * aqq)
              A := set A (p * n + q) 0.0
              A := set A (q * n + p) 0.0
              for k in [0:n] do
                let vkp := get V (k * n + p)
                let vkq := get V (k * n + q)
                V := set V (k * n + p) (c * vkp - s * vkq)
                V := set V (k * n + q) (s * vkp + c * vkq)
  -- sort ascending (selection sort on the diagonal)
  let mut idx : Array Nat := Array.range n
  for i in [0:n] do
    let mut m := i
    for j in [i + 1:n] do
      if get A (idx[j]! * n + idx[j]!) < get A (idx[m]! * n + idx[m]!) then m := j
    let t := idx[i]!
    idx := idx.set! i idx[m]!
    idx := idx.set! m t
  let mut out := zeros (n + nn)
  for j in [0:n] do
    let col := idx[j]!
    out := set out j (get A (col * n + col))
    let mut n2 := 0.0
    let mut amax := 0.0
    for i in [0:n] do
      let v := get V (i * n + col)
      n2 := n2 + v * v
      if Float.abs v > Float.abs amax then amax := v
    let mut inv := if n2 > 0.0 && isFin n2 then 1.0 / Float.sqrt n2 else 1.0
    if amax < 0.0 then inv := -inv
    for i in [0:n] do
      out := set out (n + i * n + j) (get V (i * n + col) * inv)
  return out

/-! ### Round-to-nearest double-double -/

structure DD where
  hi : Float
  lo : Float

@[inline] def DD.mk' (h l : Float) : DD := ⟨h, l⟩
@[inline] def ddFloat (x : Float) : DD := ⟨x, 0.0⟩

@[inline] def twoSum (a b : Float) : DD :=
  let s := a + b
  ⟨s, twoSumErr a b s⟩
@[inline] def quickSum (a b : Float) : DD :=
  let s := a + b
  ⟨s, b - (s - a)⟩
@[inline] def twoProd (a b : Float) : DD :=
  let p := a * b
  ⟨p, twoProdErr a b p⟩
@[inline] def DD.add (a b : DD) : DD :=
  let s := twoSum a.hi b.hi
  let t := twoSum a.lo b.lo
  let s1 := quickSum s.hi (s.lo + t.hi)
  quickSum s1.hi (s1.lo + t.lo)
@[inline] def DD.neg (a : DD) : DD := ⟨-a.hi, -a.lo⟩
@[inline] def DD.sub (a b : DD) : DD := a.add b.neg
@[inline] def DD.mul (a b : DD) : DD :=
  let p := twoProd a.hi b.hi
  let lo := p.lo + (a.hi * b.lo + a.lo * b.hi)
  let p1 := quickSum p.hi lo
  quickSum p1.hi (p1.lo + a.lo * b.lo)
def DD.div (a b : DD) : DD :=
  let q1 := a.hi / b.hi
  let r := a.sub (b.mul (ddFloat q1))
  let q2 := r.hi / b.hi
  let r := r.sub (b.mul (ddFloat q2))
  let q3 := r.hi / b.hi
  let s := (ddFloat q1).add (ddFloat q2)
  s.add (ddFloat q3)
def DD.sqrt (a : DD) : DD :=
  if !(a.hi > 0.0) then ⟨Float.sqrt a.hi, 0.0⟩
  else
    let s := Float.sqrt a.hi
    let ss := (ddFloat s).mul (ddFloat s)
    let r := a.sub ss
    (ddFloat s).add (r.div (ddFloat (2.0 * s)))

/-! ### Double-double kernels -/

@[inline] def ddGet (hi lo : FloatArray) (k : Nat) : DD := ⟨get hi k, get lo k⟩

/-- `Xt = R * b` in double-double (`iv64m_mul_dd`), output packed `hi, lo` per entry. -/
def mulDD (n m : Nat) (Rhi Rlo bhi blo : FloatArray) : FloatArray := Id.run do
  let mut out := zeros (2 * n * m)
  for i in [0:n] do
    for l in [0:m] do
      let mut s : DD := ⟨0.0, 0.0⟩
      for k in [0:n] do
        s := s.add ((ddGet Rhi Rlo (i * n + k)).mul (ddGet bhi blo (k * m + l)))
      let p := i * m + l
      out := set out (2 * p) s.hi
      out := set out (2 * p + 1) s.lo
  return out

/-- `Xt + R (B - A Xt)` in double-double (`iv64m_refine_dd`). -/
def refineDD (n m : Nat) (Ahi Alo Rhi Rlo Bhi Blo Xthi Xtlo : FloatArray) : FloatArray := Id.run do
  let nm := n * m
  let mut rhi := zeros nm
  let mut rlo := zeros nm
  for k in [0:n] do
    for l in [0:m] do
      let mut s : DD := ddGet Bhi Blo (k * m + l)
      for j in [0:n] do
        s := s.sub ((ddGet Ahi Alo (k * n + j)).mul (ddGet Xthi Xtlo (j * m + l)))
      rhi := set rhi (k * m + l) s.hi
      rlo := set rlo (k * m + l) s.lo
  let d := mulDD n m Rhi Rlo rhi rlo
  let mut out := zeros (2 * nm)
  for p in [0:nm] do
    let s := (ddGet Xthi Xtlo p).add ⟨get d (2 * p), get d (2 * p + 1)⟩
    out := set out (2 * p) s.hi
    out := set out (2 * p + 1) s.lo
  return out

/-- Midpoints of `len` Interval128 entries, packed `2 len` (`hi`, `lo` per entry). -/
def midDD (len : Nat) (lh ll uh ul : FloatArray) : FloatArray := Id.run do
  let mut out := zeros (2 * len)
  for k in [0:len] do
    let s := (ddGet lh ll k).add (ddGet uh ul k)
    let m := s.mul (ddFloat 0.5)
    out := set out (2 * k) m.hi
    out := set out (2 * k + 1) m.lo
  return out

/-- Gauss-Jordan inverse in double-double (`iv64m_approx_inv_dd`); packed `hi, lo` per entry. -/
def approxInvDD (n : Nat) (ahi alo : FloatArray) : FloatArray := Id.run do
  let nn := n * n
  let n2 := 2 * n
  -- w: n rows × 2n columns, hi and lo separately
  let mut whi := zeros (n * n2)
  let mut wlo := zeros (n * n2)
  for i in [0:n] do
    for j in [0:n] do
      whi := set whi (i * n2 + j) (get ahi (i * n + j))
      wlo := set wlo (i * n2 + j) (get alo (i * n + j))
      whi := set whi (i * n2 + n + j) (if i == j then 1.0 else 0.0)
  for c in [0:n] do
    let mut p := c
    let mut best := Float.abs (get whi (c * n2 + c))
    for i in [c + 1:n] do
      let v := Float.abs (get whi (i * n2 + c))
      if v > best then
        best := v
        p := i
    if !(best > 0.0) || !isFin best then return nanArray (2 * nn)
    if p != c then
      for j in [0:n2] do
        let th := get whi (c * n2 + j)
        let tl := get wlo (c * n2 + j)
        whi := set whi (c * n2 + j) (get whi (p * n2 + j))
        wlo := set wlo (c * n2 + j) (get wlo (p * n2 + j))
        whi := set whi (p * n2 + j) th
        wlo := set wlo (p * n2 + j) tl
    let piv := ddGet whi wlo (c * n2 + c)
    let invp := (ddFloat 1.0).div piv
    for j in [0:n2] do
      let v := (ddGet whi wlo (c * n2 + j)).mul invp
      whi := set whi (c * n2 + j) v.hi
      wlo := set wlo (c * n2 + j) v.lo
    for i in [0:n] do
      if i != c then
        let f := ddGet whi wlo (i * n2 + c)
        if !(f.hi == 0.0 && f.lo == 0.0) then
          for j in [0:n2] do
            let v := (ddGet whi wlo (i * n2 + j)).sub (f.mul (ddGet whi wlo (c * n2 + j)))
            whi := set whi (i * n2 + j) v.hi
            wlo := set wlo (i * n2 + j) v.lo
  let mut out := zeros (2 * nn)
  for i in [0:n] do
    for j in [0:n] do
      out := set out (2 * (i * n + j)) (get whi (i * n2 + n + j))
      out := set out (2 * (i * n + j) + 1) (get wlo (i * n2 + n + j))
  return out

/-- Cyclic Jacobi in double-double (`iv64m_approx_eig_dd`): `2 n` eigenvalue words, then
    `2 n²` eigenvector words. -/
def approxEigDD (n : Nat) (ahi alo : FloatArray) : FloatArray := Id.run do
  if n == 0 then return FloatArray.emptyWithCapacity 0
  let nn := n * n
  let ahi := prefixCopy ahi nn
  let alo := prefixCopy alo nn
  let mut Ah := zeros nn
  let mut Al := zeros nn
  for i in [0:n] do
    for j in [0:n] do
      let x := ddGet ahi alo (i * n + j)
      let y := ddGet ahi alo (j * n + i)
      let v := (x.add y).mul (ddFloat 0.5)
      Ah := set Ah (i * n + j) v.hi
      Al := set Al (i * n + j) v.lo
  let mut Vh := zeros nn
  let mut Vl := zeros nn
  for i in [0:n] do Vh := set Vh (i * n + i) 1.0
  let eps := 1.232595164407831e-32
  let one := ddFloat 1.0
  for _ in [0:80] do
    let mut off := 0.0
    let mut ad := 0.0
    for i in [0:n] do
      ad := ad + Float.abs (get Ah (i * n + i))
      for j in [i + 1:n] do
        let v := get Ah (i * n + j)
        off := off + v * v
    off := Float.sqrt off
    if off <= eps * (1.0 + ad) then break
    for p in [0:n - 1] do
      for q in [p + 1:n] do
        let app := ddGet Ah Al (p * n + p)
        let aqq := ddGet Ah Al (q * n + q)
        let apq := ddGet Ah Al (p * n + q)
        let scale := Float.abs app.hi + Float.abs aqq.hi
        if (apq.hi == 0.0 && apq.lo == 0.0) || Float.abs apq.hi <= eps * scale then
          Ah := set Ah (p * n + q) 0.0
          Al := set Al (p * n + q) 0.0
          Ah := set Ah (q * n + p) 0.0
          Al := set Al (q * n + p) 0.0
        else
          let tau := (aqq.sub app).div (apq.add apq)
          let t : DD :=
            if !isFin tau.hi || Float.abs tau.hi > 1.0e18 then one.div (tau.add tau)
            else
              let atau : DD := ⟨Float.abs tau.hi, if tau.hi < 0.0 then -tau.lo else tau.lo⟩
              let root := (one.add (tau.mul tau)).sqrt
              let t := one.div (atau.add root)
              if tau.hi < 0.0 then ⟨-t.hi, -t.lo⟩ else t
          if isFin t.hi then
            let c := one.div (one.add (t.mul t)).sqrt
            let s := t.mul c
            if isFin c.hi && isFin s.hi then
              for k in [0:n] do
                if k != p && k != q then
                  let akp := ddGet Ah Al (k * n + p)
                  let akq := ddGet Ah Al (k * n + q)
                  let nkp := (c.mul akp).sub (s.mul akq)
                  let nkq := (s.mul akp).add (c.mul akq)
                  Ah := set Ah (k * n + p) nkp.hi
                  Al := set Al (k * n + p) nkp.lo
                  Ah := set Ah (p * n + k) nkp.hi
                  Al := set Al (p * n + k) nkp.lo
                  Ah := set Ah (k * n + q) nkq.hi
                  Al := set Al (k * n + q) nkq.lo
                  Ah := set Ah (q * n + k) nkq.hi
                  Al := set Al (q * n + k) nkq.lo
              let cc := c.mul c
              let ss := s.mul s
              let sc := s.mul c
              let sc2 := sc.add sc
              let npp := ((cc.mul app).sub (sc2.mul apq)).add (ss.mul aqq)
              let nqq := ((ss.mul app).add (sc2.mul apq)).add (cc.mul aqq)
              Ah := set Ah (p * n + p) npp.hi
              Al := set Al (p * n + p) npp.lo
              Ah := set Ah (q * n + q) nqq.hi
              Al := set Al (q * n + q) nqq.lo
              Ah := set Ah (p * n + q) 0.0
              Al := set Al (p * n + q) 0.0
              Ah := set Ah (q * n + p) 0.0
              Al := set Al (q * n + p) 0.0
              for k in [0:n] do
                let vkp := ddGet Vh Vl (k * n + p)
                let vkq := ddGet Vh Vl (k * n + q)
                let a1 := (c.mul vkp).sub (s.mul vkq)
                let a2 := (s.mul vkp).add (c.mul vkq)
                Vh := set Vh (k * n + p) a1.hi
                Vl := set Vl (k * n + p) a1.lo
                Vh := set Vh (k * n + q) a2.hi
                Vl := set Vl (k * n + q) a2.lo
  let mut idx : Array Nat := Array.range n
  for i in [0:n] do
    let mut m := i
    for j in [i + 1:n] do
      if get Ah (idx[j]! * n + idx[j]!) < get Ah (idx[m]! * n + idx[m]!) then m := j
    let t := idx[i]!
    idx := idx.set! i idx[m]!
    idx := idx.set! m t
  let mut out := zeros (2 * n + 2 * nn)
  for j in [0:n] do
    let col := idx[j]!
    out := set out (2 * j) (get Ah (col * n + col))
    out := set out (2 * j + 1) (get Al (col * n + col))
    let mut n2 : DD := ⟨0.0, 0.0⟩
    let mut amax := 0.0
    for i in [0:n] do
      let v := ddGet Vh Vl (i * n + col)
      n2 := n2.add (v.mul v)
      if Float.abs v.hi > Float.abs amax then amax := v.hi
    let mut inv : DD := if n2.hi > 0.0 && isFin n2.hi then one.div n2.sqrt else one
    if amax < 0.0 then inv := ⟨-inv.hi, -inv.lo⟩
    for i in [0:n] do
      let v := (ddGet Vh Vl (i * n + col)).mul inv
      let p := n + i * n + j
      out := set out (2 * p) v.hi
      out := set out (2 * p + 1) v.lo
  return out

/-! ### Complex Hessenberg + shifted QR eigensolver (`iv64m_approx_eig_ns`) -/

structure Cx where
  re : Float
  im : Float
  deriving Inhabited

namespace Cx
@[inline] def ofF (x : Float) : Cx := ⟨x, 0.0⟩
@[inline] def add (a b : Cx) : Cx := ⟨a.re + b.re, a.im + b.im⟩
@[inline] def sub (a b : Cx) : Cx := ⟨a.re - b.re, a.im - b.im⟩
@[inline] def neg (a : Cx) : Cx := ⟨-a.re, -a.im⟩
@[inline] def mul (a b : Cx) : Cx := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
@[inline] def conj (a : Cx) : Cx := ⟨a.re, -a.im⟩
@[inline] def scale (a : Cx) (x : Float) : Cx := ⟨a.re * x, a.im * x⟩
/-- `|z|` without spurious overflow. -/
def abs (a : Cx) : Float :=
  let x := Float.abs a.re
  let y := Float.abs a.im
  let m := if x > y then x else y
  if m == 0.0 || !isFin m then m
  else
    let u := x / m
    let v := y / m
    m * Float.sqrt (u * u + v * v)
/-- Smith's division. -/
def div (a b : Cx) : Cx :=
  if Float.abs b.re >= Float.abs b.im then
    let r := b.im / b.re
    let d := b.re + b.im * r
    ⟨(a.re + a.im * r) / d, (a.im - a.re * r) / d⟩
  else
    let r := b.re / b.im
    let d := b.re * r + b.im
    ⟨(a.re * r + a.im) / d, (a.im * r - a.re) / d⟩
@[inline] def divF (a : Cx) (x : Float) : Cx := ⟨a.re / x, a.im / x⟩
/-- Principal square root. -/
def sqrt (a : Cx) : Cx :=
  let m := a.abs
  if m == 0.0 then ⟨0.0, 0.0⟩
  else
    let t := Float.sqrt ((m + Float.abs a.re) / 2.0)
    if a.re >= 0.0 then ⟨t, a.im / (2.0 * t)⟩
    else ⟨Float.abs a.im / (2.0 * t), if a.im < 0.0 then -t else t⟩
end Cx

@[inline] def hypot (x y : Float) : Float := Cx.abs ⟨x, y⟩

/-- Complex matrix as two `FloatArray`s. -/
structure CM where
  re : FloatArray
  im : FloatArray

@[inline] def CM.get (M : CM) (k : Nat) : Cx := ⟨PureK.get M.re k, PureK.get M.im k⟩
@[inline] def CM.set (M : CM) (k : Nat) (z : Cx) : CM := ⟨PureK.set M.re k z.re, PureK.set M.im k z.im⟩

set_option maxRecDepth 8000 in
/-- Eigenvalues (`re, im` interleaved, `2n`), then `Xr` (`n × n`), then `Xi` (`n × n`);
    column `j` of `X` is the unit-norm eigenvector of eigenvalue `j`. -/
def approxEigNs (n : Nat) (a : FloatArray) : FloatArray := Id.run do
  if n == 0 then return FloatArray.emptyWithCapacity 0
  let nn := n * n
  let a := prefixCopy a nn
  let mut H : CM := ⟨zeros nn, zeros nn⟩
  let mut Q : CM := ⟨zeros nn, zeros nn⟩
  let eps := 2.220446049250313e-16
  let mut anorm := 0.0
  for i in [0:n] do
    for j in [0:n] do
      let x0 := get a (i * n + j)
      let x := if isFin x0 then x0 else 0.0
      H := H.set (i * n + j) (Cx.ofF x)
      anorm := anorm + Float.abs x
      Q := Q.set (i * n + j) (Cx.ofF (if i == j then 1.0 else 0.0))
  if anorm == 0.0 then anorm := 1.0
  let mut v : Array Cx := Array.replicate n ⟨0.0, 0.0⟩
  -- Householder reduction to Hessenberg form
  if n >= 3 then
   for k in [0:n - 2] do
    let mut nrm := 0.0
    for i in [k + 1:n] do nrm := hypot nrm (H.get (i * n + k)).abs
    if nrm != 0.0 then
      let x0 := H.get ((k + 1) * n + k)
      let ax0 := x0.abs
      let ph : Cx := if ax0 == 0.0 then Cx.ofF 1.0 else x0.divF ax0
      let alpha := (ph.neg).scale nrm
      for i in [k + 1:n] do v := v.set! i (H.get (i * n + k))
      v := v.set! (k + 1) ((v[k + 1]!).sub alpha)
      let mut vn := 0.0
      for i in [k + 1:n] do vn := hypot vn (v[i]!).abs
      if vn != 0.0 then
        for i in [k + 1:n] do v := v.set! i ((v[i]!).divF vn)
        -- H <- P H
        for j in [0:n] do
          let mut s : Cx := ⟨0.0, 0.0⟩
          for i in [k + 1:n] do s := s.add (((v[i]!).conj).mul (H.get (i * n + j)))
          s := s.scale 2.0
          for i in [k + 1:n] do H := H.set (i * n + j) ((H.get (i * n + j)).sub ((v[i]!).mul s))
        -- H <- H P, Q <- Q P
        for i in [0:n] do
          let mut s : Cx := ⟨0.0, 0.0⟩
          let mut t : Cx := ⟨0.0, 0.0⟩
          for j in [k + 1:n] do
            s := s.add ((H.get (i * n + j)).mul (v[j]!))
            t := t.add ((Q.get (i * n + j)).mul (v[j]!))
          s := s.scale 2.0
          t := t.scale 2.0
          for j in [k + 1:n] do
            H := H.set (i * n + j) ((H.get (i * n + j)).sub (s.mul ((v[j]!).conj)))
            Q := Q.set (i * n + j) ((Q.get (i * n + j)).sub (t.mul ((v[j]!).conj)))
        for i in [k + 2:n] do H := H.set (i * n + k) ⟨0.0, 0.0⟩
  -- Shifted QR iteration (Wilkinson shift)
  let mut cs : Array Cx := Array.replicate n ⟨0.0, 0.0⟩
  let mut sn : Array Cx := Array.replicate n ⟨0.0, 0.0⟩
  let mut hi : Nat := n   -- active window is [0, hi) i.e. C's hi = this - 1
  let mut iter := 0
  let mut total := 0
  let maxTotal := 60 * n + 100
  while hi > 0 && total < maxTotal do
    let h := hi - 1
    let mut l := 0
    let mut found := false
    let mut kk := h
    while kk >= 1 && !found do
      let mut s := (H.get (kk * n + kk)).abs + (H.get ((kk - 1) * n + (kk - 1))).abs
      if s == 0.0 then s := anorm
      if (H.get (kk * n + (kk - 1))).abs <= eps * s then
        H := H.set (kk * n + (kk - 1)) ⟨0.0, 0.0⟩
        l := kk
        found := true
      kk := kk - 1
    if l == h then
      hi := hi - 1
      iter := 0
    else
      iter := iter + 1
      total := total + 1
      let mu : Cx :=
        if iter % 10 == 0 then
          Cx.add (H.get (h * n + h)) (Cx.ofF ((H.get (h * n + (h - 1))).abs +
            (if h >= 2 then (H.get ((h - 1) * n + (h - 2))).abs else 0.0)))
        else
          let aa := H.get ((h - 1) * n + (h - 1))
          let bb := H.get ((h - 1) * n + h)
          let cc := H.get (h * n + (h - 1))
          let dd := H.get (h * n + h)
          let tr := aa.add dd
          let det := (aa.mul dd).sub (bb.mul cc)
          let disc := (((tr.mul tr).scale 0.25).sub det).sqrt
          let m1 := (tr.scale 0.5).add disc
          let m2 := (tr.scale 0.5).sub disc
          if (m1.sub dd).abs < (m2.sub dd).abs then m1 else m2
      for k in [l:h + 1] do H := H.set (k * n + k) ((H.get (k * n + k)).sub mu)
      for k in [l:h] do
        let x := H.get (k * n + k)
        let y := H.get ((k + 1) * n + k)
        let r := hypot x.abs y.abs
        let (c, s) : Cx × Cx := if r == 0.0 then (Cx.ofF 1.0, Cx.ofF 0.0) else (x.divF r, y.divF r)
        cs := cs.set! k c
        sn := sn.set! k s
        for j in [k:n] do
          let u := H.get (k * n + j)
          let w := H.get ((k + 1) * n + j)
          H := H.set (k * n + j) (((c.conj).mul u).add ((s.conj).mul w))
          H := H.set ((k + 1) * n + j) (((s.neg).mul u).add (c.mul w))
      for k in [l:h] do
        let c := cs[k]!
        let s := sn[k]!
        for i in [0:k + 2] do
          let u := H.get (i * n + k)
          let w := H.get (i * n + k + 1)
          H := H.set (i * n + k) ((u.mul c).add (w.mul s))
          H := H.set (i * n + k + 1) (((u.neg).mul (s.conj)).add (w.mul (c.conj)))
        for i in [0:n] do
          let u := Q.get (i * n + k)
          let w := Q.get (i * n + k + 1)
          Q := Q.set (i * n + k) ((u.mul c).add (w.mul s))
          Q := Q.set (i * n + k + 1) (((u.neg).mul (s.conj)).add (w.mul (c.conj)))
      for k in [l:h + 1] do H := H.set (k * n + k) ((H.get (k * n + k)).add mu)
  -- eigenvectors of the triangular factor, back-transformed by Q
  let mut tnorm := 0.0
  for i in [0:n] do
    for j in [i:n] do tnorm := tnorm + (H.get (i * n + j)).abs
  if tnorm == 0.0 then tnorm := 1.0
  let small := eps * tnorm
  let mut out := zeros (2 * n + 2 * nn)
  let mut V : CM := ⟨zeros nn, zeros nn⟩
  for k in [0:n] do
    let lam := H.get (k * n + k)
    out := set out (2 * k) lam.re
    out := set out (2 * k + 1) lam.im
    v := Array.replicate n ⟨0.0, 0.0⟩
    v := v.set! k (Cx.ofF 1.0)
    for t in [0:k] do
      let i := k - 1 - t
      let mut s : Cx := ⟨0.0, 0.0⟩
      for j in [i + 1:k + 1] do s := s.add ((H.get (i * n + j)).mul (v[j]!))
      let mut d := (H.get (i * n + i)).sub lam
      if d.abs < small then d := Cx.ofF small
      v := v.set! i ((s.neg).div d)
      let m := (v[i]!).abs
      if m > 1e150 then
        for j in [i:k + 1] do v := v.set! j ((v[j]!).scale 1e-150)
    let mut nrm := 0.0
    let mut big := 0.0
    let mut bi := 0
    for i in [0:n] do
      let mut s : Cx := ⟨0.0, 0.0⟩
      for j in [0:k + 1] do s := s.add ((Q.get (i * n + j)).mul (v[j]!))
      V := V.set (i * n + k) s
      let m := s.abs
      nrm := hypot nrm m
      if m > big then
        big := m
        bi := i
    let ph : Cx := if big == 0.0 then Cx.ofF 1.0 else ((V.get (bi * n + k)).conj).divF big
    let sc := if nrm == 0.0 then 1.0 else 1.0 / nrm
    for i in [0:n] do V := V.set (i * n + k) ((V.get (i * n + k)).mul (ph.scale sc))
  for i in [0:n] do
    for j in [0:n] do
      let z := V.get (i * n + j)
      out := set out (2 * n + i * n + j) z.re
      out := set out (2 * n + nn + i * n + j) z.im
  return out

end Interval64.PureK
