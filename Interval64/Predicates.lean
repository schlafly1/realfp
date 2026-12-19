import Interval64.Ops
import Interval64.Kernel.Interval

/-!
Geometric predicates (`orient2d`, `orient3d`, `incircle`, `insphere`, `planeSide`)
evaluated in `Interval64` and kernel `KI` with the exact fixed evaluation order
shared across C (`c/iv64_predicates.h`), Python (`realfp.predicates`), and WASM.

Copyright Roger Schlafly.  Apache-2.0.
-/

namespace Interval64

/-! ### `Interval64` evaluators (fixed evaluation order) -/

/-- Interval enclosure of `det([a - c, b - c]) = (ax - cx)*(by - cy) - (ay - cy)*(bx - cx)`. -/
def orient2dIv (ax ay bx by_ cx cy : Interval64) : Interval64 :=
  let adx := ax - cx
  let ady := ay - cy
  let bdx := bx - cx
  let bdy := by_ - cy
  adx * bdy - ady * bdx

/-- Interval enclosure of `det([a - d, b - d, c - d])`. -/
def orient3dIv
    (ax ay az bx by_ bz cx cy cz dx dy dz : Interval64) : Interval64 :=
  let adx := ax - dx; let ady := ay - dy; let adz := az - dz
  let bdx := bx - dx; let bdy := by_ - dy; let bdz := bz - dz
  let cdx := cx - dx; let cdy := cy - dy; let cdz := cz - dz
  let t1 := adx * (bdy * cdz - bdz * cdy)
  let t2 := bdx * (cdy * adz - cdz * ady)
  let t3 := cdx * (ady * bdz - adz * bdy)
  (t1 + t2) + t3

/-- Interval enclosure of the 3x3 `incircle(a, b, c, d)` determinant
    with rows `(p - d, |p - d|^2)` for `p in {a, b, c}`. -/
def incircleIv
    (ax ay bx by_ cx cy dx dy : Interval64) : Interval64 :=
  let adx := ax - dx; let ady := ay - dy
  let bdx := bx - dx; let bdy := by_ - dy
  let cdx := cx - dx; let cdy := cy - dy
  let alift := square adx + square ady
  let blift := square bdx + square bdy
  let clift := square cdx + square cdy
  let bc := bdx * cdy - bdy * cdx
  let ca := cdx * ady - cdy * adx
  let ab := adx * bdy - ady * bdx
  (alift * bc + blift * ca) + clift * ab

/-- Interval enclosure of the 4x4 `insphere(a, b, c, d, e)` determinant
    with rows `(p - e, |p - e|^2)` for `p in {a, b, c, d}`. -/
def insphereIv
    (ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez : Interval64) : Interval64 :=
  let adx := ax - ex; let ady := ay - ey; let adz := az - ez
  let bdx := bx - ex; let bdy := by_ - ey; let bdz := bz - ez
  let cdx := cx - ex; let cdy := cy - ey; let cdz := cz - ez
  let ddx := dx - ex; let ddy := dy - ey; let ddz := dz - ez
  let alift := (square adx + square ady) + square adz
  let blift := (square bdx + square bdy) + square bdz
  let clift := (square cdx + square cdy) + square cdz
  let dlift := (square ddx + square ddy) + square ddz
  let ab := adx * bdy - bdx * ady
  let bc := bdx * cdy - cdx * bdy
  let cd := cdx * ddy - ddx * cdy
  let da := ddx * ady - adx * ddy
  let ac := adx * cdy - cdx * ady
  let bd := bdx * ddy - ddx * bdy
  let abc := (adz * bc - bdz * ac) + cdz * ab
  let bcd := (bdz * cd - cdz * bd) + ddz * bc
  let cda := (cdz * da + ddz * ac) + adz * cd
  let dab := (ddz * ab + adz * bd) + bdz * da
  let s1 := dlift * abc - clift * dab
  let s2 := s1 + blift * cda
  s2 - alift * bcd

/-- Interval enclosure of `((a*x + b*y) + c*z) + d`. -/
def planeSideIv (a b c d x y z : Interval64) : Interval64 :=
  ((a * x + b * y) + c * z) + d

/-! ### Kernel `KI` evaluators (for `decide +kernel` certificates) -/

namespace KF

/-- Kernel sign tests on `KI`: strictly positive (`0 < lo`) and strictly negative (`hi < 0`). -/
def kiIsPos (r : KI) : Bool := !isNaN r.lo && !isNaN r.hi && lt 0 r.lo
def kiIsNeg (r : KI) : Bool := !isNaN r.lo && !isNaN r.hi && lt r.hi 0

def orient2dK (ax ay bx by_ cx cy : KI) : KI :=
  let adx := KI.sub ax cx
  let ady := KI.sub ay cy
  let bdx := KI.sub bx cx
  let bdy := KI.sub by_ cy
  KI.sub (KI.mul adx bdy) (KI.mul ady bdx)

def orient3dK (ax ay az bx by_ bz cx cy cz dx dy dz : KI) : KI :=
  let adx := KI.sub ax dx; let ady := KI.sub ay dy; let adz := KI.sub az dz
  let bdx := KI.sub bx dx; let bdy := KI.sub by_ dy; let bdz := KI.sub bz dz
  let cdx := KI.sub cx dx; let cdy := KI.sub cy dy; let cdz := KI.sub cz dz
  let t1 := KI.mul adx (KI.sub (KI.mul bdy cdz) (KI.mul bdz cdy))
  let t2 := KI.mul bdx (KI.sub (KI.mul cdy adz) (KI.mul cdz ady))
  let t3 := KI.mul cdx (KI.sub (KI.mul ady bdz) (KI.mul adz bdy))
  KI.add (KI.add t1 t2) t3

def incircleK (ax ay bx by_ cx cy dx dy : KI) : KI :=
  let adx := KI.sub ax dx; let ady := KI.sub ay dy
  let bdx := KI.sub bx dx; let bdy := KI.sub by_ dy
  let cdx := KI.sub cx dx; let cdy := KI.sub cy dy
  let alift := KI.add (KI.square adx) (KI.square ady)
  let blift := KI.add (KI.square bdx) (KI.square bdy)
  let clift := KI.add (KI.square cdx) (KI.square cdy)
  let bc := KI.sub (KI.mul bdx cdy) (KI.mul bdy cdx)
  let ca := KI.sub (KI.mul cdx ady) (KI.mul cdy adx)
  let ab := KI.sub (KI.mul adx bdy) (KI.mul ady bdx)
  KI.add (KI.add (KI.mul alift bc) (KI.mul blift ca)) (KI.mul clift ab)

def insphereK (ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez : KI) : KI :=
  let adx := KI.sub ax ex; let ady := KI.sub ay ey; let adz := KI.sub az ez
  let bdx := KI.sub bx ex; let bdy := KI.sub by_ ey; let bdz := KI.sub bz ez
  let cdx := KI.sub cx ex; let cdy := KI.sub cy ey; let cdz := KI.sub cz ez
  let ddx := KI.sub dx ex; let ddy := KI.sub dy ey; let ddz := KI.sub dz ez
  let alift := KI.add (KI.add (KI.square adx) (KI.square ady)) (KI.square adz)
  let blift := KI.add (KI.add (KI.square bdx) (KI.square bdy)) (KI.square bdz)
  let clift := KI.add (KI.add (KI.square cdx) (KI.square cdy)) (KI.square cdz)
  let dlift := KI.add (KI.add (KI.square ddx) (KI.square ddy)) (KI.square ddz)
  let ab := KI.sub (KI.mul adx bdy) (KI.mul bdx ady)
  let bc := KI.sub (KI.mul bdx cdy) (KI.mul cdx bdy)
  let cd := KI.sub (KI.mul cdx ddy) (KI.mul ddx cdy)
  let da := KI.sub (KI.mul ddx ady) (KI.mul adx ddy)
  let ac := KI.sub (KI.mul adx cdy) (KI.mul cdx ady)
  let bd := KI.sub (KI.mul bdx ddy) (KI.mul ddx bdy)
  let abc := KI.add (KI.sub (KI.mul adz bc) (KI.mul bdz ac)) (KI.mul cdz ab)
  let bcd := KI.add (KI.sub (KI.mul bdz cd) (KI.mul cdz bd)) (KI.mul ddz bc)
  let cda := KI.add (KI.add (KI.mul cdz da) (KI.mul ddz ac)) (KI.mul adz cd)
  let dab := KI.add (KI.add (KI.mul ddz ab) (KI.mul adz bd)) (KI.mul bdz da)
  let s1 := KI.sub (KI.mul dlift abc) (KI.mul clift dab)
  let s2 := KI.add s1 (KI.mul blift cda)
  KI.sub s2 (KI.mul alift bcd)

def planeSideK (a b c d x y z : KI) : KI :=
  KI.add (KI.add (KI.add (KI.mul a x) (KI.mul b y)) (KI.mul c z)) d

end KF
end Interval64
