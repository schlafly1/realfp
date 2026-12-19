import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Interval64.Predicates
import Interval64Proofs.KernelInterval
import RealFPMathlib.Mem
import RealFPMathlib.Ops
import RealFPMathlib.Unbounded

/-!
Soundness of the geometric predicate interval filters (`orient2d`, `orient3d`,
`incircle`, `insphere`, `planeSide`) over `ℝ`, for both `Interval64` and kernel `KI`.

When the interval evaluator returns a definite sign (`lo > 0` or `hi < 0`, or
`kiIsPos` / `kiIsNeg` in kernel mode), the exact real determinant has that exact sign.

Copyright Roger Schlafly.  Apache-2.0.
-/

open Interval64 Interval64.KF Interval64Proofs.FloatBits

namespace RealFP

/-! ### Exact real-number predicate definitions -/

def orient2dR (ax ay bx by_ cx cy : ℝ) : ℝ :=
  (ax - cx) * (by_ - cy) - (ay - cy) * (bx - cx)

def orient3dR (ax ay az bx by_ bz cx cy cz dx dy dz : ℝ) : ℝ :=
  let adx := ax - dx; let ady := ay - dy; let adz := az - dz
  let bdx := bx - dx; let bdy := by_ - dy; let bdz := bz - dz
  let cdx := cx - dx; let cdy := cy - dy; let cdz := cz - dz
  (adx * (bdy * cdz - bdz * cdy) + bdx * (cdy * adz - cdz * ady)) +
    cdx * (ady * bdz - adz * bdy)

def incircleR (ax ay bx by_ cx cy dx dy : ℝ) : ℝ :=
  let adx := ax - dx; let ady := ay - dy
  let bdx := bx - dx; let bdy := by_ - dy
  let cdx := cx - dx; let cdy := cy - dy
  let alift := adx ^ 2 + ady ^ 2
  let blift := bdx ^ 2 + bdy ^ 2
  let clift := cdx ^ 2 + cdy ^ 2
  let bc := bdx * cdy - bdy * cdx
  let ca := cdx * ady - cdy * adx
  let ab := adx * bdy - ady * bdx
  (alift * bc + blift * ca) + clift * ab

def insphereR (ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez : ℝ) : ℝ :=
  let adx := ax - ex; let ady := ay - ey; let adz := az - ez
  let bdx := bx - ex; let bdy := by_ - ey; let bdz := bz - ez
  let cdx := cx - ex; let cdy := cy - ey; let cdz := cz - ez
  let ddx := dx - ex; let ddy := dy - ey; let ddz := dz - ez
  let alift := (adx ^ 2 + ady ^ 2) + adz ^ 2
  let blift := (bdx ^ 2 + bdy ^ 2) + bdz ^ 2
  let clift := (cdx ^ 2 + cdy ^ 2) + cdz ^ 2
  let dlift := (ddx ^ 2 + ddy ^ 2) + ddz ^ 2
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
  ((dlift * abc - clift * dab) + blift * cda) - alift * bcd

def planeSideR (a b c d x y z : ℝ) : ℝ :=
  ((a * x + b * y) + c * z) + d

/-! ### Equivalence to `Matrix.det` -/

theorem orient2dR_eq_det (ax ay bx by_ cx cy : ℝ) :
    orient2dR ax ay bx by_ cx cy =
      Matrix.det !![ax - cx, ay - cy; bx - cx, by_ - cy] := by
  simp [orient2dR, Matrix.det_fin_two]

theorem orient3dR_eq_det (ax ay az bx by_ bz cx cy cz dx dy dz : ℝ) :
    orient3dR ax ay az bx by_ bz cx cy cz dx dy dz =
      Matrix.det !![ax - dx, ay - dy, az - dz;
                    bx - dx, by_ - dy, bz - dz;
                    cx - dx, cy - dy, cz - dz] := by
  simp [orient3dR, Matrix.det_fin_three]
  ring

theorem incircleR_eq_det (ax ay bx by_ cx cy dx dy : ℝ) :
    incircleR ax ay bx by_ cx cy dx dy =
      Matrix.det !![ax - dx, ay - dy, (ax - dx) ^ 2 + (ay - dy) ^ 2;
                    bx - dx, by_ - dy, (bx - dx) ^ 2 + (by_ - dy) ^ 2;
                    cx - dx, cy - dy, (cx - dx) ^ 2 + (cy - dy) ^ 2] := by
  simp [incircleR, Matrix.det_fin_three]
  ring

theorem insphereR_eq_det (ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez : ℝ) :
    insphereR ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez =
      Matrix.det !![ax - ex, ay - ey, az - ez, (ax - ex) ^ 2 + (ay - ey) ^ 2 + (az - ez) ^ 2;
                    bx - ex, by_ - ey, bz - ez, (bx - ex) ^ 2 + (by_ - ey) ^ 2 + (bz - ez) ^ 2;
                    cx - ex, cy - ey, cz - ez, (cx - ex) ^ 2 + (cy - ey) ^ 2 + (cz - ez) ^ 2;
                    dx - ex, dy - ey, dz - ez, (dx - ex) ^ 2 + (dy - ey) ^ 2 + (dz - ez) ^ 2] := by
  simp [insphereR, Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

/-! ### `Interval64` enclosure soundness -/

theorem orient2dR_mem_orient2dIv
    {AX AY BX BY CX CY : Interval64} {ax ay bx by_ cx cy : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (hbx : bx ∈ BX) (hby : by_ ∈ BY)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY) :
    orient2dR ax ay bx by_ cx cy ∈ orient2dIv AX AY BX BY CX CY := by
  unfold orient2dR orient2dIv
  exact sub_mem_toSet (mem_toSet_mul (sub_mem_toSet hax hcx) (sub_mem_toSet hby hcy))
                      (mem_toSet_mul (sub_mem_toSet hay hcy) (sub_mem_toSet hbx hcx))

theorem orient3dR_mem_orient3dIv
    {AX AY AZ BX BY BZ CX CY CZ DX DY DZ : Interval64}
    {ax ay az bx by_ bz cx cy cz dx dy dz : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (haz : az ∈ AZ)
    (hbx : bx ∈ BX) (hby : by_ ∈ BY) (hbz : bz ∈ BZ)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY) (hcz : cz ∈ CZ)
    (hdx : dx ∈ DX) (hdy : dy ∈ DY) (hdz : dz ∈ DZ) :
    orient3dR ax ay az bx by_ bz cx cy cz dx dy dz ∈
      orient3dIv AX AY AZ BX BY BZ CX CY CZ DX DY DZ := by
  unfold orient3dR orient3dIv
  have hadx := sub_mem_toSet hax hdx; have hady := sub_mem_toSet hay hdy; have hadz := sub_mem_toSet haz hdz
  have hbdx := sub_mem_toSet hbx hdx; have hbdy := sub_mem_toSet hby hdy; have hbdz := sub_mem_toSet hbz hdz
  have hcdx := sub_mem_toSet hcx hdx; have hcdy := sub_mem_toSet hcy hdy; have hcdz := sub_mem_toSet hcz hdz
  have ht1 := mem_toSet_mul hadx (sub_mem_toSet (mem_toSet_mul hbdy hcdz) (mem_toSet_mul hbdz hcdy))
  have ht2 := mem_toSet_mul hbdx (sub_mem_toSet (mem_toSet_mul hcdy hadz) (mem_toSet_mul hcdz hady))
  have ht3 := mem_toSet_mul hcdx (sub_mem_toSet (mem_toSet_mul hady hbdz) (mem_toSet_mul hadz hbdy))
  exact add_mem_toSet (add_mem_toSet ht1 ht2) ht3

theorem incircleR_mem_incircleIv
    {AX AY BX BY CX CY DX DY : Interval64} {ax ay bx by_ cx cy dx dy : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (hbx : bx ∈ BX) (hby : by_ ∈ BY)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY) (hdx : dx ∈ DX) (hdy : dy ∈ DY) :
    incircleR ax ay bx by_ cx cy dx dy ∈ incircleIv AX AY BX BY CX CY DX DY := by
  unfold incircleR incircleIv
  have hadx := sub_mem_toSet hax hdx; have hady := sub_mem_toSet hay hdy
  have hbdx := sub_mem_toSet hbx hdx; have hbdy := sub_mem_toSet hby hdy
  have hcdx := sub_mem_toSet hcx hdx; have hcdy := sub_mem_toSet hcy hdy
  have halift := add_mem_toSet (mem_square hadx) (mem_square hady)
  have hblift := add_mem_toSet (mem_square hbdx) (mem_square hbdy)
  have hclift := add_mem_toSet (mem_square hcdx) (mem_square hcdy)
  have hbc := sub_mem_toSet (mem_toSet_mul hbdx hcdy) (mem_toSet_mul hbdy hcdx)
  have hca := sub_mem_toSet (mem_toSet_mul hcdx hady) (mem_toSet_mul hcdy hadx)
  have hab := sub_mem_toSet (mem_toSet_mul hadx hbdy) (mem_toSet_mul hady hbdx)
  exact add_mem_toSet (add_mem_toSet (mem_toSet_mul halift hbc) (mem_toSet_mul hblift hca))
                      (mem_toSet_mul hclift hab)

theorem insphereR_mem_insphereIv
    {AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ : Interval64}
    {ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (haz : az ∈ AZ)
    (hbx : bx ∈ BX) (hby : by_ ∈ BY) (hbz : bz ∈ BZ)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY) (hcz : cz ∈ CZ)
    (hdx : dx ∈ DX) (hdy : dy ∈ DY) (hdz : dz ∈ DZ)
    (hex : ex ∈ EX) (hey : ey ∈ EY) (hez : ez ∈ EZ) :
    insphereR ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez ∈
      insphereIv AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ := by
  unfold insphereR insphereIv
  have hadx := sub_mem_toSet hax hex; have hady := sub_mem_toSet hay hey; have hadz := sub_mem_toSet haz hez
  have hbdx := sub_mem_toSet hbx hex; have hbdy := sub_mem_toSet hby hey; have hbdz := sub_mem_toSet hbz hez
  have hcdx := sub_mem_toSet hcx hex; have hcdy := sub_mem_toSet hcy hey; have hcdz := sub_mem_toSet hcz hez
  have hddx := sub_mem_toSet hdx hex; have hddy := sub_mem_toSet hdy hey; have hddz := sub_mem_toSet hdz hez
  have halift := add_mem_toSet (add_mem_toSet (mem_square hadx) (mem_square hady)) (mem_square hadz)
  have hblift := add_mem_toSet (add_mem_toSet (mem_square hbdx) (mem_square hbdy)) (mem_square hbdz)
  have hclift := add_mem_toSet (add_mem_toSet (mem_square hcdx) (mem_square hcdy)) (mem_square hcdz)
  have hdlift := add_mem_toSet (add_mem_toSet (mem_square hddx) (mem_square hddy)) (mem_square hddz)
  have hab := sub_mem_toSet (mem_toSet_mul hadx hbdy) (mem_toSet_mul hbdx hady)
  have hbc := sub_mem_toSet (mem_toSet_mul hbdx hcdy) (mem_toSet_mul hcdx hbdy)
  have hcd := sub_mem_toSet (mem_toSet_mul hcdx hddy) (mem_toSet_mul hddx hcdy)
  have hda := sub_mem_toSet (mem_toSet_mul hddx hady) (mem_toSet_mul hadx hddy)
  have hac := sub_mem_toSet (mem_toSet_mul hadx hcdy) (mem_toSet_mul hcdx hady)
  have hbd := sub_mem_toSet (mem_toSet_mul hbdx hddy) (mem_toSet_mul hddx hbdy)
  have habc := add_mem_toSet (sub_mem_toSet (mem_toSet_mul hadz hbc) (mem_toSet_mul hbdz hac)) (mem_toSet_mul hcdz hab)
  have hbcd := add_mem_toSet (sub_mem_toSet (mem_toSet_mul hbdz hcd) (mem_toSet_mul hcdz hbd)) (mem_toSet_mul hddz hbc)
  have hcda := add_mem_toSet (add_mem_toSet (mem_toSet_mul hcdz hda) (mem_toSet_mul hddz hac)) (mem_toSet_mul hadz hcd)
  have hdab := add_mem_toSet (add_mem_toSet (mem_toSet_mul hddz hab) (mem_toSet_mul hadz hbd)) (mem_toSet_mul hbdz hda)
  have hs1 := sub_mem_toSet (mem_toSet_mul hdlift habc) (mem_toSet_mul hclift hdab)
  have hs2 := add_mem_toSet hs1 (mem_toSet_mul hblift hcda)
  exact sub_mem_toSet hs2 (mem_toSet_mul halift hbcd)

theorem planeSideR_mem_planeSideIv
    {A B C D X Y Z : Interval64} {a b c d x y z : ℝ}
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D)
    (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z) :
    planeSideR a b c d x y z ∈ planeSideIv A B C D X Y Z := by
  unfold planeSideR planeSideIv
  exact add_mem_toSet (add_mem_toSet (add_mem_toSet (mem_toSet_mul ha hx) (mem_toSet_mul hb hy))
                                     (mem_toSet_mul hc hz)) hd

/-! ### Definite sign soundness for `Interval64` -/

theorem pos_of_mem_lo {R : Interval64} {x : ℝ} (hx : x ∈ R) (h : (0 : Float) < R.lo) : 0 < x := by
  obtain ⟨⟨hl, hl'⟩, -⟩ := mem_toSet_iff_toE.1 hx
  have : (0 : EReal) < R.lo.toE := (zero_lt_iff_toE hl).1 h
  exact EReal.coe_pos.1 (lt_of_lt_of_le this hl')

theorem neg_of_mem_hi {R : Interval64} {x : ℝ} (hx : x ∈ R) (h : R.hi < (0 : Float)) : x < 0 := by
  obtain ⟨-, hh, hh'⟩ := mem_toSet_iff_toE.1 hx
  have : R.hi.toE < (0 : EReal) := (lt_zero_iff_toE hh).1 h
  exact EReal.coe_neg'.1 (lt_of_le_of_lt hh' this)


theorem orient2dR_pos_of_lo_pos
    {AX AY BX BY CX CY : Interval64} {ax ay bx by_ cx cy : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (hbx : bx ∈ BX) (hby : by_ ∈ BY)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY)
    (hpos : (0 : Float) < (orient2dIv AX AY BX BY CX CY).lo) :
    0 < orient2dR ax ay bx by_ cx cy :=
  pos_of_mem_lo (orient2dR_mem_orient2dIv hax hay hbx hby hcx hcy) hpos

theorem orient2dR_neg_of_hi_neg
    {AX AY BX BY CX CY : Interval64} {ax ay bx by_ cx cy : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (hbx : bx ∈ BX) (hby : by_ ∈ BY)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY)
    (hneg : (orient2dIv AX AY BX BY CX CY).hi < (0 : Float)) :
    orient2dR ax ay bx by_ cx cy < 0 :=
  neg_of_mem_hi (orient2dR_mem_orient2dIv hax hay hbx hby hcx hcy) hneg

theorem orient3dR_pos_of_lo_pos
    {AX AY AZ BX BY BZ CX CY CZ DX DY DZ : Interval64}
    {ax ay az bx by_ bz cx cy cz dx dy dz : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (haz : az ∈ AZ)
    (hbx : bx ∈ BX) (hby : by_ ∈ BY) (hbz : bz ∈ BZ)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY) (hcz : cz ∈ CZ)
    (hdx : dx ∈ DX) (hdy : dy ∈ DY) (hdz : dz ∈ DZ)
    (hpos : (0 : Float) < (orient3dIv AX AY AZ BX BY BZ CX CY CZ DX DY DZ).lo) :
    0 < orient3dR ax ay az bx by_ bz cx cy cz dx dy dz :=
  pos_of_mem_lo (orient3dR_mem_orient3dIv hax hay haz hbx hby hbz hcx hcy hcz hdx hdy hdz) hpos

theorem orient3dR_neg_of_hi_neg
    {AX AY AZ BX BY BZ CX CY CZ DX DY DZ : Interval64}
    {ax ay az bx by_ bz cx cy cz dx dy dz : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (haz : az ∈ AZ)
    (hbx : bx ∈ BX) (hby : by_ ∈ BY) (hbz : bz ∈ BZ)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY) (hcz : cz ∈ CZ)
    (hdx : dx ∈ DX) (hdy : dy ∈ DY) (hdz : dz ∈ DZ)
    (hneg : (orient3dIv AX AY AZ BX BY BZ CX CY CZ DX DY DZ).hi < (0 : Float)) :
    orient3dR ax ay az bx by_ bz cx cy cz dx dy dz < 0 :=
  neg_of_mem_hi (orient3dR_mem_orient3dIv hax hay haz hbx hby hbz hcx hcy hcz hdx hdy hdz) hneg

theorem incircleR_pos_of_lo_pos
    {AX AY BX BY CX CY DX DY : Interval64} {ax ay bx by_ cx cy dx dy : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (hbx : bx ∈ BX) (hby : by_ ∈ BY)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY) (hdx : dx ∈ DX) (hdy : dy ∈ DY)
    (hpos : (0 : Float) < (incircleIv AX AY BX BY CX CY DX DY).lo) :
    0 < incircleR ax ay bx by_ cx cy dx dy :=
  pos_of_mem_lo (incircleR_mem_incircleIv hax hay hbx hby hcx hcy hdx hdy) hpos

theorem incircleR_neg_of_hi_neg
    {AX AY BX BY CX CY DX DY : Interval64} {ax ay bx by_ cx cy dx dy : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (hbx : bx ∈ BX) (hby : by_ ∈ BY)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY) (hdx : dx ∈ DX) (hdy : dy ∈ DY)
    (hneg : (incircleIv AX AY BX BY CX CY DX DY).hi < (0 : Float)) :
    incircleR ax ay bx by_ cx cy dx dy < 0 :=
  neg_of_mem_hi (incircleR_mem_incircleIv hax hay hbx hby hcx hcy hdx hdy) hneg

theorem insphereR_pos_of_lo_pos
    {AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ : Interval64}
    {ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (haz : az ∈ AZ)
    (hbx : bx ∈ BX) (hby : by_ ∈ BY) (hbz : bz ∈ BZ)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY) (hcz : cz ∈ CZ)
    (hdx : dx ∈ DX) (hdy : dy ∈ DY) (hdz : dz ∈ DZ)
    (hex : ex ∈ EX) (hey : ey ∈ EY) (hez : ez ∈ EZ)
    (hpos : (0 : Float) < (insphereIv AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ).lo) :
    0 < insphereR ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez :=
  pos_of_mem_lo (insphereR_mem_insphereIv hax hay haz hbx hby hbz hcx hcy hcz hdx hdy hdz hex hey hez) hpos

theorem insphereR_neg_of_hi_neg
    {AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ : Interval64}
    {ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez : ℝ}
    (hax : ax ∈ AX) (hay : ay ∈ AY) (haz : az ∈ AZ)
    (hbx : bx ∈ BX) (hby : by_ ∈ BY) (hbz : bz ∈ BZ)
    (hcx : cx ∈ CX) (hcy : cy ∈ CY) (hcz : cz ∈ CZ)
    (hdx : dx ∈ DX) (hdy : dy ∈ DY) (hdz : dz ∈ DZ)
    (hex : ex ∈ EX) (hey : ey ∈ EY) (hez : ez ∈ EZ)
    (hneg : (insphereIv AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ).hi < (0 : Float)) :
    insphereR ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez < 0 :=
  neg_of_mem_hi (insphereR_mem_insphereIv hax hay haz hbx hby hbz hcx hcy hcz hdx hdy hdz hex hey hez) hneg

theorem planeSideR_pos_of_lo_pos
    {A B C D X Y Z : Interval64} {a b c d x y z : ℝ}
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D)
    (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z)
    (hpos : (0 : Float) < (planeSideIv A B C D X Y Z).lo) :
    0 < planeSideR a b c d x y z :=
  pos_of_mem_lo (planeSideR_mem_planeSideIv ha hb hc hd hx hy hz) hpos

theorem planeSideR_neg_of_hi_neg
    {A B C D X Y Z : Interval64} {a b c d x y z : ℝ}
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D)
    (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z)
    (hneg : (planeSideIv A B C D X Y Z).hi < (0 : Float)) :
    planeSideR a b c d x y z < 0 :=
  neg_of_mem_hi (planeSideR_mem_planeSideIv ha hb hc hd hx hy hz) hneg

/-! ### Kernel `KI` bridge and `decide +kernel` sign soundness -/

theorem pos_of_kiIsPos {R : KI} (hR : WF R) {x : ℝ} (hx : x ∈ toI R)
    (hpos : kiIsPos R = true) : 0 < x := by
  unfold kiIsPos at hpos
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpos
  have hlt : (0 : Float) < (toI R).lo := by
    have := Interval64.KF.lt_toF (by decide : (0 : Nat) < 2 ^ 64) hR.1
    have h0 : toF 0 = (0 : Float) := by decide
    rw [h0] at this
    exact of_decide_eq_true (this.trans hpos.2)
  exact pos_of_mem_lo hx hlt

theorem neg_of_kiIsNeg {R : KI} (hR : WF R) {x : ℝ} (hx : x ∈ toI R)
    (hneg : kiIsNeg R = true) : x < 0 := by
  unfold kiIsNeg at hneg
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hneg
  have hlt : (toI R).hi < (0 : Float) := by
    have := Interval64.KF.lt_toF hR.2 (by decide : (0 : Nat) < 2 ^ 64)
    have h0 : toF 0 = (0 : Float) := by decide
    rw [h0] at this
    exact of_decide_eq_true (this.trans hneg.2)
  exact neg_of_mem_hi hx hlt

theorem orient2dK_toI {AX AY BX BY CX CY : KI}
    (hax : WF AX) (hay : WF AY) (hbx : WF BX) (hby : WF BY) (hcx : WF CX) (hcy : WF CY) :
    toI (orient2dK AX AY BX BY CX CY) =
      orient2dIv (toI AX) (toI AY) (toI BX) (toI BY) (toI CX) (toI CY) ∧
    WF (orient2dK AX AY BX BY CX CY) := by
  unfold orient2dK orient2dIv
  have w1 := sub_wf hax hcx; have w2 := sub_wf hay hcy
  have w3 := sub_wf hbx hcx; have w4 := sub_wf hby hcy
  refine ⟨?_, sub_wf (mul_wf w1 w4) (mul_wf w2 w3)⟩
  rw [sub_toI (mul_wf w1 w4) (mul_wf w2 w3), mul_toI w1 w4, mul_toI w2 w3,
      sub_toI hax hcx, sub_toI hay hcy, sub_toI hbx hcx, sub_toI hby hcy]

theorem orient3dK_toI {AX AY AZ BX BY BZ CX CY CZ DX DY DZ : KI}
    (hax : WF AX) (hay : WF AY) (haz : WF AZ)
    (hbx : WF BX) (hby : WF BY) (hbz : WF BZ)
    (hcx : WF CX) (hcy : WF CY) (hcz : WF CZ)
    (hdx : WF DX) (hdy : WF DY) (hdz : WF DZ) :
    toI (orient3dK AX AY AZ BX BY BZ CX CY CZ DX DY DZ) =
      orient3dIv (toI AX) (toI AY) (toI AZ) (toI BX) (toI BY) (toI BZ)
                 (toI CX) (toI CY) (toI CZ) (toI DX) (toI DY) (toI DZ) ∧
    WF (orient3dK AX AY AZ BX BY BZ CX CY CZ DX DY DZ) := by
  unfold orient3dK orient3dIv
  have wadx := sub_wf hax hdx; have wady := sub_wf hay hdy; have wadz := sub_wf haz hdz
  have wbdx := sub_wf hbx hdx; have wbdy := sub_wf hby hdy; have wbdz := sub_wf hbz hdz
  have wcdx := sub_wf hcx hdx; have wcdy := sub_wf hcy hdy; have wcdz := sub_wf hcz hdz
  have wm1 := sub_wf (mul_wf wbdy wcdz) (mul_wf wbdz wcdy)
  have wm2 := sub_wf (mul_wf wcdy wadz) (mul_wf wcdz wady)
  have wm3 := sub_wf (mul_wf wady wbdz) (mul_wf wadz wbdy)
  have wt1 := mul_wf wadx wm1; have wt2 := mul_wf wbdx wm2; have wt3 := mul_wf wcdx wm3
  refine ⟨?_, add_wf (add_wf wt1 wt2) wt3⟩
  rw [add_toI (add_wf wt1 wt2) wt3, add_toI wt1 wt2,
      mul_toI wadx wm1, mul_toI wbdx wm2, mul_toI wcdx wm3,
      sub_toI (mul_wf wbdy wcdz) (mul_wf wbdz wcdy),
      sub_toI (mul_wf wcdy wadz) (mul_wf wcdz wady),
      sub_toI (mul_wf wady wbdz) (mul_wf wadz wbdy),
      mul_toI wbdy wcdz, mul_toI wbdz wcdy, mul_toI wcdy wadz, mul_toI wcdz wady,
      mul_toI wady wbdz, mul_toI wadz wbdy,
      sub_toI hax hdx, sub_toI hay hdy, sub_toI haz hdz,
      sub_toI hbx hdx, sub_toI hby hdy, sub_toI hbz hdz,
      sub_toI hcx hdx, sub_toI hcy hdy, sub_toI hcz hdz]

theorem incircleK_toI {AX AY BX BY CX CY DX DY : KI}
    (hax : WF AX) (hay : WF AY) (hbx : WF BX) (hby : WF BY)
    (hcx : WF CX) (hcy : WF CY) (hdx : WF DX) (hdy : WF DY) :
    toI (incircleK AX AY BX BY CX CY DX DY) =
      incircleIv (toI AX) (toI AY) (toI BX) (toI BY) (toI CX) (toI CY) (toI DX) (toI DY) ∧
    WF (incircleK AX AY BX BY CX CY DX DY) := by
  unfold incircleK incircleIv
  have wadx := sub_wf hax hdx; have wady := sub_wf hay hdy
  have wbdx := sub_wf hbx hdx; have wbdy := sub_wf hby hdy
  have wcdx := sub_wf hcx hdx; have wcdy := sub_wf hcy hdy
  have wal := add_wf (square_wf wadx) (square_wf wady)
  have wbl := add_wf (square_wf wbdx) (square_wf wbdy)
  have wcl := add_wf (square_wf wcdx) (square_wf wcdy)
  have wbc := sub_wf (mul_wf wbdx wcdy) (mul_wf wbdy wcdx)
  have wca := sub_wf (mul_wf wcdx wady) (mul_wf wcdy wadx)
  have wab := sub_wf (mul_wf wadx wbdy) (mul_wf wady wbdx)
  have wt1 := mul_wf wal wbc; have wt2 := mul_wf wbl wca; have wt3 := mul_wf wcl wab
  refine ⟨?_, add_wf (add_wf wt1 wt2) wt3⟩
  rw [add_toI (add_wf wt1 wt2) wt3, add_toI wt1 wt2,
      mul_toI wal wbc, mul_toI wbl wca, mul_toI wcl wab,
      add_toI (square_wf wadx) (square_wf wady),
      add_toI (square_wf wbdx) (square_wf wbdy),
      add_toI (square_wf wcdx) (square_wf wcdy),
      square_toI wadx, square_toI wady, square_toI wbdx, square_toI wbdy,
      square_toI wcdx, square_toI wcdy,
      sub_toI (mul_wf wbdx wcdy) (mul_wf wbdy wcdx),
      sub_toI (mul_wf wcdx wady) (mul_wf wcdy wadx),
      sub_toI (mul_wf wadx wbdy) (mul_wf wady wbdx),
      mul_toI wbdx wcdy, mul_toI wbdy wcdx, mul_toI wcdx wady, mul_toI wcdy wadx,
      mul_toI wadx wbdy, mul_toI wady wbdx,
      sub_toI hax hdx, sub_toI hay hdy, sub_toI hbx hdx, sub_toI hby hdy,
      sub_toI hcx hdx, sub_toI hcy hdy]

theorem insphereK_toI {AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ : KI}
    (hax : WF AX) (hay : WF AY) (haz : WF AZ)
    (hbx : WF BX) (hby : WF BY) (hbz : WF BZ)
    (hcx : WF CX) (hcy : WF CY) (hcz : WF CZ)
    (hdx : WF DX) (hdy : WF DY) (hdz : WF DZ)
    (hex : WF EX) (hey : WF EY) (hez : WF EZ) :
    toI (insphereK AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ) =
      insphereIv (toI AX) (toI AY) (toI AZ) (toI BX) (toI BY) (toI BZ)
                 (toI CX) (toI CY) (toI CZ) (toI DX) (toI DY) (toI DZ)
                 (toI EX) (toI EY) (toI EZ) ∧
    WF (insphereK AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ) := by
  unfold insphereK insphereIv
  have wadx := sub_wf hax hex; have wady := sub_wf hay hey; have wadz := sub_wf haz hez
  have wbdx := sub_wf hbx hex; have wbdy := sub_wf hby hey; have wbdz := sub_wf hbz hez
  have wcdx := sub_wf hcx hex; have wcdy := sub_wf hcy hey; have wcdz := sub_wf hcz hez
  have wddx := sub_wf hdx hex; have wddy := sub_wf hdy hey; have wddz := sub_wf hdz hez
  have wal := add_wf (add_wf (square_wf wadx) (square_wf wady)) (square_wf wadz)
  have wbl := add_wf (add_wf (square_wf wbdx) (square_wf wbdy)) (square_wf wbdz)
  have wcl := add_wf (add_wf (square_wf wcdx) (square_wf wcdy)) (square_wf wcdz)
  have wdl := add_wf (add_wf (square_wf wddx) (square_wf wddy)) (square_wf wddz)
  have wab := sub_wf (mul_wf wadx wbdy) (mul_wf wbdx wady)
  have wbc := sub_wf (mul_wf wbdx wcdy) (mul_wf wcdx wbdy)
  have wcd := sub_wf (mul_wf wcdx wddy) (mul_wf wddx wcdy)
  have wda := sub_wf (mul_wf wddx wady) (mul_wf wadx wddy)
  have wac := sub_wf (mul_wf wadx wcdy) (mul_wf wcdx wady)
  have wbd := sub_wf (mul_wf wbdx wddy) (mul_wf wddx wbdy)
  have wabc := add_wf (sub_wf (mul_wf wadz wbc) (mul_wf wbdz wac)) (mul_wf wcdz wab)
  have wbcd := add_wf (sub_wf (mul_wf wbdz wcd) (mul_wf wcdz wbd)) (mul_wf wddz wbc)
  have wcda := add_wf (add_wf (mul_wf wcdz wda) (mul_wf wddz wac)) (mul_wf wadz wcd)
  have wdab := add_wf (add_wf (mul_wf wddz wab) (mul_wf wadz wbd)) (mul_wf wbdz wda)
  have ws1 := sub_wf (mul_wf wdl wabc) (mul_wf wcl wdab)
  have ws2 := add_wf ws1 (mul_wf wbl wcda)
  refine ⟨?_, sub_wf ws2 (mul_wf wal wbcd)⟩
  rw [sub_toI ws2 (mul_wf wal wbcd), add_toI ws1 (mul_wf wbl wcda),
      sub_toI (mul_wf wdl wabc) (mul_wf wcl wdab),
      mul_toI wdl wabc, mul_toI wcl wdab, mul_toI wbl wcda, mul_toI wal wbcd,
      add_toI (sub_wf (mul_wf wadz wbc) (mul_wf wbdz wac)) (mul_wf wcdz wab),
      sub_toI (mul_wf wadz wbc) (mul_wf wbdz wac),
      add_toI (sub_wf (mul_wf wbdz wcd) (mul_wf wcdz wbd)) (mul_wf wddz wbc),
      sub_toI (mul_wf wbdz wcd) (mul_wf wcdz wbd),
      add_toI (add_wf (mul_wf wcdz wda) (mul_wf wddz wac)) (mul_wf wadz wcd),
      add_toI (mul_wf wcdz wda) (mul_wf wddz wac),
      add_toI (add_wf (mul_wf wddz wab) (mul_wf wadz wbd)) (mul_wf wbdz wda),
      add_toI (mul_wf wddz wab) (mul_wf wadz wbd),
      mul_toI wadz wbc, mul_toI wbdz wac, mul_toI wcdz wab,
      mul_toI wbdz wcd, mul_toI wcdz wbd, mul_toI wddz wbc,
      mul_toI wcdz wda, mul_toI wddz wac, mul_toI wadz wcd,
      mul_toI wddz wab, mul_toI wadz wbd, mul_toI wbdz wda,
      sub_toI (mul_wf wadx wbdy) (mul_wf wbdx wady),
      sub_toI (mul_wf wbdx wcdy) (mul_wf wcdx wbdy),
      sub_toI (mul_wf wcdx wddy) (mul_wf wddx wcdy),
      sub_toI (mul_wf wddx wady) (mul_wf wadx wddy),
      sub_toI (mul_wf wadx wcdy) (mul_wf wcdx wady),
      sub_toI (mul_wf wbdx wddy) (mul_wf wddx wbdy),
      mul_toI wadx wbdy, mul_toI wbdx wady, mul_toI wbdx wcdy, mul_toI wcdx wbdy,
      mul_toI wcdx wddy, mul_toI wddx wcdy, mul_toI wddx wady, mul_toI wadx wddy,
      mul_toI wadx wcdy, mul_toI wcdx wady, mul_toI wbdx wddy, mul_toI wddx wbdy,
      add_toI (add_wf (square_wf wadx) (square_wf wady)) (square_wf wadz),
      add_toI (square_wf wadx) (square_wf wady),
      add_toI (add_wf (square_wf wbdx) (square_wf wbdy)) (square_wf wbdz),
      add_toI (square_wf wbdx) (square_wf wbdy),
      add_toI (add_wf (square_wf wcdx) (square_wf wcdy)) (square_wf wcdz),
      add_toI (square_wf wcdx) (square_wf wcdy),
      add_toI (add_wf (square_wf wddx) (square_wf wddy)) (square_wf wddz),
      add_toI (square_wf wddx) (square_wf wddy),
      square_toI wadx, square_toI wady, square_toI wadz,
      square_toI wbdx, square_toI wbdy, square_toI wbdz,
      square_toI wcdx, square_toI wcdy, square_toI wcdz,
      square_toI wddx, square_toI wddy, square_toI wddz,
      sub_toI hax hex, sub_toI hay hey, sub_toI haz hez,
      sub_toI hbx hex, sub_toI hby hey, sub_toI hbz hez,
      sub_toI hcx hex, sub_toI hcy hey, sub_toI hcz hez,
      sub_toI hdx hex, sub_toI hdy hey, sub_toI hdz hez]

theorem planeSideK_toI {A B C D X Y Z : KI}
    (ha : WF A) (hb : WF B) (hc : WF C) (hd : WF D)
    (hx : WF X) (hy : WF Y) (hz : WF Z) :
    toI (planeSideK A B C D X Y Z) =
      planeSideIv (toI A) (toI B) (toI C) (toI D) (toI X) (toI Y) (toI Z) ∧
    WF (planeSideK A B C D X Y Z) := by
  unfold planeSideK planeSideIv
  have w1 := mul_wf ha hx; have w2 := mul_wf hb hy; have w3 := mul_wf hc hz
  refine ⟨?_, add_wf (add_wf (add_wf w1 w2) w3) hd⟩
  rw [add_toI (add_wf (add_wf w1 w2) w3) hd, add_toI (add_wf w1 w2) w3, add_toI w1 w2,
      mul_toI ha hx, mul_toI hb hy, mul_toI hc hz]

theorem orient2dR_pos_of_K {AX AY BX BY CX CY : KI} {ax ay bx by_ cx cy : ℝ}
    (w1 : WF AX) (w2 : WF AY) (w3 : WF BX) (w4 : WF BY) (w5 : WF CX) (w6 : WF CY)
    (h1 : ax ∈ toI AX) (h2 : ay ∈ toI AY) (h3 : bx ∈ toI BX) (h4 : by_ ∈ toI BY)
    (h5 : cx ∈ toI CX) (h6 : cy ∈ toI CY)
    (hpos : kiIsPos (orient2dK AX AY BX BY CX CY) = true) :
    0 < orient2dR ax ay bx by_ cx cy := by
  obtain ⟨heq, hwf⟩ := orient2dK_toI w1 w2 w3 w4 w5 w6
  exact pos_of_kiIsPos hwf (heq ▸ orient2dR_mem_orient2dIv h1 h2 h3 h4 h5 h6) hpos

theorem orient2dR_neg_of_K {AX AY BX BY CX CY : KI} {ax ay bx by_ cx cy : ℝ}
    (w1 : WF AX) (w2 : WF AY) (w3 : WF BX) (w4 : WF BY) (w5 : WF CX) (w6 : WF CY)
    (h1 : ax ∈ toI AX) (h2 : ay ∈ toI AY) (h3 : bx ∈ toI BX) (h4 : by_ ∈ toI BY)
    (h5 : cx ∈ toI CX) (h6 : cy ∈ toI CY)
    (hneg : kiIsNeg (orient2dK AX AY BX BY CX CY) = true) :
    orient2dR ax ay bx by_ cx cy < 0 := by
  obtain ⟨heq, hwf⟩ := orient2dK_toI w1 w2 w3 w4 w5 w6
  exact neg_of_kiIsNeg hwf (heq ▸ orient2dR_mem_orient2dIv h1 h2 h3 h4 h5 h6) hneg

theorem orient3dR_pos_of_K {AX AY AZ BX BY BZ CX CY CZ DX DY DZ : KI}
    {ax ay az bx by_ bz cx cy cz dx dy dz : ℝ}
    (w1 : WF AX) (w2 : WF AY) (w3 : WF AZ) (w4 : WF BX) (w5 : WF BY) (w6 : WF BZ)
    (w7 : WF CX) (w8 : WF CY) (w9 : WF CZ) (w10 : WF DX) (w11 : WF DY) (w12 : WF DZ)
    (h1 : ax ∈ toI AX) (h2 : ay ∈ toI AY) (h3 : az ∈ toI AZ)
    (h4 : bx ∈ toI BX) (h5 : by_ ∈ toI BY) (h6 : bz ∈ toI BZ)
    (h7 : cx ∈ toI CX) (h8 : cy ∈ toI CY) (h9 : cz ∈ toI CZ)
    (h10 : dx ∈ toI DX) (h11 : dy ∈ toI DY) (h12 : dz ∈ toI DZ)
    (hpos : kiIsPos (orient3dK AX AY AZ BX BY BZ CX CY CZ DX DY DZ) = true) :
    0 < orient3dR ax ay az bx by_ bz cx cy cz dx dy dz := by
  obtain ⟨heq, hwf⟩ := orient3dK_toI w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
  exact pos_of_kiIsPos hwf (heq ▸ orient3dR_mem_orient3dIv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hpos

theorem orient3dR_neg_of_K {AX AY AZ BX BY BZ CX CY CZ DX DY DZ : KI}
    {ax ay az bx by_ bz cx cy cz dx dy dz : ℝ}
    (w1 : WF AX) (w2 : WF AY) (w3 : WF AZ) (w4 : WF BX) (w5 : WF BY) (w6 : WF BZ)
    (w7 : WF CX) (w8 : WF CY) (w9 : WF CZ) (w10 : WF DX) (w11 : WF DY) (w12 : WF DZ)
    (h1 : ax ∈ toI AX) (h2 : ay ∈ toI AY) (h3 : az ∈ toI AZ)
    (h4 : bx ∈ toI BX) (h5 : by_ ∈ toI BY) (h6 : bz ∈ toI BZ)
    (h7 : cx ∈ toI CX) (h8 : cy ∈ toI CY) (h9 : cz ∈ toI CZ)
    (h10 : dx ∈ toI DX) (h11 : dy ∈ toI DY) (h12 : dz ∈ toI DZ)
    (hneg : kiIsNeg (orient3dK AX AY AZ BX BY BZ CX CY CZ DX DY DZ) = true) :
    orient3dR ax ay az bx by_ bz cx cy cz dx dy dz < 0 := by
  obtain ⟨heq, hwf⟩ := orient3dK_toI w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
  exact neg_of_kiIsNeg hwf (heq ▸ orient3dR_mem_orient3dIv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hneg

theorem incircleR_pos_of_K {AX AY BX BY CX CY DX DY : KI}
    {ax ay bx by_ cx cy dx dy : ℝ}
    (w1 : WF AX) (w2 : WF AY) (w3 : WF BX) (w4 : WF BY)
    (w5 : WF CX) (w6 : WF CY) (w7 : WF DX) (w8 : WF DY)
    (h1 : ax ∈ toI AX) (h2 : ay ∈ toI AY) (h3 : bx ∈ toI BX) (h4 : by_ ∈ toI BY)
    (h5 : cx ∈ toI CX) (h6 : cy ∈ toI CY) (h7 : dx ∈ toI DX) (h8 : dy ∈ toI DY)
    (hpos : kiIsPos (incircleK AX AY BX BY CX CY DX DY) = true) :
    0 < incircleR ax ay bx by_ cx cy dx dy := by
  obtain ⟨heq, hwf⟩ := incircleK_toI w1 w2 w3 w4 w5 w6 w7 w8
  exact pos_of_kiIsPos hwf (heq ▸ incircleR_mem_incircleIv h1 h2 h3 h4 h5 h6 h7 h8) hpos

theorem incircleR_neg_of_K {AX AY BX BY CX CY DX DY : KI}
    {ax ay bx by_ cx cy dx dy : ℝ}
    (w1 : WF AX) (w2 : WF AY) (w3 : WF BX) (w4 : WF BY)
    (w5 : WF CX) (w6 : WF CY) (w7 : WF DX) (w8 : WF DY)
    (h1 : ax ∈ toI AX) (h2 : ay ∈ toI AY) (h3 : bx ∈ toI BX) (h4 : by_ ∈ toI BY)
    (h5 : cx ∈ toI CX) (h6 : cy ∈ toI CY) (h7 : dx ∈ toI DX) (h8 : dy ∈ toI DY)
    (hneg : kiIsNeg (incircleK AX AY BX BY CX CY DX DY) = true) :
    incircleR ax ay bx by_ cx cy dx dy < 0 := by
  obtain ⟨heq, hwf⟩ := incircleK_toI w1 w2 w3 w4 w5 w6 w7 w8
  exact neg_of_kiIsNeg hwf (heq ▸ incircleR_mem_incircleIv h1 h2 h3 h4 h5 h6 h7 h8) hneg

theorem insphereR_pos_of_K {AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ : KI}
    {ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez : ℝ}
    (w1 : WF AX) (w2 : WF AY) (w3 : WF AZ) (w4 : WF BX) (w5 : WF BY) (w6 : WF BZ)
    (w7 : WF CX) (w8 : WF CY) (w9 : WF CZ) (w10 : WF DX) (w11 : WF DY) (w12 : WF DZ)
    (w13 : WF EX) (w14 : WF EY) (w15 : WF EZ)
    (h1 : ax ∈ toI AX) (h2 : ay ∈ toI AY) (h3 : az ∈ toI AZ)
    (h4 : bx ∈ toI BX) (h5 : by_ ∈ toI BY) (h6 : bz ∈ toI BZ)
    (h7 : cx ∈ toI CX) (h8 : cy ∈ toI CY) (h9 : cz ∈ toI CZ)
    (h10 : dx ∈ toI DX) (h11 : dy ∈ toI DY) (h12 : dz ∈ toI DZ)
    (h13 : ex ∈ toI EX) (h14 : ey ∈ toI EY) (h15 : ez ∈ toI EZ)
    (hpos : kiIsPos (insphereK AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ) = true) :
    0 < insphereR ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez := by
  obtain ⟨heq, hwf⟩ := insphereK_toI w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  exact pos_of_kiIsPos hwf (heq ▸ insphereR_mem_insphereIv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15) hpos

theorem insphereR_neg_of_K {AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ : KI}
    {ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez : ℝ}
    (w1 : WF AX) (w2 : WF AY) (w3 : WF AZ) (w4 : WF BX) (w5 : WF BY) (w6 : WF BZ)
    (w7 : WF CX) (w8 : WF CY) (w9 : WF CZ) (w10 : WF DX) (w11 : WF DY) (w12 : WF DZ)
    (w13 : WF EX) (w14 : WF EY) (w15 : WF EZ)
    (h1 : ax ∈ toI AX) (h2 : ay ∈ toI AY) (h3 : az ∈ toI AZ)
    (h4 : bx ∈ toI BX) (h5 : by_ ∈ toI BY) (h6 : bz ∈ toI BZ)
    (h7 : cx ∈ toI CX) (h8 : cy ∈ toI CY) (h9 : cz ∈ toI CZ)
    (h10 : dx ∈ toI DX) (h11 : dy ∈ toI DY) (h12 : dz ∈ toI DZ)
    (h13 : ex ∈ toI EX) (h14 : ey ∈ toI EY) (h15 : ez ∈ toI EZ)
    (hneg : kiIsNeg (insphereK AX AY AZ BX BY BZ CX CY CZ DX DY DZ EX EY EZ) = true) :
    insphereR ax ay az bx by_ bz cx cy cz dx dy dz ex ey ez < 0 := by
  obtain ⟨heq, hwf⟩ := insphereK_toI w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  exact neg_of_kiIsNeg hwf (heq ▸ insphereR_mem_insphereIv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15) hneg

theorem planeSideR_pos_of_K {A B C D X Y Z : KI} {a b c d x y z : ℝ}
    (w1 : WF A) (w2 : WF B) (w3 : WF C) (w4 : WF D) (w5 : WF X) (w6 : WF Y) (w7 : WF Z)
    (h1 : a ∈ toI A) (h2 : b ∈ toI B) (h3 : c ∈ toI C) (h4 : d ∈ toI D)
    (h5 : x ∈ toI X) (h6 : y ∈ toI Y) (h7 : z ∈ toI Z)
    (hpos : kiIsPos (planeSideK A B C D X Y Z) = true) :
    0 < planeSideR a b c d x y z := by
  obtain ⟨heq, hwf⟩ := planeSideK_toI w1 w2 w3 w4 w5 w6 w7
  exact pos_of_kiIsPos hwf (heq ▸ planeSideR_mem_planeSideIv h1 h2 h3 h4 h5 h6 h7) hpos

theorem planeSideR_neg_of_K {A B C D X Y Z : KI} {a b c d x y z : ℝ}
    (w1 : WF A) (w2 : WF B) (w3 : WF C) (w4 : WF D) (w5 : WF X) (w6 : WF Y) (w7 : WF Z)
    (h1 : a ∈ toI A) (h2 : b ∈ toI B) (h3 : c ∈ toI C) (h4 : d ∈ toI D)
    (h5 : x ∈ toI X) (h6 : y ∈ toI Y) (h7 : z ∈ toI Z)
    (hneg : kiIsNeg (planeSideK A B C D X Y Z) = true) :
    planeSideR a b c d x y z < 0 := by
  obtain ⟨heq, hwf⟩ := planeSideK_toI w1 w2 w3 w4 w5 w6 w7
  exact neg_of_kiIsNeg hwf (heq ▸ planeSideR_mem_planeSideIv h1 h2 h3 h4 h5 h6 h7) hneg


theorem le_zero_of_mem_hi_le {R : Interval64} {x : ℝ} (hx : x ∈ R) (h : R.hi ≤ (0 : Float)) : x ≤ 0 := by
  obtain ⟨-, hh, hh'⟩ := mem_toSet_iff_toE.1 hx
  have : R.hi.toE ≤ (0 : EReal) := (le_zero_iff_toE hh).1 h
  exact EReal.coe_nonpos.1 (le_trans hh' this)

theorem ge_zero_of_mem_lo_ge {R : Interval64} {x : ℝ} (hx : x ∈ R) (h : (0 : Float) ≤ R.lo) : 0 ≤ x := by
  obtain ⟨⟨hl, hl'⟩, -⟩ := mem_toSet_iff_toE.1 hx
  have : (0 : EReal) ≤ R.lo.toE := (zero_le_iff_toE hl).1 h
  exact EReal.coe_nonneg.1 (le_trans this hl')

theorem le_zero_of_kiLeZero {R : KI} (hR : WF R) {x : ℝ} (hx : x ∈ toI R)
    (hle : (!isNaN R.lo && !isNaN R.hi && le R.hi 0) = true) : x ≤ 0 := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hle
  have hle' : (toI R).hi ≤ (0 : Float) := by
    have := Interval64.KF.le_toF hR.2 (by decide : (0 : Nat) < 2 ^ 64)
    have h0 : toF 0 = (0 : Float) := by decide
    rw [h0] at this
    exact of_decide_eq_true (this.trans hle.2)
  exact le_zero_of_mem_hi_le hx hle'

theorem ge_zero_of_kiGeZero {R : KI} (hR : WF R) {x : ℝ} (hx : x ∈ toI R)
    (hge : (!isNaN R.lo && !isNaN R.hi && le 0 R.lo) = true) : 0 ≤ x := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hge
  have hge' : (0 : Float) ≤ (toI R).lo := by
    have := Interval64.KF.le_toF (by decide : (0 : Nat) < 2 ^ 64) hR.1
    have h0 : toF 0 = (0 : Float) := by decide
    rw [h0] at this
    exact of_decide_eq_true (this.trans hge.2)
  exact ge_zero_of_mem_lo_ge hx hge'

end RealFP
