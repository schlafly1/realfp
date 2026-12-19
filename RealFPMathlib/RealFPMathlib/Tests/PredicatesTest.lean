import RealFPMathlib.Predicates

open Interval64 Interval64.KF RealFP

-- Concrete kernel-certified geometric predicate examples (0 sorry, standard axioms only).
private def k0 : KI := KI.ofRat 0
private def k1 : KI := KI.ofRat 1
private def km1 : KI := KI.ofRat (-1)
private def k2 : KI := KI.ofRat 2

private theorem mem_kRat (q : ℚ) : (q : ℝ) ∈ toI (KI.ofRat q) := by
  rw [(ofRat_toI q).1]
  exact mem_toSet_ofRat q

theorem ex_orient2d_pos : 0 < orient2dR 0 0 1 0 0 1 :=
  orient2dR_pos_of_K
    (ofRat_toI 0).2 (ofRat_toI 0).2 (ofRat_toI 1).2 (ofRat_toI 0).2 (ofRat_toI 0).2 (ofRat_toI 1).2
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 0)
    (by simpa using mem_kRat 1) (by simpa using mem_kRat 0)
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 1)
    (by decide +kernel)

theorem ex_orient3d_pos : 0 < orient3dR 1 0 0 0 1 0 0 0 1 0 0 0 :=
  orient3dR_pos_of_K
    (ofRat_toI 1).2 (ofRat_toI 0).2 (ofRat_toI 0).2
    (ofRat_toI 0).2 (ofRat_toI 1).2 (ofRat_toI 0).2
    (ofRat_toI 0).2 (ofRat_toI 0).2 (ofRat_toI 1).2
    (ofRat_toI 0).2 (ofRat_toI 0).2 (ofRat_toI 0).2
    (by simpa using mem_kRat 1) (by simpa using mem_kRat 0) (by simpa using mem_kRat 0)
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 1) (by simpa using mem_kRat 0)
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 0) (by simpa using mem_kRat 1)
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 0) (by simpa using mem_kRat 0)
    (by decide +kernel)

theorem ex_incircle_pos : 0 < incircleR 1 0 0 1 (-1) 0 0 0 :=
  incircleR_pos_of_K
    (ofRat_toI 1).2 (ofRat_toI 0).2 (ofRat_toI 0).2 (ofRat_toI 1).2
    (ofRat_toI (-1)).2 (ofRat_toI 0).2 (ofRat_toI 0).2 (ofRat_toI 0).2
    (by simpa using mem_kRat 1) (by simpa using mem_kRat 0)
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 1)
    (by simpa using mem_kRat (-1)) (by simpa using mem_kRat 0)
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 0)
    (by decide +kernel)

theorem ex_insphere_pos : 0 < insphereR 1 0 0 0 1 0 0 0 1 (-1) 0 0 0 0 0 :=
  insphereR_pos_of_K
    (ofRat_toI 1).2 (ofRat_toI 0).2 (ofRat_toI 0).2
    (ofRat_toI 0).2 (ofRat_toI 1).2 (ofRat_toI 0).2
    (ofRat_toI 0).2 (ofRat_toI 0).2 (ofRat_toI 1).2
    (ofRat_toI (-1)).2 (ofRat_toI 0).2 (ofRat_toI 0).2
    (ofRat_toI 0).2 (ofRat_toI 0).2 (ofRat_toI 0).2
    (by simpa using mem_kRat 1) (by simpa using mem_kRat 0) (by simpa using mem_kRat 0)
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 1) (by simpa using mem_kRat 0)
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 0) (by simpa using mem_kRat 1)
    (by simpa using mem_kRat (-1)) (by simpa using mem_kRat 0) (by simpa using mem_kRat 0)
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 0) (by simpa using mem_kRat 0)
    (by decide +kernel)

theorem ex_planeSide_neg : planeSideR 1 0 0 (-1) 0 0 0 < 0 :=
  planeSideR_neg_of_K
    (ofRat_toI 1).2 (ofRat_toI 0).2 (ofRat_toI 0).2 (ofRat_toI (-1)).2
    (ofRat_toI 0).2 (ofRat_toI 0).2 (ofRat_toI 0).2
    (by simpa using mem_kRat 1) (by simpa using mem_kRat 0)
    (by simpa using mem_kRat 0) (by simpa using mem_kRat (-1))
    (by simpa using mem_kRat 0) (by simpa using mem_kRat 0) (by simpa using mem_kRat 0)
    (by decide +kernel)

#print axioms RealFP.orient2dR_eq_det
#print axioms RealFP.orient3dR_eq_det
#print axioms RealFP.incircleR_eq_det
#print axioms RealFP.insphereR_eq_det
#print axioms RealFP.orient2dR_pos_of_lo_pos
#print axioms RealFP.orient3dR_pos_of_lo_pos
#print axioms RealFP.incircleR_pos_of_lo_pos
#print axioms RealFP.insphereR_pos_of_lo_pos
#print axioms RealFP.orient2dR_pos_of_K
#print axioms RealFP.orient3dR_pos_of_K
#print axioms RealFP.incircleR_pos_of_K
#print axioms RealFP.insphereR_pos_of_K
#print axioms ex_orient2d_pos
#print axioms ex_orient3d_pos
#print axioms ex_incircle_pos
#print axioms ex_insphere_pos
#print axioms ex_planeSide_neg
