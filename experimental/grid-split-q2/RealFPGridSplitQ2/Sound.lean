import RealFPGrid
import RealFPGridSplitQ2.Native

/-! # RealFPGridSplitQ2.Sound (experimental): bounds from split format-3 certificates

Moved here from `RealFPGrid/TM2Sound.lean` (see `experimental/grid-split-q2/README.md`).
`proveTopQ_le/ge`: a split certificate, `midsOK` by the kernel and every sub-check by
`native_decide`. `proveTopQ2_le/ge`: the two-level form (`TopQ`) used by `grid/gen_lean.py`. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.IntervalTactic
open Interval64Proofs.FloatBits
open Finset

namespace RealFP.Grid

/-- Split format-3 certificate: `midsOK` (kernel) and every sub-check (`native_decide`). -/
theorem proveTopQ_le (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (d : Nat) (t : Top)
    (hm : t.midsOK = true)
    (hj : AllP (fun j => Job.checkQ e true (KI.ofRat c).lo d j = true) (t.jobs (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : e.denote xs ≤ (c : ℝ) := by
  have h := Top.soundQP e true (KI.ofRat c).lo d t (boxes bs) hm hj
  simp only [↓reduceIte] at h
  exact checkQ_sound e true _ (gLe_canon _) (fun y => y ≤ (c : ℝ)) (RealFP.gLe_sound c)
    (fun y z h hy => by simp only [↓reduceIte] at h; linarith) _ _ _ (boxes_wf bs)
    (RealFP.boxes_mem hxs) h

theorem proveTopQ_ge (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (d : Nat) (t : Top)
    (hm : t.midsOK = true)
    (hj : AllP (fun j => Job.checkQ e false (KI.ofRat c).hi d j = true) (t.jobs (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : (c : ℝ) ≤ e.denote xs := by
  have h := Top.soundQP e false (KI.ofRat c).hi d t (boxes bs) hm hj
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact checkQ_sound e false _ (gGe_canon _) (fun y => (c : ℝ) ≤ y) (RealFP.gGe_sound c)
    (fun y z h hy => by simp only [Bool.false_eq_true, ↓reduceIte] at h; linarith) _ _ _
    (boxes_wf bs) (RealFP.boxes_mem hxs) h

/-- Two-level split format-3 certificate (`grid/gen_lean.py` on a format-3 split certificate). -/
theorem proveTopQ2_le (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (t : TopQ) (hm : t.midsOK = true)
    (hl : AllP (fun p => checkQ e true (gLe (KI.ofRat c).lo) p.1 (p.2.map toIC) = true)
      (t.leaves (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : e.denote xs ≤ (c : ℝ) :=
  checkQ_sound e true _ (gLe_canon _) (fun y => y ≤ (c : ℝ)) (RealFP.gLe_sound c)
    (fun y z h hy => by simp only [↓reduceIte] at h; linarith) _ _ _ (boxes_wf bs)
    (RealFP.boxes_mem hxs) (TopQ.sound e true _ t _ hm hl)

theorem proveTopQ2_ge (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (t : TopQ) (hm : t.midsOK = true)
    (hl : AllP (fun p => checkQ e false (gGe (KI.ofRat c).hi) p.1 (p.2.map toIC) = true)
      (t.leaves (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : (c : ℝ) ≤ e.denote xs :=
  checkQ_sound e false _ (gGe_canon _) (fun y => (c : ℝ) ≤ y) (RealFP.gGe_sound c)
    (fun y z h hy => by simp only [Bool.false_eq_true, ↓reduceIte] at h; linarith) _ _ _
    (boxes_wf bs) (RealFP.boxes_mem hxs) (TopQ.sound e false _ t _ hm hl)

end RealFP.Grid
