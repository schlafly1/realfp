import RealFPGrid
open Interval64 Interval64.KF RealFP.Grid
-- x*(1-x) ≤ 0.2501 on [0,1]
def e1 : IExpr := .mul (.var 0) (.sub (.rat 1) (.var 0))
#eval searchGrid (compile e1) true (KI.ofRat (2501/10000)).lo 1 ((boxes [(0,1)]).map toIC) 60 1000000 |>.map (fun p => (p.1.length, p.2))
#eval searchGridT e1 true (KI.ofRat (2501/10000)).lo 1 ((boxes [(0,1)]).map toIC) 60 1000000 |>.map (fun p => (p.1, p.2))
-- LSE3
def lse3 : IExpr := .sub (.log (.add (.add (.exp (.var 0)) (.exp (.var 1))) (.exp (.var 2)))) (.div (.add (.add (.var 0) (.var 1)) (.var 2)) (.rat 3))
#eval searchGrid (compile lse3) false (KI.ofRat (109/100 - 1/64)).hi 3 ((boxes [(-2,2),(-2,2),(-2,2)]).map toIC) 90 100000000 |>.map (fun p => (p.1.length, p.2))
#eval searchGridT lse3 false (KI.ofRat (109/100 - 1/64)).hi 3 ((boxes [(-2,2),(-2,2),(-2,2)]).map toIC) 90 100000000 |>.map (fun p => (p.1.length, p.2))

theorem t1 (xs : List ℝ) (h : RealFP.InBoxes xs [(0,1)]) : e1.denote xs ≤ ((2501/10000 : ℚ) : ℝ) :=
  proveT_le e1 [(0,1)] (2501/10000) 1 "cb6dafeaaa0" (by native_decide) xs h
#print axioms t1

-- C checker vs spec on the LSE3 certificate
def lse3hex : String := match searchGridT lse3 false (KI.ofRat (109/100 - 1/64)).hi 3 ((boxes [(-2,2),(-2,2),(-2,2)]).map toIC) 90 100000000 with
  | .ok (h, _, _) => h | .error _ => ""
#eval (checkGridTImpl lse3 false (KI.ofRat (109/100 - 1/64)).hi 3 0 lse3hex ((boxes [(-2,2),(-2,2),(-2,2)]).map toIC),
       checkGridTSpec lse3 false (KI.ofRat (109/100 - 1/64)).hi 3 0 lse3hex ((boxes [(-2,2),(-2,2),(-2,2)]).map toIC))
-- a wrong bound must fail
#eval (checkGridTImpl lse3 false (KI.ofRat (109/100)).hi 3 0 lse3hex ((boxes [(-2,2),(-2,2),(-2,2)]).map toIC))
