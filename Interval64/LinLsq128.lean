/-
Verified least squares and minimum-norm solutions with a double-double residual
(`Interval64/LinLsq.lean`, but the augmented system is checked by `linCheck128`).

The data `A`, `b` are `Interval128` matrices (a binary64 matrix embeds exactly,
`IRect128.ofIRect`). The certificate is a double-double approximate inverse of `augMat128 α A`
(`mkLinCert128`); the residual `I - R K` and the defect are computed in `Interval128`, so the
check reaches condition numbers up to about `2¹⁰⁶` (binary64: about `2⁵³`). The enclosures are
read from the same output layout as the binary64 check (`lsqXEncl`, `mnXEncl`), and
`lsqREncl` scales the `s` block by `α`.
-/
import Interval64.LinSolve128
import Interval64.LinLsq

namespace Interval64

open Interval128

namespace IRect128

/-- Transpose. -/
def transpose (A : IRect128) : IRect128 := ofFn A.cols A.rows fun i j => A.get j i

end IRect128

namespace Lin

/-- `[[α I_p, A], [Aᵀ, 0]]` as an `Interval128` matrix. -/
def augMat128 (alpha : Float) (A : IRect128) : IMat128 :=
  IMat128.ofFn (A.rows + A.cols) fun i j =>
    if i < A.rows then
      (if j < A.rows then (if i = j then Interval128.point alpha else zero128)
       else A.get i (j - A.rows))
    else
      (if j < A.rows then A.get j (i - A.rows) else zero128)

/-- `[b; 0_q]` (`(p + q) × 1`). -/
def lsRhs128 (p q : Nat) (b : IRect128) : IRect128 :=
  IRect128.ofFn (p + q) 1 fun i _ => if i < p then b.get i 0 else zero128

/-- `[0_n; b]` (`(n + m) × 1`). -/
def mnRhs128 (n m : Nat) (b : IRect128) : IRect128 :=
  IRect128.ofFn (n + m) 1 fun i _ => if i < n then zero128 else b.get (i - n) 0

/-- **Least-squares check** (double-double residual). -/
def lsqCheck128 (alpha : Float) (A b : IRect128) (R Xt : DDRect) (D : FloatArray) : Bool :=
  alphaOK alpha && linCheck128 (augMat128 alpha A) (lsRhs128 A.rows A.cols b) R Xt D

/-- **Minimum-norm check** (double-double residual). -/
def mnCheck128 (alpha : Float) (A b : IRect128) (R Xt : DDRect) (D : FloatArray) : Bool :=
  alphaOK alpha &&
    linCheck128 (augMat128 alpha A.transpose) (mnRhs128 A.cols A.rows b) R Xt D

def lsqOut128 (alpha : Float) (A b : IRect128) (R Xt : DDRect) (D : FloatArray) : FloatArray :=
  linOut128 (augMat128 alpha A) (lsRhs128 A.rows A.cols b) R Xt D

def mnOut128 (alpha : Float) (A b : IRect128) (R Xt : DDRect) (D : FloatArray) : FloatArray :=
  linOut128 (augMat128 alpha A.transpose) (mnRhs128 A.cols A.rows b) R Xt D

/-- Enclosure of `x_j` (entry `p + j`) for a least-squares output with `p` rows. -/
def lsqXEnclAt (p : Nat) (out : FloatArray) (j : Nat) : Interval64 := enclOf 1 out (p + j) 0

/-! ### Untrusted: scale, certificate, solve -/

/-- Scale estimate from the high words of the midpoint. -/
def chooseAlpha128 (A : IRect128) : Float :=
  let m := A.midDD
  chooseAlpha ⟨A.rows, A.cols, m.hi, m.hi⟩

/-- Result of a double-double solve (the enclosures are binary64 hulls). -/
def lsqSolveWith128 (alpha : Float) (A b : IRect128) : LsqResult :=
  let c := mkLinCert128 (augMat128 alpha A) (lsRhs128 A.rows A.cols b)
  let ok := lsqCheck128 alpha A b c.R c.Xt c.D
  let out := lsqOut128 alpha A b c.R c.Xt c.D
  ⟨ok, alpha, (Array.range A.cols).map (lsqXEnclAt A.rows out),
    (Array.range A.rows).map (lsqREncl alpha out)⟩

/-- Verified least squares, double-double residual. -/
def lsqSolve128 (A b : IRect128) : LsqResult :=
  let r1 := lsqSolveWith128 (chooseAlpha128 A) A b
  if r1.ok then r1 else lsqSolveWith128 1 A b

def mnSolveWith128 (alpha : Float) (A b : IRect128) : LsqResult :=
  let c := mkLinCert128 (augMat128 alpha A.transpose) (mnRhs128 A.cols A.rows b)
  let ok := mnCheck128 alpha A b c.R c.Xt c.D
  let out := mnOut128 alpha A b c.R c.Xt c.D
  ⟨ok, alpha, (Array.range A.cols).map (mnXEncl out), #[]⟩

/-- Verified minimum-norm solution, double-double residual. -/
def mnSolve128 (A b : IRect128) : LsqResult :=
  let r1 := mnSolveWith128 (chooseAlpha128 A.transpose) A b
  if r1.ok then r1 else mnSolveWith128 1 A b

/-! ### Rational bounds -/

def lsqCertWithin128 (alpha : Float) (A b : IRect128) (c : LinCert128) (bnds : List Bound) :
    Bool :=
  lsqCheck128 alpha A b c.R c.Xt c.D &&
    boundsOK (A.rows + A.cols) 1 (lsqOut128 alpha A b c.R c.Xt c.D)
      (bnds.map fun b => (A.rows + b.1, b.2.1, b.2.2.1, b.2.2.2))

/-- Bounds on every least-squares solution (fresh certificate; use with `native_decide`). -/
def lsqWithin128 (A b : IRect128) (bnds : List Bound) : Bool :=
  let alpha := chooseAlpha128 A
  let c := mkLinCert128 (augMat128 alpha A) (lsRhs128 A.rows A.cols b)
  if lsqCheck128 alpha A b c.R c.Xt c.D then lsqCertWithin128 alpha A b c bnds
  else
    let c1 := mkLinCert128 (augMat128 1 A) (lsRhs128 A.rows A.cols b)
    lsqCertWithin128 1 A b c1 bnds

def mnCertWithin128 (alpha : Float) (A b : IRect128) (c : LinCert128) (bnds : List Bound) :
    Bool :=
  mnCheck128 alpha A b c.R c.Xt c.D &&
    boundsOK (A.cols + A.rows) 1 (mnOut128 alpha A b c.R c.Xt c.D) bnds

/-- Bounds on the minimum-norm solution (fresh certificate; use with `native_decide`). -/
def mnWithin128 (A b : IRect128) (bnds : List Bound) : Bool :=
  let alpha := chooseAlpha128 (A.transpose)
  let c := mkLinCert128 (augMat128 alpha A.transpose) (mnRhs128 A.cols A.rows b)
  if mnCheck128 alpha A b c.R c.Xt c.D then mnCertWithin128 alpha A b c bnds
  else
    let c1 := mkLinCert128 (augMat128 1 A.transpose) (mnRhs128 A.cols A.rows b)
    mnCertWithin128 1 A b c1 bnds

end Lin
end Interval64
