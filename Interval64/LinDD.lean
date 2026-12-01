/-
Untrusted double-double kernels used by `LinSolve128` / `LinEig128`.

These wrappers live in the precompiled `Interval64` library (they depend only
on `FloatArray`) so `native_decide` can find the C symbols. The residual
checkers themselves stay in `LinSolve128` / `LinEig128`, which import
`Interval128` and therefore cannot be part of `Interval64:shared`.
-/
import Interval64.Matrix

namespace Interval64
namespace Lin

/-- Midpoint of `len` Interval128 entries, packed as `2 len` (`hi`, `lo`). Untrusted. -/
@[extern "iv64_mid_dd"]
opaque midDDImpl (len : @& Nat) (lh ll uh ul : @& FloatArray) : FloatArray

/-- `midDDImpl` behind a compiled definition (so interpreted / `native_decide` finds it). -/
@[iv64_pure PureK.midDD]
def midDDF (len : Nat) (lh ll uh ul : FloatArray) : FloatArray := midDDImpl len lh ll uh ul

/-- Approximate inverse in double-double (`c/iv64_matrix.c`; untrusted).
    Input: `n × n` (`hi`, `lo` arrays). Output: `2 n²` packed `hi, lo`. -/
@[extern "iv64_approx_inv_dd"]
opaque approxInvDDImpl (n : @& Nat) (hi lo : @& FloatArray) : FloatArray

@[iv64_pure PureK.approxInvDD]
def approxInvDDF (n : Nat) (hi lo : FloatArray) : FloatArray := approxInvDDImpl n hi lo

/-- `Xt = R * b` in RN double-double (untrusted). Output packed `2 n m`. -/
@[extern "iv64_mul_dd"]
opaque mulDDImpl (n m : @& Nat) (Rhi Rlo bhi blo : @& FloatArray) : FloatArray

@[iv64_pure PureK.mulDD]
def mulDDFRaw (n m : Nat) (Rhi Rlo bhi blo : FloatArray) : FloatArray :=
  mulDDImpl n m Rhi Rlo bhi blo

/-- Residual-iteration step `Xt + R (mid B - mid A Xt)` in double-double (untrusted). -/
@[extern "iv64_refine_dd"]
opaque refineDDImpl (n m : @& Nat) (Ahi Alo Rhi Rlo bhi blo Xthi Xtlo : @& FloatArray) :
    FloatArray

@[iv64_pure PureK.refineDD]
def refineDDFRaw (n m : Nat) (Ahi Alo Rhi Rlo bhi blo Xthi Xtlo : FloatArray) : FloatArray :=
  refineDDImpl n m Ahi Alo Rhi Rlo bhi blo Xthi Xtlo

/-- Approximate eigendecomposition in double-double (`c/iv64_matrix.c`; untrusted).
    Output: `2 n` eigenvalue words then `2 n²` eigenvector words. -/
@[extern "iv64_approx_eig_dd"]
opaque approxEigDDImpl (n : @& Nat) (hi lo : @& FloatArray) : FloatArray

@[iv64_pure PureK.approxEigDD]
def approxEigDDF (n : Nat) (hi lo : FloatArray) : FloatArray := approxEigDDImpl n hi lo

end Lin
end Interval64
