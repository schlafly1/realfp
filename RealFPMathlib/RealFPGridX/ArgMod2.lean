import Interval64

/-! # `argMod2`: the argument of a box in ℝ², modulo 2π (DRAFT, N=6 minimal build)

`argMod2 Y X` encloses **some representative mod 2π** of `arg (x + y i)` for every `x ∈ X`,
`y ∈ Y`, by one of four charts, tried in order (docs/N6-draft.md §3.4.1):

| case | result | range |
|---|---|---|
| `0 < X.lo` | `atan (Y * inv X)` | (−π/2, π/2) |
| `X.hi < 0` | `atan (Y * inv X) + π` | (π/2, 3π/2) |
| `0 < Y.lo` | `π/2 − atan (X * inv Y)` | (0, π) |
| `Y.hi < 0` | `(π/2 − atan (X * inv Y)) − π` | (−π, 0) |
| otherwise (the box meets the origin, or a NaN) | `none` ("full") | |

Unlike `Interval64.atan2`, a box that crosses the negative real axis gets a tight enclosure
(the second chart). The quotient is `Y * inv X`, as a tape's `.div` (`evalFE`, `grid_tape.c`), so the
C checker and producers reuse those kernels (DRAFT 2, issue E4; draft 1 had `Y / X`). Soundness: `RealFP.Grid.argMod2_mem` (`RealFPGridXSound/ArgMod2.lean`). -/

namespace Interval64

/-- Argument modulo 2π of the box `X × Y` (`none` = the whole circle). -/
def argMod2 (Y X : Interval64) : Option Interval64 :=
  if (0 : Float) < X.lo then some (atan (Y * inv X))
  else if X.hi < (0 : Float) then some (atan (Y * inv X) + pi)
  else if (0 : Float) < Y.lo then some (halfPi - atan (X * inv Y))
  else if Y.hi < (0 : Float) then some (halfPi - atan (X * inv Y) - pi)
  else none

end Interval64
