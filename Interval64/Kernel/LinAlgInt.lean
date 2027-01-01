/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel-checked scaled-integer linear algebra (`Interval64.KLinInt`).

By representing dense matrices as `List (List Int)` (with explicit transpose for O(1)
sequential list traversal in the Lean kernel) and using exact GMP-backed `Int`/`Nat`
arithmetic instead of software IEEE-754 bit-unpacking on `Array`, `decide +kernel`
scales cleanly to `n = 16–48` for dense systems and `n = 64–128+` for sparse systems.

Covers:
1. Linear solve, invertibility, and inverse bounds (Rump/Krawczyk a-posteriori check).
2. Determinant bounds (triangular factorization `U_inv * L_inv * P * A = I - C`).
3. Positive-definiteness (Gershgorin and congruence `R * A * Rᵀ`) and symmetric
   eigenvalue enclosures (generalized Gershgorin on `(Qᵀ A Q, Qᵀ Q)`).
4. Least squares (exact integer normal equations `Aᵀ A x = Aᵀ b`).
5. Nonsymmetric / complex eigenvalue enclosures (complex generalized Gershgorin on
   `(R A Q, R Q)`, plus spectral radius, Hurwitz, and Schur checks).
6. Matrix exponential `exp(A)` (scaling and squaring with Horner Taylor + remainder).
7. Sparse matrices (row-list `List (List (Nat × Int))` diagonally-dominant solver,
   general sparse solver with preconditioner `R`, and sparse PosDef).
-/

namespace Interval64.KLinInt

/-! ### Core List-based integer matrix primitives -/

/-- Exact dot product of two integer lists, tail-recursive for O(1) per element in the kernel. -/
def dotInt : List Int → List Int → Int → Int
  | a :: as, b :: bs, acc => dotInt as bs (acc + a * b)
  | _, _, acc => acc

/-- Sum of absolute values of an integer list. -/
def absSumInt : List Int → Nat → Nat
  | a :: as, acc => absSumInt as (acc + a.natAbs)
  | [], acc => acc

/-- Check that a matrix has exactly `m` rows, each of length `n`. -/
def hasShape (m n : Nat) (M : List (List Int)) : Bool :=
  M.length == m && M.all (fun r => r.length == n)

/-- Extract the `j`-th column of `M` (auxiliary for transpose check). -/
def colAt (M : List (List Int)) (j : Nat) : List Int :=
  M.map (fun r => r.getD j 0)

/-- Transpose a `m × n` matrix stored as `List (List Int)` in `O(m n)` using head/tail peeling. -/
def transposeGo : Nat → List (List Int) → List (List Int)
  | 0, _ => []
  | n + 1, rows =>
    (rows.map (fun r => match r with | x :: _ => x | [] => 0)) ::
    transposeGo n (rows.map (fun r => match r with | _ :: xs => xs | [] => []))

/-- Check that `AT` is the transpose of `A` (shape `m × n`). -/
def isTranspose (m n : Nat) (A AT : List (List Int)) : Bool :=
  hasShape m n A && hasShape n m AT && (AT == transposeGo n A)

/-- Matrix multiplication `A * B` given `A` (rows) and `BT` (columns of `B`). -/
def mulMatT (A BT : List (List Int)) : List (List Int) :=
  A.map (fun r => BT.map (fun c => dotInt r c 0))

/-- Matrix-vector product `A * v`. -/
def mulVecInt (A : List (List Int)) (v : List Int) : List Int :=
  A.map (fun r => dotInt r v 0)

/-- Maximum of a list of `Nat`. -/
def maxNatList : List Nat → Nat → Nat
  | x :: xs, acc => maxNatList xs (if x > acc then x else acc)
  | [], acc => acc

/-- Check that a matrix is symmetric (`A == Aᵀ`). -/
def isSymMat (n : Nat) (A : List (List Int)) : Bool :=
  hasShape n n A && (A == transposeGo n A)

/-- Entrywise check that `A` represents an exact rational matrix `f` at scale `S`:
    `f i j = A[i][j] / S`, checked by cross-multiplying `f.num * S == A[i][j] * f.den`. -/
def ratMatExactOK (m n : Nat) (S : Nat) (A : List (List Int)) (f : Nat → Nat → Int × Nat) : Bool :=
  if S == 0 || !hasShape m n A then false
  else
    let rec goRows (i : Nat) : List (List Int) → Bool
      | [] => true
      | r :: rs =>
        let rec goCols (j : Nat) : List Int → Bool
          | [] => true
          | a :: as =>
            let (p, q) := f i j
            if q > 0 && p * (S : Int) == a * (q : Int) then goCols (j + 1) as else false
        if goCols 0 r then goRows (i + 1) rs else false
    goRows 0 A

/-! ### 1. Linear solve, invertibility, and inverse bounds -/

/-- Row `i` of `‖S * I - R * A‖_∞`: computes `∑_j |(S*δ_{ij} - dot(R_i, Aᵀ_j))|`. -/
def rowErrIminusRA (S : Int) (rowIdx : Nat) (rRow : List Int) (AT : List (List Int)) : Nat :=
  let rec go (j : Nat) (cols : List (List Int)) (acc : Nat) : Nat :=
    match cols with
    | [] => acc
    | c :: cs =>
      let d := dotInt rRow c 0
      let err := if j == rowIdx then S - d else -d
      go (j + 1) cs (acc + err.natAbs)
  go 0 AT 0

/-- Maximum row-sum `max_i ∑_j |(S*I - R*A)_{ij}|`. -/
def normIminusRA (S : Int) (R AT : List (List Int)) : Nat :=
  let rec go (i : Nat) (rows : List (List Int)) (acc : Nat) : Nat :=
    match rows with
    | [] => acc
    | r :: rs =>
      let v := rowErrIminusRA S i r AT
      go (i + 1) rs (if v > acc then v else acc)
  go 0 R 0

/-- Check invertibility of `A` (scaled by `SA`) using approximate inverse `R` (scaled by `SR`):
    verifies `‖I - (R/SR)(A/SA)‖_∞ ≤ ρNum / (SR * SA) < 1`. -/
def invIntCheck (n : Nat) (SA SR : Nat) (A AT R : List (List Int)) (rhoNum : Nat) : Bool :=
  SA > 0 && SR > 0 &&
  isTranspose n n A AT &&
  hasShape n n R &&
  rhoNum < SR * SA &&
  normIminusRA (SR * SA : Int) R AT <= rhoNum

/-- Subtract two integer lists elementwise. -/
def subListInt : List Int → List Int → List Int
  | a :: as, b :: bs => (a - b) :: subListInt as bs
  | _, _ => []

/-- Scale an integer list by `k`. -/
def scaleListInt (k : Int) (xs : List Int) : List Int :=
  xs.map (fun x => k * x)

/-- Residual vector `SA * SX * b - SB * (A * x)`. -/
def residualVecInt (SA SB SX : Nat) (A : List (List Int)) (b x : List Int) : List Int :=
  let ax := mulVecInt A x
  let sbI : Int := SB
  let saSxI : Int := SA * SX
  let rec go : List Int → List Int → List Int
    | bi :: bs, axi :: axs => (saSxI * bi - sbI * axi) :: go bs axs
    | _, _ => []
  go b ax

/-- Maximum `|v_i|` of an integer vector. -/
def maxAbsVec : List Int → Nat → Nat
  | a :: as, acc =>
    let v := a.natAbs
    maxAbsVec as (if v > acc then v else acc)
  | [], acc => acc

/-- Check linear system `(A/SA) x = (b/SB)` with approximate solution `x̃/SX` and approximate
    inverse `R/SR`.
    Verifies:
    - `‖I - (R/SR)(A/SA)‖_∞ ≤ rhoNum / (SR * SA) < 1`
    - `‖(R/SR)(b/SB - (A/SA)(x̃/SX))‖_∞ ≤ zMax / (SR * SA * SX * SB)`
    which implies `‖x - x̃/SX‖_∞ ≤ zMax / (SX * SB * (SR * SA - rhoNum))`.
    Also checks the user-supplied rational bound `zMax * errDen ≤ errNum * SX * SB * (SR * SA - rhoNum)`
    so `‖x - x̃/SX‖_∞ ≤ errNum / errDen`. -/
def linSolveVecIntCheck (n : Nat) (SA SB SR SX : Nat)
    (A AT R : List (List Int)) (b x : List Int)
    (rhoNum zMax errNum errDen : Nat) : Bool :=
  SA > 0 && SB > 0 && SR > 0 && SX > 0 && errDen > 0 &&
  b.length == n && x.length == n &&
  invIntCheck n SA SR A AT R rhoNum &&
  let res := residualVecInt SA SB SX A b x
  let z := mulVecInt R res
  let zm := maxAbsVec z 0
  zm <= zMax &&
  zMax * errDen <= errNum * (SX * SB * (SR * SA - rhoNum))

/-- Check multi-RHS linear system `(A/SA) X = (B/SB)` (e.g. `B = I` for matrix inverse),
    where `BT` and `XT` are the column lists (transposes) of `B` and `X`. -/
def linSolveMatIntCheck (n m : Nat) (SA SB SR SX : Nat)
    (A AT R BT XT : List (List Int))
    (rhoNum zMax errNum errDen : Nat) : Bool :=
  SA > 0 && SB > 0 && SR > 0 && SX > 0 && errDen > 0 &&
  hasShape m n BT && hasShape m n XT &&
  invIntCheck n SA SR A AT R rhoNum &&
  let rec goCols : List (List Int) → List (List Int) → Bool
    | [], [] => true
    | b :: bs, x :: xs =>
      let res := residualVecInt SA SB SX A b x
      let z := mulVecInt R res
      if maxAbsVec z 0 <= zMax then goCols bs xs else false
    | _, _ => false
  goCols BT XT &&
  zMax * errDen <= errNum * (SX * SB * (SR * SA - rhoNum))

/-! ### 2. Determinant bounds via triangular factorization -/

/-- Check that `L` is `n × n` lower triangular with all diagonal entries equal to `diagVal`. -/
def isUnitLowerScaled (n : Nat) (diagVal : Int) (L : List (List Int)) : Bool :=
  if !hasShape n n L then false
  else
    let rec goRows (i : Nat) : List (List Int) → Bool
      | [] => true
      | r :: rs =>
        let rec goCols (j : Nat) : List Int → Bool
          | [] => true
          | a :: as =>
            if j == i then (if a == diagVal then goCols (j + 1) as else false)
            else if j > i then (if a == 0 then goCols (j + 1) as else false)
            else goCols (j + 1) as
        if goCols 0 r then goRows (i + 1) rs else false
    goRows 0 L

/-- Check that `U` is `n × n` upper triangular (all entries below diagonal are 0). -/
def isUpperTri (n : Nat) (U : List (List Int)) : Bool :=
  if !hasShape n n U then false
  else
    let rec goRows (i : Nat) : List (List Int) → Bool
      | [] => true
      | r :: rs =>
        let rec goCols (j : Nat) : List Int → Bool
          | [] => true
          | a :: as =>
            if j < i then (if a == 0 then goCols (j + 1) as else false)
            else goCols (j + 1) as
        if goCols 0 r then goRows (i + 1) rs else false
    goRows 0 U

/-- Product of diagonal entries of an `n × n` matrix. -/
def diagProdInt (M : List (List Int)) : Int :=
  let rec go (i : Nat) : List (List Int) → Int → Int
    | [], acc => acc
    | r :: rs, acc => go (i + 1) rs (acc * r.getD i 0)
  go 0 M 1

/-- Check determinant certificate for `A` (scaled by `SA`):
    Given unit lower triangular `L_inv` (diag = `SL`), upper triangular `U_inv` (scaled by `SU`),
    and `W = L_inv * A` (computed inside the kernel as `mulMatT L_inv AT`, transposed to `WT`),
    verifies `‖I - (U_inv/SU) * (L_inv/SL) * (A/SA)‖_∞ ≤ rhoNum / (SU * SL * SA) < 1`.
    Then `(1 - ρ)^n ≤ det(U_inv/SU) * det(A/SA) ≤ (1 + ρ)^n`,
    where `det(U_inv/SU) = diagProdInt U_inv / SU^n`. -/
def detIntCheck (n : Nat) (SA SL SU : Nat)
    (A AT Linv Uinv : List (List Int)) (rhoNum : Nat) : Bool :=
  SA > 0 && SL > 0 && SU > 0 &&
  isTranspose n n A AT &&
  isUnitLowerScaled n (SL : Int) Linv &&
  isUpperTri n Uinv &&
  diagProdInt Uinv != 0 &&
  let S := SU * SL * SA
  rhoNum < S &&
  let W := mulMatT Linv AT
  let WT := transposeGo n W
  normIminusRA (S : Int) Uinv WT <= rhoNum

/-! ### 3. Positive-definiteness and symmetric eigenvalues -/

/-- Strict diagonal dominance with positive diagonal: `M_{ii} > ∑_{j≠i} |M_{ij}|` for all `i`. -/
def isStrictlyDiagDomPos (n : Nat) (M : List (List Int)) : Bool :=
  if !hasShape n n M then false
  else
    let rec goRows (i : Nat) : List (List Int) → Bool
      | [] => true
      | r :: rs =>
        let rec goCols (j : Nat) (diag : Int) (off : Nat) : List Int → Bool
          | [] => diag > (off : Int)
          | a :: as =>
            if j == i then goCols (j + 1) a off as
            else goCols (j + 1) diag (off + a.natAbs) as
        if goCols 0 0 0 r then goRows (i + 1) rs else false
    goRows 0 M

/-- Gershgorin PosDef check for symmetric `A` (`O(n²)`). -/
def posDefGershIntCheck (n : Nat) (A : List (List Int)) : Bool :=
  isSymMat n A && isStrictlyDiagDomPos n A

/-- Congruence LDLᵀ PosDef check for symmetric `A`:
    Given unit lower triangular `R` (diagonal = `SR > 0`, so `det(R/SR) = 1`),
    computes `M = R * A * Rᵀ` and checks `M` is strictly diagonally dominant with positive diagonal. -/
def posDefCongrIntCheck (n : Nat) (SR : Nat) (A R : List (List Int)) : Bool :=
  SR > 0 &&
  isSymMat n A &&
  isUnitLowerScaled n (SR : Int) R &&
  let RA := mulMatT R A       -- A is symmetric, so Aᵀ = A
  let M := mulMatT RA R       -- (R A) * Rᵀ, since transpose of Rᵀ is R
  isStrictlyDiagDomPos n M

/-- Generalized Gershgorin check for symmetric eigenvalues on `(M, G) = (Qᵀ A Q, Qᵀ Q)`.
    For each row `i`, checks:
    - `g_ii - ∑_{j≠i} |g_ij| = gMarg > 0` (proves `G` and hence `Q` are invertible)
    - `∑_j |SLam * M_{ij} - SA * lam_i * G_{ij}| * radDen ≤ radNum_i * SLam * SA * gMarg`
    so every real eigenvalue `μ` of `A/SA` satisfies `∃ i, |μ - lam_i/SLam| ≤ radNum_i/radDen`. -/
def symEigIntCheck (n : Nat) (SA SQ SLam radDen : Nat)
    (A QT : List (List Int)) (lams : List Int) (radNums : List Nat) : Bool :=
  SA > 0 && SQ > 0 && SLam > 0 && radDen > 0 &&
  isSymMat n A &&
  hasShape n n QT &&
  lams.length == n && radNums.length == n &&
  let G := mulMatT QT QT
  let QTA := mulMatT QT A
  let M := mulMatT QTA QT
  let saI : Int := SA
  let sLamI : Int := SLam
  let rec goRows (i : Nat) :
      List (List Int) → List (List Int) → List Int → List Nat → Bool
    | [], [], [], [] => true
    | gRow :: gs, mRow :: ms, lam :: ls, rNum :: rs =>
      let rec goCols (j : Nat) (gDiag : Int) (gOff : Nat) (resSum : Nat) :
          List Int → List Int → Bool
        | [], [] =>
          if gDiag <= (gOff : Int) then false
          else
            let gMarg : Nat := (gDiag - (gOff : Int)).toNat
            resSum * radDen <= rNum * (SLam * SA * gMarg)
        | g :: gRest, m :: mRest =>
          let r := (sLamI * m - saI * lam * g).natAbs
          if j == i then goCols (j + 1) g gOff (resSum + r) gRest mRest
          else goCols (j + 1) gDiag (gOff + g.natAbs) (resSum + r) gRest mRest
        | _, _ => false
      if goCols 0 0 0 0 gRow mRow then goRows (i + 1) gs ms ls rs else false
    | _, _, _, _ => false
  goRows 0 G M lams radNums

/-! ### 4. Least squares via exact integer normal equations -/

/-- Check overdetermined least squares `min_x ‖(A/SA) x - (b/SB)‖₂` for `m × n` matrix `A` (`m ≥ n`).
    Computes exact normal matrix `N = Aᵀ A` (scaled by `SA²`) and `c = Aᵀ b` (scaled by `SA * SB`),
    then runs `linSolveVecIntCheck` on `N x = c`. -/
def lsqIntCheck (m n : Nat) (SA SB SR SX : Nat)
    (A AT : List (List Int)) (b : List Int) (R : List (List Int)) (x : List Int)
    (rhoNum zMax errNum errDen : Nat) : Bool :=
  SA > 0 && SB > 0 && SR > 0 && SX > 0 && errDen > 0 &&
  isTranspose m n A AT &&
  b.length == m && x.length == n &&
  let N := mulMatT AT AT       -- N = Aᵀ A, symmetric! So Nᵀ = N
  let c := mulVecInt AT b      -- c = Aᵀ b
  linSolveVecIntCheck n (SA * SA) (SA * SB) SR SX N N R c x rhoNum zMax errNum errDen

/-! ### 4b. Least squares via the augmented system -/

/-- Top block row `i` of the scaled augmented matrix: `SA * e_i` followed by row `i` of `A`. -/
def augTopRowInt (m : Nat) (SA : Nat) (i : Nat) (aRow : List Int) : List Int :=
  (List.range m).map (fun j => if i == j then (SA : Int) else 0) ++ aRow

/-- Bottom block row of the scaled augmented matrix: a row of `Aᵀ` followed by `n` zeros. -/
def augBotRowInt (n : Nat) (atRow : List Int) : List Int :=
  atRow ++ List.replicate n 0

/-- Scaled augmented matrix `[[SA·I, A], [Aᵀ, 0]]` of size `(m + n) × (m + n)`, representing
    `[[I, A/SA], [Aᵀ/SA, 0]]`. It is symmetric whenever `AT = Aᵀ`. -/
def augMatInt (m n : Nat) (SA : Nat) (A AT : List (List Int)) : List (List Int) :=
  (List.range m).map (fun i => augTopRowInt m SA i (A.getD i [])) ++
    AT.map (fun r => augBotRowInt n r)

/-- Augmented right-hand side `[b; 0]` of length `m + n`. -/
def augRhsInt (n : Nat) (b : List Int) : List Int :=
  b ++ List.replicate n 0

/-- Least squares `min_x ‖(A/SA) x - (b/SB)‖₂` through the augmented system
    `[[I, A/SA], [Aᵀ/SA, 0]] [r; x] = [b/SB; 0]`.
    `z` (length `m + n`, scaled by `SX`) approximates `[r; x]`, and `R` (scaled by `SR`)
    approximates the inverse of the augmented matrix `K`. The check is
    `linSolveVecIntCheck` on `K z = [b; 0]`, so the condition number involved is about `κ(A)`
    rather than `κ(A)²` as in the normal equations used by `lsqIntCheck`. -/
def lsqAugIntCheck (m n : Nat) (SA SB SR SX : Nat)
    (A AT : List (List Int)) (b : List Int) (R : List (List Int)) (z : List Int)
    (rhoNum zMax errNum errDen : Nat) : Bool :=
  isTranspose m n A AT &&
  b.length == m && z.length == m + n &&
  let K := augMatInt m n SA A AT
  linSolveVecIntCheck (m + n) SA SB SR SX K K R (augRhsInt n b) z rhoNum zMax errNum errDen

/-! ### 5. Nonsymmetric / complex eigenvalue enclosures -/

/-- Complex matrix multiplication `(Are + i Aim) * (Bre + i Bim)`, given `BreT, BimT` (transposes). -/
def mulCMatT (Are Aim BreT BimT : List (List Int)) : List (List Int) × List (List Int) :=
  let re := List.zipWith (fun ar ai =>
    List.zipWith (fun br bi => dotInt ar br 0 - dotInt ai bi 0) BreT BimT) Are Aim
  let im := List.zipWith (fun ar ai =>
    List.zipWith (fun br bi => dotInt ar bi 0 + dotInt ai br 0) BreT BimT) Are Aim
  (re, im)

/-- Complex generalized Gershgorin check for ALL complex eigenvalues of a real matrix `A/SA`.
    Given complex approximate eigenvectors `Q = (Qre, Qim) / SQ` (supplied as transposes `QreT, QimT`)
    and approximate inverse `R = (Rre, Rim) / SR`, computes `G = R * Q` and `M = R * A * Q`.
    Uses `‖G_{ii}‖ ≥ |Gre_{ii}|` and `‖z‖ ≤ |z.re| + |z.im|` for exact `Int` checks:
    - `|Gre_{ii}| - ∑_{j≠i} (|Gre_{ij}| + |Gim_{ij}|) = gMarg > 0` (proves `G`, `Q` invertible over `ℂ`)
    - `∑_j (|SLam*Mre_{ij} - SA*(λre_i*Gre_{ij} - λim_i*Gim_{ij})| + |SLam*Mim_{ij} - SA*(λre_i*Gim_{ij} + λim_i*Gre_{ij})|) * radDen ≤ radNum_i * SLam * SA * gMarg`.
    Proves every complex eigenvalue `μ : ℂ` of `A/SA` satisfies
    `∃ i, ‖μ - (λre_i + i λim_i) / SLam‖ ≤ radNum_i / radDen`. -/
def nsEigIntCheck (n : Nat) (SA SQ SR SLam radDen : Nat)
    (A QreT QimT Rre Rim : List (List Int))
    (lamRe lamIm : List Int) (radNums : List Nat) : Bool :=
  SA > 0 && SQ > 0 && SR > 0 && SLam > 0 && radDen > 0 &&
  hasShape n n A && hasShape n n QreT && hasShape n n QimT &&
  hasShape n n Rre && hasShape n n Rim &&
  lamRe.length == n && lamIm.length == n && radNums.length == n &&
  let (Gre, Gim) := mulCMatT Rre Rim QreT QimT
  let AQreT := mulMatT QreT A   -- (A * Qre)ᵀ = Qreᵀ * Aᵀ
  let AQimT := mulMatT QimT A   -- (A * Qim)ᵀ = Qimᵀ * Aᵀ
  let (Mre, Mim) := mulCMatT Rre Rim AQreT AQimT
  let saI : Int := SA
  let sLamI : Int := SLam
  let rec goRows (i : Nat) :
      List (List Int) → List (List Int) → List (List Int) → List (List Int) →
      List Int → List Int → List Nat → Bool
    | [], [], [], [], [], [], [] => true
    | greR :: gres, gimR :: gims, mreR :: mres, mimR :: mims, lr :: lrs, li :: lis, rn :: rns =>
      let rec goCols (j : Nat) (gDiag : Nat) (gOff : Nat) (resSum : Nat) :
          List Int → List Int → List Int → List Int → Bool
        | [], [], [], [] =>
          if gDiag <= gOff then false
          else
            let gMarg := gDiag - gOff
            resSum * radDen <= rn * (SLam * SA * gMarg)
        | gr :: grs, gi :: gis, mr :: mrs, mi :: mis =>
          let rRe := (sLamI * mr - saI * (lr * gr - li * gi)).natAbs
          let rIm := (sLamI * mi - saI * (lr * gi + li * gr)).natAbs
          if j == i then goCols (j + 1) gr.natAbs gOff (resSum + rRe + rIm) grs gis mrs mis
          else goCols (j + 1) gDiag (gOff + gr.natAbs + gi.natAbs) (resSum + rRe + rIm) grs gis mrs mis
        | _, _, _, _ => false
      if goCols 0 0 0 0 greR gimR mreR mimR then
        goRows (i + 1) gres gims mres mims lrs lis rns
      else false
    | _, _, _, _, _, _, _ => false
  goRows 0 Gre Gim Mre Mim lamRe lamIm radNums

/-! ### 6. Matrix exponential via scaling and squaring -/

/-- `‖M‖_∞` (max row absolute sum) of an integer matrix. -/
def matInfNormInt (M : List (List Int)) : Nat :=
  M.foldl (fun acc r => let v := absSumInt r 0; if v > acc then v else acc) 0

/-- Ceiling division for `Nat`: `⌈a / b⌉`. -/
def ceilDivNat (a b : Nat) : Nat := (a + b - 1) / b

/-- Factorial. -/
def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factNat k

/-- Identity matrix scaled by `S`. -/
def eyeScaledInt (n : Nat) (S : Int) : List (List Int) :=
  List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => if i == j then S else 0

/-- Rounded integer division `a / d` (truncating toward zero; error is `< 1`). -/
def tdivInt (a : Int) (d : Int) : Int := a.tdiv d

/-- One Horner step: `P_{k-1} = S*I + tdiv(B * P_k, SA * 2^s * k)`,
    returning `(P_{k-1}, newErr)` where `newErr` is an upper bound (scaled by `S`) on
    `‖exact_Horner - P_{k-1}/S‖_∞`. -/
def hornerStep (n : Nat) (S denom : Nat) (bNorm : Nat) (B : List (List Int))
    (k : Nat) (P : List (List Int)) (err : Nat) : List (List Int) × Nat :=
  let PT := transposeGo n P
  let BP := mulMatT B PT
  let d : Int := denom * k
  let sI : Int := S
  let rec addEyeDiv (i : Nat) : List (List Int) → List (List Int)
    | [] => []
    | r :: rs =>
      let rec goRow (j : Nat) : List Int → List Int
        | [] => []
        | v :: vs =>
          let q := tdivInt v d
          (if j == i then sI + q else q) :: goRow (j + 1) vs
      goRow 0 r :: addEyeDiv (i + 1) rs
  let Pnext := addEyeDiv 0 BP
  -- Rounding error per entry is < 1/S, so row-sum error ≤ n/S.
  -- Propagated error: (bNorm / (denom * k)) * (err / S) ≤ ceilDivNat (bNorm * err) (denom * k) / S.
  let errNext := n + ceilDivNat (bNorm * err) (denom * k)
  (Pnext, errNext)

/-- Run Horner evaluation for `∑_{k=0}^p B^k / k!` starting from `P_p = S*I`, `err = 0`. -/
def hornerEval (n : Nat) (S denom bNorm : Nat) (B : List (List Int)) :
    Nat → List (List Int) → Nat → List (List Int) × Nat
  | 0, P, err => (P, err)
  | k + 1, P, err =>
    let (P', err') := hornerStep n S denom bNorm B (k + 1) P err
    hornerEval n S denom bNorm B k P' err'

/-- One squaring step `M_{j+1} = tdiv(M_j^2, S)`, updating `∞`-norm error bound `ε`. -/
def squareStep (n : Nat) (S : Nat) (M : List (List Int)) (err : Nat) : List (List Int) × Nat :=
  let mNorm := matInfNormInt M
  let MT := transposeGo n M
  let M2 := mulMatT M MT
  let sI : Int := S
  let Mnext := M2.map (fun r => r.map (fun v => tdivInt v sI))
  -- ‖exp(2B) - Mnext/S‖_∞ ≤ ‖M²/S² - Mnext/S‖_∞ + 2‖M/S‖_∞ (ε/S) + (ε/S)²
  --                        ≤ (n + ceilDivNat (2 * mNorm * err + err * err) S) / S.
  let errNext := n + ceilDivNat (2 * mNorm * err + err * err) S
  (Mnext, errNext)

/-- Repeat squaring `s` times. -/
def squareRepeat (n : Nat) (S : Nat) : Nat → List (List Int) → Nat → List (List Int) × Nat
  | 0, M, err => (M, err)
  | s + 1, M, err =>
    let (M', err') := squareStep n S M err
    squareRepeat n S s M' err'

/-- Compute certified scaled-integer matrix exponential `(M_s, err_s)` for `A / SA`
    using scaling `2^s`, Taylor degree `p ≥ 1`, working scale `S > 0`.
    Returns `some (M_s, err_s)` when `‖A / (SA * 2^s)‖_∞ ≤ 1`, meaning
    `‖NormedSpace.exp (A/SA) - M_s / S‖_∞ ≤ err_s / S`. -/
def expmIntCompute (n : Nat) (SA s p S : Nat) (A : List (List Int)) :
    Option (List (List Int) × Nat) :=
  if SA == 0 || S == 0 || p == 0 || !hasShape n n A then none
  else
    let denom := SA * (2 ^ s)
    let bNorm := matInfNormInt A
    if bNorm > denom then none
    else
      let (P0, errHorner) := hornerEval n S denom bNorm A p (eyeScaledInt n (S : Int)) 0
      -- Taylor tail bound for N = p + 1:
      -- ‖exp(B) - ∑_{k < N} B^k/k!‖_∞ ≤ ‖B‖^N * (N + 1) / (N! * N)
      -- With ‖B‖ = bNorm / denom:
      -- tail * S ≤ ceilDivNat (S * bNorm^N * (N + 1)) (denom^N * N! * N).
      let N := p + 1
      let tailErr := ceilDivNat (S * (bNorm ^ N) * (N + 1)) ((denom ^ N) * factNat N * N)
      let (Ms, errs) := squareRepeat n S s P0 (errHorner + tailErr)
      some (Ms, errs)

/-- Kernel checker for matrix exponential: checks `expmIntCompute` succeeds, matches
    supplied `Mcert`, and `err_s * errDen ≤ errNum * S`. -/
def expmIntCheck (n : Nat) (SA s p S : Nat) (A Mcert : List (List Int))
    (errNum errDen : Nat) : Bool :=
  errDen > 0 &&
  match expmIntCompute n SA s p S A with
  | none => false
  | some (Ms, errs) => Ms == Mcert && errs * errDen <= errNum * S

/-! ### 7. Sparse matrices (sorted row-list `List (List (Nat × Int))`) -/

/-- Check that a sparse row has strictly increasing column indices `< cols`. -/
def spRowWF (cols : Nat) : List (Nat × Int) → Bool
  | [] => true
  | (c, _) :: rest =>
    let rec go (prev : Nat) : List (Nat × Int) → Bool
      | [] => true
      | (c', _) :: rs => if prev < c' && c' < cols then go c' rs else false
    c < cols && go c rest

/-- Check that a sparse `rows × cols` matrix is well-formed. -/
def spMatWF (rows cols : Nat) (A : List (List (Nat × Int))) : Bool :=
  A.length == rows && A.all (spRowWF cols)

/-- Linear two-pointer dot product of a sorted sparse row with a dense vector `x`,
    `O(n)` total work without random indexing. -/
def spDotDense (row : List (Nat × Int)) (x : List Int) : Int :=
  let rec go (idx : Nat) (r : List (Nat × Int)) (acc : Int) : List Int → Int
    | [] => acc
    | xh :: xts =>
      match r with
      | [] => acc
      | (c, v) :: rs =>
        if c == idx then go (idx + 1) rs (acc + v * xh) xts
        else if idx < c then go (idx + 1) ((c, v) :: rs) acc xts
        else go (idx + 1) rs acc xts
  go 0 row 0 x

/-- Sparse matrix-vector product `A * x`. -/
def spMulVec (A : List (List (Nat × Int))) (x : List Int) : List Int :=
  A.map (fun r => spDotDense r x)

/-- Extract diagonal `|A_{ii}|` and off-diagonal sum `∑_{j≠i} |A_{ij}|` for sparse row `i`. -/
def spRowDiagOff (i : Nat) (row : List (Nat × Int)) : Int × Nat :=
  let rec go (diag : Int) (off : Nat) : List (Nat × Int) → Int × Nat
    | [] => (diag, off)
    | (c, v) :: rs =>
      if c == i then go v off rs else go diag (off + v.natAbs) rs
  go 0 0 row

/-- Sparse diagonally-dominant solver check (`O(n * nnz)` or `O(n²)` for banded, no dense `R`!).
    Verifies for each row `i`:
    - `|A_{ii}| > 0` and `rhoDen * off_i ≤ rhoNum * |A_{ii}|` with `rhoNum < rhoDen`
      (so `‖I - D⁻¹ A‖_∞ ≤ rhoNum / rhoDen < 1`, hence `det A ≠ 0`).
    - Sparse residual `r_i = SA * SX * b_i - SB * (A * x)_i` satisfies
      `|r_i| * rhoDen * errDen ≤ errNum * SX * SB * |A_{ii}| * (rhoDen - rhoNum)`
      which proves `‖A⁻¹ b - x/SX‖_∞ ≤ errNum / errDen`. -/
def spDiagDomSolveCheck (n : Nat) (SA SB SX : Nat)
    (A : List (List (Nat × Int))) (b x : List Int)
    (rhoNum rhoDen errNum errDen : Nat) : Bool :=
  SA > 0 && SB > 0 && SX > 0 && rhoDen > 0 && errDen > 0 &&
  rhoNum < rhoDen &&
  spMatWF n n A && b.length == n && x.length == n &&
  let ax := spMulVec A x
  let saSxI : Int := SA * SX
  let sbI : Int := SB
  let rec go (i : Nat) : List (List (Nat × Int)) → List Int → List Int → Bool
    | [], [], [] => true
    | row :: rs, bi :: bs, axi :: axs =>
      let (diag, off) := spRowDiagOff i row
      let dAbs := diag.natAbs
      let ri := (saSxI * bi - sbI * axi).natAbs
      if dAbs > 0 &&
         off * rhoDen <= rhoNum * dAbs &&
         ri * rhoDen * errDen <= errNum * SX * SB * dAbs * (rhoDen - rhoNum) then
        go (i + 1) rs bs axs
      else false
    | _, _, _ => false
  go 0 A b ax

/-- Sparse PosDef check via strict diagonal dominance with positive diagonal (requires symmetry
    hypotheses on the real matrix `A`). Runs in `O(nnz)`! -/
def spPosDefCheck (n : Nat) (A : List (List (Nat × Int))) : Bool :=
  if !spMatWF n n A then false
  else
    let rec go (i : Nat) : List (List (Nat × Int)) → Bool
      | [] => true
      | row :: rs =>
        let (diag, off) := spRowDiagOff i row
        if diag > (off : Int) then go (i + 1) rs else false
    go 0 A

/-- Sparse-dense row error `∑_j |(S*δ_{ij} - dot(R_i, AT_j))|` where `AT` is sparse columns of `A`. -/
def spRowErrIminusRA (S : Int) (rowIdx : Nat) (rRow : List Int) (spAT : List (List (Nat × Int))) : Nat :=
  let rec go (j : Nat) (cols : List (List (Nat × Int))) (acc : Nat) : Nat :=
    match cols with
    | [] => acc
    | c :: cs =>
      let d := spDotDense c rRow
      let err := if j == rowIdx then S - d else -d
      go (j + 1) cs (acc + err.natAbs)
  go 0 spAT 0

/-- General sparse linear solver check with dense approximate inverse `R`:
    computes `I - R * A` using sparse columns `spAT` (`O(n * nnz)`) and residual using sparse `spA`. -/
def spLinSolveVecCheck (n : Nat) (SA SB SR SX : Nat)
    (spA spAT : List (List (Nat × Int))) (R : List (List Int)) (b x : List Int)
    (rhoNum zMax errNum errDen : Nat) : Bool :=
  SA > 0 && SB > 0 && SR > 0 && SX > 0 && errDen > 0 &&
  spMatWF n n spA && spMatWF n n spAT &&
  hasShape n n R && b.length == n && x.length == n &&
  rhoNum < SR * SA &&
  let rec checkR (i : Nat) : List (List Int) → Bool
    | [] => true
    | r :: rs =>
      if spRowErrIminusRA (SR * SA : Int) i r spAT <= rhoNum then checkR (i + 1) rs else false
  checkR 0 R &&
  let ax := spMulVec spA x
  let saSxI : Int := SA * SX
  let sbI : Int := SB
  let rec mkRes : List Int → List Int → List Int
    | bi :: bs, axi :: axs => (saSxI * bi - sbI * axi) :: mkRes bs axs
    | _, _ => []
  let res := mkRes b ax
  let z := mulVecInt R res
  maxAbsVec z 0 <= zMax &&
  zMax * errDen <= errNum * (SX * SB * (SR * SA - rhoNum))

end Interval64.KLinInt
