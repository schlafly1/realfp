/-
Pure-Lean sum-of-squares (SOS) solver (`docs/SOS.md`): Mathlib-free, precompiled to native code
inside `RealFPSOSNative`.

Given a polynomial `p` and constraints `gs` (over `Rat`), it:
1. builds a monomial basis (with Newton-polytope degree bounds and optional Artin multiplier
   `q = 1 + Σ xᵢ²`),
2. optionally applies symmetry reduction (sign flips `ℤ₂ᵏ`, transpositions `S₂`, and full
   3-variable `S₃` isotypic decomposition) to block-diagonalize the Gram matrices,
3. solves the resulting block-diagonal SDP with a Mehrotra predictor-corrector HKM primal-dual
   interior-point method in `Float`,
4. rounds the numerical Gram matrices to `Rat`, projects onto the exact affine constraint
   `q · p = eps + Σ g_K · bᵀ Q b` over `Rat`, and extracts either an exact `Cert` (via exact
   pivoted `LDLᵀ`) or a `GCert` (via interval Cholesky `GramBlock.psdF`).

Everything here is untrusted search: the returned `Cert` or `GCert` is always verified by
`Cert.check` (`decide +kernel`) or `GCert.checkText` (`native_decide`).
-/
import RealFPSOSNative
import RealFPSOSGram
import Std.Data.HashMap

namespace RealFP.SOS.Solve

/-! ### Solver configuration and result -/

structure SolveConfig where
  useSymmetry : Bool := true
  maxProd : Nat := 2
  /-- Artin multiplier degree: `0` = none, `1` = `1 + Σ xᵢ²`. When `autoMult` is true,
      `0` is tried first and `1` is tried as a fallback on small unconstrained problems. -/
  multDeg : Nat := 0
  autoMult : Bool := true
  wantGram : Bool := false
  maxIter : Nat := 120
  /-- Extra relaxation degree: the degree `D` is raised by this much. -/
  extraDeg : Nat := 0
  /-- Facial reduction at rational zeros of `p` in the feasible set before the SDP, and
      (numerical kernel) facial reduction again if rational rounding fails. -/
  facial : Bool := true
  /-- Allow escalation (degree raising, triple products, constraint-sum multiplier) in
      `solveSOS` when the default attempt fails. -/
  escalate : Bool := true
  deriving Repr, Inhabited

structure SymReport where
  origSizes : Array Nat := #[]
  reducedSizes : Array Nat := #[]
  desc : String := "none"
  deriving Repr, Inhabited

inductive SolveOutput where
  | exact (cert : Cert) (sym : SymReport) (iters : Nat)
  | gram (gcert : GCert) (sym : SymReport) (iters : Nat)
  | failed (reason : String)
  deriving Repr

/-! ### Canonical monomial and polynomial helpers -/

def Mon.trim (m : Mon) : Mon :=
  (m.reverse.dropWhile (· == 0)).reverse

def Mon.deg (m : Mon) : Nat :=
  m.foldl (· + ·) 0

def Mon.get (m : Mon) (i : Nat) : Nat :=
  m.getD i 0

def Mon.ltLex : Mon → Mon → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: m, b :: n => if a < b then true else if b < a then false else Mon.ltLex m n

def Poly.canon (p : Poly) : Poly :=
  Poly.norm (p.map fun (m, c) => (Mon.trim m, c))

def Poly.deg (p : Poly) : Nat :=
  p.foldl (fun acc (m, c) => if c == 0 then acc else max acc (Mon.deg m)) 0

def Poly.minDeg (p : Poly) : Nat :=
  match p.filter (fun t => t.2 != 0) with
  | [] => 0
  | t :: ts => ts.foldl (fun acc (m, _) => min acc (Mon.deg m)) (Mon.deg t.1)

def Poly.nVars (p : Poly) : Nat :=
  p.foldl (fun acc (m, c) => if c == 0 then acc else max acc (Mon.trim m).length) 0

def Poly.varBounds (p : Poly) (nVars : Nat) : Array (Nat × Nat) := Id.run do
  let nz := p.filter (fun t => t.2 != 0)
  if nz.isEmpty then return Array.replicate nVars (0, 0)
  let mut lo := Array.replicate nVars 1000000
  let mut hi := Array.replicate nVars 0
  for (m, _) in nz do
    for i in [0:nVars] do
      let e := Mon.get m i
      if e < lo[i]! then lo := lo.set! i e
      if e > hi[i]! then hi := hi.set! i e
  let mut out := Array.mkEmpty nVars
  for i in [0:nVars] do
    out := out.push (lo[i]!, hi[i]!)
  return out

def ratToFloat (q : Rat) : Float :=
  Float.ofInt q.num / Float.ofNat q.den

def Poly.addC (a b : Poly) : Poly := Poly.canon (Poly.add a b)
def Poly.subC (a b : Poly) : Poly := Poly.canon (Poly.sub a b)
def Poly.mulC (a b : Poly) : Poly := Poly.canon (Poly.mul a b)
def Poly.scaleC (c : Rat) (p : Poly) : Poly :=
  if c == 0 then [] else Poly.canon (Poly.scale [] c p)

def monPoly (m : Mon) (c : Rat := 1) : Poly :=
  if c == 0 then [] else [(Mon.trim m, c)]

/-! ### Monomial basis generation -/

/-- Generate all trimmed monomials in `nVars` variables with total degree in `[minD, maxD]`
    and per-variable bounds `bounds[i] = (lo, hi)`. -/
partial def genMons (nVars minD maxD : Nat) (bounds : Array (Nat × Nat)) : Array Mon := Id.run do
  let mut res : Array Mon := #[]
  let rec go (i deg : Nat) (cur : List Nat) (acc : Array Mon) : Array Mon :=
    if i == nVars then
      if deg >= minD then acc.push (Mon.trim cur.reverse) else acc
    else
      let (lo, hi) := bounds.getD i (0, maxD)
      let hi' := min hi (maxD - deg)
      if lo > hi' then acc
      else Id.run do
        let mut a := acc
        for e in [lo : hi' + 1] do
          a := go (i + 1) (deg + e) (e :: cur) a
        return a
  res := go 0 0 [] #[]
  return res

/-! ### Symmetry detection and symmetry-adapted basis reduction -/

def Mon.applyPerm (m : Mon) (perm : Array Nat) : Mon := Id.run do
  let n := perm.size
  let mut arr := Array.replicate n 0
  for i in [0:n] do
    let e := Mon.get m i
    if e != 0 then
      let j := perm[i]!
      arr := arr.set! j e
  return Mon.trim arr.toList

def Poly.applyPerm (p : Poly) (perm : Array Nat) : Poly :=
  Poly.canon (p.map fun (m, c) => (Mon.applyPerm m perm, c))

def Poly.eqCanon (p q : Poly) : Bool :=
  (Poly.subC p q).all (fun t => t.2 == 0)

def polyHasVarSignSym (p : Poly) (i : Nat) : Bool :=
  p.all fun (m, c) => c == 0 || Mon.get m i % 2 == 0

def polyHasGlobalSignSym (p : Poly) : Bool :=
  p.all fun (m, c) => c == 0 || Mon.deg m % 2 == 0

/-- Partition a monomial basis by sign-flip parity characters. -/
def splitBySignSym (basis : Array Mon) (varFlips : Array Nat) (globalFlip : Bool) :
    Array (Array Mon) := Id.run do
  if varFlips.isEmpty && !globalFlip then return #[basis]
  let mut groups : Std.HashMap (List Nat) (Array Mon) := {}
  let mut keys : Array (List Nat) := #[]
  for m in basis do
    let mut sig : List Nat := []
    for i in varFlips do
      sig := (Mon.get m i % 2) :: sig
    if globalFlip then
      sig := (Mon.deg m % 2) :: sig
    match groups.get? sig with
    | some arr => groups := groups.insert sig (arr.push m)
    | none =>
      keys := keys.push sig
      groups := groups.insert sig #[m]
  let mut out : Array (Array Mon) := #[]
  for k in keys do
    if let some arr := groups.get? k then
      if !arr.isEmpty then out := out.push arr
  return out

/-- Check if a monomial set is closed under permutation `perm`. -/
def basisClosedUnder (basis : Array Mon) (perm : Array Nat) : Bool := Id.run do
  let mut s : Std.HashMap Mon Unit := {}
  for m in basis do s := s.insert m ()
  for m in basis do
    if !s.contains (Mon.applyPerm m perm) then return false
  return true

/-- Split a monomial block under a transposition `i ↔ j` into symmetric and antisymmetric
    exact rational polynomial bases. -/
def splitByTransposition (basis : Array Mon) (nVars i j : Nat) : Array (Array Poly) := Id.run do
  let mut perm := Array.range nVars
  perm := perm.set! i j
  perm := perm.set! j i
  if !basisClosedUnder basis perm then
    return #[basis.map fun m => monPoly m]
  let mut visited : Std.HashMap Mon Unit := {}
  let mut symB : Array Poly := #[]
  let mut antiB : Array Poly := #[]
  for m in basis do
    if visited.contains m then continue
    let m' := Mon.applyPerm m perm
    visited := visited.insert m ()
    if m == m' then
      symB := symB.push (monPoly m)
    else
      visited := visited.insert m' ()
      symB := symB.push (Poly.addC (monPoly m) (monPoly m'))
      antiB := antiB.push (Poly.subC (monPoly m) (monPoly m'))
  let mut out : Array (Array Poly) := #[]
  if !symB.isEmpty then out := out.push symB
  if !antiB.isEmpty then out := out.push antiB
  return out

/-- Split a 3-variable monomial block under full `S₃` into exact rational orthogonal isotypic
    components (trivial, sign, std₁, std₂). -/
def splitByS3 (basis : Array Mon) : Array (Array Poly) := Id.run do
  let p01 : Array Nat := #[1, 0, 2]
  let p12 : Array Nat := #[0, 2, 1]
  if !basisClosedUnder basis p01 || !basisClosedUnder basis p12 then
    return #[basis.map fun m => monPoly m]
  let perms : Array (Array Nat) := #[
    #[0, 1, 2], #[0, 2, 1],
    #[1, 0, 2], #[1, 2, 0],
    #[2, 0, 1], #[2, 1, 0]
  ]
  let mut visited : Std.HashMap Mon Unit := {}
  let mut trivB : Array Poly := #[]
  let mut signB : Array Poly := #[]
  let mut std1B : Array Poly := #[]
  let mut std2B : Array Poly := #[]
  for m in basis do
    if visited.contains m then continue
    -- collect distinct orbit elements
    let mut orb : Array Mon := #[]
    for pr in perms do
      let mp := Mon.applyPerm m pr
      if !orb.contains mp then orb := orb.push mp
    for mp in orb do visited := visited.insert mp ()
    if orb.size == 1 then
      trivB := trivB.push (monPoly m)
    else if orb.size == 3 then
      -- order orbit canonically by fixed slot: e0 fixed by (1↔2), e1 by (0↔2), e2 by (0↔1)
      let p02 : Array Nat := #[2, 1, 0]
      let mut a := orb[0]!; let mut b := orb[1]!; let mut c := orb[2]!
      for mp in orb do
        if Mon.applyPerm mp p12 == mp then a := mp
        else if Mon.applyPerm mp p02 == mp then b := mp
        else c := mp
      let pa := monPoly a; let pb := monPoly b; let pc := monPoly c
      trivB := trivB.push (Poly.addC (Poly.addC pa pb) pc)
      std1B := std1B.push (Poly.subC pa pb)
      std2B := std2B.push (Poly.subC (Poly.addC pa pb) (Poly.scaleC 2 pc))
    else if orb.size == 6 then
      -- canonical representative (e0, e1, e2) with e0, e1, e2 distinct
      let e0 := Mon.get m 0; let e1 := Mon.get m 1; let e2 := Mon.get m 2
      let s0 := Poly.addC (monPoly (Mon.trim [e0, e1, e2])) (monPoly (Mon.trim [e0, e2, e1]))
      let s1 := Poly.addC (monPoly (Mon.trim [e1, e0, e2])) (monPoly (Mon.trim [e2, e0, e1]))
      let s2 := Poly.addC (monPoly (Mon.trim [e1, e2, e0])) (monPoly (Mon.trim [e2, e1, e0]))
      let a0 := Poly.subC (monPoly (Mon.trim [e0, e1, e2])) (monPoly (Mon.trim [e0, e2, e1]))
      let a1 := Poly.subC (monPoly (Mon.trim [e2, e0, e1])) (monPoly (Mon.trim [e1, e0, e2]))
      let a2 := Poly.subC (monPoly (Mon.trim [e1, e2, e0])) (monPoly (Mon.trim [e2, e1, e0]))
      trivB := trivB.push (Poly.addC (Poly.addC s0 s1) s2)
      signB := signB.push (Poly.addC (Poly.addC a0 a1) a2)
      std1B := std1B.push (Poly.subC s0 s1)
      std1B := std1B.push (Poly.subC a0 a1)
      std2B := std2B.push (Poly.subC (Poly.addC s0 s1) (Poly.scaleC 2 s2))
      std2B := std2B.push (Poly.subC (Poly.addC a0 a1) (Poly.scaleC 2 a2))
    else
      -- fallback
      for mp in orb do trivB := trivB.push (monPoly mp)
  let mut out : Array (Array Poly) := #[]
  if !trivB.isEmpty then out := out.push trivB
  if !signB.isEmpty then out := out.push signB
  if !std1B.isEmpty then out := out.push std1B
  if !std2B.isEmpty then out := out.push std2B
  return out

/-- Detect symmetries of `(p, gs)` and reduce a block's monomial basis into smaller blocks of
    exact rational basis polynomials. -/
def reduceBasisSymmetry (p : Poly) (gs : List Poly) (nVars : Nat) (basis : Array Mon) :
    Array (Array Poly) × String := Id.run do
  let allPolys := p :: gs
  let mut varFlips : Array Nat := #[]
  for i in [0:nVars] do
    if allPolys.all (fun q => polyHasVarSignSym q i) then
      varFlips := varFlips.push i
  let globalFlip := varFlips.size < nVars && allPolys.all polyHasGlobalSignSym
  let signBlocks := splitBySignSym basis varFlips globalFlip
  let mut tags : Array String := #[]
  if !varFlips.isEmpty then tags := tags.push s!"sign({varFlips.size})"
  else if globalFlip then tags := tags.push "sign(global)"
  -- Check S₃ for nVars == 3
  if nVars == 3 then
    let p01 : Array Nat := #[1, 0, 2]
    let p12 : Array Nat := #[0, 2, 1]
    let inv01 := allPolys.all fun q => Poly.eqCanon q (Poly.applyPerm q p01)
    let inv12 := allPolys.all fun q => Poly.eqCanon q (Poly.applyPerm q p12)
    if inv01 && inv12 then
      tags := tags.push "S3"
      let mut out : Array (Array Poly) := #[]
      for sb in signBlocks do
        out := out ++ splitByS3 sb
      return (out, "+".intercalate tags.toList)
  -- Check a transposition (i, j)
  if nVars >= 2 then
    for i in [0:nVars] do
      for j in [i + 1 : nVars] do
        let mut perm := Array.range nVars
        perm := perm.set! i j
        perm := perm.set! j i
        if allPolys.all (fun q => Poly.eqCanon q (Poly.applyPerm q perm)) then
          tags := tags.push s!"S2({i},{j})"
          let mut out : Array (Array Poly) := #[]
          for sb in signBlocks do
            out := out ++ splitByTransposition sb nVars i j
          return (out, "+".intercalate tags.toList)
  let out := signBlocks.map fun sb => sb.map fun m => monPoly m
  let desc := if tags.isEmpty then "none" else "+".intercalate tags.toList
  return (out, desc)

/-! ### Dense Float linear algebra for HKM primal-dual IPM -/

@[inline] def matGet (a : Array Float) (n i j : Nat) : Float :=
  a[i * n + j]!

@[inline] def matSet (a : Array Float) (n i j : Nat) (v : Float) : Array Float :=
  a.set! (i * n + j) v

def matEye (n : Nat) (s : Float := 1.0) : Array Float := Id.run do
  let mut a := Array.replicate (n * n) 0.0
  for i in [0:n] do a := a.set! (i * n + i) s
  return a

def matSym (a : Array Float) (n : Nat) : Array Float := Id.run do
  let mut out := a
  for i in [0:n] do
    for j in [i + 1 : n] do
      let v := 0.5 * (a[i * n + j]! + a[j * n + i]!)
      out := out.set! (i * n + j) v
      out := out.set! (j * n + i) v
  return out

def matMul (a b : Array Float) (n : Nat) : Array Float := Id.run do
  let mut c := Array.replicate (n * n) 0.0
  for i in [0:n] do
    for k in [0:n] do
      let aik := a[i * n + k]!
      if aik != 0.0 then
        for j in [0:n] do
          let idx := i * n + j
          c := c.set! idx (c[idx]! + aik * b[k * n + j]!)
  return c

def matDot (a b : Array Float) : Float := Id.run do
  let mut s := 0.0
  for i in [0:a.size] do
    s := s + a[i]! * b[i]!
  return s

def matInfNorm (a : Array Float) : Float := Id.run do
  let mut m := 0.0
  for v in a do
    let av := Float.abs v
    if av > m then m := av
  return m

/-- Lower-triangular Cholesky `L Lᵀ = A`. Returns `none` if any pivot `≤ tol`. -/
def cholDecomp (a : Array Float) (n : Nat) (tol : Float := 0.0) : Option (Array Float) := Id.run do
  let mut L := Array.replicate (n * n) 0.0
  for i in [0:n] do
    for j in [0 : i + 1] do
      let mut sum := a[i * n + j]!
      for k in [0:j] do
        sum := sum - L[i * n + k]! * L[j * n + k]!
      if i == j then
        if sum <= tol || sum.isNaN || sum.isInf then return none
        L := L.set! (i * n + i) (Float.sqrt sum)
      else
        L := L.set! (i * n + j) (sum / L[j * n + j]!)
  return some L

def isPD (a : Array Float) (n : Nat) : Bool :=
  (cholDecomp a n 1e-15).isSome

/-- Solve `L Lᵀ x = b` given lower-triangular `L`. -/
def cholSolve (L : Array Float) (n : Nat) (b : Array Float) : Array Float := Id.run do
  let mut y := Array.replicate n 0.0
  for i in [0:n] do
    let mut s := b[i]!
    for k in [0:i] do s := s - L[i * n + k]! * y[k]!
    y := y.set! i (s / L[i * n + i]!)
  let mut x := Array.replicate n 0.0
  for idx in [0:n] do
    let i := n - 1 - idx
    let mut s := y[i]!
    for k in [i + 1 : n] do s := s - L[k * n + i]! * x[k]!
    x := x.set! i (s / L[i * n + i]!)
  return x

/-- Compute `A⁻¹ = (L Lᵀ)⁻¹` from lower-triangular `L`. -/
def cholInv (L : Array Float) (n : Nat) : Array Float := Id.run do
  let mut inv := Array.replicate (n * n) 0.0
  for j in [0:n] do
    let mut ej := Array.replicate n 0.0
    ej := ej.set! j 1.0
    let col := cholSolve L n ej
    for i in [0:n] do
      inv := inv.set! (i * n + j) col[i]!
  return inv

/-! ### Block-diagonal SDP representation and HKM primal-dual IPM -/

/-- A sparse symmetric matrix entry `(row, col, val)` with `row ≤ col`.
    In inner products `⟨A, X⟩`, off-diagonal entries contribute `2 * val * X[row, col]`. -/
structure SymEntry where
  r : Nat
  c : Nat
  v : Float
  deriving Repr, Inhabited

/-- Block-diagonal SDP:
    `min Σ_b ⟨C_b, X_b⟩` s.t. `Σ_b ⟨A_{b,i}, X_b⟩ = rhs[i]`, `X_b ⪰ 0`.
    `A[i][b]` lists the sparse symmetric entries of `A_{b,i}` (upper triangle `r ≤ c`). -/
structure SDPProblem where
  blockSizes : Array Nat
  m : Nat
  rhs : Array Float
  /-- `A[i]` is an array of `(blockIdx, entries)` for constraint `i`. -/
  A : Array (Array (Nat × Array SymEntry))
  /-- Diagonal objective `C_b` (zero if `C[b]` is empty). -/
  C : Array (Array Float)
  deriving Inhabited

def sparseDot (entries : Array SymEntry) (X : Array Float) (n : Nat) : Float := Id.run do
  let mut s := 0.0
  for e in entries do
    if e.r == e.c then
      s := s + e.v * X[e.r * n + e.c]!
    else
      s := s + 2.0 * e.v * X[e.r * n + e.c]!
  return s

/-- Compute `U = A_mat * M` where `A_mat` is symmetric given by upper-triangle `entries`. -/
def sparseMatMul (entries : Array SymEntry) (M : Array Float) (n : Nat) : Array Float := Id.run do
  let mut U := Array.replicate (n * n) 0.0
  for e in entries do
    let r := e.r; let c := e.c; let v := e.v
    for j in [0:n] do
      let idx1 := r * n + j
      U := U.set! idx1 (U[idx1]! + v * M[c * n + j]!)
    if r != c then
      for j in [0:n] do
        let idx2 := c * n + j
        U := U.set! idx2 (U[idx2]! + v * M[r * n + j]!)
  return U

/-- Add `scale * A_mat` into dense matrix `M`. -/
def addSparseMat (M : Array Float) (entries : Array SymEntry) (n : Nat) (scale : Float) :
    Array Float := Id.run do
  let mut out := M
  for e in entries do
    let v := scale * e.v
    let i1 := e.r * n + e.c
    out := out.set! i1 (out[i1]! + v)
    if e.r != e.c then
      let i2 := e.c * n + e.r
      out := out.set! i2 (out[i2]! + v)
  return out

/-- Find maximum step `α ∈ (0, 1]` such that `M_b + α dM_b ≻ 0` for all blocks `b`. -/
def maxStepPD (Ms dMs : Array (Array Float)) (sizes : Array Nat) : Float := Id.run do
  let mut alpha := 1.0
  for _ in [0:45] do
    let mut ok := true
    for b in [0:sizes.size] do
      let n := sizes[b]!
      let M := Ms[b]!; let dM := dMs[b]!
      let mut cand := Array.mkEmpty (n * n)
      for k in [0 : n * n] do
        cand := cand.push (M[k]! + alpha * dM[k]!)
      if !isPD cand n then
        ok := false
        break
    if ok then return alpha
    alpha := alpha * 0.5
  return 0.0

/-- Solve the block-diagonal SDP using Mehrotra predictor-corrector HKM IPM.
    Returns `(X_blocks, primalErr, iters)`. -/
def solveSDP (prob : SDPProblem) (maxIter : Nat := 120) (hasObj : Bool := false) :
    Array (Array Float) × Float × Nat := Id.run do
  let nB := prob.blockSizes.size
  let m := prob.m
  let mut nTotal : Nat := 0
  for sz in prob.blockSizes do nTotal := nTotal + sz
  if nTotal == 0 || m == 0 then
    return (prob.blockSizes.map (fun sz => matEye sz 1.0), 0.0, 0)
  let rhsNorm := matInfNorm prob.rhs
  let initScale := max 1.0 (Float.sqrt (max 1.0 rhsNorm))
  let mut Xs : Array (Array Float) := prob.blockSizes.map (fun sz => matEye sz initScale)
  let mut Ss : Array (Array Float) := prob.blockSizes.map (fun sz => matEye sz initScale)
  let mut y : Array Float := Array.replicate m 0.0

  -- Precompute per-block list of (constraintIdx, entries) for fast Schur complement
  let mut blkConstraints : Array (Array (Nat × Array SymEntry)) := Array.replicate nB #[]
  for i in [0:m] do
    for (b, ents) in prob.A[i]! do
      if !ents.isEmpty then
        blkConstraints := blkConstraints.modify b (·.push (i, ents))

  let mut bestXs := Xs
  let mut bestPErr := 1e30
  let mut finalIter := 0

  for iter in [0:maxIter] do
    finalIter := iter + 1
    -- Residuals
    let mut rp := Array.mkEmpty m
    for i in [0:m] do
      let mut ax := 0.0
      for (b, ents) in prob.A[i]! do
        ax := ax + sparseDot ents Xs[b]! prob.blockSizes[b]!
      rp := rp.push (prob.rhs[i]! - ax)
    let pErr := matInfNorm rp / (1.0 + rhsNorm)
    if pErr < bestPErr then
      bestPErr := pErr
      bestXs := Xs

    let mut Rds : Array (Array Float) := Array.mkEmpty nB
    let mut cNorm := 0.0
    for b in [0:nB] do
      let n := prob.blockSizes[b]!
      let mut rd := if prob.C[b]!.isEmpty then Array.replicate (n * n) 0.0 else prob.C[b]!
      let cn := matInfNorm rd
      if cn > cNorm then cNorm := cn
      let S := Ss[b]!
      for k in [0 : n * n] do rd := rd.set! k (rd[k]! - S[k]!)
      Rds := Rds.push rd
    for i in [0:m] do
      let yi := y[i]!
      if yi != 0.0 then
        for (b, ents) in prob.A[i]! do
          Rds := Rds.modify b fun rd => addSparseMat rd ents prob.blockSizes[b]! (-yi)
    let mut dErr := 0.0
    for rd in Rds do
      let e := matInfNorm rd
      if e > dErr then dErr := e
    dErr := dErr / (1.0 + cNorm)

    let mut xsDot := 0.0
    for b in [0:nB] do xsDot := xsDot + matDot Xs[b]! Ss[b]!
    let mu := xsDot / Float.ofNat nTotal

    -- Convergence check
    if !hasObj then
      if pErr < 1e-10 then break
      if pErr < 1e-8 && iter >= 25 then break
    else
      if pErr < 1e-9 && dErr < 1e-8 && mu < 1e-8 then break
      if pErr < 1e-9 && mu < 1e-6 && iter >= 15 then break

    -- Invert each S_b
    let mut Sinv : Array (Array Float) := Array.mkEmpty nB
    let mut invOk := true
    for b in [0:nB] do
      let n := prob.blockSizes[b]!
      match cholDecomp Ss[b]! n 1e-16 with
      | some L => Sinv := Sinv.push (cholInv L n)
      | none => invOk := false; break
    if !invOk then break

    -- Assemble Schur complement M (m × m): M[i, j] = Σ_b ⟨A_{b,i}, S_b⁻¹ A_{b,j} X_b⟩
    let mut M := Array.replicate (m * m) 0.0
    for b in [0:nB] do
      let n := prob.blockSizes[b]!
      let X := Xs[b]!
      let Si := Sinv[b]!
      let bcs := blkConstraints[b]!
      for idxJ in [0:bcs.size] do
        let (j, entsJ) := bcs[idxJ]!
        let ASi := sparseMatMul entsJ Si n
        let W := matMul X ASi n
        for idxI in [idxJ:bcs.size] do
          let (i, entsI) := bcs[idxI]!
          -- ⟨A_{b,i}, W⟩ (note W need not be symmetric, so use (W[r,c] + W[c,r]))
          let mut v := 0.0
          for e in entsI do
            if e.r == e.c then
              v := v + e.v * W[e.r * n + e.c]!
            else
              v := v + e.v * (W[e.r * n + e.c]! + W[e.c * n + e.r]!)
          if i == j then
            M := M.set! (i * m + i) (M[i * m + i]! + v)
          else
            M := M.set! (i * m + j) (M[i * m + j]! + v)
            M := M.set! (j * m + i) (M[j * m + i]! + v)

    -- Factor M with Cholesky (with tiny diagonal regularization if needed)
    let mut mTrace := 0.0
    for i in [0:m] do mTrace := mTrace + M[i * m + i]!
    let regBase := max 1e-13 (1e-12 * mTrace / Float.ofNat (max 1 m))
    let mut L_M : Option (Array Float) := cholDecomp M m 1e-15
    if L_M.isNone then
      for shift in #[regBase, regBase * 100.0, regBase * 1e4, regBase * 1e6] do
        let mut Mreg := M
        for i in [0:m] do Mreg := Mreg.set! (i * m + i) (Mreg[i * m + i]! + shift)
        L_M := cholDecomp Mreg m 1e-15
        if L_M.isSome then break
    let some LM := L_M | break

    -- Helper: given Rc blocks, solve for (dy, dS, dX)
    let solveDir := fun (Rcs : Array (Array Float)) => Id.run do
      let mut rhsDir := rp
      for b in [0:nB] do
        let n := prob.blockSizes[b]!
        let XRd := matMul Xs[b]! Rds[b]! n
        let mut diff := Array.mkEmpty (n * n)
        for k in [0 : n * n] do diff := diff.push (Rcs[b]![k]! - XRd[k]!)
        let T := matMul diff Sinv[b]! n
        for (i, entsI) in blkConstraints[b]! do
          let mut v := 0.0
          for e in entsI do
            if e.r == e.c then
              v := v + e.v * T[e.r * n + e.c]!
            else
              v := v + e.v * (T[e.r * n + e.c]! + T[e.c * n + e.r]!)
          rhsDir := rhsDir.set! i (rhsDir[i]! - v)
      let dy := cholSolve LM m rhsDir
      let mut dSs := Rds
      for i in [0:m] do
        let dyi := dy[i]!
        if dyi != 0.0 then
          for (b, ents) in prob.A[i]! do
            dSs := dSs.modify b fun ds => addSparseMat ds ents prob.blockSizes[b]! (-dyi)
      let mut dXs : Array (Array Float) := Array.mkEmpty nB
      for b in [0:nB] do
        let n := prob.blockSizes[b]!
        let XdS := matMul Xs[b]! dSs[b]! n
        let mut diff := Array.mkEmpty (n * n)
        for k in [0 : n * n] do diff := diff.push (Rcs[b]![k]! - XdS[k]!)
        let raw := matMul diff Sinv[b]! n
        dXs := dXs.push (matSym raw n)
      return (dy, dSs, dXs)

    -- Predictor step (σ = 0): Rc_aff = -X S
    let mut RcAff : Array (Array Float) := Array.mkEmpty nB
    for b in [0:nB] do
      let n := prob.blockSizes[b]!
      let XS := matMul Xs[b]! Ss[b]! n
      RcAff := RcAff.push (XS.map fun v => -v)
    let (_, dSAff, dXAff) := solveDir RcAff
    let apAff := maxStepPD Xs dXAff prob.blockSizes
    let adAff := maxStepPD Ss dSAff prob.blockSizes
    let mut muAffNum := 0.0
    for b in [0:nB] do
      let n := prob.blockSizes[b]!
      let X := Xs[b]!; let dX := dXAff[b]!
      let S := Ss[b]!; let dS := dSAff[b]!
      for k in [0 : n * n] do
        muAffNum := muAffNum + (X[k]! + apAff * dX[k]!) * (S[k]! + adAff * dS[k]!)
    let muAff := muAffNum / Float.ofNat nTotal
    let ratio := if mu > 1e-16 then max 0.0 (muAff / mu) else 0.2
    let minSig := if pErr > 1e-4 then 0.2 else 0.05
    let sigma := min 0.9 (max minSig (ratio * ratio * ratio))

    -- Corrector step: Rc = σ μ I - X S - dX_aff dS_aff
    let mut RcCor : Array (Array Float) := Array.mkEmpty nB
    for b in [0:nB] do
      let n := prob.blockSizes[b]!
      let dXdS := matMul dXAff[b]! dSAff[b]! n
      let mut rc := RcAff[b]!
      for k in [0 : n * n] do rc := rc.set! k (rc[k]! - dXdS[k]!)
      for i in [0:n] do
        let idx := i * n + i
        rc := rc.set! idx (rc[idx]! + sigma * mu)
      RcCor := RcCor.push rc
    let (dy, dSs, dXs) := solveDir RcCor
    let ap := min 1.0 (0.98 * maxStepPD Xs dXs prob.blockSizes)
    let ad := min 1.0 (0.98 * maxStepPD Ss dSs prob.blockSizes)
    if ap <= 1e-12 && ad <= 1e-12 then break
    for b in [0:nB] do
      let n := prob.blockSizes[b]!
      let X := Xs[b]!; let dX := dXs[b]!
      let S := Ss[b]!; let dS := dSs[b]!
      let mut Xn := Array.mkEmpty (n * n)
      let mut Sn := Array.mkEmpty (n * n)
      for k in [0 : n * n] do
        Xn := Xn.push (X[k]! + ap * dX[k]!)
        Sn := Sn.push (S[k]! + ad * dS[k]!)
      Xs := Xs.set! b (matSym Xn n)
      Ss := Ss.set! b (matSym Sn n)
    for i in [0:m] do
      y := y.set! i (y[i]! + ad * dy[i]!)

  return (bestXs, bestPErr, finalIter)

/-! ### Rational approximation, exact linear projection, and exact LDLᵀ -/

/-- Best rational approximation of `x` with denominator `≤ maxDen` via continued fractions. -/
def ratApprox (x : Float) (maxDen : Nat) : Rat := Id.run do
  if x.isNaN || x.isInf then return 0
  if Float.abs x < 1e-11 then return 0
  let neg := x < 0.0
  let ax := Float.abs x
  if ax > 1e12 then return 0
  let mut p0 : Int := 0; let mut q0 : Int := 1
  let mut p1 : Int := 1; let mut q1 : Int := 0
  let mut r := ax
  let maxD : Int := maxDen
  for _ in [0:40] do
    let a : Int := Int.ofNat (Float.floor r).toUInt64.toNat
    let p2 := a * p1 + p0
    let q2 := a * q1 + q0
    if q2 > maxD then
      let k := (maxD - q0) / q1
      if k > 0 then
        let pk := k * p1 + p0
        let qk := k * q1 + q0
        let err1 := Float.abs (ax - Float.ofInt p1 / Float.ofInt q1)
        let errk := Float.abs (ax - Float.ofInt pk / Float.ofInt qk)
        let (pf, qf) := if errk < err1 then (pk, qk) else (p1, q1)
        let num := if neg then -pf else pf
        return mkRat num qf.toNat
      break
    p0 := p1; q0 := q1
    p1 := p2; q1 := q2
    let rem := r - Float.floor r
    if rem < 1e-11 then break
    r := 1.0 / rem
  let num := if neg then -p1 else p1
  return mkRat num q1.toNat

/-- Solve `A x = b` over `Rat` using Gaussian elimination with partial pivoting.
    Returns `none` if singular. -/
def ratSolveLinear (A : Array (Array Rat)) (b : Array Rat) : Option (Array Rat) := Id.run do
  let n := b.size
  if n == 0 then return some #[]
  let mut M : Array (Array Rat) := Array.mkEmpty n
  for i in [0:n] do
    M := M.push (A[i]!.push b[i]!)
  for col in [0:n] do
    -- Find nonzero pivot
    let mut piv := col
    let mut found := false
    for r in [col:n] do
      if M[r]![col]! != 0 then
        piv := r; found := true; break
    if !found then return none
    if piv != col then
      let tmp := M[col]!
      M := M.set! col M[piv]!
      M := M.set! piv tmp
    let pv := M[col]![col]!
    for r in [col + 1 : n] do
      let f := M[r]![col]!
      if f != 0 then
        let mult := f / pv
        let mut row := M[r]!
        let pRow := M[col]!
        for c in [col : n + 1] do
          row := row.set! c (row[c]! - mult * pRow[c]!)
        M := M.set! r row
  let mut x := Array.replicate n (0 : Rat)
  for idx in [0:n] do
    let i := n - 1 - idx
    let mut s := M[i]![n]!
    for j in [i + 1 : n] do
      s := s - M[i]![j]! * x[j]!
    x := x.set! i (s / M[i]![i]!)
  return some x

/-- Exact rational pivoted `LDLᵀ` decomposition of a symmetric matrix `Q` (`n × n`).
    Returns `some (Array (d, coeffs))` with `d > 0` such that
    `bᵀ Q b = Σ d_k · (Σ_i coeffs[i] · b_i)²`, or `none` if `Q` is not PSD. -/
def ratLDLT (Q0 : Array (Array Rat)) : Option (Array (Rat × Array Rat)) := Id.run do
  let n := Q0.size
  if n == 0 then return some #[]
  let mut Q := Q0
  let mut perm := Array.range n
  let mut factors : Array (Rat × Array Rat) := #[]
  for k in [0:n] do
    -- Find largest diagonal entry in [k, n)
    let mut best := k
    let mut bestVal := Q[k]![k]!
    for i in [k:n] do
      let v := Q[i]![i]!
      if v < 0 then return none
      if v > bestVal then
        bestVal := v; best := i
    if bestVal == 0 then
      -- All remaining diagonal entries are 0; off-diagonals must also be 0
      for i in [k:n] do
        for j in [i + 1 : n] do
          if Q[i]![j]! != 0 then return none
      break
    -- Swap row/col k and best
    if best != k then
      let tmpP := perm[k]!
      perm := perm.set! k perm[best]!
      perm := perm.set! best tmpP
      let tmpR := Q[k]!
      Q := Q.set! k Q[best]!
      Q := Q.set! best tmpR
      for i in [0:n] do
        let row := Q[i]!
        let tmp := row[k]!
        Q := Q.set! i ((row.set! k row[best]!).set! best tmp)
    let d := Q[k]![k]!
    -- Column k of L in original basis ordering
    let mut lCol := Array.replicate n (0 : Rat)
    lCol := lCol.set! perm[k]! 1
    let mut colVals := Array.replicate n (0 : Rat)
    for i in [k + 1 : n] do
      let lij := Q[i]![k]! / d
      colVals := colVals.set! i lij
      lCol := lCol.set! perm[i]! lij
    factors := factors.push (d, lCol)
    -- Schur complement update
    for i in [k + 1 : n] do
      let lik := colVals[i]!
      if lik != 0 then
        let mut row := Q[i]!
        for j in [k + 1 : n] do
          let ljk := colVals[j]!
          if ljk != 0 then
            row := row.set! j (row[j]! - d * lik * ljk)
        Q := Q.set! i row
  return some factors

/-! ### Row independence selection (Float Gaussian elimination) -/

/-- Select a maximal linearly independent subset of constraint rows. -/
def selectIndependentRows (rows : Array (Array (Nat × Float))) (nCols : Nat) : Array Nat := Id.run do
  let m := rows.size
  if m == 0 || nCols == 0 then return #[]
  -- Maintain row-echelon basis: (pivotCol, normalizedRow)
  let mut basis : Array (Nat × Array Float) := #[]
  let mut kept : Array Nat := #[]
  for r in [0:m] do
    let mut vec := Array.replicate nCols 0.0
    for (c, v) in rows[r]! do
      vec := vec.set! c (vec[c]! + v)
    -- Reduce against existing basis
    for (pCol, bVec) in basis do
      let f := vec[pCol]!
      if Float.abs f > 1e-13 then
        for c in [pCol:nCols] do
          vec := vec.set! c (vec[c]! - f * bVec[c]!)
    -- Find largest remaining entry
    let mut bestC := 0
    let mut bestV := 0.0
    for c in [0:nCols] do
      let av := Float.abs vec[c]!
      if av > bestV then bestV := av; bestC := c
    if bestV > 1e-10 then
      let pv := vec[bestC]!
      for c in [0:nCols] do vec := vec.set! c (vec[c]! / pv)
      basis := basis.push (bestC, vec)
      kept := kept.push r
  return kept

/-! ### Top-level SOS attempt for a given multiplier `q` -/

structure SOSBlock where
  K : List Nat
  basis : Array Poly
  deriving Inhabited

/-- Compute `bᵀ Q b` as a canonical sparse polynomial over `Rat`. -/
def evalGramPoly (basis : Array Poly) (Q : Array (Array Rat)) : Poly := Id.run do
  let r := basis.size
  let mut acc : Poly := []
  for i in [0:r] do
    for j in [i:r] do
      let q := Q[i]![j]!
      if q != 0 then
        let coeff := if i == j then q else 2 * q
        let prod := Poly.scaleC coeff (Poly.mulC basis[i]! basis[j]!)
        acc := Poly.addC acc prod
  return acc

/-- Exact sparse rational constraint entry for projection: `(colIdx, ratCoeff)`. -/
abbrev RatRow := Array (Nat × Rat)

/-- Project rounded rational matrices `Qs` onto the exact affine constraint
    `Σ_b g_{K_b} (b_bᵀ Q_b b_b) = targetPoly`. -/
def exactProjectRat (blocks : Array SOSBlock) (gProds : Array Poly) (targetPoly : Poly)
    (monMap : Std.HashMap Mon Nat) (nMons : Nat)
    (ratRows : Array RatRow) (keptRows : Array Nat)
    (Qs : Array (Array (Array Rat))) (activeCols : Option (Array Bool) := none) :
    Option (Array (Array (Array Rat))) := Id.run do
  -- Compute exact residual polynomial
  let mut lhs : Poly := []
  for b in [0:blocks.size] do
    let gp := evalGramPoly blocks[b]!.basis Qs[b]!
    lhs := Poly.addC lhs (Poly.mulC gProds[b]! gp)
  let resPoly := Poly.subC targetPoly lhs
  if resPoly.all (fun t => t.2 == 0) then return some Qs

  -- Residual vector indexed by monMap
  let mut resVec := Array.replicate nMons (0 : Rat)
  for (m, c) in resPoly do
    if c != 0 then
      match monMap.get? (Mon.trim m) with
      | some idx => resVec := resVec.set! idx (resVec[idx]! + c)
      | none => return none

  -- Map flat column index <-> (block, i, j) with i ≤ j
  let mut colInfo : Array (Nat × Nat × Nat) := #[]
  for b in [0:blocks.size] do
    let r := blocks[b]!.basis.size
    for i in [0:r] do
      for j in [i:r] do
        colInfo := colInfo.push (b, i, j)
  let nCols := colInfo.size

  -- Fast path: check if every column appears in at most one row (monomial basis, gs = [])
  let mut colCount := Array.replicate nCols 0
  let mut decoupled := true
  for r in [0:nMons] do
    for (c, _) in ratRows[r]! do
      let cnt := colCount[c]! + 1
      colCount := colCount.set! c cnt
      if cnt > 1 then decoupled := false

  let mut Qout := Qs
  if decoupled then
    for r in [0:nMons] do
      let rv := resVec[r]!
      if rv != 0 then
        let row := ratRows[r]!
        if row.isEmpty then return none
        -- Minimum-norm step: Δq_c = a_{r,c} * rv / (Σ a_{r,c}²)
        let mut denom : Rat := 0
        for (_, a) in row do denom := denom + a * a
        if denom == 0 then return none
        for (c, a) in row do
          let dq := a * rv / denom
          let (b, i, j) := colInfo[c]!
          let rowI := Qout[b]![i]!
          Qout := Qout.modify b fun Q => Q.set! i (rowI.set! j (rowI[j]! + dq))
          if i != j then
            let rowJ := Qout[b]![j]!
            Qout := Qout.modify b fun Q => Q.set! j (rowJ.set! i (rowJ[i]! + dq))
  else
    -- General case: solve normal equations (A_kept A_keptᵀ) z = res_kept over Rat, Δq = A_keptᵀ z
    let mk := keptRows.size
    if mk == 0 then return none
    -- Build column -> list of (keptRowIdx, ratVal) for fast A Aᵀ
    let mut colToRows : Array (Array (Nat × Rat)) := Array.replicate nCols #[]
    let mut rhsK := Array.mkEmpty mk
    for kr in [0:mk] do
      let r := keptRows[kr]!
      rhsK := rhsK.push resVec[r]!
      for (c, a) in ratRows[r]! do
        let ok := match activeCols with | some ac => ac.getD c true | none => true
        if ok then
          colToRows := colToRows.modify c (·.push (kr, a))
    let mut AAT : Array (Array Rat) := Array.replicate mk (Array.replicate mk (0 : Rat))
    for c in [0:nCols] do
      let cr := colToRows[c]!
      for idx1 in [0:cr.size] do
        let (r1, a1) := cr[idx1]!
        for idx2 in [idx1:cr.size] do
          let (r2, a2) := cr[idx2]!
          let prod := a1 * a2
          AAT := AAT.modify r1 fun row => row.set! r2 (row[r2]! + prod)
          if r1 != r2 then
            AAT := AAT.modify r2 fun row => row.set! r1 (row[r1]! + prod)
    let some z := ratSolveLinear AAT rhsK | return none
    for c in [0:nCols] do
      let mut dq : Rat := 0
      for (kr, a) in colToRows[c]! do
        dq := dq + a * z[kr]!
      if dq != 0 then
        let (b, i, j) := colInfo[c]!
        let rowI := Qout[b]![i]!
        Qout := Qout.modify b fun Q => Q.set! i (rowI.set! j (rowI[j]! + dq))
        if i != j then
          let rowJ := Qout[b]![j]!
          Qout := Qout.modify b fun Q => Q.set! j (rowJ.set! i (rowJ[i]! + dq))

  -- Verify exact zero residual
  let mut lhs2 : Poly := []
  for b in [0:blocks.size] do
    let gp := evalGramPoly blocks[b]!.basis Qout[b]!
    lhs2 := Poly.addC lhs2 (Poly.mulC gProds[b]! gp)
  if (Poly.subC targetPoly lhs2).all (fun t => t.2 == 0) then
    return some Qout
  else
    return none

/-! ### Facial reduction at rational zeros -/

/-- Evaluate a monomial at a rational point. -/
def monEvalQ (z : Array Rat) (m : Mon) : Rat := Id.run do
  let mut acc : Rat := 1
  for i in [0:m.length] do
    let e := m[i]!
    if e != 0 then acc := acc * (z.getD i 0) ^ e
  return acc

/-- Evaluate a polynomial at a rational point. -/
def polyEvalQ (z : Array Rat) (p : Poly) : Rat :=
  p.foldl (fun acc (m, c) => acc + c * monEvalQ z m) 0

/-- Rational nullspace basis (as a list of vectors) of `{v | r · v = 0 for r in rows}`. -/
def nullspaceRat (rows : Array (Array Rat)) (n : Nat) : Array (Array Rat) := Id.run do
  let mut M := rows
  let mut pivots : Array Nat := #[]
  let mut r := 0
  for c in [0:n] do
    let mut k := r
    let mut found := false
    for i in [r:M.size] do
      if !found && M[i]!.getD c 0 != 0 then
        k := i; found := true
    if found then
      let tmp := M[r]!
      M := M.set! r M[k]!
      M := M.set! k tmp
      let pv := M[r]!.getD c 0
      M := M.set! r (M[r]!.map (· / pv))
      for i in [0:M.size] do
        if i != r then
          let f := M[i]!.getD c 0
          if f != 0 then
            let pr := M[r]!
            M := M.set! i ((M[i]!).mapIdx fun j v => v - f * pr.getD j 0)
      pivots := pivots.push c
      r := r + 1
  let mut basis : Array (Array Rat) := #[]
  for fc in [0:n] do
    if !pivots.contains fc then
      let mut v := Array.replicate n (0 : Rat)
      v := v.set! fc 1
      for i in [0:pivots.size] do
        v := v.set! pivots[i]! (-(M[i]!.getD fc 0))
      basis := basis.push v
  return basis

/-- Candidate rational coordinates for the zero search. -/
def zeroGridVals : Array Rat := #[0, 1, -1, 1/2, -1/2, 2, -2]

/-- Rational zeros of `p` in the feasible set, searched on a small grid (only for
    `nVars ≤ 4`, and for constrained problems only; bounded work). -/
def findRationalZeros (p : Poly) (gs : List Poly) (nVars : Nat) : Array (Array Rat) := Id.run do
  if nVars == 0 || nVars > 4 then return #[]
  let vals := if nVars <= 3 then zeroGridVals else #[0, 1, -1, 1/2, -1/2]
  let mut pts : Array (Array Rat) := #[#[]]
  for _ in [0:nVars] do
    let mut next : Array (Array Rat) := #[]
    for pt in pts do
      for v in vals do
        next := next.push (pt.push v)
    pts := next
  let mut zs : Array (Array Rat) := #[]
  for z in pts do
    if polyEvalQ z p == 0 && gs.all (fun g => 0 <= polyEvalQ z g) then
      zs := zs.push z
  return zs

/-- Restrict a block basis to the rational nullspace of evaluation at the zeros `z` where
    `g_K(z) ≠ 0`. Returns the new basis (possibly empty). -/
def reduceBasisByZeros (basis : Array Poly) (gK : Poly) (zs : Array (Array Rat)) : Array Poly := Id.run do
  let mut rows : Array (Array Rat) := #[]
  for z in zs do
    if polyEvalQ z gK != 0 then
      rows := rows.push (basis.map (polyEvalQ z))
  if rows.isEmpty then return basis
  let N := nullspaceRat rows basis.size
  let mut out : Array Poly := #[]
  for v in N do
    let mut pw : Poly := []
    for i in [0:basis.size] do
      if v[i]! != 0 then pw := Poly.addC pw (Poly.scaleC v[i]! basis[i]!)
    out := out.push pw
  return out

/-- Single attempt at solving `q · p = eps + Σ g_K σ_K`. -/
def solveAttempt (pOrig : Poly) (gsOrig : List Poly) (nVars : Nat) (strict : Bool)
    (qc : Rat) (qsq : List (Rat × Poly)) (cfg : SolveConfig)
    (qlin : List (Rat × Nat) := []) : SolveOutput := Id.run do
  let gs := gsOrig.map Poly.canon
  let qpoly : Poly := Poly.canon (Poly.add (Poly.add (Poly.const qc) (wsos qsq)) (qlinPoly gs qlin))
  let p := Poly.mulC qpoly (Poly.canon pOrig)
  if p.all (fun t => t.2 == 0) then
    if strict then return .failed "polynomial is identically zero (cannot prove strict inequality)"
    else return .exact { qc, qsq, eps := 0, blocks := [], qlin } {} 0

  let pDeg := Poly.deg p
  if gs.isEmpty && pDeg % 2 == 1 then
    return .failed s!"unconstrained polynomial has odd degree {pDeg}"

  -- Determine target degree D and constraint products K
  let mut maxGDeg := 0
  for g in gs do maxGDeg := max maxGDeg (Poly.deg g)
  let rawD := max pDeg maxGDeg
  let D0 := if gs.isEmpty then pDeg else rawD
  let D := D0 + cfg.extraDeg

  let mut Klist : Array (List Nat) := #[[]]
  if !gs.isEmpty then
    let mG := gs.length
    for i in [0:mG] do
      if Poly.deg (gs.getD i []) <= D then
        Klist := Klist.push [i]
    if cfg.maxProd >= 2 && mG <= 8 then
      for i in [0:mG] do
        for j in [i + 1 : mG] do
          if Poly.deg (gs.getD i []) + Poly.deg (gs.getD j []) <= D then
            Klist := Klist.push [i, j]
    if cfg.maxProd >= 3 && mG <= 6 then
      for i in [0:mG] do
        for j in [i + 1 : mG] do
          for k in [j + 1 : mG] do
            let dg := Poly.deg (gs.getD i []) + Poly.deg (gs.getD j []) + Poly.deg (gs.getD k [])
            if dg <= D then
              Klist := Klist.push [i, j, k]

  -- Build blocks (with optional symmetry reduction)
  let mut blocks : Array SOSBlock := #[]
  let mut origSizes : Array Nat := #[]
  let mut reducedSizes : Array Nat := #[]
  let mut symDesc := "none"

  let bounds := if gs.isEmpty then
      (Poly.varBounds p nVars).map fun (lo, hi) => ((lo + 1) / 2, hi / 2)
    else
      Array.replicate nVars (0, D / 2)
  let minBasisD := if gs.isEmpty then (Poly.minDeg p + 1) / 2 else 0

  for K in Klist do
    let gK := Poly.canon (gprod gs K)
    let dg := Poly.deg gK
    if dg > D then continue
    let maxB := (D - dg) / 2
    let minB := if K.isEmpty then minBasisD else 0
    if minB > maxB then continue
    let monBasis := genMons nVars minB maxB bounds
    if monBasis.isEmpty then continue
    origSizes := origSizes.push monBasis.size
    if cfg.useSymmetry && K.isEmpty then
      let (symBlocks, desc) := reduceBasisSymmetry p gs nVars monBasis
      symDesc := desc
      for sb in symBlocks do
        reducedSizes := reducedSizes.push sb.size
        blocks := blocks.push ⟨K, sb⟩
    else
      reducedSizes := reducedSizes.push monBasis.size
      blocks := blocks.push ⟨K, monBasis.map fun m => monPoly m⟩

  -- Facial reduction at rational zeros of `p` in the feasible set
  let zeros := if cfg.facial && !gs.isEmpty then findRationalZeros (Poly.canon pOrig) gs nVars else #[]
  if !zeros.isEmpty then
    let mut nb : Array SOSBlock := #[]
    reducedSizes := #[]
    for blk in blocks do
      let b2 := reduceBasisByZeros blk.basis (Poly.canon (gprod gs blk.K)) zeros
      if !b2.isEmpty then
        nb := nb.push { blk with basis := b2 }
        reducedSizes := reducedSizes.push b2.size
    blocks := nb
  let symRep : SymReport := { origSizes, reducedSizes, desc := symDesc }
  if blocks.isEmpty then return .failed "empty monomial basis"

  let gProds : Array Poly := blocks.map fun blk => Poly.canon (gprod gs blk.K)

  -- Map all monomials appearing in p or block products
  let mut monMap : Std.HashMap Mon Nat := {}
  let mut mons : Array Mon := #[]
  let addMon := fun (mm : Std.HashMap Mon Nat) (ms : Array Mon) (m : Mon) =>
    let mt := Mon.trim m
    if mm.contains mt then (mm, ms)
    else (mm.insert mt ms.size, ms.push mt)

  -- Always include constant monomial [] at index 0 (needed for strict eps)
  (monMap, mons) := addMon monMap mons []
  for (m, c) in p do
    if c != 0 then (monMap, mons) := addMon monMap mons m

  -- Precompute polynomial products for each symmetric variable (b, i, j) with i ≤ j
  let mut blockColBase : Array Nat := Array.mkEmpty blocks.size
  let mut totalCols : Nat := 0
  for b in [0:blocks.size] do
    blockColBase := blockColBase.push totalCols
    let r := blocks[b]!.basis.size
    totalCols := totalCols + r * (r + 1) / 2

  -- Accumulate exact rational constraint entries per monomial
  -- Each entry is (monIdx, blockIdx, i, j, colIdx, ratCoeffInGram)
  let mut rawEntries : Array (Nat × Nat × Nat × Nat × Nat × Rat) := #[]
  for b in [0:blocks.size] do
    let basis := blocks[b]!.basis
    let gK := gProds[b]!
    let r := basis.size
    let mut col := blockColBase[b]!
    for i in [0:r] do
      for j in [i:r] do
        let prod := Poly.mulC gK (Poly.mulC basis[i]! basis[j]!)
        for (m, c) in prod do
          if c != 0 then
            (monMap, mons) := addMon monMap mons m
            let mIdx := monMap.get! (Mon.trim m)
            -- In Σ Q_ij b_i b_j, off-diagonal (i < j) appears twice
            let coeff := if i == j then c else 2 * c
            rawEntries := rawEntries.push (mIdx, b, i, j, col, coeff)
        col := col + 1

  let nMons := mons.size
  let mut rhsQ : Array Rat := Array.replicate nMons 0
  for (m, c) in p do
    if c != 0 then
      let mIdx := monMap.get! (Mon.trim m)
      rhsQ := rhsQ.set! mIdx (rhsQ[mIdx]! + c)

  -- Build per-row sparse Rat rows (for exact projection) and Float rows (for independence)
  let mut ratRows : Array RatRow := Array.replicate nMons #[]
  let mut fltRows : Array (Array (Nat × Float)) := Array.replicate nMons #[]
  let mut sdpRowMap : Array (Array (Nat × SymEntry)) := Array.replicate nMons #[]
  for (mIdx, b, i, j, col, coeff) in rawEntries do
    ratRows := ratRows.modify mIdx (·.push (col, coeff))
    let fCoeff := ratToFloat coeff
    fltRows := fltRows.modify mIdx (·.push (col, fCoeff))
    -- In SDP ⟨A, X⟩, off-diagonal entry e contributes 2 * e.v * X[i,j], so e.v = coeff / 2 when i < j
    let sdpV := if i == j then fCoeff else 0.5 * fCoeff
    sdpRowMap := sdpRowMap.modify mIdx (·.push (b, ⟨i, j, sdpV⟩))

  -- Check if any monomial in p has no SOS columns covering it
  for r in [0:nMons] do
    if ratRows[r]!.isEmpty && rhsQ[r]! != 0 then
      if !(strict && r == 0) then
        return .failed s!"monomial {mons[r]!} in polynomial is not covered by the SOS basis"

  -- Select independent rows for the SDP
  let keptRows := selectIndependentRows fltRows totalCols
  let mKept := keptRows.size

  -- Build SDPProblem
  let nB := blocks.size
  let mut sdpSizes : Array Nat := blocks.map (·.basis.size)
  let mut sdpC : Array (Array Float) := Array.replicate nB #[]
  let mut sdpRhs : Array Float := Array.mkEmpty (if strict then mKept + 1 else mKept)
  let mut sdpA : Array (Array (Nat × Array SymEntry)) := Array.mkEmpty (if strict then mKept + 1 else mKept)

  let epsBlock := nB
  let slackBlock := nB + 1
  if strict then
    sdpSizes := sdpSizes.push 1 |>.push 1
    sdpC := sdpC.push #[-1.0] |>.push #[]

  for kr in [0:mKept] do
    let r := keptRows[kr]!
    sdpRhs := sdpRhs.push (ratToFloat rhsQ[r]!)
    -- Group sdpRowMap[r] by block index
    let mut byBlk : Std.HashMap Nat (Array SymEntry) := {}
    for (b, e) in sdpRowMap[r]! do
      byBlk := byBlk.insert b ((byBlk.getD b #[]).push e)
    if strict && r == 0 then
      byBlk := byBlk.insert epsBlock #[⟨0, 0, 1.0⟩]
    let mut rowA : Array (Nat × Array SymEntry) := #[]
    for (b, es) in byBlk.toList do
      rowA := rowA.push (b, es)
    sdpA := sdpA.push rowA

  if strict then
    -- eps + slack = 1
    sdpRhs := sdpRhs.push 1.0
    sdpA := sdpA.push #[(epsBlock, #[⟨0, 0, 1.0⟩]), (slackBlock, #[⟨0, 0, 1.0⟩])]

  let sdpProb : SDPProblem := {
    blockSizes := sdpSizes
    m := sdpRhs.size
    rhs := sdpRhs
    A := sdpA
    C := sdpC
  }

  let (Xs, pErr, iters) := solveSDP sdpProb cfg.maxIter strict
  if pErr > 1e-3 then
    return .failed s!"SDP did not converge to a feasible point (primal residual {pErr})"

  let epsFloat := if strict then Xs[epsBlock]![0]! else 0.0
  if strict && epsFloat <= 1e-9 then
    return .failed s!"SDP found no strictly positive margin (eps ≈ {epsFloat})"

  -- Round to Rat, project onto exact affine constraint, and verify PSD
  let maxDens : Array Nat := #[12, 60, 1000, 100000, 10000000]
  for maxDen in maxDens do
    let epsQ : Rat := if !strict then 0 else
      let q1 := ratApprox (epsFloat * 0.5) maxDen
      if q1 > 0 then q1
      else
        let q2 := ratApprox epsFloat maxDen
        if q2 > 0 then q2 / 2 else mkRat 1 (max 1000 maxDen)
    let targetPoly := if epsQ == 0 then p else Poly.subC p (Poly.const epsQ)

    let mut Qs : Array (Array (Array Rat)) := Array.mkEmpty nB
    for b in [0:nB] do
      let sz := blocks[b]!.basis.size
      let X := Xs[b]!
      let mut Q := Array.replicate sz (Array.replicate sz (0 : Rat))
      for i in [0:sz] do
        for j in [i:sz] do
          let q := ratApprox X[i * sz + j]! maxDen
          Q := Q.modify i fun row => row.set! j q
          if i != j then
            Q := Q.modify j fun row => row.set! i q
      Qs := Qs.push Q

    -- Build active-column mask (entries whose diagonal values in X are > 1e-4)
    let activeMask : Array Bool := Id.run do
      let mut ac : Array Bool := #[]
      for b in [0:nB] do
        let sz := blocks[b]!.basis.size
        let X := Xs[b]!
        for i in [0:sz] do
          for j in [i:sz] do
            ac := ac.push (X[i * sz + i]! > 1e-4 && X[j * sz + j]! > 1e-4)
      return ac
    let projRes :=
      match exactProjectRat blocks gProds targetPoly monMap nMons ratRows keptRows Qs (some activeMask) with
      | some Qp => some Qp
      | none => exactProjectRat blocks gProds targetPoly monMap nMons ratRows keptRows Qs none
    match projRes with
    | none => continue
    | some Qproj =>
      if cfg.wantGram then
        let mut gBlocks : List GramBlock := []
        let mut allPD := true
        for b in [0:nB] do
          let blk : GramBlock := {
            K := blocks[b]!.K
            basis := blocks[b]!.basis.toList
            Q := Qproj[b]!.toList.map (·.toList)
          }
          if !blk.psdF then
            allPD := false; break
          gBlocks := gBlocks ++ [blk]
        if allPD then
          let gcert : GCert := { base := { qc, qsq, eps := epsQ, blocks := [], qlin }, grams := gBlocks }
          if gcert.checkPoly (Poly.canon pOrig) gs then
            return .gram gcert symRep iters
      else
        -- Extract exact weighted squares via ratLDLT per block
        let mut certBlocks : Array (List Nat × List (Rat × Poly)) := #[]
        let mut allPSD := true
        for b in [0:nB] do
          match ratLDLT Qproj[b]! with
          | none => allPSD := false; break
          | some facs =>
            let basis := blocks[b]!.basis
            let mut sqs : List (Rat × Poly) := []
            for (d, coeffs) in facs do
              if d > 0 then
                let mut lPoly : Poly := []
                for i in [0:basis.size] do
                  let ci := coeffs[i]!
                  if ci != 0 then
                    lPoly := Poly.addC lPoly (Poly.scaleC ci basis[i]!)
                if !lPoly.all (fun t => t.2 == 0) then
                  sqs := sqs ++ [(d, lPoly)]
            if !sqs.isEmpty then
              certBlocks := certBlocks.push (blocks[b]!.K, sqs)
        if allPSD then
          -- Merge blocks with the same K
          let mut merged : List (List Nat × List (Rat × Poly)) := []
          for (K, sqs) in certBlocks do
            merged := merged ++ [(K, sqs)]
          let cert : Cert := { qc, qsq, eps := epsQ, blocks := merged, qlin }
          if cert.checkPoly (Poly.canon pOrig) gs then
            return .exact cert symRep iters

  -- Fallback: if C = 0 converged to a rank-deficient face with irrational coordinates,
  -- re-solve minimizing Tr(X) (pushes to a low-rank vertex with small rational coordinates)
  if !strict then
    let sdpProbTr : SDPProblem := {
      sdpProb with
      C := sdpSizes.map fun sz => matEye sz 1.0
    }
    let (XsTr, pErrTr, itersTr) := solveSDP sdpProbTr cfg.maxIter true
    if pErrTr <= 1e-3 then
      for maxDen in maxDens do
        let mut Qs : Array (Array (Array Rat)) := Array.mkEmpty nB
        for b in [0:nB] do
          let sz := blocks[b]!.basis.size
          let X := XsTr[b]!
          let mut Q := Array.replicate sz (Array.replicate sz (0 : Rat))
          for i in [0:sz] do
            for j in [i:sz] do
              let q := ratApprox X[i * sz + j]! maxDen
              Q := Q.modify i fun row => row.set! j q
              if i != j then
                Q := Q.modify j fun row => row.set! i q
          Qs := Qs.push Q
        let activeMask : Array Bool := Id.run do
          let mut ac : Array Bool := #[]
          for b in [0:nB] do
            let sz := blocks[b]!.basis.size
            let X := XsTr[b]!
            for i in [0:sz] do
              for j in [i:sz] do
                ac := ac.push (X[i * sz + i]! > 1e-4 && X[j * sz + j]! > 1e-4)
          return ac
        let projRes :=
          match exactProjectRat blocks gProds p monMap nMons ratRows keptRows Qs (some activeMask) with
          | some Qp => some Qp
          | none => exactProjectRat blocks gProds p monMap nMons ratRows keptRows Qs none
        match projRes with
        | none => continue
        | some Qproj =>
          if cfg.wantGram then
            let mut gBlocks : List GramBlock := []
            let mut allPD := true
            for b in [0:nB] do
              let blk : GramBlock := {
                K := blocks[b]!.K
                basis := blocks[b]!.basis.toList
                Q := Qproj[b]!.toList.map (·.toList)
              }
              if !blk.psdF then allPD := false; break
              gBlocks := gBlocks ++ [blk]
            if allPD then
              let gcert : GCert := { base := { qc, qsq, eps := 0, blocks := [], qlin }, grams := gBlocks }
              if gcert.checkPoly (Poly.canon pOrig) gs then
                return .gram gcert symRep (iters + itersTr)
          else
            let mut certBlocks : Array (List Nat × List (Rat × Poly)) := #[]
            let mut allPSD := true
            for b in [0:nB] do
              match ratLDLT Qproj[b]! with
              | none => allPSD := false; break
              | some facs =>
                let basis := blocks[b]!.basis
                let mut sqs : List (Rat × Poly) := []
                for (d, coeffs) in facs do
                  if d > 0 then
                    let mut lPoly : Poly := []
                    for i in [0:basis.size] do
                      let ci := coeffs[i]!
                      if ci != 0 then
                        lPoly := Poly.addC lPoly (Poly.scaleC ci basis[i]!)
                    if !lPoly.all (fun t => t.2 == 0) then
                      sqs := sqs ++ [(d, lPoly)]
                if !sqs.isEmpty then
                  certBlocks := certBlocks.push (blocks[b]!.K, sqs)
            if allPSD then
              let cert : Cert := { qc, qsq, eps := 0, blocks := certBlocks.toList, qlin }
              if cert.checkPoly (Poly.canon pOrig) gs then
                return .exact cert symRep (iters + itersTr)
  return .failed "SDP found a numerical point, but rational rounding/LDLᵀ could not certify PSD"

/-- Format a `Rat` in certificate text format. -/
def ratFmt (q : Rat) : String :=
  if q.den == 1 then s!"{q.num}" else s!"{q.num}/{q.den}"

/-- Format a `Poly` in certificate text format. -/
def polyFmt (p : Poly) : String :=
  let nz := p.filter (fun t => t.2 != 0)
  if nz.isEmpty then "0@"
  else " ".intercalate (nz.map fun (m, c) =>
    let mt := Mon.trim m
    s!"{ratFmt c}@{",".intercalate (mt.map toString)}")

def kFmt (K : List Nat) : String :=
  if K.isEmpty then "-" else ",".intercalate (K.map toString)

/-- Format an exact `Cert` as `realfp-sos-cert 1` text. -/
def certToText (c : Cert) : String := Id.run do
  let mut lines : Array String := #["realfp-sos-cert 1"]
  if c.qc != 1 then lines := lines.push s!"qc {ratFmt c.qc}"
  for (d, l) in c.qsq do
    lines := lines.push s!"qsq {ratFmt d} {polyFmt l}"
  for (d, k) in c.qlin do
    lines := lines.push s!"qlin {ratFmt d} {k}"
  if c.eps != 0 then lines := lines.push s!"eps {ratFmt c.eps}"
  for (K, sqs) in c.blocks do
    lines := lines.push s!"block {kFmt K}"
    for (d, l) in sqs do
      lines := lines.push s!"sq {ratFmt d} {polyFmt l}"
  return "
".intercalate lines.toList

/-- Format a `GCert` as `realfp-sos-gram 1` text. -/
def gcertToText (c : GCert) : String := Id.run do
  let mut lines : Array String := #["realfp-sos-gram 1"]
  if c.base.qc != 1 then lines := lines.push s!"qc {ratFmt c.base.qc}"
  for (d, l) in c.base.qsq do
    lines := lines.push s!"qsq {ratFmt d} {polyFmt l}"
  for (d, k) in c.base.qlin do
    lines := lines.push s!"qlin {ratFmt d} {k}"
  if c.base.eps != 0 then lines := lines.push s!"eps {ratFmt c.base.eps}"
  for (K, sqs) in c.base.blocks do
    lines := lines.push s!"block {kFmt K}"
    for (d, l) in sqs do
      lines := lines.push s!"sq {ratFmt d} {polyFmt l}"
  for g in c.grams do
    lines := lines.push s!"gram {kFmt g.K}"
    for b in g.basis do
      lines := lines.push s!"b {polyFmt b}"
    let r := g.basis.length
    for i in [0:r] do
      for j in [i:r] do
        let v := qget g.Q i j
        if v != 0 then
          lines := lines.push s!"q {i} {j} {ratFmt v}"
  return "
".intercalate lines.toList

/-- Is the constant term of `p` zero? -/
def Poly.constTermZero (p : Poly) : Bool :=
  p.all fun (m, c) => c == 0 || Mon.deg m > 0

/-- The constraints that are positive multiples of a variable, as `qlin` entries. -/
def varConstraintQlin (gs : List Poly) : List (Rat × Nat) :=
  (List.range gs.length).filterMap fun k =>
    match Poly.posVar? (Poly.canon (gs.getD k [])) with
    | some _ => some ((1 : Rat), k)
    | none => none

/-- Main entry point: solve an SOS problem in pure Lean. Tries the default relaxation first;
    on failure of a constrained problem, escalates (bounded): degree raising `D + 2`, triple
    constraint products, and the constraint-sum multiplier `q = Σ gᵢ` over the constraints
    that are positive multiples of variables. -/
def solveSOS (p : Poly) (gs : List Poly) (nVars : Nat) (strict : Bool)
    (cfg : SolveConfig := {}) : SolveOutput := Id.run do
  let qsqFor := fun (deg : Nat) =>
    if deg == 0 then []
    else (List.range nVars).map fun i => ((1 : Rat), [(Mon.var i, (1 : Rat))])
  if cfg.multDeg > 0 then
    return solveAttempt p gs nVars strict 1 (qsqFor cfg.multDeg) cfg
  let res0 := solveAttempt p gs nVars strict 1 [] cfg
  match res0 with
  | .exact .. | .gram .. => return res0
  | .failed msg =>
    if !cfg.escalate then return .failed msg
    -- Auto-fallback to Artin multiplier q = 1 + Σ xᵢ² on small unconstrained problems
    if gs.isEmpty then
      if cfg.autoMult && nVars >= 1 && nVars <= 4 && Poly.deg p <= 6 then
        let res1 := solveAttempt p gs nVars strict 1 (qsqFor 1) cfg
        match res1 with
        | .exact .. | .gram .. => return res1
        | .failed _ => return .failed msg
      else
        return .failed msg
    if nVars > 4 || gs.length > 8 then return .failed msg
    let pC := Poly.canon p
    let mut maxGDeg := 0
    for g in gs do maxGDeg := max maxGDeg (Poly.deg g)
    let rawD := max (Poly.deg pC) maxGDeg
    -- 1. degree raising D + 2 (pairs of constraints)
    if rawD + 2 <= 8 then
      let r := solveAttempt p gs nVars strict 1 [] { cfg with extraDeg := cfg.extraDeg + 2 }
      match r with
      | .exact .. | .gram .. => return r
      | .failed _ => pure ()
    -- 2. triple constraint products, with D at least 4
    if cfg.maxProd < 3 && 3 <= gs.length && gs.length <= 6 then
      let extra := max cfg.extraDeg (4 - min 4 rawD)
      let r := solveAttempt p gs nVars strict 1 [] { cfg with maxProd := 3, extraDeg := extra }
      match r with
      | .exact .. | .gram .. => return r
      | .failed _ => pure ()
      -- and with D + 2 more
      if extra + 2 <= 6 then
        let r := solveAttempt p gs nVars strict 1 [] { cfg with maxProd := 3, extraDeg := extra + 2 }
        match r with
        | .exact .. | .gram .. => return r
        | .failed _ => pure ()
    -- 3. constraint-sum multiplier q = Σ (variable constraints)
    let ql := varConstraintQlin gs
    if !ql.isEmpty && Poly.constTermZero pC then
      let r := solveAttempt p gs nVars strict 0 [] cfg ql
      match r with
      | .exact .. | .gram .. => return r
      | .failed _ => pure ()
      if 3 <= gs.length && gs.length <= 6 then
        let extra := max cfg.extraDeg (4 - min 4 rawD)
        let r := solveAttempt p gs nVars strict 0 [] { cfg with maxProd := 3, extraDeg := extra } ql
        match r with
        | .exact .. | .gram .. => return r
        | .failed _ => pure ()
    return .failed msg

end RealFP.SOS.Solve
