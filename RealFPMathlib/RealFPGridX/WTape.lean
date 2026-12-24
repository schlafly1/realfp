import RealFPGridX.X

/-! # Shared-subexpression tapes for problems with `wleaf 1`

The per-atom tapes of `tapeTW` / `tapeQW` (W.lean) walk `IExpr` trees: `IExpr.deriv` (= `dsimp ∘ diff`),
`hessQ` and `tapeAux` (whose memo key is the printed subtree) all take time proportional to the tree,
which is exponential in the size of the shared expression for some problems. This file computes the
**same output** (instructions, constants, output registers, side conditions, `econds`) on a
hash-consed DAG:

* `ofI` interns an `IExpr` (node key: operation and child ids, so equal ids ⇔ equal trees);
* `diffD`, `dsimpD`, `derivD` are `IExpr.diff`, `IExpr.dsimp` (with `mkAdd` … `mkPow`), `IExpr.deriv`
  node by node, memoized by id;
* `regD` is `tapeAux ∘ compile` memoized by id; its key is the operation and the child **registers**
  (a register is emitted once per `tapeAux` key, so the two keys determine each other and the
  registers, constants and instruction order are those of `tapeAux`: a node already seen is a
  subtree whose every node `tapeAux` has already emitted);
* `condsD` is `domCondsW` (visited set by id, children first; `atan2`, `matan`, `ext` give `never`
  and their arguments are not walked).

Data only: no proof reads these functions (`checkW` reads `domConds` and `compile` itself, and
`checkGridWT_eq` is `rfl`). Tested against `tapeTW` / `tapeQW` in `RealFPGridN6Tests/W.lean`. -/

open Interval64 Interval64.KF

namespace RealFP.Grid.WD

/-- Unary elementary functions, with `tapeAux`'s function code. -/
inductive UF where
  | exp | log | sin | cos | atan | sinh | cosh | tanh | log2 | log10 | tan | asin | acos | matan
  deriving BEq, Inhabited

def UF.code : UF → Nat
  | .exp => 0 | .log => 1 | .sin => 2 | .cos => 3 | .atan => 4 | .sinh => 5 | .cosh => 6
  | .tanh => 7 | .log2 => 8 | .log10 => 9 | .tan => 10 | .asin => 11 | .acos => 12 | .matan => 13

/-- A DAG node (children are node ids). -/
inductive DN where
  | var (i : Nat)
  | rat (q : Rat)
  | pi
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | div (a b : Nat)
  | atan2 (a b : Nat)
  | neg (a : Nat)
  | inv (a : Nat)
  | sqrt (a : Nat)
  | abs (a : Nat)
  | pow (a n : Nat)
  | un (f : UF) (a : Nat)
  | ext (k : Nat) (d : IExpr) (a : Nat)
  | extN (k : Nat) (ds : List IExpr) (args : List Nat)
  deriving Inhabited

def DN.key : DN → String
  | .var i => s!"v{i}"
  | .rat q => s!"q{q}"
  | .pi => "p"
  | .add a b => s!"+{a} {b}"
  | .sub a b => s!"-{a} {b}"
  | .mul a b => s!"*{a} {b}"
  | .div a b => s!"/{a} {b}"
  | .atan2 a b => s!"t{a} {b}"
  | .neg a => s!"n{a}"
  | .inv a => s!"i{a}"
  | .sqrt a => s!"r{a}"
  | .abs a => s!"a{a}"
  | .pow a n => s!"^{a} {n}"
  | .un f a => s!"f{f.code} {a}"
  | .ext k d a => s!"x{k} {a} {reprStr d}"
  | .extN k ds args => s!"X{k} {args} {reprStr ds}"

/-- State: the DAG (nodes, key → id), the memos of `diff` (key `i:n`) and `dsimp`, and the tape
(instructions, constants, compact key → register, node → register). -/
structure WS where
  nodes : Array DN := #[]
  idx : Std.HashMap String Nat := {}
  dm : Std.HashMap String Nat := {}
  sm : Std.HashMap Nat Nat := {}
  code : Array UInt32 := #[]
  ks : Array Float := #[]
  km : Std.HashMap String Nat := {}
  rm : Std.HashMap Nat Nat := {}
  deriving Inhabited

abbrev WM := StateT WS Option

def intern (n : DN) : WM Nat := do
  let s ← get
  let k := n.key
  match s.idx[k]? with
  | some i => return i
  | none =>
    let i := s.nodes.size
    set { s with nodes := s.nodes.push n, idx := s.idx.insert k i }
    return i

def nd (i : Nat) : WM DN := return (← get).nodes[i]!

def ofI : IExpr → WM Nat
  | .var i => intern (.var i)
  | .rat q => intern (.rat q)
  | .pi => intern .pi
  | .add a b => do let x ← ofI a; let y ← ofI b; intern (.add x y)
  | .sub a b => do let x ← ofI a; let y ← ofI b; intern (.sub x y)
  | .mul a b => do let x ← ofI a; let y ← ofI b; intern (.mul x y)
  | .div a b => do let x ← ofI a; let y ← ofI b; intern (.div x y)
  | .atan2 a b => do let x ← ofI a; let y ← ofI b; intern (.atan2 x y)
  | .neg a => do intern (.neg (← ofI a))
  | .inv a => do intern (.inv (← ofI a))
  | .sqrt a => do intern (.sqrt (← ofI a))
  | .abs a => do intern (.abs (← ofI a))
  | .pow a n => do intern (.pow (← ofI a) n)
  | .exp a => do intern (.un .exp (← ofI a))
  | .log a => do intern (.un .log (← ofI a))
  | .sin a => do intern (.un .sin (← ofI a))
  | .cos a => do intern (.un .cos (← ofI a))
  | .atan a => do intern (.un .atan (← ofI a))
  | .sinh a => do intern (.un .sinh (← ofI a))
  | .cosh a => do intern (.un .cosh (← ofI a))
  | .tanh a => do intern (.un .tanh (← ofI a))
  | .log2 a => do intern (.un .log2 (← ofI a))
  | .log10 a => do intern (.un .log10 (← ofI a))
  | .tan a => do intern (.un .tan (← ofI a))
  | .asin a => do intern (.un .asin (← ofI a))
  | .acos a => do intern (.un .acos (← ofI a))
  | .matan a => do intern (.un .matan (← ofI a))
  | .ext k d a => do intern (.ext k d (← ofI a))
  | .extN k ds args => do intern (.extN k ds (← args.mapM ofI))

def UF.toI (f : UF) (a : IExpr) : IExpr := match f with
  | .exp => .exp a | .log => .log a | .sin => .sin a | .cos => .cos a | .atan => .atan a
  | .sinh => .sinh a | .cosh => .cosh a | .tanh => .tanh a | .log2 => .log2 a | .log10 => .log10 a
  | .tan => .tan a | .asin => .asin a | .acos => .acos a | .matan => .matan a

/-- The tree of a node (only for `ext`, which has no DAG rule). -/
partial def toI (i : Nat) : WM IExpr := do
  match ← nd i with
  | .var j => return .var j
  | .rat q => return .rat q
  | .pi => return .pi
  | .add a b => return .add (← toI a) (← toI b)
  | .sub a b => return .sub (← toI a) (← toI b)
  | .mul a b => return .mul (← toI a) (← toI b)
  | .div a b => return .div (← toI a) (← toI b)
  | .atan2 a b => return .atan2 (← toI a) (← toI b)
  | .neg a => return .neg (← toI a)
  | .inv a => return .inv (← toI a)
  | .sqrt a => return .sqrt (← toI a)
  | .abs a => return .abs (← toI a)
  | .pow a n => return .pow (← toI a) n
  | .un f a => return f.toI (← toI a)
  | .ext k d a => return .ext k d (← toI a)
  | .extN k ds args => return .extN k ds (← args.mapM toI)

def rat (q : Rat) : WM Nat := intern (.rat q)

/-- `IExpr.diff i` on the DAG. -/
partial def diffD (i : Nat) (n : Nat) : WM Nat := do
  let key := s!"{i}:{n}"
  if let some r := (← get).dm[key]? then return r
  let r ← match ← nd n with
    | .var j => rat (bif Nat.beq j i then 1 else 0)
    | .rat _ => rat 0
    | .pi => rat 0
    | .atan2 _ _ => rat 0
    | .add a b => do let x ← diffD i a; let y ← diffD i b; intern (.add x y)
    | .sub a b => do let x ← diffD i a; let y ← diffD i b; intern (.sub x y)
    | .mul a b => do
      let x ← diffD i a; let y ← diffD i b
      intern (.add (← intern (.mul x b)) (← intern (.mul a y)))
    | .div a b => do
      match ← nd b with
      | .pow c (m + 1) =>
        let x ← diffD i a; let y ← diffD i c
        let num ← intern (.sub (← intern (.mul x c)) (← intern (.mul (← intern (.mul (← rat ((m + 1 : Nat) : Rat)) a)) y)))
        intern (.div num (← intern (.pow c (m + 2))))
      | _ =>
        let x ← diffD i a; let y ← diffD i b
        let num ← intern (.sub (← intern (.mul x b)) (← intern (.mul a y)))
        intern (.div num (← intern (.pow b 2)))
    | .neg a => do intern (.neg (← diffD i a))
    | .inv a => do let x ← diffD i a; intern (.neg (← intern (.div x (← intern (.pow a 2)))))
    | .sqrt a => do let x ← diffD i a; intern (.div x (← intern (.mul (← rat 2) n)))
    | .abs a => do let x ← diffD i a; intern (.mul (← intern (.div a n)) x)
    | .pow a k => do
      let x ← diffD i a
      intern (.mul (← intern (.mul (← rat (k : Rat)) (← intern (.pow a (k - 1))))) x)
    | .un f a => do
      let x ← diffD i a
      match f with
      | .exp => intern (.mul n x)
      | .log => intern (.div x a)
      | .sin => intern (.mul (← intern (.un .cos a)) x)
      | .cos => intern (.neg (← intern (.mul (← intern (.un .sin a)) x)))
      | .atan => intern (.div x (← intern (.add (← rat 1) (← intern (.pow a 2)))))
      | .sinh => intern (.mul (← intern (.un .cosh a)) x)
      | .cosh => intern (.mul (← intern (.un .sinh a)) x)
      | .tanh => intern (.div x (← intern (.pow (← intern (.un .cosh a)) 2)))
      | .log2 => intern (.div (← intern (.div x a)) (← intern (.un .log (← rat 2))))
      | .log10 => intern (.div (← intern (.div x a)) (← intern (.un .log (← rat 10))))
      | .tan => intern (.div x (← intern (.pow (← intern (.un .cos a)) 2)))
      | .asin => intern (.div x (← intern (.sqrt (← intern (.sub (← rat 1) (← intern (.pow a 2)))))))
      | .acos => intern (.neg (← intern (.div x (← intern (.sqrt (← intern (.sub (← rat 1) (← intern (.pow a 2)))))))))
      | .matan => rat 0
    | .ext _ _ _ | .extN _ _ _ => do ofI ((← toI n).diff i)
  modify fun s => { s with dm := s.dm.insert key r }
  return r

def mkNegD (x : Nat) : WM Nat := do
  match ← nd x with
  | .rat p => rat (-p)
  | .neg a => return a
  | _ => intern (.neg x)

def mkAddD (x y : Nat) : WM Nat := do
  match ← nd x, ← nd y with
  | .rat p, .rat q => rat (p + q)
  | .rat p, _ => bif p == 0 then return y else intern (.add x y)
  | _, .rat q => bif q == 0 then return x else intern (.add x y)
  | _, _ => intern (.add x y)

def mkSubD (x y : Nat) : WM Nat := do
  match ← nd x, ← nd y with
  | .rat p, .rat q => rat (p - q)
  | .rat p, _ => bif p == 0 then mkNegD y else intern (.sub x y)
  | _, .rat q => bif q == 0 then return x else intern (.sub x y)
  | _, _ => intern (.sub x y)

def mkMulCD (p : Rat) (y : Nat) : WM Nat := do
  match ← nd y with
  | .rat q => rat (p * q)
  | .mul c d =>
    match ← nd c with
    | .rat q => bif p * q == 0 then rat 0 else bif p * q == 1 then return d else intern (.mul (← rat (p * q)) d)
    | _ => bif p == 0 then rat 0 else bif p == 1 then return y else intern (.mul (← rat p) y)
  | _ => bif p == 0 then rat 0 else bif p == 1 then return y else intern (.mul (← rat p) y)

def mkMulD (x y : Nat) : WM Nat := do
  match ← nd x, ← nd y with
  | .rat p, _ => mkMulCD p y
  | _, .rat q => mkMulCD q x
  | _, _ => intern (.mul x y)

def mkDivD (x y : Nat) : WM Nat := do
  match ← nd y with
  | .rat q => bif q == 0 then rat 0 else mkMulCD (1 / q) x
  | _ => intern (.div x y)

def mkPowD (x n : Nat) : WM Nat := do
  match ← nd x with
  | .rat p => rat (p ^ n)
  | _ => bif Nat.beq n 0 then rat 1 else bif Nat.beq n 1 then return x else intern (.pow x n)

/-- `IExpr.dsimp` on the DAG. -/
partial def dsimpD (n : Nat) : WM Nat := do
  if let some r := (← get).sm[n]? then return r
  let r ← match ← nd n with
    | .add a b => do let x ← dsimpD a; let y ← dsimpD b; mkAddD x y
    | .sub a b => do let x ← dsimpD a; let y ← dsimpD b; mkSubD x y
    | .mul a b => do let x ← dsimpD a; let y ← dsimpD b; mkMulD x y
    | .div a b => do let x ← dsimpD a; let y ← dsimpD b; mkDivD x y
    | .neg a => do mkNegD (← dsimpD a)
    | .pow a k => do mkPowD (← dsimpD a) k
    | .inv a => do intern (.inv (← dsimpD a))
    | .sqrt a => do intern (.sqrt (← dsimpD a))
    | .abs a => do intern (.abs (← dsimpD a))
    | .un f a => do intern (.un f (← dsimpD a))
    | .ext k d a => do intern (.ext k d (← dsimpD a))
    | .extN k ds args => do intern (.extN k ds (← args.mapM dsimpD))
    | _ => return n
  modify fun s => { s with sm := s.sm.insert n r }
  return r

/-- `IExpr.deriv i` on the DAG. -/
def derivD (i n : Nat) : WM Nat := do dsimpD (← diffD i n)

/-! ### Tape (`tapeAux ∘ compile`) -/

def emitD (key : String) (op a b : Nat) : WM Nat := do
  let s ← get
  if a < 2 ^ 32 ∧ b < 2 ^ 32 then
    let r := s.code.size / 3
    set { s with code := s.code.push op.toUInt32 |>.push a.toUInt32 |>.push b.toUInt32, km := s.km.insert key r }
    return r
  else failure

def leafD (key : String) (mk : WM Nat) : WM Nat := do
  match (← get).km[key]? with
  | some r => return r
  | none => mk

def constD (I : Interval64) : WM Nat := do
  let key := s!"k{I.lo.toBits}:{I.hi.toBits}"
  leafD key do
    let s ← get
    let j := s.ks.size / 2
    set { s with ks := s.ks.push I.lo |>.push I.hi }
    emitD key 1 j 0

def ratI (q : Rat) : Interval64 := match compile (.rat q) with
  | .const I => I
  | _ => default

/-- The register of node `n` (`tapeAux (compile e)` for its tree `e`). -/
partial def regD (n : Nat) : WM Nat := do
  if let some r := (← get).rm[n]? then return r
  let bin (s : String) (op a b : Nat) : WM Nat := do
    let x ← regD a; let y ← regD b
    let key := s!"{s}{x} {y}"
    leafD key (emitD key op x y)
  let un (s : String) (op a c : Nat) : WM Nat := do
    let x ← regD a
    let key := s!"{s}{x} {c}"
    leafD key (emitD key op x c)
  let r ← match ← nd n with
    | .var i => leafD s!"v{i}" (emitD s!"v{i}" 0 i 0)
    | .rat q => constD (ratI q)
    | .pi => constD Interval64.pi
    | .add a b => bin "+" 2 a b
    | .sub a b => bin "-" 3 a b
    | .mul a b => bin "*" 4 a b
    | .div a b => bin "/" 7 a b
    | .atan2 a b => bin "t" 12 a b
    | .neg a => un "n" 5 a 0
    | .pow a k => un "^" 6 a k
    | .sqrt a => un "r" 8 a 0
    | .abs a => un "a" 10 a 0
    | .inv a => un "i" 11 a 0
    | .un f a => un s!"f{f.code}:" 9 a f.code
    | .ext _ _ _ | .extN _ _ _ => failure
  modify fun s => { s with rm := s.rm.insert n r }
  return r

/-- Own conditions of a node (after its children), as in `dcW`. -/
def ownD (n : Nat) : WM (List (Nat × Nat)) := do
  match ← nd n with
  | .div _ b => return [(1, b)]
  | .inv a | .abs a => return [(1, a)]
  | .sqrt a => return [(0, a)]
  | .un .log a | .un .log2 a | .un .log10 a => return [(0, a)]
  | .un .tan a => return [(1, ← intern (.un .cos a))]
  | .un .asin a | .un .acos a => do
    let p ← intern (.pow a 2)
    return [(0, ← intern (.sub (← rat 1) p))]
  | .atan2 _ _ | .un .matan _ | .ext _ _ _ | .extN _ _ _ => return [(2, 0)]
  | _ => return []

/-- The walk of `condsD`: visited set and the conditions so far. -/
partial def condsGo (n : Nat) : StateT (Std.HashSet Nat × Array (Nat × Nat)) WM Unit := do
  if (← get).1.contains n then return
  match ← (nd n : WM DN) with
  | .add a b | .sub a b | .mul a b | .div a b => do condsGo a; condsGo b
  | .neg a | .inv a | .sqrt a | .abs a | .pow a _ => condsGo a
  | .un f a => if f == .matan then pure () else condsGo a
  | _ => pure ()
  let cs ← (ownD n : WM _)
  modify fun (v, out) => (v.insert n, out ++ cs.toArray)

/-- The side conditions of node `n` in `domCondsW` order (fresh visited set). -/
def condsD (n : Nat) : WM (Array (Nat × Nat)) := do
  let ((), (_, out)) ← (condsGo n).run ({}, #[])
  return out

def condReg (c : Nat × Nat) : WM (Nat × Nat) :=
  if c.1 == 2 then return (2, 0) else do return (c.1, ← regD c.2)

/-- `tapeQW e d` on the DAG. -/
def tapeQD (e : IExpr) (d : Nat) :
    Option (Array UInt32 × Array Float × Array UInt32 × Array UInt32 × Nat) :=
  let act : WM (Array UInt32 × Array UInt32 × Nat) := do
    let f ← ofI e
    let r0 ← regD f
    let mut outs : Array UInt32 := #[r0.toUInt32]
    let mut ds : Array Nat := #[]
    for i in [0:d] do
      let g ← derivD i f
      ds := ds.push g
      outs := outs.push (← regD g).toUInt32
    for t in [0:d * d] do
      let k := t / d; let j := t % d
      let h ← derivD (min k j) (← derivD (max k j) f)
      outs := outs.push (← regD h).toUInt32
    let mut cs : Array UInt32 := #[]
    for c in ← condsD f do
      let (k, r) ← condReg c
      cs := cs.push k.toUInt32 |>.push r.toUInt32
    let ne := cs.size / 2
    for g in ds do
      for c in ← condsD g do
        let (k, r) ← condReg c
        cs := cs.push k.toUInt32 |>.push r.toUInt32
    return (outs, cs, ne)
  match act.run {} with
  | some ((outs, cs, ne), s) =>
    if 0 < s.code.size && s.code.size ≤ 3 * maxTapeLen then some (s.code, s.ks, outs, cs, ne) else none
  | none => none

/-- `tapeTW e d` on the DAG. -/
def tapeTD (e : IExpr) (d : Nat) :
    Option (Array UInt32 × Array Float × Array UInt32 × Array UInt32) :=
  let act : WM (Array UInt32 × Array UInt32) := do
    let f ← ofI e
    let r0 ← regD f
    let mut outs : Array UInt32 := #[r0.toUInt32]
    for i in [0:d] do
      outs := outs.push (← regD (← derivD i f)).toUInt32
    let mut cs : Array UInt32 := #[]
    for c in ← condsD f do
      let (k, r) ← condReg c
      cs := cs.push k.toUInt32 |>.push r.toUInt32
    return (outs, cs)
  match act.run {} with
  | some ((outs, cs), s) =>
    if 0 < s.code.size && s.code.size ≤ 3 * maxTapeLen then some (s.code, s.ks, outs, cs) else none
  | none => none

end RealFP.Grid.WD
