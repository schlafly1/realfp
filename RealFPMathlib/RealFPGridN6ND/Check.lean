import RealFPGridN6.ShardIO

/-! # Campaign data as `native_decide` theorems: the check (DRAFT, wip-n6-ndpilot)

Mathlib-free and precompiled (lean_lib `RealFPGridN6ND`), so that a `native_decide` over embedded chunk
data runs the decoder and the C checker as native code. Generic (any format-5 problem `P`, tables `Ts`).

The data of a stage (or part of one) is two string literals, written by `grid/n6/gen_ndcert.py` into
generated, gitignored modules:
* `rootsTxt`: the stage's roots, one `draft 2` root line (`<depth> <2d hex words>`) per line;
* `blob`: the chunk files of those roots, verbatim, concatenated: per root its pass-1 chunk, then its
  pass-2 chunks (one per open leaf of the pass-1 chunk, in preorder), then pass 3, ...

Nothing here is trusted: the decoded trees are only evidence for `rootChainOK`, whose soundness
(`RealFP.N6.rootChainOK_sound`) holds for any trees. A decoding failure gives an empty chain, i.e. the
root is reported as open (`ndOpens`), never as proved.

* `chainOpenN`, `rootChainOKN`, `rootChainOpensN`: copies of `chainOpen`, `rootChainOK`,
  `rootChainOpens` in the precompiled library (equal by `RealFPGridN6NDSound.ND`).
* `ndRoots`, `ndGroups`, `ndPasses`, `ndChain`: the roots, the chunk texts per root, a root's decoded
  chain.
* `ndRange D rootsTxt blob a b`: roots `a … b-1` exist and their chains pass `rootChainOKN`.
* `ndOpens`: the open boxes left (root order); `ndOpensOK … n expTxt`: there are `n` roots and the
  open boxes are exactly the boxes of `expTxt` (same line format). -/

open Interval64 Interval64.KF

namespace RealFP.Grid.ND

/-- `chainOpen` (RealFPGrid/Stages.lean), in the precompiled library. -/
def chainOpenN {ι μ L B : Type} (ok : ι → μ → Bool) (lower upper : B → ι → μ → B) (isOpen : L → Bool) :
    List (List (CTree ι μ L)) → List B → Option (List (B × L) × List B)
  | [], roots => some ([], roots)
  | ts :: rest, roots =>
    match leavesAll ok lower upper roots ts with
    | none => none
    | some lv =>
      match chainOpenN ok lower upper isOpen rest ((lv.filter (fun p => isOpen p.2)).map (·.1)) with
      | none => none
      | some (c, o) => some (lv.filter (fun p => !isOpen p.2) ++ c, o)

/-- `rootChainOK` (RealFPGridN6Sound/Shards.lean), in the precompiled library. -/
def rootChainOKN [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (r : Nat × List KI)
    (passes : List (List PTree)) : Bool :=
  match chainOpenN splitOK kLower kUpper CLeaf.isOpen passes [r.2] with
  | some (ls, _) => ls.all (leafOKX D)
  | none => false

/-- `rootChainOpens`, in the precompiled library. -/
def rootChainOpensN (r : Nat × List KI) (passes : List (List PTree)) : List (List KI) :=
  match chainOpenN splitOK kLower kUpper CLeaf.isOpen passes [r.2] with
  | some (_, os) => os
  | none => []

/-- The roots: one `draft 2` line each (empty lines skipped); `[]` if a line does not parse. -/
def ndRoots (d : Nat) (rootsTxt : String) : List (Nat × List KI) :=
  (((rootsTxt.splitOn "\n").filter (· ≠ "")).mapM (parseRootLineD d)).getD []

def chunkMagic : String := "# realfp-grid chunk v5\n"

/-- The chunk files of a blob (split at the first header line of each). -/
def ndChunks (blob : String) : List String :=
  ((blob.splitOn chunkMagic).filter (· ≠ "")).map (chunkMagic ++ ·)

/-- A pass-1 chunk (its `root` line is `#k`) starts a new root. -/
def isPass1 (s : String) : Bool := (s.splitOn "\nroot #").length > 1

/-- The chunk texts per root: a pass-1 chunk and the chunks after it up to the next pass-1 chunk. -/
def groupChunks : List String → List (List String)
  | [] => []
  | s :: ss =>
    match groupChunks ss with
    | [] => [[s]]
    | g :: gs => if isPass1 (g.headD "") then [s] :: g :: gs else (s :: g) :: gs

def ndGroups (blob : String) : List (List String) := groupChunks (ndChunks blob)

/-- Decode a root's chain: pass `p + 1` = one chunk per open leaf (depth, box) of pass `p`, in order. -/
def decodeChain (P : XProb) (Ts : List XTab) : Nat → List (Nat × List KI) → List ShardIO.Chunk →
    Option (List (List PTree))
  | _, _, [] => some []
  | 0, _, _ => none
  | fuel + 1, cur, cs =>
    if cur.isEmpty then none else
    let now := cs.take cur.length
    if now.length != cur.length then none else
    match (cur.zip now).mapM (fun (r, c) => topTreeX P Ts c.top c.recs.toList r.1 r.2) with
    | none => none
    | some ts =>
      match (cur.zip ts).mapM (fun (r, t) => openRootsD t r.1 r.2) with
      | none => none
      | some os => (decodeChain P Ts fuel os.flatten (cs.drop cur.length)).map (ts :: ·)

/-- A root's chain, decoded from its chunk texts (`[]`, i.e. the root left open, on any failure). -/
def ndPasses (P : XProb) (Ts : List XTab) (r : Nat × List KI) (g : List String) : List (List PTree) :=
  match g.mapM (fun s => (ShardIO.parseChunk s.toUTF8 s.utf8ByteSize).toOption) with
  | some cs => (decodeChain P Ts (cs.length + 1) [r] cs).getD []
  | none => []

/-- Root `i` and its decoded chain. -/
def ndChain (P : XProb) (Ts : List XTab) (rs : List (Nat × List KI)) (gs : List (List String)) (i : Nat) :
    Option ((Nat × List KI) × List (List PTree)) :=
  match rs[i]?, gs[i]? with
  | some r, some g => some (r, ndPasses P Ts r g)
  | _, _ => none

/-- **The check of roots `a … b-1`**: each exists, has a chunk group and its chain passes `rootChainOKN`. -/
def ndRange [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (rootsTxt blob : String) (a b : Nat) : Bool :=
  let rs := ndRoots P.d rootsTxt
  let gs := ndGroups blob
  (List.range' a (b - a)).all fun i =>
    match ndChain P Ts rs gs i with
    | some (r, ps) => rootChainOKN D r ps
    | none => false

/-- The open boxes the roots leave, in root order (a root without a chunk group is open). -/
def ndOpens (P : XProb) (Ts : List XTab) (rootsTxt blob : String) : List (List KI) :=
  let rs := ndRoots P.d rootsTxt
  let gs := ndGroups blob
  (List.range rs.length).flatMap fun i =>
    match ndChain P Ts rs gs i with
    | some (r, ps) => rootChainOpensN r ps
    | none => (rs[i]?.map fun r => [r.2]).getD []

/-- There are `n` roots and the open boxes are exactly those of `expTxt` (root lines). -/
def ndOpensOK (P : XProb) (Ts : List XTab) (rootsTxt blob : String) (n : Nat) (expTxt : String) : Bool :=
  (ndRoots P.d rootsTxt).length == n && ndOpens P Ts rootsTxt blob == (ndRoots P.d expTxt).map Prod.snd

/-- There are `n` roots and no open box is left. -/
def ndClosedOK (P : XProb) (Ts : List XTab) (rootsTxt blob : String) (n : Nat) : Bool :=
  (ndRoots P.d rootsTxt).length == n && (ndOpens P Ts rootsTxt blob).isEmpty

/-- The closed leaves of one chunk on its box `r` (a per-chunk sample check for timing, not a stage). -/
def ndChunkLeavesOK [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (r : Nat × List KI) (s : String) : Bool :=
  match ShardIO.parseChunk s.toUTF8 s.utf8ByteSize with
  | .ok c =>
    match topTreeX P Ts c.top c.recs.toList r.1 r.2 with
    | some t =>
      match leavesD t r.1 r.2 with
      | some lv => lv.all fun p => p.2.2.isOpen || leafOKX D (p.2.1, p.2.2)
      | none => false
    | none => false
  | .error _ => false

/-- The root depth of a chunk (untrusted, for decoding): the largest `d ≤` the least record depth at which the
decoded leaf depths equal the record depths (0 if none). -/
def chunkRootDepth (P : XProb) (Ts : List XTab) (c : ShardIO.Chunk) : Nat :=
  let m := c.depths.foldl min (c.depths[0]?.getD 0)
  ((List.range (m + 1)).reverse.find? fun d =>
    match topTreeX P Ts c.top c.recs.toList d c.box with
    | some t => (leavesD t d c.box).map (·.map (·.1)) == some c.depths.toList
    | none => false).getD 0

/-- Per-chunk sample check (timing only, not a stage): every chunk of the blob parses and its closed leaves
pass `leafOKX` on its own box line, at its decoded depth. -/
def ndChunksLeavesOK [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (blob : String) : Bool :=
  (ndChunks blob).all fun s =>
    match ShardIO.parseChunk s.toUTF8 s.utf8ByteSize with
    | .ok c => ndChunkLeavesOK D (chunkRootDepth P Ts c, c.box) s
    | .error _ => false

/-! ### wip-n6-ndfull: big roots split over modules, open boxes inside a list, links -/

/-- Root `i`'s chain: its closed leaves and open boxes (`chainOpenN`). -/
def ndRootLeaves (P : XProb) (Ts : List XTab) (rootsTxt blob : String) (i : Nat) :
    Option (List (List KI × CLeaf) × List (List KI)) :=
  match ndChain P Ts (ndRoots P.d rootsTxt) (ndGroups blob) i with
  | some (r, ps) => chainOpenN splitOK kLower kUpper CLeaf.isOpen ps [r.2]
  | none => none

/-- **Closed leaves `a … b-1` of root `i`** pass `leafOKX` (a big root split over modules). -/
def ndLeafRange [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (rootsTxt blob : String) (i a b : Nat) : Bool :=
  match ndRootLeaves P Ts rootsTxt blob i with
  | some (ls, _) => ((ls.drop a).take (b - a)).all (leafOKX D)
  | none => false

/-- Root `i`'s chain decodes and has exactly `n` closed leaves. -/
def ndLeafCount (P : XProb) (Ts : List XTab) (rootsTxt blob : String) (i n : Nat) : Bool :=
  match ndRootLeaves P Ts rootsTxt blob i with
  | some (ls, _) => ls.length == n
  | none => false

/-- There are `n` roots and every open box left is a box of `expTxt` (root lines). -/
def ndOpensSubOK (P : XProb) (Ts : List XTab) (rootsTxt blob : String) (n : Nat) (expTxt : String) : Bool :=
  (ndRoots P.d rootsTxt).length == n &&
    (ndOpens P Ts rootsTxt blob).all fun o => ((ndRoots P.d expTxt).map Prod.snd).contains o

/-- **Links of a campaign**: stage 0's root list is the single box `box`; the root list `rootsAll` is the
concatenation of the bulk shards' roots; the root list `stage2` is the concatenation of the last stage's roots. -/
def ndLinkOK (d : Nat) (box : List KI) (txt0 rootsAll stage2 : String) (bulk fine : List String) : Bool :=
  (ndRoots d txt0).map Prod.snd == [box] && ndRoots d rootsAll == bulk.flatMap (ndRoots d) &&
    ndRoots d stage2 == fine.flatMap (ndRoots d)

end RealFP.Grid.ND
