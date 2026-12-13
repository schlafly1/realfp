import RealFPGridN6.Roots

/-! # Sharded campaign stages: root-key resolution (DRAFT, wip-n6-shards)

Mathlib-free part used by the compiled driver (`RealFPGridN6/ShardIO.lean`): `resolveKeys` (shard
manifests and overrides: exactly one base entry per root, overrides win) and `fnv64`. The stage
specification (`rootChainOK`, `stageOK`, `shardStageOK`, ..., on `chainOpen` from
`RealFPGrid/Stages.lean`) and its soundness are in `RealFPGridN6Sound/Shards.lean`. -/

namespace RealFP.Grid

/-- Mark keys `ks` (entry `i` = `ks[i]`) in `a`; `none` on a key out of range or a taken slot. -/
def markKeys (fromOvr : Bool) (taken : Option (Bool × Nat) → Bool) :
    Array (Option (Bool × Nat)) → Nat → List Nat → Option (Array (Option (Bool × Nat)))
  | a, _, [] => some a
  | a, i, k :: ks =>
    if h : k < a.size then
      if taken a[k] then none else markKeys fromOvr taken (a.set k (some (fromOvr, i))) (i + 1) ks
    else none

/-- For each root `k < n`: `(true, i)` if override entry `i` is for `k`, else `(false, i)` for the base
entry `i` for `k`; `none` unless the base keys are exactly `0 ... n-1` once each (any order) and the
override keys are distinct and `< n`. -/
def resolveKeys (n : Nat) (bk ok : List Nat) : Option (Array (Bool × Nat)) := do
  let a ← markKeys false Option.isSome (Array.replicate n none) 0 bk
  let a ← markKeys true (fun o => o.any (·.1)) a 0 ok
  a.mapM id

/-- FNV-1a 64 (the problem-text digest of the tool and chunk headers). -/
def fnv64 (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

end RealFP.Grid
