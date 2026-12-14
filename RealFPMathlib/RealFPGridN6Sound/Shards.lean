import RealFPGridXSound.Shards

/-! Compatibility shim (wip-generic): this module moved to `RealFPGridXSound.Shards` (generic format-5 code, not specific to N=6). It re-exports
the new module, so `import RealFPGridN6Sound.Shards` keeps working.
The declarations moved from namespace `RealFP.N6` to `RealFP.Grid`; the old names are kept as aliases
(`export`), so `RealFP.N6.foo` still resolves to `RealFP.Grid.foo`. -/


namespace RealFP.N6
export RealFP.Grid (rootChainOK_sound shardStage shard_sound shard_then_sound stageOK_iff stage_sound)
end RealFP.N6
