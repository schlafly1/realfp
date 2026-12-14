import RealFPGridXSound.Stages

/-! Compatibility shim (wip-generic): this module moved to `RealFPGridXSound.Stages` (generic format-5 code, not specific to N=6). It re-exports
the new module, so `import RealFPGridN6Sound.Stages` keeps working.
The declarations moved from namespace `RealFP.N6` to `RealFP.Grid`; the old names are kept as aliases
(`export`), so `RealFP.N6.foo` still resolves to `RealFP.Grid.foo`. -/


namespace RealFP.N6
export RealFP.Grid (FamHolds_mono FamWeaker XHolds_mono XHolds_weaken_fams campaignOpenD campaignOpenD_of_campaignLeavesD campaignOpen_soundXD inSome_boxes proveTwoStagesX xStage xStage_claim xStage_dom xStage_rest)
end RealFP.N6

namespace RealFP.N6.GAtom
export RealFP.Grid.GAtom (Holds_weaken)
end RealFP.N6.GAtom
