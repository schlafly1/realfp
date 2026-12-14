import RealFPGridXSound.Roots

/-! Compatibility shim (wip-generic): this module moved to `RealFPGridXSound.Roots` (generic format-5 code, not specific to N=6). It re-exports
the new module, so `import RealFPGridN6Sound.Roots` keeps working.
The declarations moved from namespace `RealFP.N6` to `RealFP.Grid`; the old names are kept as aliases
(`export`), so `RealFP.N6.foo` still resolves to `RealFP.Grid.foo`. -/


namespace RealFP.N6
export RealFP.Grid (campaign_soundX campaign_soundXD leafOKX_sound leavesD_map openRootsD_boxes proveCampaignX)
end RealFP.N6
