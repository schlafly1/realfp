import RealFPGridXSound.Refine

/-! Compatibility shim (wip-generic): this module moved to `RealFPGridXSound.Refine` (generic format-5 code, not specific to N=6). It re-exports
the new module, so `import RealFPGridN6Sound.Refine` keeps working.
The declarations moved from namespace `RealFP.N6` to `RealFP.Grid`; the old names are kept as aliases
(`export`), so `RealFP.N6.foo` still resolves to `RealFP.Grid.foo`. -/


namespace RealFP.N6
export RealFP.Grid (RealCert RefCellOK RefCert RefRecsOK axis_soundR cell_pickR findAux_spec find_spec fineLeaf_sound realCert_fine realCert_of_tabCert refCell_of_job refRecAux_sound refRecsOK_of_check refRecsOK_refl refRecsOK_trans tabHolds_fineHdr tabLeafCoreF_sound)
end RealFP.N6
