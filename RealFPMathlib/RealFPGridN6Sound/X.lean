import RealFPGridXSound.X

/-! Compatibility shim (wip-generic): this module moved to `RealFPGridXSound.X` (generic format-5 code, not specific to N=6). It re-exports
the new module, so `import RealFPGridN6Sound.X` keeps working.
The declarations moved from namespace `RealFP.N6` to `RealFP.Grid`; the old names are kept as aliases
(`export`), so `RealFP.N6.foo` still resolves to `RealFP.Grid.foo`. -/


namespace RealFP.N6
export RealFP.Grid (FamHolds RefCertO TabAtomHolds XHolds autoOK_cases checkX_sound checkX_split_map famOK_sound fineOK_sound mem_evalFE noRefs proveX proveXSpec refCertO_of_none tabOK_sound)
end RealFP.N6

namespace RealFP.N6.XTab
export RealFP.Grid.XTab (ok_hdr)
end RealFP.N6.XTab
