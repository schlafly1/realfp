import RealFPGridXSound.ArgMod2

/-! Compatibility shim (wip-generic): this module moved to `RealFPGridXSound.ArgMod2` (generic format-5 code, not specific to N=6). It re-exports
the new module, so `import RealFPGridN6Sound.ArgMod2` keeps working.
The declarations moved from namespace `RealFP.N6` to `RealFP.Grid`; the old names are kept as aliases
(`export`), so `RealFP.N6.foo` still resolves to `RealFP.Grid.foo`. -/


namespace RealFP.N6
export RealFP.Grid (argMod2_mem arg_polar neg_of_mem_hi qmem sqrt_one_add_ne sqrt_one_add_pos)
end RealFP.N6
