import RealFPGridXSound.Tab

/-! Compatibility shim (wip-generic): this module moved to `RealFPGridXSound.Tab` (generic format-5 code, not specific to N=6). It re-exports
the new module, so `import RealFPGridN6Sound.Tab` keeps working.
The declarations moved from namespace `RealFP.N6` to `RealFP.Grid`; the old names are kept as aliases
(`export`), so `RealFP.N6.foo` still resolves to `RealFP.Grid.foo`. -/


namespace RealFP.N6
export RealFP.Grid (CellOK RowsOK TabCert TabHolds angOf axisCells_lt axis_sound cellOK_of_job cell_pick finF_some ge_of_mem_hi_rat hdr_bounds idxHi_sound idxLo_sound idxRange_sound le_of_mem_lo_rat mem_cellI mem_ptI per per_mem rat_floor_eq rowAux_sound rowsOK_of_check rowsOK_refl rowsOK_trans tabLeafCore_sound toI_cellI_hi toI_cellI_lo two_pi_eq wf_cellI wf_pt zloR)
end RealFP.N6
