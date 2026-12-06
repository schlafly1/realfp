Benchmark inputs for the format-4 table in docs/GPU.md ("Format 4 on Flyspeck inequalities").
Not built by any library. Run from RealFPMathlib/ with `lake lean <file>` after
`lake build RealFPGrid` (FSB2 also uses `realfp-grid`, built with `NOGPU=1 grid/build.sh`).
FSB1: 4887115291; FSB2: 6789182745; FSB3: 2485876245b, 7175074394; FSB4: 8293089898.
Sources: github.com/flyspeck/flyspeck text_formalization/nonlinear/{main_estimate_ineq,ineq}.hl,
text_formalization/general/sphere.hl.
FastFlyspeck.lean (6789182745, 2485876245b, 7175074394) and FastFlyspeck8293.lean (8293089898):
the fast-mode worked example of docs/Flyspeck.md (theorems, `set_option realfp.grid.fast true`).
