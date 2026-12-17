#!/usr/bin/env python3
"""gen_ndfull.py  (wip-n6-ndfull; refactored on wip-generic; N6-ndfull.md, sphere-packing; realfp history 5caf049, docs/generic-grid.md)

Generates the gitignored modules of the full N=6 campaign theorem (all data as native_decide theorems) into
RealFPMathlib/RealFPGridN6NDGen/. A thin wrapper: the generator is grid/gen_nd.py, the N=6 layout is
grid/n6/n6_nd_config.py. The output is byte for byte the output of the former monolithic script.

  stage 0  Z0      the pass-0 chunk on box0 (problem n6Prob {}, [tabD2]); its open boxes = the root list
  bulk     B000…   one module group per bulk shard (46,572 roots; caproots overrides); open boxes ⊆ stage 2 roots
  fine     F<k>    one module group per near root k (2.5° problem, [tabD2f]), multi-pass chains, all closed
  Roots            rootsAll (pass0/cuts.roots root lines), stage2Txt (nearroots/stage2_roots.txt root lines)
  Link             native_decide: ndLinkOK (box0 = stage 0's root; root list = bulk shards' roots concatenated;
                   stage-2 list = fine shards' roots concatenated)
  Final            the composition (ndCampaign), table hypotheses as arguments; no native_decide

Usage: python3 grid/n6/gen_ndfull.py [--out RealFPMathlib] [--only Z0,B028,F8651] [--bulk DIR] [--generic-imports]
(--generic-imports: the generated modules import RealFPGridND.Check / RealFPGridNDSound.ND directly instead of the
legacy RealFPGridN6ND* shims; not byte-identical to the pre-wip-generic output.)
--pure: the pure-Lean checker (choices (2) and (3)) into RealFPMathlib/RealFPGridN6NDGenPure/ (needs the --pure table and
refinement modules of gen_tabcert.py / gen_finecert.py); --backend-guard (with --pure): the check modules fail to build
unless IV64_BACKEND=pure. See n6_nd_config.make_config."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import gen_nd, n6_nd_config

if __name__ == '__main__':
    argv = sys.argv[1:]
    generic = '--generic-imports' in argv
    pure = '--pure' in argv
    guard = '--backend-guard' in argv
    argv = [x for x in argv if x not in ('--generic-imports', '--pure', '--backend-guard')]
    gen_nd.main(n6_nd_config.make_config(generic, pure, guard), argv)
