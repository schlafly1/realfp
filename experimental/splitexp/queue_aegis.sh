#!/bin/bash
# aegis queue (problem files in ~/grok/splitexp/named, not in the repo)
cd ~/grok/splitexp
S=~/grok/splitexp/realfp/experimental/splitexp/run.sh
R="rotate sens hybrid widest trial"
N=named
mkdir -p res
$S res/aegis.txt 200000000 3600 "$R" $N/5546286427.problem $N/1948775510.problem $N/7550003505_1_1_1.problem
$S res/aegis.txt 200000000 3600 "rotate sens hybrid widest" $N/TSKAJXY_WKGUESB_sym.problem $N/IXPOTPA_split_0_2.problem
$S res/aegis.txt 400000000 7200 "rotate sens hybrid widest" $N/8875146520.problem
$S res/aegis.txt 100000000 3600 "rotate sens hybrid" $N/7550003505_0_0_0.problem $N/7550003505_0_1_1.problem $N/7550003505_0_4_4.problem
echo QUEUE_DONE >> res/aegis.txt
