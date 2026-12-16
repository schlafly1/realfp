#!/bin/bash
# gx10 queue (problems in ~/grok/splitexp/named and pilot/); resumable
cd ~/grok/splitexp
S=~/grok/splitexp/realfp/experimental/splitexp/run.sh
export EXTRA="--budget nodes"
N=named
mkdir -p res
$S res/gx10.txt 100000000 3600 "rotate sens widest hybrid" $N/1586903463.problem $N/GLFVCVK4_param_split_0_64.problem
$S res/gx10_pilot.txt 20000000 3600 "rotate sens widest hybrid" pilot/p2_00001512.problem pilot/p2_00000504.problem
$S res/gx10.txt 100000000 3600 "rotate sens widest hybrid" $N/7863247282.problem $N/9225295803.problem $N/GLFVCVK4_2477216213_split_0_64.problem
$S res/gx10_pilot.txt 20000000 3600 "rotate sens widest" pilot/p2_00001410.problem pilot/p2_00001474.problem
$S res/gx10.txt 400000000 7200 "rotate sens widest" $N/QITNPEA_5400790175_b_split_2_4.problem $N/OXLZLEZ_6346351218_1_39.problem
echo QUEUE_DONE >> res/gx10.txt
