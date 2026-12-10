realfp-lp-data 1
# x >= 0 without upper bounds; max = 24 (lp2)
vars 2
box 0 0 inf
box 1 0 inf
row le 4 0:1 1:-1
row le 6 0:-1 1:2
obj 0:1 1:1
