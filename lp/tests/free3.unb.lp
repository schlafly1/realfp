realfp-lp-data 1
# unbounded: x0 >= 0, x1 <= 5, x2 free (lp2)
vars 3
box 0 0 inf
box 1 -inf 5
free 2
row le 6 0:-1 1:2
row eq 1 2:1 0:-1
obj 0:1 1:1 2:1
