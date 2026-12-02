"""Finite sums with `sum_bound`: a harmonic sum, the Basel partial sum with a tail bound,
and a 10^5-term sum checked by compiled evaluation (`trust="native"`).

`kind` selects the index set (`Icc` by default, also `Ico`/`Ioc`/`Ioo`/`range`).
`block` is the leaf size of the pairwise summation tree (optional).
`trust="kernel"` (default) uses `decide +kernel`; `trust="native"` uses `native_decide`.
"""
import realfp
from _common import project, show

project()

# H_100 = sum_{i=0}^{99} 1/(i+1) = sum_{k=1}^{100} 1/k, on Finset.range
show("harmonic, 100 terms (range)",
     realfp.finite_sum("1/(i+1)", "i", 0, 100, lo="5.18737751", hi="5.18737752",
                       kind="range"))

# Integral test for the tail of the Basel series:
#   pi^2/6 - 1/100 < sum_{i=1}^{100} 1/i^2 < pi^2/6 - 1/101
show("Basel partial sum with tail",
     realfp.finite_sum("1/i**2", "i", 1, 100, lo="pi**2/6 - 1/100", hi="pi**2/6 - 1/101",
                       kind="Icc", block=4))

# 10^5 terms: compiled evaluation, reported as trust == "native"
show("harmonic, 10^5 terms (native)",
     realfp.finite_sum("1/(i+1)", "i", 0, 100000, lo="12.0901", hi="12.0902",
                       kind="range", trust="native"))
