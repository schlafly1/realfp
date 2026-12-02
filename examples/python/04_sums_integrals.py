"""Finite sums (`sum_bound`) and integrals (`integral_bound`)."""
import realfp
from _common import project, show

project()
# integral test for the Basel series: pi^2/6 - 1/100 < sum_{i<=100} 1/i^2 < pi^2/6 - 1/101
show("Basel tail", realfp.finite_sum("1/i**2", "i", 1, 100, lo="pi**2/6 - 1/100", hi="pi**2/6 - 1/101"))
# 10^5 terms: compiled evaluation (native_decide), reported as such
show("harmonic, 10^5 terms", realfp.finite_sum("1/(i+1)", "i", 0, 100000, lo="12.0901", hi="12.0902",
                                                kind="range", trust="native"))
show("Gaussian integral piece", realfp.integral("exp(-x**2)", 0, 1, lo=0.74, hi=0.75))
