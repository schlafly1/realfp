# Spherical-triangle overlap atoms (N=6 preparation)

`gen_sphtri.py` writes realfp format-4 atoms for "the interiors of two spherical triangles
intersect", the building block of a packing proof by exclusion (see `docs/N6Prep.md`, item 6). No
new operations are needed: every atom is one inequality `δ ≤ e`, with the conjunctions inside an
atom written as a minimum (`min(a,b) = (a + b − |a − b|)/2`, `|·|` is a tape op).

| atom | meaning (each implies the interiors overlap) | per pair |
|---|---|---|
| `vin` | vertex `m` of P strictly inside Q: three determinants `det(q_k, q_k+1, p_m) > 0` | 6 |
| `cin` | centre of P strictly inside Q (nearly coincident triangles) | 2 |
| `cross` | edge `i` of P crosses edge `j` of Q: endpoints on opposite sides of each other's great circle, and the arc test `(X·(p_i + p_i+1))·(X·(q_j + q_j+1)) > 0`, `X = (p_i × p_i+1) × (q_j × q_j+1)` | 9 |
| `mid` (`--witness`) | midpoint of the centres inside both | 1 |

`gen_sphtri.py pair` writes `SphTriPair.lean` (not committed: 450 kB): two equilateral triangles
of circumradius 1/5 on the sphere, A fixed at the north pole, B with centre angle `θ ∈ [0, 3/20]`,
azimuth and spin in `[0, 2π/3]`: some of the 17 atoms holds everywhere. `check` compares the
atoms with an independent numpy overlap test (20000 samples: no atom positive without an overlap,
and some atom positive in every sample; smallest maximum 9·10⁻⁴).

Run (box, CPU, 8 threads): `realfp-grid` finds a format-4c certificate with 217,152 hex digits
(868,608 bits, 89,734 leaves, 66,099 centred, 11,875 monotonicity nodes, 831,927 boxes) in
19 s; the Lean check (`native_decide`) takes 2 s; elaboration of the 17-atom goal takes the rest
of the 7.6 minutes (the tactic's final `simp` needs `set_option maxRecDepth 100000`, which the
generated file sets). Axioms: standard + `native_decide`.

The separating-great-circle form (disjoint triangles, one atom per edge of either triangle) is
the converse direction and not needed for an overlap proof; `separation_atoms` has it.
`count N` gives the all-pairs atom count: for N=6 with 17 atoms per pair, 255 atoms per
configuration, just inside the new limit of 256 (a configuration test usually needs only the pairs
that can be close, see `docs/N6Prep.md`).

**Soundness fix (crossing atom).** Up to main 95ae5a2 the third term of `cross` was the "same
hemisphere" term `(p_i + p_i+1)·(q_j + q_j+1) > 0`, which rules out the antipodal intersection of
the two great circles only for edges ≤ 90°. For longer edges (N=6: 95.4°) it can be positive when
the arcs meet at opposite antipodal points, i.e. claim an overlap that is not real (20,000 random
pairs: 2 false claims at 95.4°, 54 at 110°). It is replaced by the arc test: `X` is a crossing
point of the two great circles, and `Y·(p_i + p_i+1) > 0` exactly for the one of `Y ∈ {±X}` that
lies on the edge arc (edges < 180°; every equilateral spherical triangle has edges < 120°), so the
product is positive iff the same point lies on both arcs. Same number of atoms (17 per pair, 255
for N=6). `--old-hemi` reproduces the old term for comparison.

`check` now tests edges 60°, 90°, 95.4° and 110°: per edge length 20,000 random pairs, 10,000
near-crossing pairs and 5,000 antipodal pairs, compared with an independent separating-axis
overlap test. With the arc test: 0 false claims, and no real overlap without a positive atom.
