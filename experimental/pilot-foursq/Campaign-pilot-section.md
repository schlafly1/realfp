
## Pilot: four squares without witnesses

[This directory](README.md) (on the branch: `grid/pilot/foursq/`) redoes four squares (`R_opt(4) < RT`)
as a campaign with 59 witness-free format-4 atoms: pair distances, centre midpoints, and vertices
inside squares. Passes 0–1 took 45.7M nodes and about 41 minutes on gx10 (20 cores), leaving 17,490
open boxes. Four squares closed with 78.7M nodes in total, but it splits adaptively and uses
per-box overlap witnesses and pair refinement. The atoms cover the domain with a positive margin,
so subdivision alone can close the open boxes. At these caps, though, the open count still grows
each pass: the cyclic split rule spends most splits on the rotation angles too slowly. The README
has the numbers and the reasons.
