# N=6 campaign modules: rebuild instructions moved

The instructions for regenerating and building the N=6 campaign modules (the gitignored
`RealFPGridN6TabGen*`, `RealFPGridN6FineGen*` and `RealFPGridN6NDGen*` modules), with their inputs, sha256
values, times and memory, are specific to the N=6 triangle-packing application. They are moving to
[schlafly1/sphere-packing](https://github.com/schlafly1/sphere-packing) together with the other N=6 notes.

The previous text of this page, and the N=6 notes it referred to, remain in this repository's git history at
commit `5caf049`, for example:

    git show 5caf049:docs/n6-rebuild.md
    git show 5caf049:docs/N6-draft.md

The generic `xgrid` (Extended Grid) machinery that the N=6 campaign used is documented in
[generic-grid.md](generic-grid.md), [CertificateFormats.md §2.9](CertificateFormats.md#29-format-5-box-search-certificates-with-tables-families-cuts-and-campaigns),
[grid-shards.md](grid-shards.md), [grid-refinement.md](grid-refinement.md) and [stages.md](stages.md).
