# Three cubes

[Repository overview](../../README.md)

| Path | Contents |
| --- | --- |
| [`CubeRegions.lean`](../../CubeRegions.lean) | Library entry point |
| [`CubeRegions/Defs.lean`](../../CubeRegions/Defs.lean) | The ambient space, the cube model, bounded regions and the Escher solids |
| [`CubeRegions/Common/`](../../CubeRegions/Common) | Halfspaces, polyhedra, cube coordinates and supporting geometry |
| [`CubeRegions/Three/Maximum.lean`](../../CubeRegions/Three/Maximum.lean) | The universal upper bound and its attainment |
| [`CubeRegions/Three/UpperBound/`](../../CubeRegions/Three/UpperBound) | Escape rays, membership patterns, corner forests and the count inside one cube |
| [`CubeRegions/Three/Escher/`](../../CubeRegions/Three/Escher) | Orthogonal frames for the attaining cubes, rational witnesses and convex sign chambers |
| [`CubeRegions/Three/Polytope/`](../../CubeRegions/Three/Polytope) | The triple-boundary estimate and the conditional homological region bound |
| [`Palomar/Three/`](../../Palomar/Three) | Standalone Challenge, library-backed Solution, Comparator configuration and submission metadata |
| [`paper/`](paper/README.md) | Manuscript for the cube theorems and companion proofs |

`Point` is `Fin 3 → ℝ`. The linear frame of a cube preserves the sum of squared coordinates. Its inverse takes the coordinate box of the given half-side length to the solid around the specified center. The topological frontier includes the edges and vertices, and set union handles coincident portions of boundaries. The cardinality in the theorem counts components even when finiteness has yet to be proved. [Definitions](../../CubeRegions/Defs.lean)

The Challenge copies its definitions from `CubeRegions/Defs.lean` and imports Mathlib. The Solution imports the theorem module and uses the same declaration names as the Challenge. The axiom audit imports the proof bodies of all library modules and of the Solution. [Challenge](../../Palomar/Three/Challenge.lean) · [Solution](../../Palomar/Three/Solution.lean) · [Audit](../../scripts/Audit.lean)
