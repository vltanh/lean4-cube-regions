# Regions enclosed by cube surfaces

[![Lean CI](https://github.com/vltanh/lean4-cube-regions/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-cube-regions/actions/workflows/lean_action_ci.yml)

The surfaces of three Euclidean cubes enclose at most **67 bounded regions**. The cubes may have independent centers, orientations and positive side lengths. The Escher compound attains the bound. A region is a connected component of the complement of the union of the surfaces.

| Lean theorem | Statement |
| --- | --- |
| [`ThreeCube.three_cube_maximum`](ThreeCube/Three/Maximum.lean) | 67 is the greatest cardinality attained over all triples of cubes. |
| [`ThreeCube.Escher.body_region_count`](ThreeCube/Three/Escher/Exact.lean) | Three cubes obtained by rotating $[-1,1]^3$ through 45° about the coordinate axes enclose exactly 67 bounded regions. |

The upper bound counts regions by which cube interiors contain them. Inside one cube and outside the other two, each component reaches a free corner or a gap on a cube edge. Forests on the corners give the bound for that pattern. In the Escher compound, rational witnesses represent the regions, and each feasible supporting-plane sign pattern lies in a single component. [Elementary proof](docs/Three/paper/elementary-proof.md)

Hoeflin posed the problem. MathWorld records the Escher compound's count and asks whether another arrangement can exceed it. The `dmi-000/cubes` project studies the concentric problem and develops the homological approach used in the companion manuscript. [Hoeflin's problem](https://megasociety.org/admission/power/) · [MathWorld](https://mathworld.wolfram.com/Cube3-Compound.html) · [Concentric cube results](https://github.com/dmi-000/cubes/blob/main/RESULTS.md)

The [companion manuscript](docs/Three/paper/three-cube.pdf) treats arbitrary convex polytopes with at most six facets each. The [supplementary Lean theorem](ThreeCube/Three/Polytope/RegionBound.lean) assumes the topological inputs to that argument in `PolyhedralTopology`.

## Build and verification

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_shared_definitions.py
lake env lake comparator --config=Palomar/Three/comparator.json
```

[Library layout](docs/Three/layout.md) · [Palomar Challenge](Palomar/Three/Challenge.lean) · [Solution](Palomar/Three/Solution.lean) · [Metadata](Palomar/Three/formalization.yaml) · [Credits](docs/Three/CREDITS.md)
