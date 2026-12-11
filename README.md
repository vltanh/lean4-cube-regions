# Regions enclosed by cube surfaces

[![Lean Action CI](https://github.com/vltanh/lean4-cube-regions/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-cube-regions/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

## The question

Place three hollow cube shells so that they can overlap. Their
surfaces cut space into compartments. Each shell can have its own center,
orientation, and positive side length.

**What is the greatest number of bounded compartments they can enclose?**

The maximum is **67**, attained by the three-cube compound depicted in
Escher's *Waterfall*. The upper bound includes tangencies and coincident
faces. [Manuscript](docs/Three/paper/main.pdf) · [LaTeX source and build instructions](docs/Three/paper/README.md)

![Wireframe of the Escher compound alongside its component cubes, colored by the coordinate axis about which each cube is rotated through 45 degrees.](docs/Three/figures/escher-compound.png)

*The three equal cubes share a center. Each turns by 45° about a different coordinate axis.*

Open [`docs/index.html`](docs/index.html) in a browser from a local checkout
to rotate the compound. Choose **Pull apart regions** to separate the pieces
and select one to see its witness coordinates. **Slice** shows a horizontal
cross section. The visualizer works offline.

## Results

A region is a bounded connected component of the complement of the union
of the cube boundaries. The boundary of each closed solid includes its faces,
edges, and vertices. [Definitions](CubeRegions/Defs.lean)

| Setting | Result |
| --- | --- |
| Arbitrary triples of Euclidean cubes | At most 16 regions for each pattern inside one cube, at most six for each pattern inside two cubes, and at most one inside all three. The all-exterior pattern contributes no bounded region. |
| Escher compound | 48 regions inside exactly one cube, 18 inside exactly two cubes, and one inside all three. Rational representatives identify the regions. |

A companion proof treats convex polytopes with at most six facets each.
The supplementary Lean theorem uses explicit Alexander duality and
Mayer-Vietoris hypotheses. [Companion manuscript](docs/Three/paper/three-cube.pdf) · [Polytope theorem](CubeRegions/Three/Polytope/RegionBound.lean)

## Lean statements

The Challenge states the results using Mathlib definitions. The Solution
proves them from the library. [Challenge](Palomar/Three/Challenge.lean) · [Solution](Palomar/Three/Solution.lean) · [Statement alignment](Palomar/Three/formalization.yaml)

| Declaration | Statement |
| --- | --- |
| [`CubeRegions.three_cube_maximum`](CubeRegions/Three/Maximum.lean) | `IsGreatest` asserts that 67 is attained and bounds the cardinality of the bounded regions for every triple of cubes. |
| [`CubeRegions.Escher.body_region_count`](CubeRegions/Three/Escher/Exact.lean) | The regions cut out by the explicit Escher solids have cardinality 67. |

## Proof outline

A point outside all three solids has a ray to infinity that violates a
fixed supporting inequality for each cube. Inside two cubes, the violated
inequalities of the third cube give a cover by convex sets.
[Assembly of the membership patterns](CubeRegions/Three/UpperBound/RegionAssembly.lean)

Inside one cube, take a smaller closed box containing representatives
from the regions being counted. Each component outside the obstacles
reaches an edge. Forests on the free corners account for corners that
belong to the same component, while gaps between the obstacles account
for components that reach no free corner.
[Test-box proof](docs/Three/paper/sections/upper-bound.tex) · [Lean count](CubeRegions/Three/UpperBound/SingleCount.lean)

For the Escher compound, the signs of the supporting-plane inequalities
are constant on each bounded region. Every feasible strict sign pattern
gives a convex chamber with a rational witness.
[Escher witness table and proof](docs/Three/paper/sections/escher-compound.tex) · [Lean classification](CubeRegions/Three/Escher/Exact.lean)

## Prior work

Ronald K. Hoeflin posed the extremal problem as Problem 36 of the Mega Test
in *Omni* (April 1985, p. 129). MathWorld attributes the Escher compound's
count to Hoeflin. The `dmi-000/cubes` project studies concentric
arrangements and develops a homological approach.
[MathWorld](https://mathworld.wolfram.com/Cube3-Compound.html) · [Concentric cube results](https://github.com/dmi-000/cubes/blob/main/RESULTS.md)

## Layout and verification

[CubeRegions.lean](CubeRegions.lean) exports the library. The case proof
is in [CubeRegions/Three/](CubeRegions/Three/), and the manuscript and
companion proofs are in [docs/Three/paper/](docs/Three/paper/README.md).
[Module guide](docs/Three/layout.md)

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_shared_definitions.py
lake env lake comparator --config=Palomar/Three/comparator.json
```

Lean is pinned at `v4.37.0-rc2`, and the Mathlib revision is in
`lake-manifest.json`. The audit checks the library and Solution against
`propext`, `Classical.choice`, and `Quot.sound`. The standalone Challenge
uses `sorry` for the comparison targets. Comparator runs on Linux with
`bwrap` and checks statement agreement and proof replay.
[Comparator configuration](Palomar/Three/comparator.json) · [Palomar preflight](.github/workflows/palomar_preflight_three.yml)

## Credits

The-Anh Vu-Le maintains the formalization. [Credits](docs/Three/CREDITS.md)

## License

[Apache-2.0](LICENSE)
