# The three-cube problem

**The maximum number of bounded regions enclosed by the surfaces of three Euclidean cubes is 67.** The centers, orientations and positive side lengths vary independently. A region is a connected component of the complement of the three boundaries. The Escher arrangement attains the maximum.

[Elementary proof used in Lean](paper/elementary-proof.md) · [Manuscript with the polytope generalization (PDF)](paper/three-cube.pdf) · [Lean statements](Challenge.lean)

## Lean proof

**Uncompiled draft.** Both compared theorems have Lean proof bodies. The proof sources contain zero admissions and zero project-defined axioms. All finite certificates are expressed in Lean and use kernel reduction. Elaboration, kernel checking and Comparator replay remain outstanding.

| Declaration | Result | Proof |
| --- | --- | --- |
| `ThreeCube.Palomar.three_cube_maximum` | 67 is the greatest number attained by any triple of cubes | [Maximum.lean](ThreeCube/Maximum.lean) |
| `ThreeCube.Palomar.escher_region_count` | The three solids specified by the 45-degree rotations have exactly 67 regions | [Exact.lean](ThreeCube/Exact.lean) |

For the upper bound, fix the cube whose interior contains a region and remove the two closed obstacles. In any smaller closed box, every remaining component reaches an edge. It contains a free corner or the gap between the two obstacles on that edge. Counting the corners and gaps together gives at most 16 components. Each of the three double-interior patterns contributes at most six, and the common interior contributes at most one. A point outside all three cubes has a ray to infinity. [Component count](ThreeCube/SingleCount.lean) · [Passage to arbitrary cubes](ThreeCube/Transport.lean) · [Assembly](ThreeCube/RegionAssembly.lean)

For attainment, 67 rational witnesses give distinct supporting-plane signs. The proof script classifies all feasible sign patterns inside at least one Escher cube and connects points in each pattern by convexity. [Witnesses](ThreeCube/Sharpness.lean) · [Sign classification](ThreeCube/WitnessMasks.lean)

## Palomar draft

The standalone [Challenge](Challenge.lean) imports Mathlib and defines the mathematical objects in full. Its two intentional statement holes belong to the Challenge side of the comparison. The [Solution](Solution.lean) imports the proof and prints the axiom dependencies of both declarations when replayed. The [Comparator configuration](comparator.json) permits only `propext`, `Quot.sound`, and `Classical.choice`. The [manifest](lake-manifest.json) pins the dependencies. The [metadata](formalization.yaml) records provenance, automation and review status.

The manuscript also proves an upper bound of 67 for arbitrary full-dimensional convex polytopes with at most six facets each. The supplemental Lean development proves the 32-vertex bound and states the remaining duality and exact-sequence inputs as explicit hypotheses for that broader theorem. The two compared cube theorems have no such hypotheses and their modules do not import the supplemental argument. [Supporting-plane bound](ThreeCube/UpperGeometry.lean) · [Conditional polytope theorem](ThreeCube/RegionBound.lean)

Hoeflin posed the problem in 1985. MathWorld records the 67-cell construction and asks whether another placement can exceed it. The earlier `dmi-000/cubes` draft develops the Mayer–Vietoris count used in the PDF. [Hoeflin, problem 26](https://megasociety.org/admission/power/) · [MathWorld](https://mathworld.wolfram.com/Cube3-Compound.html) · [Earlier polytope bound](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/HEXA_BOUND_DRAFT.md)
