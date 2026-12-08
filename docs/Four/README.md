# Four cube surfaces

Let $M_4$ be the largest number of bounded connected components of the complement of the four surfaces. Each cube may have its own center, orientation and positive side length. The bounds in this setting are

$$183 \le M_4 \le 189.$$

**When the four cubes have a common center, the exact maximum is 183.** Each cube can have its own orientation and side length. The proof counts maximal pairs and treats the remaining cycles by exact finite sign calculations. [Sharp concentric bound](paper/README.md#why-the-exact-concentric-maximum-is-183)

For one explicit fixed triple the exact maximum over every possible fourth cube is also 183. Keep cubes B, C and D in the table below fixed. Cube A attains the maximum. The fourth cube can have any center, orientation and positive side length. The [paper upper bound of 189](paper/README.md) follows from rigidity of maximal pairs and a classification of their triples. The earlier [polyhedral bound of 195](../Three/paper/three-cube.tex) has a Lean specialization taking the existing `PolyhedralTopology` hypothesis. The exact value of $M_4$ remains open in this analysis.

## An explicit arrangement with 183 bounded regions

For each row below take the cube defined by $|a_j\cdot x|\le d$ for its three integer axes $a_j$. Within each row the three vectors have length $d$ and are mutually orthogonal. Thus each solid is a rotated copy of the side-two cube about the origin.

| Cube | First axis | Second axis | Third axis | $d$ |
|---|---|---|---|---:|
| A | (1, 0, 0) | (0, 1, 0) | (0, 0, 1) | 1 |
| B | (12, 30, 20) | (30, −20, 12) | (20, 12, −30) | 38 |
| C | (15, 10, −6) | (6, −15, −10) | (−10, 6, −15) | 19 |
| D | (−15, −10, −6) | (6, −15, 10) | (−10, 6, 15) | 19 |

These are the four rotations called configuration A in [dmi-000/cubes](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/src/map_183.py). That project reports the 183 count and conjectures maximality among congruent concentric cubes. Its [results](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/RESULTS.md) distinguish exact counts for individual placements from bounds for the whole family.

| Cubes containing the region | Feasible convex patches | Connected regions |
|---|---:|---:|
| Exactly one | 104 | 92 |
| Exactly two | 66 | 66 |
| Exactly three | 24 | 24 |
| All four | 1 | 1 |
| **Total** | **195** | **183** |

Fix the subset of cubes whose interiors contain a point. Off the walls this subset is locally constant, so a connected region stays within one such subset. For each cube outside the subset, choose one of its six violated face inequalities. The six strict interior inequalities of each inside cube and the chosen exterior inequalities define an open convex patch. These patches cover the stratum, including points on extensions of faces outside the actual squares. The 15 nonempty subsets give $4\cdot6^3+6\cdot6^2+4\cdot6+1=1105$ candidate patches. Each is bounded by an inside cube. A point outside all four cubes can follow its outward radial ray to infinity, since the cubes have a common center. Thus exactly the components in these 15 strata are bounded.

A rational point certifies a feasible patch. For an infeasible patch we give positive integer weights on rows $a_t\cdot x<b_t$ whose weighted normals sum to zero and whose weighted right sides sum to a nonpositive number. Adding those strict inequalities gives a contradiction. The same two tests decide the intersections needed for connectivity.

It suffices to join overlapping patches that differ in just one choice of violated face. If two patches contain the same point, change their differing choices one at a time. The point satisfies every intermediate patch and belongs to every consecutive overlap. Each graph component therefore gives a connected union of patches. These unions are open and pairwise disjoint, so they are precisely the connected components of the stratum. [General open-cover lemma](../../CubeRegions/Four/PatchCover.lean)

Of the 1105 patches, 910 are empty and 195 have rational witnesses. Among the feasible patches there are 12 certified joins, each joining a different pair of patches. All 252 single-choice comparisons between distinct labels have infeasibility certificates. This leaves 183 components.

## Why 183 is optimal for the fixed triple B, C, D

Each pair among B, C and D has a connected boundary-intersection graph with 14 vertices and 20 edges. Each therefore has first Betti number $20-14+1=7$. For any fourth cube X, each of its three pair intersections has first Betti number at most 11. The pair-sensitive bound below then gives

$$R(B,C,D,X) \le 129 + 3\cdot 7 + 3\cdot 11 = 183.$$

Cube A realizes equality. Each pair involving A has a connected graph with eight vertices and 18 edges, hence rank 11. A second count via Euler characteristic recovers the same 183 directly from the pair, triple and fourfold intersections. [Incidence computation](witness-incidences.md)

## The unrestricted upper bound

Write $e_{ij}=b_1(\partial Q_i\cap\partial Q_j;\mathbb Q)$. The four-cube argument gives $R\le129+\sum_{i<j}e_{ij}$. The manuscript's pair bound gives $e_{ij}\le11$, hence $R\le195$. A pair with $e_{ij}\le6$ saves at least five from this ceiling. These Lean statements use the same Alexander duality and Mayer–Vietoris inputs as the repository's three-polyhedron result. [Four-cube inequalities](../../CubeRegions/Four/Upper.lean)

For the sharper geometric estimate, call a pair regular when the cubes share no facet plane and their closed edge skeletons are disjoint. Six regular pairs give at most 153 regions. Any four-cube arrangement with at least 183 regions has at least five exceptional pairs. The proof of this refinement is in the [regular-pair note](regular-pairs.md).

## Formalization scope

The draft theorem `CubeRegions.Four.Record.record_region_count` gives the number of bounded components of the four concrete cube surfaces. It uses exact integer witnesses and infeasibility certificates, a cover by open convex patches, and an escaping ray outside the four solids. For a direct check of the label partition, every same-mask pair of occupied patches with different labels has a separating circuit. This includes pairs differing in several face choices. The arithmetic and geometric proofs are written in Lean. [Region count](../../CubeRegions/Four/FixedTriple.lean) · [Cell and circuit semantics](../../CubeRegions/Four/CertificateSound.lean) · [Patch labels](../../CubeRegions/Four/CertificateLabels.lean) · [Euclidean cubes](../../CubeRegions/Four/RecordCubes.lean)

`CubeRegions.Four.Record.fixed_triple_maximum` combines attainment with the upper bound over all fourth cubes. Its upper-bound argument takes the repository's existing `PolyhedralTopology` hypothesis. The uncompiled declaration `upper_bound_189_of_paper_inputs` assembles the new ceiling from the pair-rank gaps and the five-pair case proved in the paper. The uncompiled `concentric_maximum_of_paper_inputs` combines attainment with the common-center rank gap and the classification when four or more pairs have rank eleven. These geometric lemmas and the regular-pair refinement are paper results. [Fixed-triple maximum](../../CubeRegions/Four/FixedTriple.lean) · [Rank bounds for B, C and D](../../CubeRegions/Four/BaseRanks.lean) · [Regular-pair proof](regular-pairs.md)
