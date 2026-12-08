# An upper bound of 189 for four freely placed cubes

Let $M_4$ be the maximum number of bounded connected components of the complement of four cube surfaces in Euclidean three-space. The centers, side lengths and orientations are independent. Then

$$183\le M_4\le189.$$

If the four cubes are congruent and concentric the upper bound is **187**. If the cubes are concentric and have different side lengths, the upper bound is **183**. Any configuration reaching 188 must contain one of just two triples, the octahedral (Escher) triple or the golden triple, and a fourth cube centered elsewhere. The exact unrestricted maximum remains open.

## Proof

Write $S_i=\partial Q_i$ and $b_{ij}=\dim H_1(S_i\cap S_j;\mathbb Q)$. Call a pair maximal when $b_{ij}=11$ and write $e$ for the number of maximal pairs. The four-surface Mayer–Vietoris estimate, with at most 32 components on each triple boundary, gives
$$R\le129+\sum_{i<j}b_{ij}.$$
The known rational placement has 183 bounded regions. [Four-surface estimate and witness](../README.md)

Three facts about maximal pairs determine the bound.

1. A maximal pair has the same center and side length. After normalizing those, the two cubes either share a body diagonal or share a line through opposite edge midpoints with relative twist in $[\arccos(1/3),\pi/2]$, modulo cube symmetries. The proof follows the six edges joining the support corners of one cube for the six facets of the other. Intersections on opposite edges give equations that force equal scale, then equal center. [Rigidity and converse](maximal-pair-rigidity.md)
2. Every nonmaximal pair has rank at most **9**. For concentric cubes of any side lengths this improves to **7**. To lose only one of the twelve facet patches would require a single lost facet or a single edge entering the other cube. Five intact marked edge crossings force a translation incompatible with either possibility. At a common center, antipodal symmetry and the edge equations also exclude ranks eight and nine. [Rank gaps](pair-rank-gaps.md)
3. With at least five maximal pairs the count is at most **183**. Three cubes with a common body diagonal already reduce a triple's component bound by twelve. The other triangles of maximal pairs have a finite classification. A maximal edge in the octahedral triple has just one completion of that kind. A golden edge has three, and using two of them gives four members of the five-cube compound, with eighteen isolated fourfold points. [Triangle classification](saturated.md) · [Golden fourfold points](golden-count.md)

If $e\le3$, the second fact gives
$$R\le129+11e+9(6-e)=183+2e\le189.$$
If $e=4$, the graph of maximal pairs on four vertices is connected, since a disconnected graph has at most three edges. The first fact propagates equal center and side length along the graph. Thus the two remaining pairs have rank at most seven and
$$R\le129+4\cdot11+2\cdot7=187.$$
The third fact settles $e\ge5$. This proves the unrestricted bound. For congruent concentric cubes the second fact gives $R\le171+4e$ for $e\le4$, proving the claimed upper bound of 187.

## Where a larger example could occur

| Maximal pairs | Upper bound | Consequence |
|---:|---:|---|
| 0 | 183 | A larger example must contain a pair from the rigidity classification. |
| 1 | 185 | A larger example requires the other two cubes to lie in distinct center-and-side-length classes from one another and from the maximal pair. |
| 2 | 187 | If the two pairs meet at a cube, their third pair has rank at most seven and the bound improves to 185. |
| 3 | 189 | A connected graph gives at most 183. A disconnected three-edge graph is a triangle and an isolated cube. |
| 4 | 187 | All four cubes have the same center and size. Only a cycle of four maximal pairs can exceed 183. |
| 5 or 6 | 183 | The nonaxial case gives at most 177. |

For one maximal pair, putting a third cube in that pair's class creates two nonmaximal pairs of rank at most seven. Putting the other two cubes together in a separate class creates one. Either saving is sufficient to rule out 184 in the corresponding case.

In the three-edge triangle case, a common body diagonal gives at most 183. The other possible triangles are octahedral or golden. Thus any configuration reaching 188 consists of one of those two explicit triples and a fourth cube with a different center. Its interior must contain the center of the triple. If it misses that point or merely touches it, the Escher triple gives at most 177 and the golden triple at most 183. [Central section of each pair](separated-fourth.md)

Equality at 189 would require that each of the three pairs involving the fourth cube have rank nine and that every triple attain 32 common-boundary components.

For concentric cubes of unequal sizes, at least three pairs cross size classes and each of those has rank at most seven. For multiplicities $3+1$, $2+2$, $2+1+1$, and $1+1+1+1$, the resulting bounds are 183, 179, 175, and 171, respectively.

With four maximal pairs the graph is either a triangle with a fourth cube attached to one vertex or a four-cycle. The triangle case gives at most 183 by an exact quadratic sign calculation. A cycle using four shared corner lines also gives at most 183. If a line repeats, at least three cubes share its two corners, costing twelve triple components. For distinct lines, the two possible signs of the product of consecutive scalar products lead to separate calculations. [Triangle with a fourth cube](triangle-with-fourth.md) · [Positive corner cycle](corner-cycle.md) · [Negative corner cycle](negative-corner-cycle.md)

Every arrangement above 183 must have a point strictly inside all four cubes, intersecting edge skeletons for all six pairs, no parallel edge directions between cubes, and largest-to-smallest side ratio strictly below $1+1/\sqrt2$. For the specific three orientations in the 183 witness, the maximum over their three independent side lengths at a common center and every possible fourth cube is exactly 183. [Necessary contacts and sizes](necessary-conditions.md) · [Variable-size witness triple](scaled-triple.md)

An explicit arrangement also answers a separate conjecture from the concentric-cube project. Its six pair ranks sum to 58 and its four triple intersections contribute 128 components. Their sum is 186, exceeding the proposed ceiling of 182. Eighteen fourfold intersections bring the actual region count down to 169. [Coordinates and integer checks](joint-bound-counterexample.md)

The bounds and rigidity arguments in this directory are paper proofs. The Lean draft covers the explicit 183-region arrangement, its fixed-triple optimality under the stated topological inputs, the earlier ceiling of 195, and the arithmetic deduction of 189 from the new geometric inputs. The rank gaps and the geometric case with five or six maximal pairs are explicit hypotheses of that last declaration. [Lean assembly](../../../CubeRegions/Four/Upper.lean) The concentric-cube project records the prior configuration counts and the pair-rank questions. [Prior pair results](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/data/pair_lemma_report.md) · [Prior four-cube results](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/RESULTS.md)
