# An independent incidence check on the 183-region witness

Index the quaternion cubes by $0,1,2,3$ in the order $(1,0,0,0)$, $(0,5,3,2)$, $(1,-4,-1,1)$, $(1,1,-1,-4)$. Write $S_i$ for their surfaces. The following counts use their integer supporting-plane rows. A shared intersection of two or more surfaces is a subgraph of the solid intersection's edge skeleton, since no two cubes have a common facet plane. All solid intersections have nonempty interior, since all four cubes contain a neighborhood of the origin.

| Bodies | Number of such subsets | Trace vertices | Trace edges | Connected components | First Betti number |
| --- | ---: | ---: | ---: | ---: | ---: |
| $0,i$ with $i>0$ | 3 | 8 | 18 | 1 | 11 |
| $i,j$ with $0<i<j$ | 3 | 14 | 20 | 1 | 7 |
| Any three | 4 | 32 | 0 | 32 | 0 |
| All four | 1 | 0 | 0 | 0 | 0 |

The integers can be recovered without constructing the regions. For each subset of cubes, enumerate every independent triple of its supporting-plane normals. Solve the three equalities by Cramer's rule and keep the resulting point if it satisfies every closed inequality of the selected cubes. Deduplicate the resulting solid vertices. Retain as trace vertices precisely those whose active planes include every cube label in the subset. Join distinct retained vertices if the planes active at both include every selected label and their normals span dimension at least two. Indeed, their common equalities cut out a face of dimension at most one containing both points, hence the segment between them is a full edge. Conversely, an edge belongs to the trace precisely when its relative interior has an active constraint from each selected cube.

The six pair traces give a connected union of the four spheres. By additivity for finite polyhedra, its Euler characteristic is
$$
2\cdot4-\bigl[3(1-11)+3(1-7)\bigr]+4\cdot32=184.
$$
Alexander duality gives $R=b_2(S_0\cup S_1\cup S_2\cup S_3)$. The union has dimension two and is connected, so $R=183+b_1(S_0\cup S_1\cup S_2\cup S_3)\ge183$. The refined upper bound $R\le129+\sum_{i<j}b_1(S_i\cap S_j)=183$ gives equality. Thus the construction saturates the bound which retains the six individual first Betti numbers.

## A fixed triple with exact fourth-cube maximum 183

Keep the three nonidentity cubes $Q_1,Q_2,Q_3$ of the rational witness fixed. For each pair $i,j$ among them, the common boundary of the two cubes has first Betti number at most seven. Thus for every Euclidean cube $D$ the pair-sensitive bound gives
$$
R(Q_1,Q_2,Q_3,D) \le 129+3\cdot7+3\cdot11=183.
$$
The identity cube attains equality. The upper bound allows every center, positive side length, and orthogonal frame for $D$.

Here is a short certificate for the three estimates of seven. In a cube's own coordinates, number its facets from zero in the order $+x,-x,+y,-y,+z,-z$. A directed pair $(i,j)$ supplies six convex patches, one on each facet of $Q_i$ inside the interior of $Q_j$. The two directions together cover the boundary of the solid overlap with its common trace removed. In each row of the table, $v/95$ belongs to both indicated facets of $Q_i$ and lies strictly inside $Q_j$.

| Owner $i$ | Other $j$ | Facets | $v$ |
|---:|---:|---|---|
| 1 | 2 | 2, 4 | $(119,-35,-55)$ |
| 2 | 1 | 0, 5 | $(119,35,55)$ |
| 1 | 3 | 0, 3 | $(-55,119,35)$ |
| 3 | 1 | 0, 2 | $(-55,-119,35)$ |
| 2 | 3 | 2, 4 | $(-35,-55,-119)$ |
| 3 | 2 | 2, 4 | $(-35,-55,119)$ |

The claims can be checked by multiplying $v/95$ by the two rational frame matrices. Its local coordinates in the owner have absolute values $1,1,1/5$. Its local coordinates in the other cube have absolute values $1765/1805,1789/1805,575/1805$, in some order. The antipodal point joins the opposite two patches. These two disjoint pairs of facet labels reduce each six-patch cover to four preconnected sets. Both directions together yield at most eight components. Alexander duality on the sphere bounding the solid overlap gives at most seven for the first Betti number of the boundary trace.

[Lean upper bound for the fixed triple](../../CubeRegions/Four/BaseRanks.lean) · [Exact incidence computation](../../CubeRegions/Four/Incidence.lean)
