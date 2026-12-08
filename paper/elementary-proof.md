# An elementary proof of the three-cube maximum

**Theorem.** The surfaces of three cubes of positive side length in Euclidean three-space enclose at most 67 bounded regions. The Escher arrangement attains 67. The argument permits all sizes, orientations and translations, including tangencies and coincident faces.

A region is a connected component of the complement of the three surfaces. Membership in each open cube interior is locally constant in this complement. Hence every region has a single pattern of inside and outside memberships. All regions inside at least one cube are bounded.

## Membership patterns

If a point is outside all three closed cubes, choose one strictly violated halfspace inequality from each. Write their three normal forms as the rows of a linear map $L$ on three-space. If $L$ is singular, its kernel contains a nonzero vector $v$. Otherwise take $v=L^{-1}(1,1,1)$. In either case all three forms are nondecreasing along the ray in direction $v$. The entire ray stays outside all three cubes, so the region is unbounded.

Every pattern with at least one inside membership is covered by convex sets. For each outside membership choose one of the six strict violations. Intersect the selected open halfspaces and inside cube interiors. Each nonempty intersection lies in one region, and every point of the pattern lies in such an intersection. This already bounds the number of bounded regions by $3\cdot6^2+3\cdot6+1=127$. For any specified pair of inside memberships there are at most six regions, and the common interior gives at most one. It remains to improve the bound for each specified single inside membership from 36 to 16.

## Inside one cube

Use the coordinates of the inside cube $A$ and let $H=[-r,r]^3$ be a closed, concentric cube strictly inside it. Write $B,C$ for the other two closed solids. The following count bounds the number of components of $H\setminus (B\cup C)$ by 16.

**Every component reaches a box edge.** For $x\in H\setminus (B\cup C)$, take normal forms $f,g$ of one inequality violated at $x$ for each obstacle, with increasing values directed outside. Maximize $g$ on the compact polytope $H\cap\{f\ge f(x)\}$ and choose a vertex $y$ of its maximizing face. This is a vertex of the clipped box. If two coordinates of $y$ lay strictly between their endpoints, there would be a nonzero direction supported on those two coordinates in the kernel of $f$. A short segment through $y$ in that direction would stay in the clipped box, contradicting extremality. Thus $y$ is on a box edge. Both chosen inequalities are strictly violated along $[x,y]$.

**Two types of edge witnesses suffice.** Each obstacle cuts an edge in an interval, possibly empty or a point. Each component remaining on that edge either connects to a free endpoint or lies between two obstructed portions. There is at most one such middle gap per edge, since there are only two obstacle intervals. Let $M$ be the edges with a middle gap. A middle gap requires both obstacles to meet its edge. Its edge also has no endpoint in both obstacles, since two intervals sharing an endpoint have interval union. Thus every component of the box complement is represented by a free corner or by a middle gap.

**A forest for each obstacle.** Let $V_B$ be the box corners outside $B$. We construct a forest $F_B$ of box edges outside $B$ on those corners with $|V_B|\le |F_B|+6$. Order the six inequalities of $B$. Each corner outside $B$ chooses its first violated inequality. For each inequality fix a maximizing corner by choosing the better sign in each coordinate, with a fixed choice at ties. Unless the corner equals the chosen maximizer of its inequality, flip one differing coordinate toward that maximizer. Its linear form cannot decrease, so the entire chosen edge remains outside $B$. At the next corner the index of the first violated inequality either decreases, or stays fixed while the number of coordinates differing from its maximizer decreases. This gives an acyclic orientation with one outgoing edge at each non-root corner. There is at most one root per inequality. The same construction gives $V_C,F_C$.

**Counting corners and gaps.** The forest $F_B\cap F_C$ on $V_B\cap V_C$ lies entirely in the box complement. Its free corners therefore represent at most $|V_B\cap V_C|-|F_B\cap F_C|$ different components. Let $I$ be the corners inside both closed obstacles. Orient the four edges of each of the two opposite square faces in a cycle. The outgoing edges assign a distinct incident edge to each of the eight corners.

No edge assigned to $I$ can lie in either forest or in $M$. The two forests are also disjoint from $M$, since a middle gap requires both obstacles. Consequently

$$
 |M|\le12-|F_B\cup F_C|-|I|.
$$

Since $|I|=8-|V_B\cup V_C|$, the number of components is at most

$$
 |V_B\cap V_C|-|F_B\cap F_C|+|M|
 \le 12-8+(|V_B|-|F_B|)+(|V_C|-|F_C|)\le16.
$$

If 17 distinct regions lay inside $A$ alone, choose one point from each. Some $H$ strictly inside $A$ contains all 17 points. Paths or connected subsets of its complement also lie in the same membership pattern of the original arrangement. The 17 points must therefore fall in 17 distinct components of that box complement, contrary to the count.

There are three single-inside patterns and three double-inside patterns. Together with the common interior they give $3\cdot16+3\cdot6+1=67$. For attainment, take three copies of $[-1,1]^3$ and rotate one by $45^\circ$ about each coordinate axis. The 67 witnesses and their separation into components are given in the manuscript. This is the classical Escher compound documented by Hoeflin, Hart, and MathWorld. [Construction and rational witnesses](three-cube.pdf) · [MathWorld](https://mathworld.wolfram.com/Cube3-Compound.html)

## Extension to convex 3-polytopes

The edge count has a paper extension. Suppose the three bounded full-dimensional convex polytopes have $f_A,f_B,f_C$ facets and put $s=f_A+f_B+f_C$. In a smaller homothetic copy of $A$, a vertex of a one-halfspace clipping lies on an original edge or at an original vertex. Indeed any face of dimension at least two has a tangent direction in the kernel of the clipping form at every point of its relative interior.

For any single violated inequality, all violating vertices are connected by edges in its open halfspace. To see this, perturb the linear objective to separate the finitely many vertex values while preserving their strict order whenever the original values differ. From any vertex below the unique perturbed maximum, an incident edge increases the perturbed objective, because incident edge directions generate the feasible tangent cone. Along these steps the original objective is nondecreasing. Thus the graph outside $B$ has at most $f_B$ components and has a spanning forest with $|V_B|-|F_B|\le f_B$. The corresponding bound for $C$ is $f_C$.

Every vertex of the graph of a 3-polytope has degree at least three. Any set of $k$ vertices is therefore incident with at least $3k/2$ distinct edges. Hall's theorem assigns each vertex a distinct incident edge as required above. Writing $E,V$ for the edge and vertex counts of $A$, the same calculation bounds its single-inside regions by $E-V+f_B+f_C=s-2$ using Euler's formula. For each double-inside pattern, the outside polytope contributes its number of facets. The total bound is $3(s-2)+s+1=4s-5$. This gives 67 for three polytopes with at most six facets each. The cube-specific Lean argument uses the eight explicit corners and twelve explicit edges.

## A separate vertex bound in dimension three

For the common-solid argument in the manuscript, the sharp vertex estimate also has a proof using linear functionals. Let $K\subset\mathbb R^3$ be an intersection of $m$ closed halfspaces. At an extreme point $v$, the normals of the active inequalities span the dual space. Otherwise they annihilate a nonzero direction. Both short steps along that direction preserve the active equalities and all finitely many inactive strict inequalities, contradicting extremality. Thus three independent active planes uniquely determine $v$, so the vertex set is finite.

Choose a height functional $L$ taking distinct values on all vertices. This is possible since each unwanted equality excludes a proper linear subspace of the dual. Give each defining plane one slot for the minimum height and one for the maximum height among vertices on that plane. Each slot has at most one occupant. To see that every vertex occupies a slot, write $L=c_1n_1+c_2n_2+c_3n_3$ in a basis of active normals at that vertex, oriented so that $n_j(y-v)\le0$ on $K$. Two coefficients share a weak sign. On the plane of the remaining normal its contribution vanishes, so $L(y-v)$ has a fixed weak sign there. Thus $v$ attains an extremum on that plane.

With at least two vertices, the global height minimum and maximum are distinct. Each occupies at least three slots because three distinct active planes pass through it. Counting gives $V+4\le2m$ and hence $V\le32$ for $m\le18$. Empty, singleton and lower-dimensional intersections are included. No position or transversality assumption enters either argument.
