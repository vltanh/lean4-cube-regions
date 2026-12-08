# Four cubes with regular pairs

For four closed solid cubes of arbitrary positive side lengths, write $S_i$ for their boundaries and $R$ for the number of bounded connected components of the complement of their union. No assumptions on the four centers or orientations are imposed. The statements below also hold for full-dimensional bounded convex 3-polytopes with at most six facets apiece.

A pair is **regular** here if its facet planes are all distinct between the two bodies and its two closed edge skeletons are disjoint. The edge skeleton includes all vertices. These are sufficient conditions that can be tested on a specified pair. Call every other pair **exceptional**. On the four body labels, let $g$ be the number of regular pairs and $c$ the number of connected components of the graph of exceptional pairs, counting isolated labels. Then

$$
R \le 195-9g+4(c-1).
$$

In particular, **six regular pairs give at most 153 regions**. One regular pair gives at most 186. Two or more regular pairs give at most 177. Thus any arrangement with at least 183 bounded regions has at least five pairs with either a shared facet plane or an edge–edge contact. A record above 186 would require all six pairs to be exceptional. This narrows the configurations in which to search for the unrestricted maximum.

## The trace of a regular pair

Put $E=S_A\cap S_B$ and $K=A\cap B$. Write $b_i$ for rational Betti numbers. If the solid interiors are disjoint, $E=K$ is convex or empty. Under regularity $K$ cannot be two-dimensional, since an open planar patch on both boundaries requires a shared facet plane. Hence this trace is empty, a point or a single line segment.

If the interiors intersect, $K$ is a convex 3-polytope with at most 12 facets and at most 20 vertices. The latter bound follows from Euler's formula and $3V\le2E_{\rm edges}$. Active inequalities are constant on the relative interior of a face. Intersecting two distinct input facet planes gives at most a line, so the entire trace is a subcomplex of the edge skeleton of $K$. This argument includes input inequalities that become redundant in the intersection.

At every point of the trace, at least one original body has the point in the relative interior of a facet. In a sufficiently small neighborhood around this point, its boundary is its facet plane. If that plane cuts the interior of the other body, its intersection with the other boundary is the perimeter of a convex plane polygon. If it supports the other body, the intersection is a point or segment, by the assumption on shared planes. The trace graph therefore has maximum degree two. Each cyclic component contains at least three vertices, since edges are straight segments with no parallel edges between a given pair of vertices. All components are isolated vertices, paths, or simple polygonal cycles. Giving a segment its two endpoints and a singleton one formal vertex handles the lower-dimensional cases with the same budget $V\le20$. Consequently $b_1(E)\le6$.

The regular-pair bound 6 is sharp even for concentric cubes of different sizes. Take $A=[-1,1]^3$, let $M=(2/3)\mathbf1\mathbf1^{\mathsf T}-I$, and let $B=\{x:\|Mx\|_\infty\le3/2\}$. The matrix is a half-turn: $M^2=I$ and its eigenvalues are $1,-1,-1$. Each of the six signed rows has maximum $5/3$ at a different corner of $A$. On its cutting plane, the deficit from that maximum is $1/6$. Since each absolute row entry is at least $1/3$, all points of the cap in $A$ are within sup-distance $1/2$ of the maximizing corner. The six closed caps are disjoint. Each plane cuts the three incident box edges before their other endpoints and gives a triangular section. Thus $E$ consists of the six perimeters. No edge of $B$ meets $A$, since this would require two truncating planes at the same point, and none of these planes is a coordinate plane.

## Adding a regular trace

Order the four boundaries and add them successively. On the new boundary $S$, assemble its traces $S\cap S_i$ with the previous boundaries one at a time. Suppose a regular trace $E=S\cap S_i$ follows a union $U$ of $k$ earlier traces on $S$, and put $J=E\cap U$. Here $k=1$ or $2$. Let $u$ be the number of *cyclic* components of $E$ disjoint from $U$.

The Mayer–Vietoris sequence of this union yields

$$
 b_1(U\cup E)\le b_1(U)+c(J)+u,
$$

where $c(\varnothing)=0$. Indeed, in the ordinary sequence the map from $H_0(J)$ to $H_0(U)\oplus H_0(E)$ has rank at least the number of cyclic components of $E$ meeting $J$: choose one point from $J$ on each such component and project its class to $H_0(E)$. The resulting classes are independent. Since $b_1(E)$ equals the number of cycles, this gives the inequality, also when $J$ is empty. All spaces involved are finite polyhedra and admit compatible triangulations.

Every triple of boundaries has at most 32 common components. To recall why, at a common point choose one incident facet from each body. Their three supporting planes cut a face of the common solid intersection which contains that point and lies entirely on the three boundaries. The face contains a vertex, so every component includes a vertex of the common solid. Its at most 18 halfspaces give at most 32 vertices when it is three-dimensional, at most 18 if it is planar, and at most two in lower dimensions. The union of $k$ triple sets therefore gives $c(J)\le32k$.

There is a second bound involving $u$. Discard the $u$ cycles of $E$ avoiding $U$; at most $20-3u$ vertices remain. In the remaining path and cycle components, the number of edges is at most the number of vertices in those components. Count one additional piece for each isolated vertex; the total number of pieces is still at most $20-3u$. Every straight closed edge meets the boundary of a convex body in at most two connected pieces. If the line passes through the body's interior, only endpoints of the line section can belong to the boundary. Otherwise its entire intersection is convex and lies in the boundary. Intersecting with the finite edge preserves this bound, including a collinear boundary segment. Each isolated vertex contributes at most one piece per additional body. Since $E\cap(S\cap S_j)=E\cap S_j$, it follows that

$$
 c(J)\le\min\{32k,\;2k(20-3u)\}.
$$

In particular $c(J)+u\le32k+1$. For $u\le1$ the first estimate suffices. For $u\ge2$, the second gives $40k-(6k-1)u\le28k+2\le32k+1$.

## Assembly and the choice of order

By Alexander duality on the one-point compactification, $R=b_2(S_1\cup\cdots\cup S_4)$. A new boundary sphere increases the upper estimate by at most one plus the first Betti number of its union of traces on the previous boundaries. The first trace on a new sphere contributes at most 11 by the two-body estimate, improved to 6 when regular. The general two-body estimate follows from Alexander duality on the sphere bounding the solid intersection: off the common trace this sphere is covered by at most twelve convex facet patches. With disjoint interiors the trace is convex or empty.

A subsequent trace with $k$ predecessors generally adds at most $11+32k-1$, by reduced Mayer–Vietoris and the triple bound. This estimate includes an empty intersection since $k\ge1$. A regular trace instead adds at most $32k+1$, by the preceding argument. There are three first traces, two subsequent traces with $k=1$, and one with $k=2$. The baseline is

$$
 4+3\cdot 11+2(11+32-1)+(11+64-1)=195.
$$

A regular first trace saves 5 and a regular subsequent trace saves 9. The three pairs used as first traces can be any spanning tree on the four labels: root the tree and order every parent before its children, using the parent trace first when a child is added. A tree can be chosen with exactly $c-1$ regular pairs by first spanning each exceptional component internally and then linking those components. This gives $R\le195-9g+4(c-1)$. In particular, any two distinct pairs can be kept outside a spanning tree because deleting them from $K_4$ leaves a connected graph; two regular pairs therefore save at least 18.

## Counting branching contacts without a shared plane

A quantitative variant applies when there is no shared facet plane between any two bodies, even when their edge skeletons meet. For the full-dimensional intersection polytope of a pair, regard its boundary trace as the same straight-line subgraph as above. Let $B_{ij}$ count vertices of this graph whose trace degree $d(v)$ is at least three, and let $s_{ij}=\sum_{d(v)\ge3} d(v)$. Use zero for empty or lower-dimensional solid intersections. Every vertex counted by $B_{ij}$ lies on both original edge skeletons, by the same local facet-plane argument.

Writing $\beta_{ij}=b_1(S_i\cap S_j)$, one has

$$
 3\beta_{ij}\le20+\tfrac12 s_{ij}.
$$

For each component that has a cycle, its rank is $1+\tfrac12\sum_v(d(v)-2)$. It has at least three vertices. Summing and dropping negative contributions gives $3\beta_{ij}\le V(K)+\tfrac32\sum_{d(v)\ge3}(d(v)-2)$. If $D(v)$ is the full polytope vertex degree, Euler gives $V(K)=2F(K)-4-\sum_v(D(v)-3)$. Since $D(v)\ge d(v)$ and $F(K)\le12$, the claimed inequality follows. At a vertex, $D(v)$ equals the number of incident polytope facets, by the polygonal vertex figure. Each of the two original cubes supplies at most three active facet planes, so $d(v)\le6$. Hence $\beta_{ij}\le6+B_{ij}$. If no corner of either cube lies on an edge of the other, $d(v)\le4$ at a branching contact and $3\beta_{ij}\le20+2B_{ij}$.

The same Mayer–Vietoris count gives $R\le129+\sum_{i<j}\beta_{ij}$ without replacing the pair terms by constants. Thus $R\ge183$ forces at least 18 branching pair contacts across the six pairs, counted separately for each pair. If no cube corner lies on another cube's edge, the lower bound is 21. These numerical contact estimates use the bound of three active planes per original cube corner, so this paragraph concerns actual cubes.
