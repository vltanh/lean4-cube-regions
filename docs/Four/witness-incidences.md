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
