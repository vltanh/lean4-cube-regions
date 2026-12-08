### Three independently rescaled cubes and a free fourth cube

Take the three oriented cubes B, C, D of the 183-region construction. Their centers coincide, and their half-side lengths may be any positive numbers. A fourth cube may have any center, size and orientation. The maximum over this family is exactly 183. If precisely two of the three half-side lengths agree, the bound is 181. If all three differ, it is 180.

For two of the three cubes of equal size the first Betti number of their common boundary is 7, by the unit pair count and scaling. Consider an unequal pair. Translate and scale space so the smaller cube has center zero and half-side length one. Denote the ratio of the larger half-side length to the smaller by $s>1$.

Number a cube's facets $0,1,2,3,4,5$ in the order $+x,-x,+y,-y,+z,-z$ in its local frame. An entry $(i,j,t)$ specifies the point on the intersection of facets $i,j$ whose remaining local coordinate equals $t$ (in the positive direction of that coordinate). Each row below gives a spanning tree on the six facet labels of the smaller cube. All five points belong to the closed *unit* cube with the other orientation.

| Smaller, other | Five entries $(i,j,t)$ |
|---|---|
| B, C | $(2,4,-7/45),(3,5,7/45),(0,3,9/10),(1,2,-9/10),(2,5,-5/6)$ |
| C, B | $(0,5,-7/45),(1,4,7/45),(0,3,9/10),(0,4,-5/6),(1,2,-9/10)$ |
| B, D | $(0,3,-7/45),(1,2,7/45),(0,2,-5/6),(0,5,9/10),(1,4,-9/10)$ |
| D, B | $(0,2,7/45),(1,3,-7/45),(0,3,-5/6),(0,4,-4/15),(1,5,4/15)$ |
| C, D | $(2,4,-7/45),(3,5,7/45),(0,3,4/15),(1,2,-4/15),(2,5,5/6)$ |
| D, C | $(2,4,7/45),(3,5,-7/45),(0,2,-4/15),(1,3,4/15),(2,5,-5/6)$ |

The table can be checked by multiplying each local vector by the owner frame transpose and then by the other frame. In all 30 entries the maximum absolute output coordinate is exactly one. Dilation by $s>1$ puts the five points strictly inside the other cube. The six smaller-cube facet patches lying inside it therefore form a connected union. Each of the six larger-cube facet patches inside the smaller cube is convex. The boundary of the solid overlap, after removing the common trace, has at most seven components. Spherical Alexander duality gives pair rank at most six.

The three pairs involving the fourth cube contribute at most $3\cdot11$. With $e$ equal-size pairs among B, C, D, the pair-sensitive bound is $129+33+18+e=180+e$. The unit-size record construction realizes equality at $e=3$.
