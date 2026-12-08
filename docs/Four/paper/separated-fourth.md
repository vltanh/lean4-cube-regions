# A fourth cube separated from the center of a maximal triple

Fix either the Escher triple or the golden triple of centered cubes of half-side one. Let $X$ have arbitrary position, orientation and side length. If the common center $0$ is outside $X$ or belongs to its boundary, then adjoining $X$ gives at most **177** regions for the Escher triple and at most **183** for the golden triple.

## A halfspace estimate including tangency

Let $G$ be the edge graph of a centrally symmetric three-dimensional polytope centered at the origin. Let $e$ be its edge count and $H$ the greatest number of its edges crossed by a plane through the origin avoiding all vertices. If a convex body $X$ lies in a closed halfspace whose boundary contains the origin, then
$$
 c(G\cap\partial X)\le e+H.
$$
Choose a normal whose nonnegative side contains $X$. Record signs of the two endpoints of each edge. Write $a,b,c,d$ for the counts of edges of types $++,+-,+0,00$. Central symmetry gives $a$ edges of type $--$ and $c$ of type $-0$. Any segment cuts a convex boundary in at most two connected pieces. A $--$ edge misses $X$; a $-0$ edge contributes at most its endpoint; and on a $00$ edge the entire intersection with $X$ is a single convex set contained in its boundary. Summing the resulting contributions gives $2a+2b+3c+d=e+b+c$. For two small, opposite generic perturbations of the normal, the $b$ strict crossings persist and the $2c$ edges with one zero endpoint have $c$ crossings on average. Therefore $b+c\le H$.

A generic central section of a polytope with at most twelve facets is a polygon with at most twelve edges, so $H\le12$ always. For a maximal cube pair its whole common solid has all twelve facets, and every edge lies in the common boundary trace: otherwise an edge of one cube enters the other cube's interior. Thus the lemma applies to each of the three base pairs.

## Golden pairs

Each golden pair shares two opposite corners. At each such corner all six input facet planes are incident facets of the pair intersection. For example, the cross-section by a nearby plane perpendicular to the common diagonal gives two equilateral triangles circumscribed about the same circle, with six distinct tangent lines. At every other vertex degree is at least four, because the two colors of incident facets alternate around its link. With twelve facets, Euler gives $V=e-10$; the degree sum gives $2e\ge4V+4$, or $e\le18$. The triple trace involving $X$ and that pair therefore has at most 30 components, for each of the three golden pairs.

## Escher pairs

For each Escher pair one can permute coordinates to write the closed intersection as
$$
 |x|,|y|\le1,\qquad |x|+|z|,\ |y|+|z|\le\sqrt2 .
$$
At $|z|\le t=\sqrt2-1$, the horizontal section is the square $[-1,1]^2$. For $t\le |z|\le\sqrt2$ it is the square with half-side $\sqrt2-|z|$. The graph has two square rings at heights $\pm t$, the four vertical edges between them, and an apex joined to each of the four corners of its ring at each end. In particular $e=20$.

Take a generic central plane with its normal pointing positively at the upper apex. Let $k$ be the number of negative vertices on the upper square. Opposite horizontal corners there have positive sign sum, so $k\le2$. For $k>0$ the negative corners form a single consecutive block. The two rings therefore contribute either zero or four crossings in total. The two apex fans contribute $2k$, and the four vertical edges contribute $4-2k$: beneath a negative top vertex the bottom vertex is negative, and the antipodal vertical edge has both endpoints positive. Every remaining vertical edge has endpoints of opposite signs. Thus $H\le8$ and each triple containing $X$ and a base pair has at most 28 trace components.

The hypothesis on $X$ supplies a separating or supporting plane through zero. Its center differs from the base center, so each of its three pair ranks with the base cubes is at most nine by the maximal-pair rigidity and rank gap. The three fixed pair ranks are eleven and the base triple has at most 32 trace components. Substituting the positive caps in the four-body bound gives $1+33+27+32+3\cdot30=183$ for the golden triple and $1+33+27+32+3\cdot28=177$ for the Escher triple.
