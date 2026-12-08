# Gaps in the possible pair ranks

For arbitrary Euclidean cubes the rank $b_1(\partial A\cap\partial B)$ belongs to $\{0,1,\ldots,9,11\}$. If the cubes have the same center, the rank belongs to $\{0,1,\ldots,7,11\}$. In particular a pair of rank 10 cannot occur, regardless of translations and scale.

We use the notation for caps, corners $\pm u,\pm p_i$, the matrix $M=(m_{ij})$, and axial offsets $s$ from the [maximal-pair proof](maximal-pair-rigidity.md). A property used several times below holds if only the six patches on $A$ are nonempty and pairwise disjoint. Namely each cap has a marked maximizing corner, and any point of $B$ strictly in one cap satisfies the other five inequalities strictly. Thus the normalization $m_{ii}\le0$, $m_{ij}>0$ for $i\ne j$ still holds. For the strict off-diagonal inequalities one only needs to compare the values at the endpoints $p_i,-p_j$ of the edge in direction $e_k$. The endpoints strictly violate different inequalities, so both relevant coefficients are nonzero.

## Excluding rank ten

If there were eleven complement patches after taking connected components, there would be exactly one lost facet or one merger. Indeed each of the twelve sets $F\cap\operatorname{int}B$ and its reversed counterpart is convex, and components are counted within each direction separately. The patches are relatively closed in their union in each direction, so the connected components are exactly those of the finite intersection graph. If one patch is empty, the other eleven are disjoint. If all twelve are nonempty, a single component joins exactly two patches, necessarily adjacent facets of the same cube. Label the cubes so the six patches on $A$ are nonempty and disjoint. At most one original edge of $B$ can meet $\operatorname{int}A$. Call such an edge defective. Two different original edges give different adjacent pairs of facets, so two defects would cost at least two components.

The six marked corners form three antipodal pairs of edges on the cycle between the $p_i$ and the $-p_j$, $i\ne j$. At least two opposite edge pairs are free of any defect. Their cap transitions on both edges are exact, by the open-edge argument of the maximal-pair proof. The two resulting equations $m_{jk}s_i=m_{ik}s_j$ involve two different unordered pairs of indices $i,j$. Since all coefficients are positive, these imply $s=0$ or that all three offsets have the same strict sign. After simultaneous central reflection we may assume they are positive in the latter case; the geometric hypotheses and the matrix do not change.

Put $z=Mu$. At the two remaining corners, in original and reflected coordinates, the vectors relative to the center of $A$ are $z-s$ and $z+s$. Every entry of each vector is strictly greater than $-r$. If its $i$th entry were at most $-r$, going to $p_j$ for $j\ne i$ would decrease that entry by $2m_{ij}>0$; the new corner already strictly violates positive face $j$. The reflected argument applies at $-u$. Neither corner lies in the interior of $A$, since all three incident edges would be defective.

Consequently the maximum coordinate of $z-s$ is at least $r$. If it equals $r$, exactly one coordinate $m$ can attain $r$: the larger vector $z+s$ cannot violate two facets. Along either edge from $u$ to $p_i$, $i\ne m$, coordinate $m$ initially decreases by the positive slope $m_{mi}$, while the other coordinates stay strictly inside their bounds for a short distance. This makes two distinct edges defective. We conclude that the maximum of $z-s$ is strictly greater than $r$, attained at a unique index $m$. Then $z+s$ strictly violates the same face, by componentwise strict increase and cap disjointness.

For each $i\ne m$, the edges $u$ to $p_i$ and $-u$ to $-p_i$ therefore transition between opposite copies of the same two face labels. At least one of these two opposite edge pairs is entirely nondefective. Write the common contacts as $u-t e_i$ on the first edge and, after negating, $u-t' e_i$ on the other. For both $j=m$ and $j=i$ this gives
$$
 z_j-m_{ji}t=r+s_j,\qquad z_j-m_{ji}t'=r-s_j.
$$
It follows that $m_{mi}s_i=m_{ii}s_m$. Its left side is positive and its right side is nonpositive, a contradiction. Thus $s=0$. Central reflection then pairs every absent patch with its distinct opposite and every defective edge with its distinct opposite. This rules out both ways to lose exactly one component.

## Concentric cubes of the same size

A common edge direction already gives rank at most seven by the prism argument. Otherwise every one of the twelve patches is nonempty: the center of each face of one cube is strictly inside the other, because its unit displacement from the common center is parallel to none of the other cube's frame axes. Within a directional cover of six facets, getting exactly five components would require just one adjacent pair to merge, which antipodal reflection rules out. Thus each direction has six components or at most four.

Suppose the cover on $A$ has six components. All six of its patches are disjoint, so normalize the cube frames as before with $r=1$, $s=0$. On the edge $p_i$ to $-p_j$, the negative $j$ cap and the positive $i$ cap cannot overlap. Their threshold values along $e_k$ therefore give
$$
 m_{jk}(d_i+m_{ij})+m_{ik}(d_j+m_{ji}) \le m_{ik}+m_{jk}.
$$
By the quaternion expansion in the rigidity proof, this says $4w(x_i-x_j)\le0$ for each cyclic triple. Their sum is zero, so either $w=0$ or $x_1=x_2=x_3$. In the former case $M$ is an orthogonal involution, so it interchanges the two cubes. In the latter case the rotation fixes their common body-diagonal line in the direction $(1,1,1)$. A coordinate transposition $J$ conjugates it to its inverse, since $J$ fixes this axis and reverses orientation. Thus $MJ$ interchanges the two cubes as well. The reversed cover also has six components. Either both directions contribute six, giving rank 11, or both contribute at most four, giving rank at most seven.

## Concentric cubes of different sizes

In this case rank 9 is impossible as well. Central symmetry rules out five components in either directional cover. Thus rank 9 would require $c(U_A)=6$, $c(U_B)=4$ after interchanging the names. All patches on $A$ are nonempty and disjoint. At most two patches on $B$ can be empty and, if any are empty, there are exactly two and all remaining patches are disjoint. If none are empty, the intersection graph on the six $B$ facets has four components. An antipodally fixed component must have even size. No two opposite facets meet, so such a component would use at least four facets, leaving at most three components overall. Consequently its four components comprise two antipodal pairs, of sizes $2,2,1,1$. The only defective edges are the two antipodal edges joining the paired facets. In all cases at most one antipodal pair of $B$ edges can enter $\operatorname{int} A$.

Use the same normalization, now with $s=0$. The nonnegative cap gaps on the three cyclic edges give
$$
(r-1)(m_{ik}+m_{jk})\ge4w(x_i-x_j).
$$
Summation yields $r\ge1$, hence $r>1$ by the assumption on sizes. If all six marked edges avoided $\operatorname{int} A$, these three inequalities would be equalities, implying $r=1$. Thus exactly one antipodal pair on the marked hexagon is defective. In particular all six edges incident to $u$ and $-u$ avoid the interior.

In a cyclic order the other two hex-edge equations give $w(x_i-x_j)>0$. Choose the common sign of the quaternion so $x_1,x_2,x_3$ are all positive. A cyclic permutation puts the two good pairs at $(1,2)$ and $(2,3)$. Hence either $w>0$ with $x_1>x_2>x_3$, or $w<0$ with $x_1<x_2<x_3$. Simultaneously swapping labels 1 and 3 in both frames conjugates $M$ by the corresponding coordinate transposition. Taking the new quaternion to be $(-w,x_3,x_2,x_1)$ reduces the second case to the first, preserving both good unordered pairs. Assume $w>0$ and $x_1>x_2>x_3$.

Put $Z=Mu$. Its entries exceed $-r$ by the neighbor argument above. If its maximum were $r$, then every coordinate would equal $r$: otherwise along an edge flipping an index below the maximum all maximizers decrease, so the edge would enter $\operatorname{int} A$. Three equal entries $r$ are impossible since $\|Mu\|^2=3$ and $r>1$. Therefore $u$ strictly violates a unique positive facet $m$. For each $i\ne m$, the nondefective edge $u-t e_i$ gives an exact transition between facets $m,i$. Eliminating $t$ gives
$$
(r-1)(m_{mi}-m_{ii})=m_{mi}(Z_i-1)-m_{ii}(Z_m-1).
$$
Sum over the two $i\ne m$. Direct expansion in the unit quaternion shows that the sum on the right is $-4w(x_{m+1}-x_{m+2})$, with cyclic indices. For example when $m=1$ the two terms respectively factor as $-2(x_2-x_3)(w+x_1-x_2-x_3)$ and $2(x_2-x_3)(-w+x_1-x_2-x_3)$. Both left-hand terms are positive. The strict ordering therefore forces $m=2$. On the other hand, with $T=x_1+x_2+x_3$ the diagonal-coordinate formula is
$$
 Z_i=2w^2-1+2Tx_i+2w(x_{i+1}-x_{i+2}).
$$
It gives $Z_1>Z_2$, contradicting the unique violated coordinate $m=2$. This proves that different-size concentric pairs have rank at most eight.

Rank 8 is impossible for different-size concentric cubes, too. Its directional counts would be six and three, since five is impossible. All six $B$ patches must be active. An antipodal pair of missing facets would leave four active facets, among which exactly one merger is impossible by antipodality. Four or more missing facets leave at most two components. Among three components some component must be invariant under central reflection. Such a component contains both signs of at least two facet axes, since opposite facets cannot meet one another. Consequently there is exactly one component of four facets, and the remaining two opposite facets are singletons. On the four facets the possible adjacency graph is a square. Its edges occur in antipodal pairs, and selecting only one such pair leaves it disconnected. All four edges occur. The four defective edges of $B$ are therefore parallel, in the direction of the remaining facet axis.

Exactly one opposite pair of edges on the marked hexagon is parallel to this direction. The other two cyclic equations are equalities, and $r>1$ as above. Use the same normalization $w>0$, $x_1>x_2>x_3>0$. The defective hex edges connect the pair of coordinate labels $3,1$, so the common direction of all defective $B$ edges is $e_2$.

Using the formula for $Z$, its largest coordinate is $Z_1$. We already have $Z_1>Z_2$, and
$$
 Z_1-Z_3=2T(x_1-x_3)+2w(2x_2-x_1-x_3)>0.
$$
Indeed $|2x_2-x_1-x_3|<x_1-x_3$ and $T>w$ since $w^2+x_1^2\le1/2$ by $m_{11}\le0$. If $Z_1<r$, every edge incident to $u$ is defective. If $Z_1=r$, the two edges in directions $e_2,e_3$ are defective because the other coordinates are strictly inside their bounds. Both cases contradict parallelism. Thus $u$ strictly violates positive facet 1. The edge $u-t e_3$ is nondefective. Its common contact with facets 1 and 3 gives
$$
 (r-1)(m_{13}-m_{33})=2(x_2-x_3)(-w+x_1-x_2-x_3).
$$
The left side is positive. The right side is negative since $m_{11}\le0$ implies $x_1^2+w^2\le x_2^2+x_3^2$ and hence $x_1<x_2+x_3$. This contradiction proves the improved cap of seven.

As a consequence **every four-cube concentric arrangement with at least two different side lengths has at most 183 regions**. At least three of its six pair ranks are at most seven, giving $R\le129+3\cdot11+3\cdot7=183$. Size multiplicities $2+2$, $2+1+1$ and $1+1+1+1$ give 179, 175 and 171, respectively.
