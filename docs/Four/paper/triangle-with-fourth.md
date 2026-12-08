# Four maximal pairs forming a triangle with a pendant edge

Suppose $AB,AC,BC,AD$ are maximal pairs, and the other two pairs are not maximal. Then the arrangement has at most **183** bounded regions. A common-axis triangle satisfies the [common-corner bound](saturated.md), so take $A$ to have the coordinate frame and $ABC$ to be one of the two nonaxial triangles in the Gram table. The following finite one-variable computation bounds the sum of the two remaining pair ranks by 10. The pair-sensitive bound is then $129+4\cdot11+10=183$.

Use $B,C_1$ from the [golden frame table](saturated.md) for the golden case. For the octahedral case put $w=\sqrt2$ and take the columns of the two frames, multiplied by two, to be
$$
 B:\ (-w,1,1),\ (-w,-1,-1),\ (0,-w,w);
 \qquad C:\ (-w,1,-1),\ (-w,-1,1),\ (0,w,w).
$$
These are representatives with any specified vertex of the triangle serving as $A$: the Gram rows have equal line types and identical off-diagonal products under every permutation, and the surviving sign choices are mirror images. For $AD$ choose a common axis $u$, in raw signed coordinates of squared length $n=2$ or $3$. Independent cube symmetries allow the fourth cube to have frame
$$
 R_s v=\frac{(1-ns^2)v+2s(u\times v)+2s^2u(u\cdot v)}{N},\qquad N=1+ns^2.
$$
For a body diagonal use $-1/3\le s\le1/3$ by the $120^\circ$ cube symmetry. For an edge midpoint use $1/2\le s\le1$: the half-turn symmetry identifies phases modulo $180^\circ$, and the maximal-pair angle restriction is $\arccos(1/3)\le\theta\le\arccos(-1/3)$. Here $s=\tan(\theta/2)/\sqrt n$.

For either of the two pairs $BD,CD$ the facet centers are strictly inside the opposite cube unless the cubes share a facet plane. In the absence of a shared plane, take the graph on the six facets of each cube and join two adjacent facets if their common edge enters the interior of the other cube. Both graph component counts summed, less one, give the pair rank by the facet-cover formula. If the frames share one coordinate-axis line, the common trace consists of two convex polygonal disks joined by eight vertical segments, so its rank is seven. Sharing two coordinate-axis lines makes the cubes identical.

Here are explicit recurrences reproducing the finite arithmetic. For a pair of frames with first cube $F=B$ or $C$, write $P_{ij}=N F_i\cdot R_s e_j$, with $F_i$ its $i$th column. Use $P$ for the facet graph of $F$ and $P^{\mathsf T}$ for the other graph. To test the edge with fixed signed coordinates $x_i=a,x_j=b$ for $a,b\in\{-1,1\}$, let $k$ be the remaining coordinate. Form eight rows $(g,h)$ expressing $g\lambda<h$ for the free coordinate $\lambda$:
$$
 (1,1),\quad (-1,1),\quad
 (\epsilon P_{k f},\ N-\epsilon(aP_{i f}+bP_{j f}))
 \quad(f=1,2,3,\ \epsilon=\pm1).
$$
Keep the edge precisely if all rows with $g=0$ have $h>0$ and all pairs with $g_v<0<g_w$ have $h_v g_w-h_w g_v>0$. These conditions say that the strict lower bounds on $\lambda$ lie below every upper bound.

Split the parameter interval at the real roots of the nonzero polynomials $g,h,h_vg_w-h_wg_v$ for all rows and row pairs in the two facet graphs of both pairs, and of $N\pm P_{ij}$ for the shared-axis check. Every polynomial in this prescription of degree above two is divisible by $N$; this can also be checked by division when forming the rows. Remove that positive factor. The remaining polynomials have degree at most two. Test the endpoints, all roots, and one point in each open interval. Merge the endpoints of every retained graph edge. Discard coincident-cube cases and cases where either remaining pair has rank 11, already treated. In the table each entry gives the number of sample points before discards and the largest sum of the two remaining ranks. A dash means the class is empty.

| Axis $u$ | Octahedral triple | Golden triple |
|---|---:|---:|
| $(0,1,1)$ | 9 / 9 | 63 / 10 |
| $(0,1,-1)$ | 9 / 9 | 63 / 10 |
| $(1,0,1)$ | 49 / 9 | 65 / 10 |
| $(1,0,-1)$ | 49 / 9 | 65 / 10 |
| $(1,1,0)$ | 49 / 9 | 51 / 10 |
| $(1,-1,0)$ | 49 / 9 | 75 / 6 |
| $(1,1,1)$ | 145 / 10 | 69 / – |
| $(1,1,-1)$ | 145 / 10 | 69 / – |
| $(1,-1,1)$ | 145 / 10 | 69 / 6 |
| $(1,-1,-1)$ | 145 / 10 | 69 / 6 |

All signs in this table can be evaluated in the ordered quadratic ground field $K=\mathbb Q(\sqrt2)$ or $\mathbb Q(\sqrt5)$ by rational operations and sign comparisons. For an event at a root $r=(-b\pm\sqrt{b^2-4c})/2$ of $X^2+bX+c$, reduce the polynomial being tested modulo that quadratic to $A X+B$. The sign at $r$ is the sign of $2B-Ab\pm A\sqrt{b^2-4c}$. If the two terms oppose, compare their squares. Repeated roots and linear roots are in $K$. The same test certifies a rational separator strictly between consecutive distinct event roots, so close or coincident events require no numerical tolerance. The within-cell rank is constant because every feasibility and plane-sharing predicate above is sign-invariant.
