# A four-cycle containing an edge-midpoint contact

Suppose the four maximal pairs form a cycle. Mark each of its edges with a common body-diagonal line (B) or edge-midpoint line (E) from maximal-pair rigidity. The two other pairs have rank at most seven by the concentric equal-size rank gap. If either has rank at most three, the arrangement has at most $129+44+7+3=183$ bounded regions.

Suppose some mark is E. If both kinds occur, some two consecutive marks have different types. If all marks are E and some two consecutive lines coincide, three cubes share a common edge-midpoint line. At the two antipodal midpoints their intersection has two active facets from each cube. If some adjacent lines are distinct and not perpendicular, take that pair. In the remaining all-E case, all consecutive lines are perpendicular. Writing them in cyclic order $l_1,l_2,l_3,l_4$, either $l_1=l_3$ or both $l_2$ and $l_4$ are the unique common perpendicular of $l_1,l_3$. In either event all four cubes share an edge-midpoint line. For any triple sharing a line of E midpoints, the triple intersection body has two vertices of degree at least six when no plane is shared. Its number of vertices is at most $2F-4-2(6-3)\le26$ by Euler's formula. When a face plane is shared, the two antipodal duplicates give $F\le16$ and at most 28 vertices. Each component of the triple boundary intersection contains a vertex. The resulting saving of four from 32 suffices.

For the remaining wedges let $A$ be the common cube and $B,D$ its two neighbors. Take $A$ to be the coordinate cube. Write $B=R_u(t)A$ and $D=R_z(s)A$ using the Rodrigues matrix of the [one-parameter triangle calculation](triangle-with-fourth.md). Up to a coordinate symmetry and changes of signs of the *unoriented* marked lines, it suffices to take $u=(0,1,1)$ and
$$
 z=(1,0,1),\quad (1,1,-1),\quad (1,1,1)
$$
in that order for the rows below. This uses only the single cube $A$: no second cube is inferred from a pair of line images. Write $n=u\cdot u=2$, $m=z\cdot z$. For an E axis the parameter interval is $[1/2,1]$, for B it is $[-1/3,1/3]$ with zero omitted. All admissible twist signs are represented because a half-turn about an E axis and a third-turn about a B axis are cube symmetries.

### The pair strata used in the calculation

Put $q=(a,b,c,d)$. Let $H$ consist of the 24 raw integer vectors with entries $0,1,-1$, with respectively 1, 2 or 4 nonzero entries and first nonzero entry positive. On any open sign stratum of the forms $q\cdot h$ for $h\in H$, the rank of the centered congruent pair is constant. Here and below the quaternion may have arbitrary positive norm.

The proof uses the colored convex hull of the twelve signed face normals, including its nonsimple faces. The off-mirror rank is two. Both the proof of constancy and the exact table for the fifteen face types are given separately. [Pair ranks on the quaternion mirrors](pair-mirrors.md)

### Verifiable one-variable test

The relative quaternion for $B,D$ is proportional to
$$
 Q(t,s)=(1+ts\,u\cdot z,\ sz-tu-ts\,u\times z).
$$
For each $w\in H$ form $w\cdot Q=a+bt+cs+dts$. Take distinct coefficient 4-tuples up to nonzero scalar (24 in each row). None is identically zero. If $ad\ne bc$, substitute $s=-(a+bt)/(c+dt)$, omitting poles. Otherwise use the union of the horizontal and vertical lines of this equation: the horizontal line has $s=-a/c$ if $c\ne0$, or $s=-b/d$ if $d\ne0$; the vertical line has $t=-a/b$ if $b\ne0$, or $t=-c/d$ if $d\ne0$. Include only lines that satisfy the equation identically; an inconsistent nonzero constant equation contributes none. Use the varying coordinate as $x$. Denote the two parameters by ratios $T_1/T_0,S_1/S_0$ of affine polynomials in $x$ (for instance $T_1=x,T_0=1$ on a nonvertical branch).

Compute the columns of the frames $B_i=B_i'/N_B$ and $D_i=D_i'/N_D$, where $N_B=T_0^2+nT_1^2$ and
$$
 B_i'=(T_0^2-nT_1^2)e_i+2T_0T_1(u\times e_i)+2T_1^2u(u\cdot e_i)
$$
and similarly for $D$. On each branch split the natural interval of its varying coordinate at the zeros of the following nonzero polynomials, including its endpoints separately.

1. Include numerators/denominators of both parameters, and equality with both endpoints of their respective intervals. Include all $w\cdot (T_0 S_0 Q)$, for $w\in H$.
2. For every entry $v$ of $B'$ include $N_B\pm v$, and likewise for $D'$. For each of the twelve coordinate cube edges $p+\lambda e_k$ ($p_k=0$, $p_i,p_j=\pm1$) and signed facet $\epsilon B_f$, set $P=\epsilon N_B-p\cdot B_f'$, $U=e_k\cdot B_f'$. If $U$ is not identically zero include $U$ and $U\pm P$.

All these polynomials have degree at most two. Test each root and each intervening interval including the natural endpoints. Exclude poles, parameters outside their intervals, and zero parameters. Evaluate the outer-pair rank directly with the six-facet patch graph of the [one-parameter triangle calculation](triangle-with-fourth.md), using $B'^\mathsf T D'$ and $N_BN_D$ in place of $P,N$. It is constant on each retained open interval by the mirror-stratum argument. A coincident outer pair is recorded separately.

For rank seven, try all $(p,k,P,U)$ with $U\ne0$, $U^2-P^2\ge0$, and put $X=p+(P/U)e_k$. For each signed facet $(f,\epsilon)$ of $B$, test
$$
 U(\epsilon N_B-p\cdot B_f')-P(e_k\cdot B_f')=0
$$
and similarly for facets of $D$. Accept if at least two different facet axes are equalities in each cube. For an open interval require the tested equalities to be polynomial identities on the whole branch. The cuts in step 2 guarantee the accepted bound $|P/U|\le1$ throughout that interval. At an isolated root, evaluate the equality at the root instead. Since $|X|^2=2+(P/U)^2\le3$, the two active signed facets in each cube automatically place $X$ inside its third slab.

| $u\cdot z$ and types | Samples | Coincident | Rank 3 | Rank 7 | Rank 11 | Rank 7 with such $X$ |
|---|---:|---:|---:|---:|---:|---:|
| 1, E/E | 26 | 9 | 3 | 14 | 0 | 14 |
| 0, E/B | 54 | 18 | 14 | 16 | 6 | 16 |
| 2, E/B | 30 | 0 | 16 | 14 | 0 | 14 |

Distinct mirror equations are tested separately, so an isolated configuration may contribute more than once. The table uses just rational polynomial addition/multiplication, quadratic root ordering and sign evaluation. The root comparison rule and the graph edge-merger recurrence are those of the [one-parameter triangle calculation](triangle-with-fourth.md). As a short alternative check of the outer ranks, in the canonical closed cone let the four bits record positivity of $a-b-c-d,b-c,c-d,d$. In lexicographic order $0001$ through $1111$, the ranks are $11,11,11,0,7,11,7,0,11,7,7,7,3,3,2$, with 0 denoting identical cubes. One sample for each stratum is obtained by assigning its four differences the bits themselves.

If any two cubes of the triple share a plane, $F\le16$ already gives the required saving. In all remaining rank-seven entries, $X$ and $-X$ are vertices with at least six distinct supporting facets apiece (unit normals guarantee each active plane is a genuine facet; distinct sphere points are exposed vertices of their dual hull). The triple trace therefore has at most 26 components. For rank three the pair bound already suffices, and for rank eleven the four-cycle no longer has exactly four maximal edges. This proves the 183 bound for every cycle with an E mark.
