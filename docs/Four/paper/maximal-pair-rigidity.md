# Rigidity of a maximal pair

Let $A,B$ be arbitrary solid Euclidean cubes. If $b_1(\partial A\cap\partial B)=11$, then the cubes have **the same center and the same side length**. Their relative orientation has one of two forms after signed permutations of their coordinate frames:

1. A rotation about $(1,1,1)$, with angle strictly between $120^\circ$ and $240^\circ$.
2. A half-turn with unit axis $(b,a,a)$, where $0<a\le b\le\sqrt 2\,a$.

The first alternative gives a shared pair of antipodal cube corners. The second gives a shared pair of opposite edge midpoints, since the half-turn sends $(0,1,-1)$ to its negative. Conversely, each normalized orientation in the two families has rank 11. In the first family the two cubes must be distinct.

## Six distinguished corners

The interiors intersect: otherwise the common boundary is convex or empty, of rank zero. Alexander duality on the boundary of the solid overlap gives exactly twelve components of its complement of the common trace. There are just twelve convex facet patches available, six for each input cube, of the form $F\cap\operatorname{int} B$ or the reverse. Thus every patch is nonempty and no two intersect. In particular **no edge of either cube meets the interior of the other**.

For any facet $F$ of $A$ in plane $H$, the open planar section $H\cap\operatorname{int} B$ meets the relative interior of $F$ and avoids all four of its sides. By convexity it lies entirely in the relative interior of $F$. Because $H$ cuts the interior of $B$, taking its relative closure gives $B\cap H\subset F$.

It follows that a point of $B$ strictly beyond one facet of $A$ is strictly inside all the other five supporting halfspaces. To see that it cannot strictly violate two, take the segment from an interior point common to the two cubes. At the second crossing of a supporting plane its first inequality already fails, contrary to $B\cap H\subset F$. Simultaneous first crossings on this segment are impossible inside $B$, since no edge of $A$ enters its interior. If the point were on a second supporting plane, the same inclusion would fail immediately.

Call the part of $B$ strictly beyond a particular facet of $A$ its cap. Each of the six caps is nonempty. If two adjacent corners of $B$ lie in different caps, their connecting edge meets the two corresponding facet planes of $A$ at the same point in the open edge. Indeed every other inequality is strict along the edge, since it is strict at both endpoints. The two strict cap intervals cannot overlap. A gap between their closures would lie in $\operatorname{int} A$, which no edge of $B$ meets.

Use coordinates centered at $B$ and scale its half-side to 1. For each pair of opposite facets of $A$, maximize its positive normal over the corners of $B$. Select a maximizing corner and its antipode for the negative normal. The six chosen corners strictly violate their respective inequalities, so they are distinct, even when a maximizing corner is not unique. The remaining two corners are antipodes. By signing the coordinates of $B$ we may take them to be $u=(1,1,1)$ and $-u$. Write $p_i=u-2e_i$. By ordering and signing the axes of $A$, we may take $p_i$ to be the corner chosen for its $i$th positive facet, for $1\le i\le3$.

## Opposite edge equations force equal size

Write $A=\{x: |(Mx)_i-s_i|\le r,\ 1\le i\le3\}$ with $M=(m_{ij})$ orthogonal and $r>0$. Maximization at $p_i$ gives $m_{ii}\le0$ and $m_{ij}\ge0$ for $i\ne j$. For distinct $i,j,k$, the corners $p_i$ and $-p_j$ are adjacent, joined in direction $e_k$. One strictly violates positive facet $i$, the other negative facet $j$. The transition in these two inequalities forces $m_{ik}>0$ and $m_{jk}>0$. Hence all off-diagonal entries are strictly positive. Also $\det(M)m_{21}=m_{13}m_{32}-m_{12}m_{33}>0$ by the cofactor identity, so $M$ is a rotation.

Let $d_i=-m_{ii}$. On the segment $p_i$ to $-p_j$, we have $x_i=-1$, $x_j=1$, and $x_k=t$. At the common facet intersection,
$$
d_i+m_{ij}+m_{ik}t=r+s_i,\qquad
-m_{ji}-d_j+m_{jk}t=-r+s_j.
$$
On the opposite edge one obtains the same equations with $s$ replaced by $-s$ by negating coordinates first. Eliminating $t$ and then taking the average and difference gives
$$
r(m_{ik}+m_{jk})=m_{jk}(d_i+m_{ij})+m_{ik}(d_j+m_{ji}),
\qquad m_{jk}s_i=m_{ik}s_j. \tag{1}
$$

Use a unit quaternion $(w,x_1,x_2,x_3)$ for $M$. In cyclic order $(i,j,k)$ its entries are $m_{ii}=2(w^2+x_i^2)-1$, $m_{ij}=2(x_i x_j-wx_k)$ and $m_{ji}=2(x_i x_j+wx_k)$. Substitution in the first equation of (1) gives
$$
(r-1)(m_{ik}+m_{jk})=4w(x_i-x_j). \tag{2}
$$
For instance for $(1,2,3)$ expand $m_{23}(d_1+m_{12}-1)+m_{13}(d_2+m_{21}-1)$ and use $w^2+x_1^2+x_2^2+x_3^2=1$. Cycling indices gives the other two formulas. Their right sides sum to zero, and all the coefficients of $r-1$ are positive. Hence $r=1$. Moreover $w=0$ or $x_1=x_2=x_3$.

## The center and the remaining corners

Both $m_{ij}$ and $m_{ji}$ are positive, so $x_i x_j>0$ for every distinct $i,j$. In particular $x_1x_2x_3\ne0$. The second equations of (1) give either $s=0$ or
$$
 m_{21}m_{32}m_{13}-m_{12}m_{23}m_{31}=0.
$$
The displayed difference expands in the quaternion entries to $16wx_1x_2x_3$. Thus if $w\ne0$, then $s=0$ and $x_1=x_2=x_3$ gives the first alternative.

Suppose now $w=0$. Write $M=2vv^{\mathsf T}-I$ with $v_i>0$ and $\sum v_i^2=1$, and put $T=\sum v_i$. Equation (1) makes $s=\lambda v$. All six selected corners strictly violate the appropriate facets. At $p_i$ the maximum of coordinate $i$ is $1+2v_i(T-2v_i)$, so the two signs give
$$|\lambda|<2(T-2v_i)\qquad (i=1,2,3).$$
In particular both $h_+=2T-\lambda$ and $h_-=2T+\lambda$ are positive. At the remaining corner $u$ in centered $A$ coordinates the vector is $(h_+v_i-1)_i$; at $-u$ its negative is $(h_-v_i-1)_i$. Every entry in either displayed positive-sign description is strictly greater than $-1$.

For either value $h=h_+$ or $h_-$ the maximum of $hv_i$ is at least 2, since a corner of $B$ cannot lie inside $A$. If it is exactly 2, then all three coordinates must reach 2. Otherwise take an index $j$ that does not reach 2. Moving a short way from that corner along the edge obtained by flipping its $j$th coordinate decreases all the coordinates that had reached 2, because $m_{ij}>0$ for $i\ne j$. All the other coordinates remain strictly between their bounds, so this edge enters $\operatorname{int} A$. Thus this equality case forces all $v_i$ equal. At the other corner, a larger $h$ would violate three facets and a smaller $h$ would put that corner inside $A$. Therefore $h_+=h_-$ and $\lambda=0$.

If both maxima are strictly greater than 2, there is a unique largest coordinate $v_m$ since no point can violate two facets. The corners $u,-u$ lie in the opposite caps with labels $+m,-m$. For either $i\ne m$, the edges $u$ to $p_i$ and $-u$ to $-p_i$ have corresponding intersections with the two facet planes of labels $m,i$ and their negatives. Subtracting the two pairs of plane equations along direction $e_i$ gives
$$
m_{mi}s_i=m_{ii}s_m.
$$
As $m_{mi}>0$, $m_{ii}\le0$, and $s=\lambda v$ with all $v_j>0$, this forces $\lambda=0$.

It remains to restrict the half-turn axis. With $s=0$ and unique maximum $v_m=b$, the common contact on $u$ to $p_i$ can be written $u-t e_i$. Equating coordinates $m$ and $i$ to 1 gives
$$
Tb=1+2v_i b-2v_i^2\qquad(i\ne m).
$$
Subtracting the two equations shows $(v_i-v_j)(b-v_i-v_j)=0$. The strict bound $T>2b$ eliminates the second factor. Thus the two smaller coordinates have a common value $a$. Finally $m_{mm}=2b^2-1\le0$ and $b^2+2a^2=1$ give $b\le\sqrt2\,a$. The case of three equal coordinates already has the same form. This proves the stated rigidity.

## Sufficiency and the two rotation intervals

For a rotation about $u$ we can add a $120^\circ$ symmetry of the cube, obtaining an angle in $(120^\circ,240^\circ)$ when the two cubes are distinct. In that interval the diagonal entries are negative and the off-diagonal entries positive by Rodrigues' formula. For the half-turn family the same off-diagonal signs hold, and the diagonal entries are nonpositive. In either family no coordinate direction is common to both cubes. Thus the center of every square face of either cube lies strictly inside the other.

It suffices to show that each edge of $B$ avoids $\operatorname{int} A$. Indeed this makes the six patches of $B$ nonempty and disjoint. The matrices also give an isometry exchanging the two cubes. A half-turn interchanges them directly. In the diagonal-rotation case the transposition $J$ of two coordinates conjugates $M$ to $M^{-1}$, so $MJ$ interchanges them. Hence the reverse six patches are also disjoint and the rank is 11.

In both families the $i$th coordinate of $Mp_i$ is the $\ell_1$ norm of the $i$th unit row of $M$, strictly greater than 1. On the six edges from $p_i$ to $-p_j$, $i\ne j$, the thresholds at which coordinates $i$ and $j$ reach 1 and $-1$, respectively, coincide by the algebraic identity (2) with $r=1$, $s=0$ and $w(x_i-x_j)=0$. Since both coordinates increase with the edge coordinate $t$, every point satisfies either $(Mx)_i\ge1$ or $(Mx)_j\le-1$.

For the diagonal rotation $Mu=u$, so on $u-t e_i$ with $0\le t\le2$, coordinate $i$ is $1-tm_{ii}\ge1$. Antipodal reflection deals with the opposite three edges. For the half-turn with $v=(b,a,a)$ one has
$$
Mu=(1+4a(b-a),\;1-2b(b-a),\;1-2b(b-a)).
$$
On $u-t e_1$, coordinate 1 stays at least 1. On $u-t e_i$ for $i=2,3$, the threshold where coordinate 1 reaches 1 is also where coordinate $i$ reaches 1, since $Tb=1+2ab-2a^2$. Explicitly it is $t=2(b-a)/b$, using $2a^2-1=-b^2$. Coordinate 1 decreases to the threshold and coordinate $i$ increases from it. This accounts for all twelve edges.

The second interval can also be expressed using an edge-midpoint axis. The coordinate half-turn $H=\operatorname{diag}(1,-1,-1)$ and $M$ both negate $(0,1,-1)$. Their product fixes this direction and has rotation cosine $2b^2-1\in[-1/3,0]$. Modulo a $180^\circ$ cube symmetry around this edge axis, the reduced unsigned twist therefore ranges from $\arccos(1/3)$ to $90^\circ$. Every angle in this interval occurs by continuity and monotonicity of $2b^2-1$. The common endpoint with the diagonal-rotation family is $a=b$.
