# Four cubes when two have parallel edges

Let $R$ be the number of bounded regions enclosed by four cube surfaces. If any two cubes have parallel edges, then **$R\le183$**. This includes every arrangement with a shared facet plane. Centers, side lengths and relative positions may vary freely.

For a chosen pair with a common axis, project both solids onto that axis. If the two projection intervals differ, then $R\le180$. If their endpoints strictly interlace, then $R\le177$.

## Two prisms in a common direction

After an isometry the two solids are $A=P\times I$ and $B=Q\times J$, where $P,Q$ are planar squares and $I,J$ are closed intervals with lengths equal to the respective side lengths. Write $E=\partial A\cap\partial B$. If the interiors are disjoint then $E=A\cap B$ is convex or empty, so $b_1(E)=0$. Assume henceforth that the interiors intersect.

On the sphere $\partial(A\cap B)$ the complement of $E$ is the disjoint union of $U_A=\partial A\cap\operatorname{int}B$ and $U_B=\partial B\cap\operatorname{int}A$. These are relatively open. Alexander duality on the sphere gives $b_1(E)=c(U_A)+c(U_B)-1$ when this complement is nonempty. If $A=B$, then $b_1(E)=0$ directly.

Put $H=\partial P\cap\operatorname{int}Q$ and $W=P\cap\operatorname{int}Q$. We have
$$
U_A=(H\times(I\cap\operatorname{int}J))
       \cup(W\times(\partial I\cap\operatorname{int}J)).
$$
The four sides of $P$ cover $H$ by four convex sets. If $\partial I\cap\operatorname{int}J$ is empty, the first term gives at most four components. If it is nonempty, every nonempty side piece in the first term meets every horizontal copy of the convex set $W$ in the second term. Consequently $U_A$ is connected if $H$ is nonempty, and has at most two components otherwise. This proves $c(U_A)\le4$. Interchanging the bodies gives $c(U_B)\le4$, hence $b_1(E)\le7$.

Whenever $I$ has an endpoint in $\operatorname{int}J$, in fact $U_A$ is connected. The only outstanding case would be $H=\varnothing$ with both endpoints there. Since the planar interiors overlap, the connected set $\operatorname{int}Q$ meets $\operatorname{int}P$ and avoids $\partial P$; it lies entirely in $\operatorname{int}P$. This implies $Q\subseteq P$, contradicting the smaller area of $P$ when $I\subset\operatorname{int}J$. If $I\ne J$ and their interiors overlap, at least one has an endpoint strictly inside the other. Thus $b_1(E)\le4$. Strictly interlacing endpoints give $b_1(E)=1$.

## The two triple intersections

In the solid intersection of $A,B$ and any third cube $C$, four inequalities have normals along the common axis. Their two upper bounds reduce to one upper bound and their two lower bounds reduce to one lower bound. At most sixteen halfspaces remain.

Every connected component of $\partial A\cap\partial B\cap\partial C$ contains a vertex of the solid intersection. Indeed, take a point of the common boundary and one supporting facet plane from each incident body. Their common equality set in the solid intersection is a nonempty face. This face is convex, stays on all three boundaries, and contains a vertex. The argument applies to redundant inequalities and to lower-dimensional intersections. A three-dimensional polytope with at most sixteen facets has at most 28 vertices by Euler's formula. A planar intersection has at most sixteen vertices, a segment has at most two, and a singleton has one. Each triple containing the chosen pair therefore has at most 28 common components.

The four-surface Mayer–Vietoris estimate costs at most 11 for each unrestricted pair and at most 32 for each unrestricted triple. In its assembly, a nonempty intersection costs one fewer than its component count, and an empty one costs zero. Replacing a cap of 32 by 28 preserves these savings since both caps are positive. Compared with 195, the two triples save eight in total and the pair saves at least four. Thus $R\le183$. With distinct overlapping axial intervals the pair saves at least seven, giving $R\le180$. Strictly interlacing endpoints save ten on the pair, giving $R\le177$. Disjoint solid interiors also satisfy the bounds since the pair has rank zero.
