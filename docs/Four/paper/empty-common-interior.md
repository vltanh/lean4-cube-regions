# Four cubes without a common interior point

If four solid Euclidean cubes have no point strictly inside all four, their surfaces enclose at most 183 bounded regions. If one solid triple has dimension at most two (including an empty triple), the bound is 181. Otherwise the sharper bound is $183-6e$, where $e$ denotes the number of pairs of rank eleven. Here the rank of a pair is the rational first Betti number of its common boundary.

## The section of a maximal pair

Let $A,B$ be cubes whose pair rank is eleven. On the sphere bounding $A\cap B$, the complement of their common trace consists of twelve connected components by Alexander duality. There are just twelve convex patches available, one for each closed facet intersected with the other cube's open interior. Every patch is nonempty and separated from the other eleven. In particular no edge of either cube meets the inside of the other. All twelve original supporting planes define genuine facets of the three-dimensional polytope $A\cap B$. They are distinct since coincident planes with matching interior sides would eliminate both associated patches, and opposite sides would prevent an interior overlap.

Fix any facet $F$ of $B$, having plane $L$. The section $P=A\cap L$ is contained in the square $F$. Indeed $L$ cuts the interior of $A$, and the connected open polygon $L\cap\operatorname{int} A$ meets the square's relative interior while avoiding its boundary. Taking its closure proves the containment.

Every vertex of $P$ lies on the square boundary. If a vertex were in the relative interior of $F$, it would either be a transverse crossing of an $A$ edge with $L$, or be an $A$ corner. In the first case that edge would enter $\operatorname{int}B$. In the second, some incident $A$ edge points to the inner side of $L$: the three incident directions generate the tangent cone of $A$, and $A$ has points strictly on that side. It too would enter $\operatorname{int}B$.

No two polygon vertices can belong to the same square side. Otherwise $P$ has a positive-length side on an original $B$ edge. This side also lies on an $A$ facet plane, so that three distinct genuine facet planes of $A\cap B$ contain a single segment. Their intersection in the polytope would be an edge with at least three incident facets. This is impossible. Thus $P$ has at most four sides. A face of $A$ that reaches strictly outside the halfspace for $F$ also has points strictly inside this halfspace, since its patch in $\operatorname{int} B$ is nonempty. Its relative interior crosses $L$, contributing its own distinct side to $P$. Consequently at most four of the six $A$ faces reach strictly outside the halfspace. This conclusion holds for every selected face of either cube in a rank-eleven pair.

## Choosing one halfspace per cube

If one triple of the solid cubes has dimension at most two, the corresponding common boundary has at most 18 components. Each component meets a vertex of the common solid. A planar section defined by 18 halfspaces has at most 18 vertices, a segment has two, and an empty intersection contributes none. Replacing one cap of 32 by 18 in the four-surface upper bound gives $195-14=181$.

Now suppose every solid triple has interior but the four interiors have empty intersection. Helly's theorem on the 24 open defining halfspaces supplies a conflicting subsystem consisting of at most four inequalities. It has exactly one $u_i\cdot x<b_i$ per cube by triple feasibility. By the strict linear theorem of alternatives there are positive $\lambda_i$ with $\sum_i\lambda_i u_i=0$ and $\sum_i\lambda_i b_i\le0$. Coefficients given initially as nonnegative must all be positive, since every proper subsystem is strictly feasible. For the closed solid triple $K_i$ formed by omitting cube $i$, adding the other three inequalities shows
$$K_i\subseteq\{x:u_i\cdot x\ge b_i\}.$$

For each rank-eleven pair $i,j$, at most four faces of $Q_j$ can provide genuine facets of $K_i$. The other faces have no point in the open exterior of $u_i\cdot x\le b_i$. Their points in the closed exterior lie on the selected plane. Because $Q_i,Q_j$ have no coinciding facet planes, those points cannot contain a planar facet of $K_i$. Writing $d_i$ for the number of rank-eleven pairs incident to $i$, the triple $K_i$ therefore has at most $18-2d_i$ facets. Euler's vertex bound gives at most $32-4d_i$ vertices, hence at most this many common-boundary components.

The four-surface bound allows individual upper caps on the four triple-component counts, all at least one. The six pair ranks sum to at most $54+2e$ by the rank-ten exclusion; each nonmaximal pair has rank at most nine. Since $\sum_i d_i=2e$, the resulting bound is
$$R\le 1+(54+2e)+\sum_i(32-4d_i)=183-6e.$$
