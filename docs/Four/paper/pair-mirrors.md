# Pair ranks for concentric congruent cubes

Take $A=[-1,1]^3$, $B=R A$ for a rotation $R$, and $T=\partial A\cap\partial B$. The possible values of $b_1(T)$ are $0,2,3,7,11$. Every trace of positive rank except rank 2 is connected. A rank-2 trace has two connected components. The table below identifies the rank from the relative rotation. The earlier concentric-cube project recorded the same four positive ranks in its experiments. [Previous pair-rank report](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/HEXA_BOUND_DRAFT.md#94-measured-classification-not-proved)

## The mirrors

Write the rotation as a unit quaternion $q=(a,b,c,d)$, acting by $v\mapsto qv\bar q$ on imaginary quaternions. The proper symmetries of the standard cube have 48 unit quaternion lifts. They are the signed coordinate permutations of
$$
(1,0,0,0),\quad (1,1,0,0)/\sqrt2,\quad (1,1,1,1)/2.
$$
Indeed these are lifts of the identity, rotations through $90^\circ$ or $180^\circ$ about coordinate axes, $180^\circ$ about edge-midpoint axes, and $120^\circ$ about corner axes. Identifying opposite lifts gives $4+12+8=24$ normal lines. For each such normal $h$, call $q\cdot h=0$ a mirror. These are the mirrors of the $F_4$ reflection arrangement.

Fix an edge of $A$ and a reference edge of the standard cube carried by $R$ to an edge of $B$. The four signed unit facet normals that define those two edges are affinely coplanar **exactly on the union of two mirrors**. To prove this, use the two infinite lines of the primal edges. The four normals are coplanar precisely when these lines meet or are parallel. A plane of nonzero offset in normal space scales to $n\cdot x=1$ and gives their meeting point $x$. A plane through the origin gives a common tangent direction. Conversely a meeting point or common tangent direction gives the corresponding plane of normals.

At a meeting point write $x=m+t e=m'+s e'$, where $m,m'$ are the edge midpoints and $e,e'$ their unit tangent vectors. Both midpoints have squared norm 2 and are perpendicular to their respective tangent, so $t^2=s^2$. Orient $e'$ so $s=t$. For nonparallel tangents, reflection across $(e-e')^\perp$ sends $e$ to $e'$ and $m$ to $m'$. This follows from $m-m'=-t(e-e')$ and equal midpoint lengths. If $t=0$, the common midpoint is perpendicular to both tangents. For parallel lines, reflect in a plane containing the tangent direction and interchanging $m,m'$ in its orthogonal plane. Such a plane exists also when $m=m'$. Each reflection described above sends the chosen edge to its mate and exchanges the two cubes, since the edge midpoint and tangent line determine a centered unit cube uniquely. Indeed the two signed unit facet normals of that edge are $(m\pm e\times m)/2$, and the third axis is the tangent.

There are exactly two improper signed permutation matrices $U$ sending the selected standard edge to its selected reference mate. The stabilizer of one edge has four elements, two in each determinant class. Thus the reflection has the form $R U$ for one of these two choices. An improper orthogonal map is a plane reflection exactly when its negative is a proper half-turn. If $h$ lifts $(-U)^{-1}$, the scalar part of $q\bar h$ equals $q\cdot h$, so $R U$ is a reflection exactly when $q\cdot h=0$. Conversely, a line and its image under a plane reflection meet in the reflecting plane or are parallel. This proves the coplanarity characterization. In particular every concentric congruent pair with an edge meeting an edge lies on a mirror.

A fixed signed corner match is an intersection of mirrors. Independent proper cube symmetries reduce it to a rotation fixing $(1,1,1)$, whose quaternions have $b=c=d$. Similarly a fixed match of signed face normals reduces to rotations fixing $(0,0,1)$, whose quaternions have $b=c=0$. Left or right multiplication by a quaternion lift of a cube symmetry permutes the 24 mirror normals, since the 48 lifts form a group.

## Constancy on every open face

Consider the polar polytope $P=\operatorname{conv}\{\pm e_i,\pm R e_i:1\le i\le 3\}$ of $A∩B$. Color its signed normals according to their cube. Fix a relatively open face of the mirror arrangement, meaning a connected set on which each mirror's defining form has a specified sign or vanishes. If a face normal is shared, that same match holds throughout this stratum by the preceding paragraph. When all three axes agree, the cubes coincide and $b_1(T)=0$. With exactly one shared axis, the cubes are products of equal centered squares with the same interval. Two distinct equal centered squares have eight boundary crossings, one on each side between an axis direction and the next corner direction around the center. Equivalently, both squares are circumscribed about the same circle and their eight signed outward normals alternate cyclically, so their common polygon is an octagon with sides of alternating colors. Their spatial trace consists of two end polygons joined by eight vertical intervals. It has rank 7.

Suppose all 12 normals are distinct. No three are collinear since they lie on a sphere. If a supporting plane of $P$ contains three points of one color, they must be three signed distinct coordinate axes in that cube's frame. Its corresponding primal point $x$ is a corner of that cube and lies in the other. But $|x|^2=3$ and the other cube has all three coordinate magnitudes at most one there. Thus $x$ is a shared corner. The same marked corner match persists throughout the stratum.

For each triple of normals consider its affine plane. If it fails to support $P$ at a parameter value, strict witnesses on opposite sides persist in a neighborhood. If it supports $P$, each other point lying off the plane remains on the same strict side locally. For a fourth point on the plane, either the four split two per color, in which case the fixed two-mirror characterization preserves coplanarity throughout the stratum, or three belong to one color, in which case their marked corner match preserves the supporting plane incidence. Four signed axes of a single cube cannot form a supporting face. Hence every supporting triple retains its full labeled face locally. The colored face lattice is constant on this connected stratum. By polarity the same holds for the trace graph on $A∩B$.

## Fifteen representatives and integer counts

Reflection in the hyperplane perpendicular to a unit mirror normal $h$ sends $q$ to $-h\bar qh$. Hence it preserves the pair up to proper cube symmetries, interchange of the cubes, and the irrelevant choice of lift. It permutes all 24 normal lines. The generated group is finite since it permutes the finite set of 48 unit normals, which spans quaternion space. It includes coordinate sign changes and coordinate swaps. Choose an orbit point maximizing its first coordinate, and arrange its coordinates as $a\ge b\ge c\ge d\ge 0$. Reflection perpendicular to $(1,-1,-1,-1)/2$ would increase the first coordinate to $(a+b+c+d)/2$ if $b+c+d>a$. Thus we may take
$$
a\ge b+c+d,\qquad b\ge c\ge d\ge 0.
$$
Here the sign or vanishing of every mirror is determined by which of the four gaps $a-b-c-d,b-c,c-d,d$ vanish. For a four-coordinate sum, orient the coefficient of $a$ positively and use the first gap plus twice the sum of the positively signed remaining coordinates. One- and two-coordinate forms follow from the displayed ordering. The relatively open faces of this cone are connected. Replace each positive gap by 1, retaining every zero. These bits, excluding 0000, supply all required representatives. Quaternion normalization is unnecessary in the table.

| Gaps | $(a,b,c,d)$ | Trace vertices | Trace edges | Components | $b_1(T)$ |
|---|---:|---:|---:|---:|---:|
| 0001 | (3,1,1,1) | 8 | 18 | 1 | 11 |
| 0010 | (2,1,1,0) | 8 | 18 | 1 | 11 |
| 0011 | (5,2,2,1) | 10 | 20 | 1 | 11 |
| 0100 | (1,1,0,0) | coincident | | 1 | 0 |
| 0101 | (4,2,1,1) | 12 | 18 | 1 | 7 |
| 0110 | (3,2,1,0) | 8 | 18 | 1 | 11 |
| 0111 | (6,3,2,1) | 14 | 20 | 1 | 7 |
| 1000 | (1,0,0,0) | coincident | | 1 | 0 |
| 1001 | (4,1,1,1) | 8 | 18 | 1 | 11 |
| 1010 | (3,1,1,0) | 12 | 18 | 1 | 7 |
| 1011 | (6,2,2,1) | 14 | 20 | 1 | 7 |
| 1100 | (2,1,0,0) | shared axis | | 1 | 7 |
| 1101 | (5,2,1,1) | 16 | 18 | 1 | 3 |
| 1110 | (4,2,1,0) | 16 | 18 | 1 | 3 |
| 1111 | (7,3,2,1) | 20 | 20 | 2 | 2 |

The table can be checked with integer determinants as follows. For $v=(b,c,d)$ and $N=a^2+v\cdot v$, use the twelve points
$$
\pm N e_i,\qquad \pm \big[(a^2-v\cdot v)e_i+2(v\cdot e_i)v+2a(v\times e_i)\big].
$$
For each triple $i,j,k$ set $y=(p_j-p_i)\times (p_k-p_i)$. Retain the triple when $(p_i-p_ℓ)\cdot y$ has the same weak sign for every $ℓ$. Record the set of indices giving zero, once per distinct set. In the rows without shared axes, take the mixed-color recorded sets as graph vertices. Join two if their common indices include both colors. By polarity this counts precisely the trace vertices and edges. Finally $b_1=E-V+\#\text{components}$.
