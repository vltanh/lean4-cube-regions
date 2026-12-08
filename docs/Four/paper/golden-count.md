# An explicit upper bound for the golden four cubes

Set $f=(1+\sqrt5)/2$ and $h=f-1=1/f$. Take the three cyclic shifts of $(-h,f,1)$ as rows of a matrix $N$. They have length two and are mutually orthogonal because $fh=1$ and $1+h=f$. For each diagonal sign matrix $D$, define the cube by $\|NDx\|_\infty\le2$. Reversing every sign gives the same cube, so there are four choices. These are the four cubes left after removing the coordinate cube from the classical five-cube compound. For example, rotation by $72^\circ$ about $(0,1,f)$ has matrix
$$
G=\tfrac12\begin{pmatrix}h&-f&1\\ f&1&h\\ -1&h&f\end{pmatrix}.
$$
The four row frames $2(G^k)^{\mathsf T}$ for $1\le k\le4$ are exactly the matrices $ND$ up to signed row permutations. Interchanging the second and third coordinates takes the four noncoordinate frames in the [triangle classification](saturated.md) to the four sign choices above, up to signed permutations of their normals. The rotation $G$ acts transitively on the five choices of omitted cube. Hence the computation applies to every four of the five.

There are eighteen distinct points at which every surface meets, each isolated in every three-surface intersection. Six are the coordinate permutations of $(\pm2/f,0,0)$. Twelve are the cyclic permutations of $(\pm1,0,\pm h)$, with independent signs. The configuration is invariant under coordinate sign changes and cyclic permutations, so two points suffice to check.

* At $(2/f,0,0)$ the unique active normal from each cube has the form $(f,\pm1,\pm h)$. The four sign choices are independent. Any three of these rows are linearly independent because no three corners of a rectangle are collinear in the plane of their last two coordinates.
* At $(1,0,h)$ take the first diagonal sign equal to $+1$. If the third sign is positive, the unique active row has the form $(1,\pm h,f)$. If it is negative, the row is $(f,\pm1,h)$. In each case its value is 2, while the other absolute row values are at most $2h<2$. Among any three active rows there are two of one type. Their difference spans the second coordinate axis, and the two types have independent projections to the first and third coordinates.

At each listed point the participating surfaces are locally their facet planes. Independence of any three normals gives the required isolation. Add the fourth sphere last. When its last pair trace is joined to the previous two, their meeting set is the union of two triple traces. Each has at most 32 components. The eighteen common isolated points are distinct components of both, so the union has at most $32+32-18=46$ components. In the four-surface bound this saves eighteen from 195, giving **at most 177 bounded regions**.
