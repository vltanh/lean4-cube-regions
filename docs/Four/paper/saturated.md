# Four cubes with at least five maximal pairs

Call a pair maximal if the first Betti number of its common boundary is 11. For any four cubes with at least five maximal pairs, the number of bounded regions is at most 183. In the case without a common symmetry axis on a triangle of maximal pairs, the bound is 177.

By maximal-pair rigidity the four cubes are congruent and concentric, since the graph of maximal pairs is connected. Normalize their common half-side length to one. Write B for the four unoriented body-diagonal lines, represented by the sign vectors of squared length three, and E for the six lines from the center to an edge midpoint, represented by the signed permutations of $(1,1,0)$ up to sign.

A maximal pair shares a B-line or shares an E-line with relative phase satisfying $|\cos\theta|\le1/3$. For the latter restriction there is a direct check. Align the E-line with $(1,1,0)$, and reduce the phase to $0\le\theta\le\pi/2$ using cube symmetries. On the plane perpendicular to the line, in coordinates $X=(x-y)/\sqrt2,Z=z$, the unit cube has the rectangular section $|X|\le\sqrt2$, $|Z|\le1$. Its side $X=\sqrt2$ is a cube edge. A corner of the rotated rectangle has coordinates $(\sqrt2\cos\theta+\sin\theta,\sqrt2\sin\theta-\cos\theta)$. If $0<\theta<\arccos(1/3)$ the first coordinate exceeds $\sqrt2$ and the second has absolute value less than one. Scaling that point toward the origin until $X=\sqrt2$ gives an edge point strictly inside the other cube, contradicting maximality. At zero phase the cubes coincide. The phase test can be made with the scalar product of the two coordinate axes perpendicular to the shared E-line, one from each frame.

Consider a triangle of maximal pairs. If the three cubes share a B-line, they share two opposite corners. At each of these corners the common solid has nine incident facets: the three from each cube have distinct planes, and each facet center is strictly inside the other cubes. The two excess degrees $9-3$ thus save twelve vertices from the three-polytope vertex bound $2\cdot18-4=32$. This triple boundary has at most 20 components, giving $195-12=183$ in the four-body argument. If all three share an E-line, their phases lie on a circle of circumference $\pi$. Two phases are at distance at most $\pi/3$. The rectangle argument excludes their pair from maximality.

## Nonaxial triangles

Select a matched line on each triangle edge, denoted $x$ on $AB$, $y$ on $AC$, and $z$ on $BC$. These lines are pairwise distinct in the absence of a common line. The following finite calculation uses ordinary three-vector operations. It is included to specify all choices, including reflected realizations and zero Gram determinants.

Let $n_1,n_2,n_3$ be the squared lengths of the marked direction representatives, sorted by relabeling the triangle; E has length squared 2 and B has length squared 3. Put $h=x\cdot y$, $k=x\cdot z$, and $j=y\cdot z$. Axis signs give $h,k\ge0$, and $j\ge0$ if $hk=0$. For two distinct local lines the possible absolute products are $0,1$ (EE), $0,2$ (EB) and $1$ (BB). Select one standard pair $x,y$ in cube A with product $h$; signed coordinate permutations are transitive on such pairs of lines. Put $d=n_1 n_2-h^2$ and $\Delta=n_1 n_2 n_3+2hkj-n_1j^2-n_2k^2-n_3h^2$. For $\Delta\ge0$ use
$$
 z=((n_2 k-hj)x+(n_1j-hk)y\ \pm\sqrt\Delta\,(x\times y))/d .
$$
Use just one sign at $\Delta=0$.

Here is the frame test used in the table. To construct every cube carrying an ordered target pair $a,b$, take standard signed local vectors $p,q$ of the same types with $p\cdot q=a\cdot b$. Its rotation is the unique linear map sending $(p,q,p\times q)$ to $(a,b,a\times b)$. Count resulting cubes by their unordered triples of unsigned column lines. Apply this to $(a,b)=(x,z)$ for cube B and $(y,z)$ for cube C. Discard coincident cubes. Keep a pair of frames only when each of AB, BC, CA passes the B-line or E-line test above. All tests take place in $\mathbb Q(\sqrt\Delta)$.

| Types | Admissible $(h,k,j)$ | Choices of $z$ | Frame combinations | Surviving combinations |
|---|---|---:|---:|---|
| EEE | 000, 001, 010, 011, 100, 101, $11(-1)$, 110, 111 | 17 | 40 | 2, both 000 |
| EEB | 000, 002, 020, 100, 102, 120, 122 | 14 | 34 | 0 |
| EBB | 001, 021, 201, 221 | 7 | 11 | 0 |
| BBB | $11(-1)$, 111 | 4 | 4 | 2, both 111 |

The two signs in each surviving row are mirror images (an overall isometry is allowed). For EEE, the three lines are mutually perpendicular. In BBB they have the Gram matrix with diagonal entries 3 and off-diagonal entries 1. These give the octahedral and golden triples, respectively.

## Extending a saturated edge twice

With five maximal pairs, two vertices $A,B$ in the graph are joined to every other vertex. Both $C$ and $D$ complete $AB$ to maximal-pair triangles. Use an anchor $A,B$ from the preceding table. The two anchor types cannot be interchanged: the octahedral anchor has only a common E-line, the golden anchor only a common B-line. For a fixed anchor, let $u$ be that common marked line. Run through every line $v\ne u$ of the same type in $A$ and $w\ne u$ in $B$. The octahedral row requires $u,v,w$ mutually perpendicular. The golden row requires $|u\cdot v|=|u\cdot w|=|v\cdot w|=1$ with positive product of the three signed products. For either row a pair $v,w$ of the indicated type and angle determines a unique cube up to signed permutation of its frame. There is one possibility in the octahedral row, since each cube containing one E-line has just one other perpendicular E-line. The golden row gives three possibilities as follows.

Take $A$ to be the coordinate cube and let $g=(1+\sqrt5)/2$, $t=g-1$. In the table each displayed vector is twice a face normal; the three vectors on one row form the three columns of the frame after division by two.

| Cube | Columns multiplied by two |
|---|---|
| $B$ | $(1,g,-t),(t,-1,-g),(-g,t,-1)$ |
| $C_1$ | $(-t,1,-g),(-1,-g,-t),(-g,t,1)$ |
| $C_2$ | $(1,-g,-t),(-g,-t,-1),(t,1,-g)$ |
| $C_3$ | $(-t,-1,-g),(-g,-t,1),(-1,g,-t)$ |

The common line of $A,B$ is $(1,1,1)$. Each other body diagonal of $A$ pairs with exactly one of the three other B-lines of $B$ by the positive-Gram-product test. The $120^\circ$ coordinate cycle about the common line fixes $A,B$ and cycles the three completions. Thus any two distinct completions give a congruent quadruple. The 18 isolated fourfold points of this golden quadruple reduce the last union of two triple traces from at most 64 components to at most 46. This gives $195-18=177$. [Coordinates and proof of the eighteen isolated points](golden-count.md)

The earlier concentric-cube project identified the octahedral and golden maximal triples and counted the golden quadruple. Its reports distinguish measured pair spectra from the conjectured unrestricted bound. [Pair and triple types](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/MAXIMISER_TAXONOMY.md) · [Golden quadruple, P370](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/LEDGER.md#p370)
