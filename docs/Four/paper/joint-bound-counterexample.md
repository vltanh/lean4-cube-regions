# A counterexample to the proposed bound on six pair ranks and four triple counts

The four congruent, concentric cubes below have no parallel face directions between different cubes. Their six pair ranks sum to 58 and their four triple counts sum to 128. Thus $\Phi=186$ disproves the auxiliary conjecture $\Phi\le182$ in [dmi-000/cubes, Results §4](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/RESULTS.md). It also disproves the proposed inequality $P-12m\le54$ of [Postscript 501](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/LEDGER.md#p501). Here $P=58$ and no three cubes share a corner line. The true region count of the example is 169.

Take corners $u=(\sqrt2/3,0,5/3)$ and $v=(0,\sqrt{66}/5,3/5)$. Both have squared length three and $u\cdot v=1$. The rows
$$f_0=(u-v)/2,\quad f_1=(u+v+u\times v)/4,\quad f_2=(u+v-u\times v)/4$$
are orthonormal. Let $A$ have center zero, half-side one and these rows as face normals. Write $X,Y$ for reflection in $x=0,y=0$ respectively. In cyclic order the four cubes are $A,XA,XYA,YA$. The three positive $z$ components of the rows are distinct, and every $x$ and $y$ component is nonzero. Thus the different cubes have no parallel facet planes. The corners $u$ and $v$ of $A$ are fixed by $Y$ and $X$ respectively. Each consecutive pair therefore shares a corner axis and has rank eleven by the body-diagonal rotation case of the pair classification.

For the opposite pair the relative isometry, in cube coordinates, is $M=2ww^\top-I$ with
$$w=(8/15,(17+\sqrt{33})/30,(17-\sqrt{33})/30).$$
All six facet centers are strictly inside the other cube. A point on an original edge with two fixed coordinates of opposite signs cannot enter its interior: $|(Mx)_i|<1$ at a fixed coordinate $x_i=\pm1$ requires $w\cdot x$ to have that same sign. Up to central inversion the other three edges have $x_i=x_j=1,x_k=t\in[-1,1]$. Put $h=w_i+w_j$ and $s=h+w_kt$. The fixed rows of $Mx$ are $2sw_i-1,2sw_j-1$ and the remaining row is $2w_kh+(2w_k^2-1)t$. Numbering coordinates from zero, the following tests locate all merges:
- $k=0$: for $t\le2/5$ the remaining row exceeds one. For $t\ge2/5$ row 1 exceeds one.
- $k=1$: the remaining row exceeds one already at its minimum on the interval.
- $k=2$: at $t=0$ all three rows lie strictly between minus one and one.

These rational-radical comparisons follow, for example, from $5.7445<\sqrt{33}<5.7446$. Only a pair of antipodal edges therefore joins face patches. There are four components in each direction, giving rank $4+4-1=7$. Every opposite pair has this rank. In particular the four maximal pairs form a cycle, which rules out a triple with a shared corner line.

Here is a finite arithmetic certificate for the triple counts. On each cube label its signed rows in the order $f_0,-f_0,f_1,-f_1,f_2,-f_2$. For the first three cubes, each tuple in this table lists three active planes. The last column lists a fourth-cube face through that point, when there is one.

| First face | Pairs of second and third faces | Fourth face, in corresponding order |
|---:|---|---|
| 0 | (0,1), (0,2), (5,1), (5,2) | 1, 2, 4, none |
| 2 | (0,2), (0,4), (2,0), (2,2), (4,0), (4,4) | none, none, 0, 2, none, 2 |
| 4 | (1,0), (1,5), (2,0), (2,2), (5,2), (5,5) | none, 0, none, 4, none, 4 |

For a short check of the 16 triple witnesses, the integer matrix
$$N=\begin{pmatrix}235702&-812404&533333\\-559152&335491&758152\\794854&476913&375181\end{pmatrix}$$
approximates $10^6(f_0,f_1,f_2)$ with entry errors less than one. Form the signed reflected rows of $N$ as above. For each tabulated triple $a,b,c$ let $D=[a,b,c]$ denote its determinant. The minimum of $|D|$ is $206002273278800620$. Over these triples and the remaining 15 signed rows $n$ of the first three cubes, the minimum of
$$\operatorname{sign}(D)(D-[n,b,c]-[a,n,c]-[a,b,n])$$
is $71111055767600620$. These are direct integer checks on the three rows displayed above. Dividing each row by $10^6$ incurs an error below $2\cdot10^{-5}$ in each determinant: expand its six products and telescope the three factors, whose absolute values are at most $1+10^{-6}$. Thus Cramer's rule with the exact normals gives 16 distinct feasible vertices with all other inequalities strict. Their antipodes give 16 more, and 18 facets give at most 32 vertices. These are the entire triple trace: three distinct planes tangent to the common unit sphere cannot meet along a line, since a line lies in at most two distinct tangent planes. The coordinate reflections act transitively on triples, giving 32 points in each.

The last column can be verified using the same Cramer numerators with the exact rows in $\mathbb Q(\sqrt2,\sqrt{33})$. A listed fourth face gives determinant numerator zero and every other fourth inequality is strict. For the entries marked 'none', the point is outside the fourth cube except at $(2,4,0)$, which is strictly inside. Hence the fourfold trace has 18 points. Each adjacent pair trace is connected because it is the full skeleton of its solid overlap. For an opposite pair, every overlap vertex lies on both cubes: a corner of a concentric congruent cube lies on their common circumsphere and therefore cannot be strictly inside the other. From the overlap skeleton delete the interiors of the four monochromatic edges identified above to obtain the common trace. In the planar dual graph the deleted edges form a matching of four edges (two disjoint pairs of $A$ facets and two disjoint pairs of the other cube's facets). They contain no cycle, so their deletion in the primal graph preserves connectivity.

Successively adjoining the four spheres gives a connected union with vanishing first homology by Mayer–Vietoris. At each step the intersection is a connected union of pair traces, since any two of those traces meet at a triple point. Inclusion–exclusion gives the Euler characteristic
$$8-\bigl(4(1-11)+2(1-7)\bigr)+4\cdot32-18=170.$$
The sphere union has dimension two, hence second Betti number $170-1=169$. Alexander duality yields 169 bounded regions.
