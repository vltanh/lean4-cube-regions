# Closing the negative-sign four-cycle of corner lines

Suppose four congruent concentric cubes share corner lines consecutively around a cycle. The four lines are distinct and the product of the signs of their adjacent scalar products is negative. Then the configuration has at most 182 bounded regions. Away from six explicitly specified diagonal parameters the bound improves to 177. We give the finite algebraic reduction and its arithmetic certificate.

Represent the corner lines by vectors $u,v,w,x$ of squared length three, signed so that
$$u\cdot v=v\cdot w=w\cdot x=1,\qquad x\cdot u=-1.$$
Write $k=u\cdot w$, $L=9-k^2>0$, $P=21+2k-3k^2$ and $Q=21-2k-3k^2$. In the ordered basis $(u,w,u\times w)$ the other two representatives are
$$Lv=(3-k,3-k,A),\qquad Lx=(-3-k,3+k,B),\qquad A^2=P,\quad B^2=Q.$$
These formulas follow by imposing the stated scalar products and lengths. In particular $|k|\le7/3$. They include the endpoints where one square root vanishes. A cube determined by its oriented adjacent corners $e,g$ with $e\cdot g=1$ has three unit normals
$$F(e,g)=((e-g)/2,(e+g+e\times g)/4,(e+g-e\times g)/4).$$
The cyclic cubes are $F(u,v),F(w,v),F(w,x),F(-u,x)$; ordering each pair of corners differently gives the same cube.

If an original edge from each of two cubes meets, the corresponding signed face normals $a,b,c,d$ satisfy $\det(b-a,c-a,d-a)=0$. All four tangent planes have unit offset, so their simultaneous equations imply affine dependence of the normals. A shared signed facet plane also gives such a zero determinant by including this row on both sides. There are twelve possible signed row pairs for each cube (different axes), hence 144 determinants for any pair of cubes.

For either of the two opposite pairs take the algebraic norm of each determinant as described below. None of the 144 norms vanishes identically. The complete list of primitive irreducible polynomial factors, up to sign, is as follows. Multiplicities count how many of the 144 polynomials contain the factor. Both choices of sign in a row have the displayed multiplicity separately.

| Factor in $k$ | Multiplicity | Largest exponent |
|---|---:|---:|
| $k\pm3$ | 144 | 8 |
| $k\pm1$ | 72 | 2 |
| $k^2-5$ | 104 | 2 |
| $k^2\pm2k-7$ | 12 | 2 |
| $k^4-14k^2\pm8k+85$ | 24 | 1 |

Here are finite instructions for checking the table using only integers. Work in the ring with $A^2=P$ and $B^2=Q$. Use $o=(1,0,0)$ or $(0,1,0)$ and let $g$ be one of the displayed numerator vectors $Lv,Lx$. For the last cube use $o=(-1,0,0)$. Put $(s,t,h)=o\times_{\mathrm{coord}}g$, the ordinary cross product of coordinate triples, and $j=(3s-kt,3t-ks,h)$. This represents the Euclidean cross product in the chosen basis. The six signed rows of the cube, multiplied by $4L$, are
$$\pm 2(Lo-g),\qquad \pm(Lo+g+j),\qquad \pm(Lo+g-j).$$
For the desired opposite pair take all determinants of differences as above, using two distinct axes on each side. To take the norm of $a+bA+cB+dAB$ compute
$$J=a^2+Pb^2-Q(c^2+Pd^2),\qquad H=2(ab-Qcd),\qquad N=J^2-PH^2.$$
This is multiplication over the four sign choices of the radicals. The first two coordinates of a scaled row have weighted degree at most two, and the third at most one, giving degree at most 20 after taking the norm. Thus an alternative check is to evaluate these integer operations at $k=0,1,\ldots,20$ and interpolate each norm by finite differences. In each opposite-pair table there are 90 polynomials of degree 20, 36 of degree 18 and 18 of degree 16. Successive exact division by the listed factors leaves nonzero constants in every case.

The quartics are $(k^2-7)^2+36\pm8k>0$ over the feasible interval. Consequently, outside
$$k\in\{\pm1,\;\pm\sqrt5,\;\pm(2\sqrt2-1)\}$$
both opposite pairs are regular, and the two-regular-pair bound gives 177.

For $|k|=1$, either $(u,v,w)$ or $(u,x,w)$ has every pairwise absolute scalar product one and negative sign product. Their representatives can be oriented to give all three scalar products minus one. They are three vertices of an inscribed regular tetrahedron and hence corner lines of a single cube. Two consecutive cubes are therefore equal: two distinct corner lines determine their cube uniquely. For $|k|=\sqrt5$, use $(v\cdot x)^2=(49-9k^2)/(9-k^2)=1$ and exchange the two diagonals. In all these cases at most three distinct cube boundaries occur and the bound is 67.

Finally, changing $(u,v,w,x)$ to $(-u,x,w,v)$ interchanges the sign of $k$ without changing the cube collection. Reflection across the span of $u,w$ flips both radicals without changing the count. Interchanging $u,w$ while negating $x$ permutes the cubes; after reflecting coordinates it retains one radical sign and switches the other. It therefore suffices to check a single realization at $K=2\sqrt2-1$. Set
$$b=\sqrt{(3+K)/2},\ a=\sqrt{(3-K)/2},\ c=\sqrt{3-b^{-2}},\ s=\sqrt{3-a^{-2}},$$
and take $u=(a,0,b)$, $w=(-a,0,b)$, $v=(0,c,b^{-1})$, $x=(-a^{-1},-s,0)$. In the following table use $F(u,v),F(v,w),F(w,x),F(-x,u)$ to fix row ordering. Every displayed integer differs from $10^6$ times the corresponding normal coordinate by less than one.

| Cube | First row | Second row | Third row |
|---|---|---|---|
| 0 | (382683,−804019,455090) | (−433290,278863,857027) | (815974,525156,241657) |
| 1 | (382683,804019,−455090) | (433290,278863,857027) | (−815974,525156,241657) |
| 2 | (270598,568527,776887) | (−76301,−791790,606009) | (−959664,223262,170878) |
| 3 | (270598,568527,−776887) | (959664,−223262,170878) | (76301,791790,606009) |

The minimum absolute value of the 144 integer determinants for cubes 0 and 2 is 54775807780937596. In unit coordinates the determinant error is less than $0.001$ by expanding into six products and telescoping their factors, so this pair is regular. In cube 1 the edge midpoint of local coordinates $(1,0,1)$ has absolute coordinates less than $0.81,0.76,0.90$ respectively in cube 3. Thus the other opposite pair has an edge entering the interior of the other cube, ruling out rank eleven. Its rank is at most seven by the concentric rank gap. Order the assembly so that the regular pair is used as a subsequent trace. Its contribution, beyond the existing triple-component cap and reduced-component subtraction, is at most two by the regular-trace argument. Charging the four cyclic pairs at eleven gives $R\le129+4\cdot11+7+2=182$.
