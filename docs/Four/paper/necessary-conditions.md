# Necessary contacts and side lengths

An arrangement enclosing more than 183 bounded regions has a point inside all four cubes, has an edge contact for **each of its six pairs**, and has largest-to-smallest side ratio strictly less than $1+1/\sqrt2$. A ratio of at least $\sqrt3$ gives at most 176 regions.

## One regular pair suffices

A pair is regular if its facet planes are distinct and its closed edge skeletons are disjoint. Make it a subsequent trace when assembling the pair traces on the last sphere. This is possible for any specified pair: put one of its cubes last and use a different pair as the first trace on this sphere. With $k=1$ or 2 previous traces, the regular trace costs at most $32k+1$, whereas the ordinary estimate charges $b_{ij}+32k-1$. Thus one can replace its pair rank by 2 in the bound $129+\sum b_{ij}$. [Mayer–Vietoris proof of the regular-trace estimate](../regular-pairs.md)

A regular pair has rank at most six, hence is nonmaximal. If there are at most three maximal pairs, charging 2 instead of the usual cap of 9 gives at most $189-7=182$. With exactly four maximal pairs, the remaining ranks have cap 7, giving at most $187-5=182$. Five or six maximal pairs already give at most 183. A shared facet plane implies parallel cube edges, a separate case with upper bound 183. Thus every pair in an arrangement exceeding 183 has two closed edges that meet, and no two cubes have parallel edge directions. A separate argument shows that their four interiors have a common point. [Maximal-pair count](README.md) · [Parallel edges](shared-directions.md) · [Common interior](empty-common-interior.md)

## Missing supporting planes

Suppose the four interiors meet. In the three directions of a larger cube of half-side $H$, write the rows of the orthogonal frame change from a smaller cube of half-side $h$ as $v_i$. Write $t_i$ for the components of their center displacement in the larger frame. The two opposite supporting planes in direction $i$ both meet the smaller cube's interior exactly when
$$H+|t_i|<h\|v_i\|_1.$$
Indeed the open projection of the smaller cube is an interval of radius $h\|v_i\|_1$. Whenever the condition fails, at least one of the two halfspace inequalities of the larger cube is redundant over the smaller cube. The halfspace contains an interior point of the smaller cube because the two solids have a common interior point.

If $m$ directions fail this test, the corresponding $m$ larger-cube face patches are empty and the pair rank is at most $11-m$. Each of the two solid triples containing this pair has at most $18-m$ facets and hence at most $32-2m$ vertices. In the four-cube count this saves $4m$ from the two triple contributions. For unequal sizes there are at most three maximal pairs, since four maximal edges force all four cubes congruent. Thus the upper bound becomes $189-4m$, improved by one further when $m=3$ because this pair has rank at most eight in place of the nonmaximal cap of nine.

For $H/h\ge\sqrt3$ every direction fails, since $\|v_i\|_1\le\sqrt3$. This gives the upper bound of 176. This numerical bound holds also without a common fourfold interior: whenever the chosen pair's interiors meet, the same redundancy argument holds, and the vertex bound still applies to lower-dimensional triples (a plane polygon has at most $18-m$ vertices). If their interiors do not meet, both triple intersections have at most 18 vertices and the pair has rank zero.

There is also a two-direction estimate. For any two orthogonal unit rows $v,w$, choose sign vectors $p,q\in\{-1,1\}^3$ that maximize the respective scalar products. When $p=\pm q$, orthogonality gives $v\cdot p+w\cdot q\le\sqrt6$. Otherwise $p\cdot q=\pm1$, and
$$
\|v\|_1+\|w\|_1
=\tfrac12((v+w)\cdot(p+q)+(v-w)\cdot(p-q))
\le\sqrt2(2+\sqrt8)/2=2+\sqrt2.
$$
Hence at most one row can have norm strictly greater than $1+1/\sqrt2$. When $H/h\ge1+1/\sqrt2$, at least two directions fail, giving at most 181.
