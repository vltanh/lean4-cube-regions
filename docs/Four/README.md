# Four cubes: unrestricted interval and contact reduction

**Status: partial.** Let \(M_4\) be the maximum number of bounded connected components of the complement of the surfaces of four Euclidean cubes. Centers, orientations and positive side lengths vary independently.

\[
183\le M_4\le195.
\]

The upper bound is the \(n=4\) specialization of the common-solid argument in the existing three-cube manuscript. The lower bound is the previously discovered rational concentric compound of dmi-000; the exact independent check below reproduces it. The additional contact restrictions in §3–4 are mathematical deductions in this note; no novelty claim is made without further literature review. In particular, **183 is not proved maximal**.

## 1. Four-body Mayer–Vietoris count

Write \(S_i=\partial P_i\), \(E_{ij}=S_i\cap S_j\), \(T_{ijk}=S_i\cap S_j\cap S_k\). The \(P_i\) can in this section be arbitrary bounded full-dimensional convex three-polytopes with at most six facets. Let \(c(X)\) count components, including \(c(\varnothing)=0\), and \(\beta_{ij}=b_1(E_{ij};\mathbb Q)\).

As in the existing three-cube paper, each pair has \(\beta_{ij}\le11\). Each triple trace component contains a vertex of the common solid: intersect its three active supporting planes with the solid intersection to obtain a nonempty face, then join the point to a vertex of that face. The intersection has at most 18 facets and hence at most 32 vertices. Empty or lower-dimensional intersections satisfy the same bound. Therefore \(c(T_{ijk})\le32\).

All boundary unions and intersections are finite polyhedra; compatible triangulations allow ordinary and reduced Mayer–Vietoris. Alexander duality on the one-point compactification of \(\mathbb R^3\) identifies the bounded-region count \(B\) with \(b_2(\bigcup_i S_i)\). This counts also possible bounded pockets outside all four solids; we do NOT discard those pockets for arbitrary centers.

Order the four surfaces as 1,2,3,4. On adding \(S_3\), the union of its two pair traces has first Betti number bounded by the sum of their first Betti numbers and \((c(T_{123})-1)_+\), where \((x-1)_+=\max(x-1,0)\). On adding \(S_4\), first combine \(E_{14}\) and \(E_{24}\), then add \(E_{34}\). The two reduced-degree-zero contributions are \((c(T_{124})-1)_+\) and \((c(T_{134}\cup T_{234})-1)_+\). In degree two, each new sphere contributes at most one plus the first Betti number of its trace on the preceding union. Thus
\[
B\le4+\sum_{i<j}\beta_{ij}
 +(c(T_{123})-1)_+
 +(c(T_{124})-1)_+
 +(c(T_{134}\cup T_{234})-1)_+.\tag{1}
\]
This holds for **every** permutation of the indices.

Subadditivity of component counts for unions gives the unrestricted bound
\[
B\le4+6(11)+31+31+63=195.
\]
There is no general-position, common-center, equal-size, or common-interior assumption. Empty intersections are included by truncated subtraction.

The draft Lean module [UpperBound.lean](../../drafts/Four/UpperBound.lean) reuses the existing `PolyhedralTopology`, pair estimate, triple estimate, and MV rank lemmas. Its topology parameter remains explicit: it is not an unconditional machine-checked four-cube theorem.

## 2. A sharper deficit and overlap budget

If one triple trace has at most \(20\) components, apply (1) with that triple as \(T_{123}\). It contributes at most 19 instead of 31, giving \(B\le183\). In particular every triple trace of a counterexample must have at least 21 components. Each triple common solid must be full-dimensional: an intersection of dimension two has at most 18 vertices, a segment has two, and a singleton has one.

For the remainder assume all four triple traces are nonempty. Let \(\gamma_I=c(T_I)\), where \(I\) ranges over the four triples, and set
\[
D=\sum_{i<j}(11-\beta_{ij})+\sum_I(32-\gamma_I),\qquad
\Delta=\max_{I\ne J}\{\gamma_I+\gamma_J-c(T_I\cup T_J)\}.
\]
Any two distinct triples share two indices and can be made the last two in (1) by reordering the cubes. Consequently
\[
B\le195-D-\Delta.\tag{2}
\]
Every counterexample to 183 must satisfy \(D+\Delta\le11\). Equivalently, its sum of pair Betti numbers is at least 55, and any triple deficit or overlap requires even larger pair richness.

For any triple with \(\gamma_I=32\), the trace consists of exactly 32 isolated points. Indeed each trace point belongs to a nonempty common-solid face lying in the trace, and a positive-dimensional face has at least two vertices. Such a face would put two vertices into one component, impossible when all 32 vertex slots are occupied by distinct components. More generally, at most \(32-\gamma_I\) trace components can contain more than one point: each such component contains at least two vertices, and every other component contains at least one.

If both traces in a pair are finite point sets, their overlap loss is exactly \(|T_I\cap T_J|\). In particular if all triple counts equal 32, then \(\Delta\) is precisely the number of common points of all four boundaries. Formula (2) exposes the trade-off that the separate pair and triple caps cannot capture.

## 3. Simple pairs cannot produce the record

Call a pair *regular* if the interiors of the solids are disjoint, or if every vertex of their full-dimensional common solid \(K=P_i\cap P_j\) has exactly three active inequalities among the twelve labeled supporting inequalities (counting duplicate constraints separately). For cubes each has six genuine facets. The latter condition excludes shared active face planes, edge-edge contacts, and vertex-on-face contacts.

**Proposition.** A regular pair has \(\beta_{ij}\le6\).

For disjoint interiors the boundary intersection is convex or empty, so its first Betti number vanishes. Otherwise \(K\) is full-dimensional with at most 12 facets and at most 20 vertices by Euler's formula. At a vertex exactly three independent supporting planes are active, and the facets and edges of \(K\) incident there have those labels. On the relative interior of any face of \(K\), the set of active inequalities is constant. A two-dimensional face cannot have both colors active: that would duplicate its supporting plane, giving at least four labeled active inequalities at a vertex of the face. Hence the pair trace is a subgraph of the one-skeleton of \(K\). An edge is in the trace exactly when its two active facets have different colors. At a vertex with three planes, either all three have one color (trace degree zero), or exactly two of the three incident edges have different colors (trace degree two). Thus the trace is a disjoint union of polygonal cycles. Each cycle uses at least three distinct vertices of the convex polytope, so there are at most \(\lfloor20/3\rfloor=6\) of them. This proves the proposition.

With \(g\) regular pairs among the six, (1) gives
\[
B\le195-5g.
\]
In particular:
- all six regular: at most 165 regions;
- at least three regular: at most 180;
- at least two regular: at most 185.

Therefore any configuration with at least 184 regions has **at least four exceptional pairs**. For a full-dimensional common solid, an exceptional pair has a vertex with at least four active labeled planes. At most three can come from either cube. Thus it has a vertex of one cube on the other cube's boundary, or intersecting edges of two cubes (including endpoint coincidences). This is an exact contact condition, not a small numerical tolerance.

## 4. Quantitative contact count when supporting planes are not shared

For a pair with full-dimensional common solid \(K\), assume the two cubes have no identical geometric supporting plane. Let \(q_{ij}\) be the number of vertices of \(K\) at which at least four of the twelve inequalities are active. Set \(q_{ij}=0\) when interiors are disjoint. Then
\[
\beta_{ij}\le \min(11,6+q_{ij}).\tag{3}
\]

Proof. The pair trace is a subgraph of the one-skeleton of \(K\): if a relative interior facet point had both colors active, the supporting plane would be shared. This remains true with redundant supporting constraints on edges or vertices. Prune all vertices of degree zero or one and their incident edges repeatedly; the remaining graph \(G\) has minimum degree two and the same first Betti number. Every component has at least three vertices because the polytope graph is simple. With \(d_G(v)\) the degree in \(G\), \(d_K(v)\) the degree in \(K\), and \(W=V(G)\),
\[
\beta=c(G)+\frac12\sum_{v\in W}(d_G(v)-2)
 \le\sum_{v\in W}\left(\frac13+\frac{d_G(v)-2}{2}\right).
\]
At an ordinary vertex of \(K\) the three active planes give \(d_K=3\), and the pair trace has degree at most two by §3. Its contribution is at most \((d_K-2)/3\). At an exceptional vertex \(d_G\le d_K\le6\): the vertex figure has as many sides as incident facets, and each cube has at most three active facets. Its contribution is at most
\[
\frac{d_K-2}{3}+\frac{d_K}{6}
 \le \frac{d_K-2}{3}+1.
\]
The sum of \(d_K(v)-2\) over all vertices equals \(2E-2V=2F-4\le20\). Summing the preceding estimates yields \(\beta\le20/3+q_{ij}\), hence (3) by integrality. An empty pruned graph has \(\beta=0\), also covered.

If no pair shares a supporting plane, a counterexample to 183 must therefore satisfy
\[
\sum_{i<j} q_{ij}\ge 55-6\cdot6=19.
\]
The vertices here are counted with their pair labels, not necessarily as 19 distinct points in ambient space. Shared supporting planes form a separate algebraic exceptional case. If the same oriented plane occurs in both cubes, both corresponding patches in the pair-patch proof are empty, so \(\beta\le9\); for opposite orientations the interiors are disjoint. In either case the unqualified cap 11 is safe.

These restrictions reduce the search to contact strata and high triple richness. They do not establish the missing inequality \(D+\Delta\ge12\).

## 5. Independent exact record count

Source: [dmi-000/cubes, n4_search_report.md](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/n4_search_report.md). Four unit-half-side cubes centered at zero have rotation quaternions
\[
(1,0,0,0),\ (0,5,3,2),\ (1,-4,-1,1),\ (1,1,-1,-4).
\]
Each rotation is rational (divide the usual quaternion rotation numerator by the squared norm). The local coordinates are the transpose of that rotation. The 24 supporting inequalities thus have integer normals and offsets.

The independent counter [verify_record.py](verify_record.py) uses only exact integer predicates and rational arithmetic. It counts actual regions, not chambers of the infinite supporting planes. Here is the mathematical justification:

1. For each nonempty membership set \(I\), choose one violated strict inequality from each cube outside \(I\). Intersect those halfspaces with all six strict inequalities of each inside cube. The resulting finite family of open convex patches covers exactly the membership stratum. Every region of the stratum is bounded since it lies in an inside cube. Different membership strata cannot connect in the surface complement.
2. The components of this union equal the graph components of nonempty patches, with edges for nonempty overlap. It suffices to test labels differing in one coordinate: if two patches overlap, all intermediate single-coordinate switches contain the same common point. Conversely, every tested adjacency is a genuine intersection. Graph components partition the union into disjoint relatively open sets, each connected by overlaps.
3. Each patch or tested overlap is a strict system with bounded weak relaxation, because at least one cube is inside. Its weak relaxation is a compact polytope. Every vertex is the unique intersection of three independent active planes, including for lower-dimensional relaxations. Enumerate all nonsingular triples of the 24 supporting planes using Cramer's rule. Strict feasibility is equivalent to having, for every required inequality, at least one feasible enumerated vertex strictly satisfying it. Necessity follows by maximizing its slack over the weak relaxation; sufficiency follows by averaging one such vertex per inequality. This also handles coincident planes and weak-only feasible contacts.
4. All four record cubes contain the origin in their interiors. An all-outside point \(x\) follows the ray \(t x\), \(t\ge1\), remaining outside each closed solid by convexity and common origin. Thus there are no bounded all-outside regions. The counter enforces the same common-origin hypothesis for its translated/resized test inputs. The *upper bound* in §1 does not need it.

The exact counts by membership mask (bit \(i\) corresponds to cube \(i\)) are:

| Mask | Components | Nonempty convex patches |
|---:|---:|---:|
|1|26|26|
|2|22|26|
|3|10|10|
|4|22|26|
|5|10|10|
|6|12|12|
|7|6|6|
|8|22|26|
|9|10|10|
|10|12|12|
|11|6|6|
|12|12|12|
|13|6|6|
|14|6|6|
|15|1|1|

The depth profile is \(92,66,24,1\), totaling 183. The three pairs involving cube 0 have \(\beta=11\), eight common-solid vertices, all eight exceptional. The remaining pairs have \(\beta=7\), fourteen vertices, six exceptional. Every triple has 32 common-solid vertices, all on the three boundaries; no two lie in the same common supporting face, so every trace consists of 32 isolated points. The fourfold common solid has 44 vertices, none on all four boundaries; a nonempty common trace would contain a vertex, hence the fourfold trace is empty. This verifies \(D=12,\Delta=0\): inequality (2) is exactly tight at this example.

The verifier also tests 48 rational departures: move one of cubes 1–3 along a coordinate axis by \(\pm 1/10\) or \(\pm 1/100\), or change its half-side by one of those amounts, keeping the other parameters fixed. The largest count was 170. This is a finite test only, not a local or global optimality proof.

## 6. Remaining work

The first target is to prove \(D+\Delta\ge12\) for all four-cube configurations, or find a counterexample with more than 183 regions. In this formulation it suffices to consider four full-dimensional triple common solids, every triple trace having at least 21 components, and at least four exceptional pair contact configurations. In the nonshared-plane case there must be at least 19 pair-labeled exceptional vertices. Use exact incidences (linear equations for the supporting planes), not floating-point near contacts. Enumerate compatible contact patterns modulo cube symmetries, then use geometric inequalities or certified real algebraic feasibility. The contact conditions alone are not a completed finite classification.

The repository's original three-cube Palomar submission remains unchanged. The four-cube Lean file is an uncompiled supplemental draft outside the default build targets; neither the exact rational verifier nor its output is imported by Lean. A future unconditional four-cube Palomar claim requires eliminating the topology parameter, formalizing the geometric contact reduction and the record graph certificate, and resolving the 183–195 gap if a maximum rather than an interval is claimed.

### References

- Existing [three-cube manuscript](../Three/paper/three-cube.pdf), especially the general \(n\)-surface corollary.
- A. Hatcher, *Algebraic Topology*, §§2.2, 3.3, for Mayer–Vietoris and Alexander duality.
- dmi-000, [PROJECT.md](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/PROJECT.md), [HEXA_BOUND_DRAFT.md](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/HEXA_BOUND_DRAFT.md), and [n4_search_report.md](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/n4_search_report.md). The 183 construction and the concentric four-cube question predate this note; the earlier general-polytope draft supplies the MV counting approach.
