# The three-cube problem

**Three cube surfaces enclose at most 67 bounded regions in three-dimensional space.** The cubes may have arbitrary centers, orientations and positive side lengths. Three congruent cubes in the Escher compound attain the maximum. A region is an entire connected component of the complement of the union of the three surfaces.

[Read the proof (PDF)](paper/three-cube.pdf) · [TeX source](paper/three-cube.tex) · [Unrestricted Lean statement](ThreeCube/Maximum.lean)

## Why the upper bound is 67

The proof works for any three bounded, full-dimensional convex polytopes with at most six facets each. Let $T$ be the common part of all three boundaries and $K$ the intersection of the three solids. At each point of $T$, choose one incident supporting plane from each polytope. The three planes cut out a face of $K$ lying entirely in $T$. This joins the point to a vertex of $K$ in the same component of $T$. The solid $K$ has at most 18 defining halfspaces and at most 32 vertices, including in lower-dimensional cases. Consequently $T$ has at most 32 components even when faces coincide.

Each pair of boundaries has first Betti number at most 11. Alexander duality and Mayer–Vietoris then bound the number of bounded regions by $3+3\cdot11+(32-1)=67$. The construction attains 48 regions inside exactly one cube, 18 inside exactly two, and one inside all three.

## Lean formalization status

The Lean 4 source is an **uncompiled draft**. Its main theorem, `ThreeCube.three_cube_maximum`, states the maximum over all triples of Euclidean cubes. The project pins Lean and mathlib in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). The manuscript gives the mathematical proofs of all six lemmas whose Lean bodies currently contain `sorry` or cites the underlying standard results. The scripts have yet to be elaborated and may require additional fixes.

| Source | Contents |
| --- | --- |
| [Regions](ThreeCube/Regions.lean) | Cube surfaces and bounded components of their complement |
| [UpperGeometry](ThreeCube/UpperGeometry.lean) | Supporting halfspaces, extreme points, and the 32-component bound. The polyhedral incidence lemma remains open in Lean. |
| [RegionBound](ThreeCube/RegionBound.lean) | Rational Betti numbers and the count of 67. Five lemmas remain open in Lean, covering the second Betti number of a boundary sphere, two applications of Alexander duality, and two Mayer–Vietoris inequalities. |
| [Cube](ThreeCube/Cube.lean) | Cubes with arbitrary centers, positive half-side lengths, and orthogonal frames, represented by six halfspaces |
| [Sharpness](ThreeCube/Sharpness.lean) | The three explicit solids, 67 rational witnesses, and a supporting-plane sign argument separating their components |
| [Maximum](ThreeCube/Maximum.lean) | Orthogonal frames for the witness cubes, attainment, and the unrestricted maximum |

## Earlier work

Hoeflin posed the problem in 1985. MathWorld records the 67-cell Escher construction and asks whether another placement can exceed it. [Hoeflin's wording, problem 26](https://megasociety.org/admission/power/) · [MathWorld](https://mathworld.wolfram.com/Cube3-Compound.html) · [Hart's cube compounds](https://www.georgehart.com/virtual-polyhedra/compound-cubes-info.html)

The earlier `dmi-000/cubes` draft gives the Mayer–Vietoris reduction, the pair bound 11, and a general triple-boundary bound of 72. The common-face argument above lowers that last bound to 32. [Earlier general bound, §§2–3 and 6](https://github.com/dmi-000/cubes/blob/be551bc5e1c7c83e42399971b42c5d3299572067/HEXA_BOUND_DRAFT.md)
