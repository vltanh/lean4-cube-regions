# Formalization of the Cube Regions Problem in Lean 4

[![Lean build](https://github.com/vltanh/lean4-cube-regions/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-cube-regions/actions/workflows/lean_action_ci.yml)

Machine-checked proofs that three Euclidean cube surfaces enclose at most 67
bounded regions and that the Escher compound attains 67. Each cube can have
its own center, orientation and positive side length.

## Definitions

The objects in the theorem statements are defined in
[`CubeRegions/Defs.lean`](CubeRegions/Defs.lean).

### Cubes

A point has three real coordinates. A cube has a center and a positive
half-side length. Its linear coordinate frame preserves squared Euclidean
length. The solid consists of the points whose coordinates in that frame
lie in the closed box.

```lean
abbrev Point := Fin 3 → ℝ

def squareLength (x : Point) : ℝ := (x 0)^2 + (x 1)^2 + (x 2)^2

structure Cube where
  center : Point
  halfSide : ℝ
  halfSide_pos : 0 < halfSide
  frame : Point ≃L[ℝ] Point
  orthogonal : ∀ x, squareLength (frame x) = squareLength x

def Cube.carrier (Q : Cube) : Set Point :=
  {x | ∀ i, |Q.frame (x - Q.center) i| ≤ Q.halfSide}
```

### Bounded regions

The topological frontier of each solid includes its faces, edges and
vertices. A region is a bounded connected component of the complement of
their union. The count uses `Cardinal.mk`, so the upper bound proves
finiteness as well.

```lean
noncomputable def surfaces (A B C : Set Point) : Set Point :=
  frontier A ∪ frontier B ∪ frontier C

def BoundedRegion (S : Set Point) :=
  {D : Set Point // (∃ x ∈ Sᶜ, D = connectedComponentIn Sᶜ x) ∧ Bornology.IsBounded D}
```

### The Escher compound

Rotate the coordinate cube `[-1, 1]³` through 45° about each coordinate
axis. The solid for axis `i` extends from `-1` to `1` along that axis and
has the diamond `|u| + |v| ≤ √2` as its cross-section in the other
coordinates. The coordinate indices are cyclic.

```lean
noncomputable def Escher.body (i : Fin 3) : Set Point :=
  {x | |x i| ≤ 1 ∧ |x (i + 1)| + |x (i + 2)| ≤ Real.sqrt 2}
```

## Results

`CubeRegions.three_cube_maximum` gives a universal upper bound and asserts
that some triple attains it. `CubeRegions.Escher.body_region_count` computes
the count for the explicit Escher solids. [Maximum](CubeRegions/Three/Maximum.lean) · [Escher count](CubeRegions/Three/Escher/Exact.lean)

```lean
theorem three_cube_maximum :
    IsGreatest {n : Cardinal.{0} | ∃ A B C : Cube,
      n = Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier))} 67

theorem Escher.body_region_count :
    Cardinal.mk (BoundedRegion (surfaces (Escher.body 0) (Escher.body 1) (Escher.body 2))) = 67
```

The companion manuscript treats triples of convex polytopes with at most
six facets each. The supplementary Lean theorem for that statement takes
the Alexander duality identifications and the relevant Mayer-Vietoris
sequence fragments as hypotheses in `PolyhedralTopology`.
[Manuscript](docs/Three/paper/three-cube.pdf) · [Polytope bound](CubeRegions/Three/Polytope/RegionBound.lean)

## Proof outline

- A region has a fixed pattern of membership in the cube interiors. A point
  outside all three solids has a ray to infinity. Each pattern inside exactly
  two cubes contributes at most six regions, and the common interior
  contributes at most one. [Region assembly](CubeRegions/Three/UpperBound/RegionAssembly.lean)
- Inside one cube and outside the other two, each component reaches an edge of
  a closed test box in the cube's frame. Free corners and gaps between the
  obstacles represent the components. A forest for each obstacle accounts for
  corners that represent the same component and gives at most 16 regions for
  each single-interior pattern. [Single-interior count](CubeRegions/Three/UpperBound/SingleCount.lean) · [Passage to the open cube](CubeRegions/Three/UpperBound/Transport.lean)
- In the Escher compound, rational witnesses have distinct supporting-plane
  signs. Every feasible sign pattern inside at least one cube belongs to a
  convex chamber containing a witness. [Rational witnesses](CubeRegions/Three/Escher/Sharpness.lean) · [Exact count](CubeRegions/Three/Escher/Exact.lean)

[Elementary proof](docs/Three/paper/elementary-proof.md)

## Prior work

Ronald K. Hoeflin posed the extremal problem as Problem 36 of the Mega Test
in *Omni* (April 1985, p. 129). MathWorld records the count for the Escher
compound and asks whether another arrangement can exceed it.
[MathWorld](https://mathworld.wolfram.com/Cube3-Compound.html)

The `dmi-000/cubes` project studies concentric arrangements and develops the
homological approach used in the companion manuscript.
[Concentric cube results](https://github.com/dmi-000/cubes/blob/main/RESULTS.md)

## Layout

```text
CubeRegions.lean               library entry point
CubeRegions/
├── Defs.lean                cubes, bounded regions and the Escher solids
├── Common/                  halfspaces, polyhedra and cube coordinates
└── Three/
    ├── Maximum.lean         the sharp bound for three cubes
    ├── UpperBound/          the elementary region count
    ├── Escher/              attainment and the exact Escher count
    └── Polytope/            the supplementary homological argument
Palomar/Three/               Challenge, Solution and submission files
docs/Three/                  proof, manuscript and credits
scripts/                     axiom audit and shared-definition check
```

[Module guide](docs/Three/layout.md)

## Verification

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_shared_definitions.py
lake env lake comparator --config=Palomar/Three/comparator.json
```

The project uses Lean `v4.37.0-rc2` and the Mathlib revision in
`lake-manifest.json`. The axiom audit checks the library and Solution against
`propext`, `Classical.choice` and `Quot.sound`. The build reports `sorry`
warnings for the statements in the standalone Challenge. Comparator runs on
Linux with `bwrap` and checks the statements and proof replay.

## Palomar registry

The Challenge imports Mathlib, copies the definitions in `CubeRegions/Defs.lean`
and gives the statements with `sorry` proofs. The Solution proves those
statements from the library. The Comparator configuration pairs the modules,
and the metadata records the scope and provenance of the three-cube case.
[Challenge](Palomar/Three/Challenge.lean) · [Solution](Palomar/Three/Solution.lean) · [Comparator](Palomar/Three/comparator.json) · [Metadata](Palomar/Three/formalization.yaml)

The preflight workflow runs Palomar's mechanical verification on a public
commit. [Palomar preflight](.github/workflows/palomar_preflight_three.yml)

## License

[Apache-2.0](LICENSE)

## Contributors

The-Anh Vu-Le maintains the formalization. [Credits](docs/Three/CREDITS.md)

## Four-cube research extension (partial)

The unrestricted maximum for four cubes is not yet determined. The research note proves the interval **183–195**, reproduces the known rational 183 configuration independently, and restricts any improvement to highly degenerate pair contacts and rich triple intersections. See [four-cube research note](docs/Four/README.md) and [uncompiled supplementary Lean draft](drafts/Four/UpperBound.lean). The existing checked three-cube library and Palomar targets are unchanged.
