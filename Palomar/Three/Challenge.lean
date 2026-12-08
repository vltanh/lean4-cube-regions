module

public import Mathlib

/-! The enclosed regions are bounded connected components of the complement in
three-dimensional real coordinate space. Frontiers include all edges and faces;
overlapping or coincident surfaces need no convention about multiplicity. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace CubeRegions

noncomputable section

/-- Real coordinate three-space with its product topology and bornology. -/
abbrev Point := Fin 3 → ℝ

/-- The union of the three topological boundaries. -/
noncomputable def surfaces (A B C : Set Point) : Set Point :=
  frontier A ∪ frontier B ∪ frontier C

/-- A bounded region is the entire connected component containing a point
off all the surfaces. Regions are equal exactly when their point sets agree. -/
def BoundedRegion (S : Set Point) :=
  {D : Set Point // (∃ x ∈ Sᶜ, D = connectedComponentIn Sᶜ x) ∧ Bornology.IsBounded D}

/-- The usual squared Euclidean length of a coordinate vector. -/
def squareLength (x : Point) : ℝ := (x 0)^2 + (x 1)^2 + (x 2)^2

/-- A Euclidean cube given by its center, positive half-side length, and
orthogonal coordinate frame. The center and frame are allowed to vary
independently for each cube. -/
structure Cube where
  center : Point
  halfSide : ℝ
  halfSide_pos : 0 < halfSide
  frame : Point ≃L[ℝ] Point
  orthogonal : ∀ x, squareLength (frame x) = squareLength x

/-- The solid closed cube in the specified frame. -/
def Cube.carrier (Q : Cube) : Set Point :=
  {x | ∀ i, |Q.frame (x - Q.center) i| ≤ Q.halfSide}

namespace Escher

/-- The closed side-two cube turned through 45 degrees about coordinate axis
`i`. Addition of indices is cyclic in `Fin 3`. -/
noncomputable def body (i : Fin 3) : Set Point :=
  {x | |x i| ≤ 1 ∧ |x (i + 1)| + |x (i + 2)| ≤ Real.sqrt 2}

end Escher
end
end CubeRegions
-- END SHARED DEFINITIONS

namespace CubeRegions.Palomar

/-- The three specified cubes enclose exactly 67 bounded regions. -/
theorem escher_region_count :
    Cardinal.mk (BoundedRegion (surfaces (Escher.body 0) (Escher.body 1) (Escher.body 2))) = 67 := by
  sorry

/-- Among all triples of cubes, 67 is both attained and an upper bound. -/
theorem three_cube_maximum :
    IsGreatest {n : Cardinal.{0} | ∃ A B C : Cube,
      n = Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier))} 67 := by
  sorry

end CubeRegions.Palomar
