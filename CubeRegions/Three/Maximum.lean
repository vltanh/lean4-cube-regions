module

public import CubeRegions.Common.CubePolyhedron
public import CubeRegions.Three.UpperBound.RegionAssembly
public import CubeRegions.Three.UpperBound.Transport
public import CubeRegions.Three.Escher.Exact

@[expose] public section

namespace CubeRegions

noncomputable section

theorem cube_upper_bound (A B C : Cube) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier)) ≤ 67 := by
  have single (X Y Z : Cube) :
      Cardinal.mk (ConnectedComponents (Elementary.singleStratum
        X.toPolyhedron Y.toPolyhedron Z.toPolyhedron)) ≤ 16 := by
    have h : Elementary.singleStratum X.toPolyhedron Y.toPolyhedron Z.toPolyhedron =
        interior X.carrier ∩ Y.carrierᶜ ∩ Z.carrierᶜ := by
      simp only [Elementary.singleStratum, Cube.toPolyhedron_carrier]
    rw [h]
    exact Elementary.cube_single_count X Y Z
  simpa only [Cube.toPolyhedron_carrier] using
    Elementary.regions_le_of_single_bounds A.toPolyhedron B.toPolyhedron C.toPolyhedron
      (single A B C) (single B C A) (single C A B)

/-- Hoeflin's unrestricted maximum over all triples of Euclidean cubes. -/
theorem three_cube_maximum :
    IsGreatest {n : Cardinal.{0} | ∃ A B C : Cube,
      n = Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier))} 67 := by
  constructor
  · exact ⟨Escher.cube 0, Escher.cube 1, Escher.cube 2, Escher.attains.symm⟩
  · rintro n ⟨A, B, C, rfl⟩
    exact cube_upper_bound A B C

end
end CubeRegions
