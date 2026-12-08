module

public import CubeRegions.Three.Maximum

/-! Proofs of the theorems in the standalone Challenge. -/

@[expose] public section

namespace CubeRegions.Palomar

/-- The three specified cubes enclose exactly 67 bounded regions. -/
theorem escher_region_count :
    Cardinal.mk (BoundedRegion (surfaces (Escher.body 0) (Escher.body 1) (Escher.body 2))) = 67 := by
  exact CubeRegions.Escher.body_region_count

/-- Among all triples of cubes, 67 is both attained and an upper bound. -/
theorem three_cube_maximum :
    IsGreatest {n : Cardinal.{0} | ∃ A B C : Cube,
      n = Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier))} 67 := by
  exact CubeRegions.three_cube_maximum

end CubeRegions.Palomar

#print axioms CubeRegions.Palomar.escher_region_count
#print axioms CubeRegions.Palomar.three_cube_maximum
