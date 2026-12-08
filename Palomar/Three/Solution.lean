module

public import ThreeCube.Three.Maximum

/-! Proofs of the theorems in the standalone Challenge. -/

@[expose] public section

namespace ThreeCube.Palomar

/-- The three specified cubes enclose exactly 67 bounded regions. -/
theorem escher_region_count :
    Cardinal.mk (BoundedRegion (surfaces (Escher.body 0) (Escher.body 1) (Escher.body 2))) = 67 := by
  exact ThreeCube.Escher.body_region_count

/-- Among all triples of cubes, 67 is both attained and an upper bound. -/
theorem three_cube_maximum :
    IsGreatest {n : Cardinal.{0} | ∃ A B C : Cube,
      n = Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier))} 67 := by
  exact ThreeCube.three_cube_maximum

end ThreeCube.Palomar

#print axioms ThreeCube.Palomar.escher_region_count
#print axioms ThreeCube.Palomar.three_cube_maximum
