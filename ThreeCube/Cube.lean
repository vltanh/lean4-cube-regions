module

public import ThreeCube.Regions

/-! Euclidean cubes of arbitrary center, orientation and positive side length.
The coordinate space has its usual product topology. Its squared Euclidean
length, defined below, specifies exactly which linear frames are orthogonal. -/

@[expose] public section

namespace ThreeCube

noncomputable section

open Set

def squareLength (x : Point) : ℝ := (x 0)^2 + (x 1)^2 + (x 2)^2

structure Cube where
  center : Point
  halfSide : ℝ
  halfSide_pos : 0 < halfSide
  frame : Point ≃L[ℝ] Point
  orthogonal : ∀ x, squareLength (frame x) = squareLength x

namespace Cube

def carrier (Q : Cube) : Set Point :=
  {x | ∀ i, |Q.frame (x - Q.center) i| ≤ Q.halfSide}

end Cube
end
end ThreeCube
