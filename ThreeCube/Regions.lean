module

public import Mathlib

/-! A bounded region is one entire connected component of the complement
of the actual polytope surfaces. Using a cardinal in the statements avoids
assigning zero to an infinite set of components. -/

@[expose] public section

namespace ThreeCube

abbrev Point := Fin 3 → ℝ

noncomputable def surfaces (A B C : Set Point) : Set Point :=
  frontier A ∪ frontier B ∪ frontier C

def BoundedRegion (S : Set Point) :=
  {D : Set Point // (∃ x ∈ Sᶜ, D = connectedComponentIn Sᶜ x) ∧ Bornology.IsBounded D}

end ThreeCube
