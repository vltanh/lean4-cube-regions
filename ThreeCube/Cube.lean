import ThreeCube.UpperGeometry

/-! Euclidean cubes of arbitrary center, orientation and positive side length.
The coordinate space has its usual product topology. Its squared Euclidean
length, defined below, specifies exactly which linear frames are orthogonal. -/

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

private def row (Q : Cube) (i : Fin 3) : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).comp Q.frame.toContinuousLinearMap

private theorem row_ne_zero (Q : Cube) (i : Fin 3) : Q.row i ≠ 0 := by
  intro h
  let u : Point := fun _ => 1
  have he := congrArg (fun f : Point →L[ℝ] ℝ => f (Q.frame.symm u)) h
  simpa [row, u] using he

private def side (Q : Cube) : Fin 3 ⊕ Fin 3 → Halfspace
  | .inl i => ⟨Q.row i, Q.row_ne_zero i, Q.halfSide + Q.row i Q.center⟩
  | .inr i => ⟨-Q.row i, neg_ne_zero.mpr (Q.row_ne_zero i), Q.halfSide - Q.row i Q.center⟩

private def sixSides (Q : Cube) (i : Fin 6) : Halfspace :=
  Q.side (finSumFinEquiv.symm i)

private theorem sixSides_carrier (Q : Cube) :
    {x : Point | ∀ i, x ∈ (Q.sixSides i).closedSide} = Q.carrier := by
  ext x
  constructor
  · intro h i
    have up := h (finSumFinEquiv (Sum.inl i : Fin 3 ⊕ Fin 3))
    have lo := h (finSumFinEquiv (Sum.inr i : Fin 3 ⊕ Fin 3))
    simp [sixSides, side, Halfspace.closedSide, row] at up lo
    rw [map_sub, Pi.sub_apply, abs_le]
    constructor <;> linarith
  · intro h i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective i
    cases j with
    | inl j =>
      have hj := abs_le.mp (h j)
      simp only [map_sub, Pi.sub_apply] at hj
      simp [sixSides, side, Halfspace.closedSide, row]
      linarith [hj.2]
    | inr j =>
      have hj := abs_le.mp (h j)
      simp only [map_sub, Pi.sub_apply] at hj
      simp [sixSides, side, Halfspace.closedSide, row]
      linarith [hj.1]

theorem compact_carrier (Q : Cube) : IsCompact Q.carrier := by
  let box : Set Point := Icc (fun _ => -Q.halfSide) (fun _ => Q.halfSide)
  let move : Point → Point := fun y => Q.frame.symm y + Q.center
  have hbox : IsCompact box := isCompact_Icc
  have hm : Continuous move := Q.frame.symm.continuous.add continuous_const
  have image_eq : move '' box = Q.carrier := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      have h := abs_le.mpr (And.intro (hy.1 i) (hy.2 i))
      simpa [move] using h
    · intro h
      refine ⟨Q.frame (x - Q.center), ⟨fun i => (abs_le.mp (h i)).1,
        fun i => (abs_le.mp (h i)).2⟩, ?_⟩
      simp [move]
  exact image_eq ▸ hbox.image hm

theorem interior_nonempty (Q : Cube) : (interior Q.carrier).Nonempty := by
  let U : Set Point := ⋂ i : Fin 3, {x : Point | |Q.frame (x - Q.center) i| < Q.halfSide}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hs : U ⊆ Q.carrier := fun _ h i => (mem_iInter.mp h i).le
  refine ⟨Q.center, interior_maximal hs ho (mem_iInter.mpr ?_)⟩
  intro i
  simpa using Q.halfSide_pos

def toPolyhedron (Q : Cube) : Polyhedron where
  constraints := Q.sixSides
  compact_carrier := Q.sixSides_carrier.symm ▸ Q.compact_carrier
  interior_nonempty := Q.sixSides_carrier.symm ▸ Q.interior_nonempty

@[simp] theorem toPolyhedron_carrier (Q : Cube) : Q.toPolyhedron.carrier = Q.carrier :=
  Q.sixSides_carrier

end Cube
end
end ThreeCube
