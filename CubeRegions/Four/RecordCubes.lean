module

public import CubeRegions.Defs
public import CubeRegions.Four.CertificateCircuits

/-! The four rational frames underlying the 183-region certificate. -/

@[expose] public section

namespace CubeRegions.Four.Record

noncomputable section

/-- The integer row vectors of each local coordinate frame. -/
def axes : Fin 4 → Fin 3 → Fin 3 → ℤ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![12, 30, 20], ![30, -20, 12], ![20, 12, -30]],
    ![![15, 10, -6], ![6, -15, -10], ![-10, 6, -15]],
    ![![-15, -10, -6], ![6, -15, 10], ![-10, 6, 15]]]

def denominator : Fin 4 → ℤ := ![1, 38, 19, 19]

/-- The axes defining the solid are taken from the positive rows of the certificate. -/
theorem face_agrees (i : Fin 4) (j : Fin 3) :
    Certificate.faces[6*i.val + 2*j.val]?.getD default =
      ⟨axes i j 0, axes i j 1, axes i j 2, denominator i⟩ := by
  fin_cases i <;> fin_cases j <;> rfl

def numerator (i : Fin 4) (j : Fin 3) (x : Point) : ℝ :=
  (axes i j 0 : ℝ) * x 0 + (axes i j 1 : ℝ) * x 1 + (axes i j 2 : ℝ) * x 2

private def localCoords (i : Fin 4) (x : Point) : Point :=
  fun j => numerator i j x / (denominator i : ℝ)

private def worldCoords (i : Fin 4) (x : Point) : Point :=
  fun j => ((axes i 0 j : ℝ) * x 0 + (axes i 1 j : ℝ) * x 1 + (axes i 2 j : ℝ) * x 2) /
    (denominator i : ℝ)

private def frame (i : Fin 4) : Point ≃ₗ[ℝ] Point where
  toFun := localCoords i
  invFun := worldCoords i
  left_inv x := by
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [worldCoords, localCoords, numerator, axes, denominator] <;> ring
  right_inv x := by
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [worldCoords, localCoords, numerator, axes, denominator] <;> ring
  map_add' x y := by
    funext j
    simp [localCoords, numerator]
    ring
  map_smul' a x := by
    funext j
    simp [localCoords, numerator, smul_eq_mul]
    ring

/-- Four ordinary cubes of side length two, with the origin as their common center. -/
@[no_expose] def cube (i : Fin 4) : Cube where
  center := 0
  halfSide := 1
  halfSide_pos := zero_lt_one
  frame := (frame i).toContinuousLinearEquiv
  orthogonal x := by
    change squareLength (localCoords i x) = squareLength x
    fin_cases i <;> norm_num [squareLength, localCoords, numerator, axes, denominator] <;> ring

/-- Every cube in the attaining configuration has center zero. -/
@[simp] theorem cube_center (i : Fin 4) : (cube i).center = 0 := rfl

theorem cube_carrier (i : Fin 4) :
    (cube i).carrier = {x | ∀ j, |numerator i j x| ≤ (denominator i : ℝ)} := by
  ext x
  change (∀ j, |localCoords i (x - 0) j| ≤ 1) ↔ _
  rw [sub_zero]
  have hpos : (0 : ℝ) < denominator i := by fin_cases i <;> norm_num [denominator]
  simp [localCoords, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]

end
end CubeRegions.Four.Record
