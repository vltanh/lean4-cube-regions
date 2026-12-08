import ThreeCube.Cube
import ThreeCube.RegionBound
import ThreeCube.Sharpness

namespace ThreeCube

noncomputable section

theorem cube_upper_bound (A B C : Cube) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier)) ≤ 67 := by
  simpa only [Cube.toPolyhedron_carrier] using
    upper_bound A.toPolyhedron B.toPolyhedron C.toPolyhedron

namespace Escher

private def t : ℝ := Real.sqrt 2 / 2

private theorem t_pos : 0 < t := by unfold t; positivity

private theorem t_sq : t ^ 2 = 1 / 2 := by
  unfold t
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private def coordinates (k : Fin 3) (x : Point) : Point :=
  ![![x 0, t * (x 1 + x 2), t * (x 1 - x 2)],
    ![t * (x 2 - x 0), x 1, t * (x 2 + x 0)],
    ![t * (x 0 + x 1), t * (x 0 - x 1), x 2]] k

private theorem twist_add (u v : ℝ) : t * (t * (u+v) + t * (u-v)) = u := by
  linear_combination (2*u) * t_sq

private theorem twist_sub (u v : ℝ) : t * (t * (u+v) - t * (u-v)) = v := by
  linear_combination (2*v) * t_sq

private theorem involutive (k : Fin 3) : Function.Involutive (coordinates k) := by
  intro x
  funext j
  fin_cases k <;> fin_cases j <;> simp [coordinates, twist_add, twist_sub]

private def linearFrame (k : Fin 3) : Point ≃ₗ[ℝ] Point where
  toFun := coordinates k
  invFun := coordinates k
  left_inv := involutive k
  right_inv := involutive k
  map_add' x y := by
    funext j
    fin_cases k <;> fin_cases j <;> simp [coordinates] <;> ring
  map_smul' a x := by
    funext j
    fin_cases k <;> fin_cases j <;> simp [coordinates, smul_eq_mul] <;> ring

private theorem twist_length (u v : ℝ) :
    (t*(u+v))^2 + (t*(u-v))^2 = u^2 + v^2 := by
  linear_combination (2*(u^2+v^2)) * t_sq

private theorem coordinates_orthogonal (k : Fin 3) (x : Point) :
    squareLength (coordinates k x) = squareLength x := by
  fin_cases k
  · simp [squareLength, coordinates]
    linarith [twist_length (x 1) (x 2)]
  · simp [squareLength, coordinates]
    linarith [twist_length (x 2) (x 0)]
  · simp [squareLength, coordinates]
    linarith [twist_length (x 0) (x 1)]

/-- Each orthogonal frame gives a genuine cube of side two. Reflections in the
local square preserve it, so handedness of the frame does not change the solid. -/
def cube (k : Fin 3) : Cube where
  center := 0
  halfSide := 1
  halfSide_pos := zero_lt_one
  frame := (linearFrame k).toContinuousLinearEquiv
  orthogonal := coordinates_orthogonal k

private theorem scaled_inequality (w : ℝ) : |t*w| ≤ 1 ↔ |w| ≤ Real.sqrt 2 := by
  have ht : t * Real.sqrt 2 = 1 := by
    unfold t
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [abs_mul, abs_of_pos t_pos, ← ht, mul_le_mul_iff_right₀ t_pos]

private theorem diamond (u v : ℝ) :
    (|t*(u+v)| ≤ 1 ∧ |t*(u-v)| ≤ 1) ↔ |u| + |v| ≤ Real.sqrt 2 := by
  rw [scaled_inequality, scaled_inequality, abs_le, abs_le]
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
    simp (disch := assumption) only [abs_of_nonneg, abs_of_nonpos] <;> constructor
  all_goals first
    | rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩; linarith
    | intro h; constructor <;> constructor <;> linarith

private theorem all_three (p : Fin 3 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · rintro ⟨h₀, h₁, h₂⟩ i
    fin_cases i <;> assumption

theorem cube_carrier (k : Fin 3) : (cube k).carrier = body k := by
  ext x
  change (∀ j, |coordinates k (x - 0) j| ≤ 1) ↔
    |x k| ≤ 1 ∧ |x (k+1)| + |x (k+2)| ≤ Real.sqrt 2
  rw [sub_zero, all_three]
  fin_cases k
  · exact and_congr_right' (diamond (x 1) (x 2))
  · have h := diamond (x 2) (x 0)
    change (|t*(x 2 - x 0)| ≤ 1 ∧ |x 1| ≤ 1 ∧ |t*(x 2 + x 0)| ≤ 1) ↔
      |x 1| ≤ 1 ∧ |x 2| + |x 0| ≤ Real.sqrt 2
    tauto
  · have h := diamond (x 0) (x 1)
    change (|t*(x 0 + x 1)| ≤ 1 ∧ |t*(x 0 - x 1)| ≤ 1 ∧ |x 2| ≤ 1) ↔
      |x 2| ≤ 1 ∧ |x 0| + |x 1| ≤ Real.sqrt 2
    tauto

theorem attains :
    Cardinal.mk (BoundedRegion (surfaces (cube 0).carrier (cube 1).carrier (cube 2).carrier)) = 67 := by
  apply le_antisymm (cube_upper_bound _ _ _)
  simpa only [cube_carrier] using lower_bound

end Escher

/-- Hoeflin's unrestricted maximum over all triples of Euclidean cubes. -/
theorem three_cube_maximum :
    IsGreatest {n : Cardinal.{0} | ∃ A B C : Cube,
      n = Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier))} 67 := by
  constructor
  · exact ⟨Escher.cube 0, Escher.cube 1, Escher.cube 2, Escher.attains.symm⟩
  · rintro n ⟨A, B, C, rfl⟩
    exact cube_upper_bound A B C

end
end ThreeCube
