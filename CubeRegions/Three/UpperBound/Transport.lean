module

public import CubeRegions.Three.UpperBound.SingleCount
public import CubeRegions.Common.CubePolyhedron

/-! Pass from closed, axis-aligned test boxes to the interior of an arbitrary
Euclidean cube, while carrying both six-halfspace obstacles along in the same
coordinates. Only a common box for seventeen representatives is needed. -/

@[expose] public section

namespace CubeRegions.Elementary

open Set

noncomputable section

/-- Every finite collection of representatives in an open box fits in a
strictly smaller closed box. If its members came from distinct open regions,
they remain distinct in the smaller space. -/
theorem open_box_single_count (R : ℝ) (hR : 0 < R) (p q : Fin 6 → Halfspace) :
    Cardinal.mk (ConnectedComponents ↥(openBox R ∩ (solid p)ᶜ ∩ (solid q)ᶜ)) ≤ 16 := by
  classical
  let U := openBox R ∩ (solid p)ᶜ ∩ (solid q)ᶜ
  change Cardinal.mk (ConnectedComponents U) ≤ 16
  by_contra h
  have hlt : (16 : Cardinal) < Cardinal.mk (ConnectedComponents U) := lt_of_not_ge h
  have h17 : (17 : Cardinal) ≤ Cardinal.mk (ConnectedComponents U) := by
    calc
      (17 : Cardinal) = ((16 : ℕ) : Cardinal) + 1 := by norm_num
      _ ≤ _ := (Cardinal.natCast_add_one_le_iff (n := 16)).mpr hlt
  obtain ⟨e⟩ : Nonempty (Fin 17 ↪ ConnectedComponents U) :=
    (Cardinal.le_def _ _).mp (by simpa only [Cardinal.mk_fin, Nat.cast_ofNat] using h17)
  choose x hx using fun i : Fin 17 => ConnectedComponents.surjective_coe (e i)
  let radius (ij : Fin 17 × Fin 3) := |(x ij.1).val ij.2|
  obtain ⟨ij,_,hmax⟩ := Finset.univ.exists_max_image radius Finset.univ_nonempty
  have hsmall : radius ij < R := (x ij.1).property.1.1 ij.2
  have hnonneg : 0 ≤ radius ij := abs_nonneg _
  let r := (radius ij + R) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hrr : radius ij ≤ r := by dsimp [r]; linarith
  let W := box r ∩ (solid p)ᶜ ∩ (solid q)ᶜ
  have hWU : W ⊆ U := by
    intro y hy
    exact ⟨⟨fun j => (hy.1.1 j).trans_lt hrR, hy.1.2⟩, hy.2⟩
  let pt (i : Fin 17) : W := ⟨(x i).val,
    ⟨⟨fun j => (hmax (i,j) (Finset.mem_univ _)).trans hrr, (x i).property.1.2⟩,
      (x i).property.2⟩⟩
  let inclusion : W → U := Set.inclusion hWU
  have hc : Continuous inclusion := continuous_inclusion hWU
  have hi : Function.Injective (fun i => ConnectedComponents.mk (pt i)) := by
    intro i j hij
    apply e.injective
    calc
      e i = ConnectedComponents.mk (x i) := (hx i).symm
      _ = ConnectedComponents.mk (x j) := congrArg hc.connectedComponentsMap hij
      _ = e j := hx j
  have hcard := (Cardinal.mk_le_of_injective hi).trans (closed_box_single_count r hr p q)
  rw [Cardinal.mk_fin] at hcard
  norm_num at hcard

/-- Transform points of the coordinate cube back to the original ambient space. -/
private def world (A : Cube) : Point ≃ₜ Point where
  toFun y := A.frame.symm y + A.center
  invFun x := A.frame (x - A.center)
  left_inv y := by simp
  right_inv x := by simp
  continuous_toFun := A.frame.symm.continuous.add continuous_const
  continuous_invFun := A.frame.continuous.comp (continuous_id.sub continuous_const)

private theorem preimage_cube (A : Cube) : world A ⁻¹' A.carrier = box A.halfSide := by
  ext y
  simp [world, Cube.carrier, box]

private theorem interior_box (r : ℝ) : interior (box r) = openBox r := by
  have h : box r = (Set.univ : Set (Fin 3)).pi (fun _ => Set.Icc (-r) r) := by
    ext x
    simp [box, abs_le, Pi.le_def, forall_and]
  rw [h, interior_pi_set Set.finite_univ]
  ext x
  simp [Set.mem_pi, interior_Icc, openBox, abs_lt]

private theorem preimage_interior_cube (A : Cube) :
    world A ⁻¹' interior A.carrier = openBox A.halfSide := by
  rw [(world A).preimage_interior, preimage_cube, interior_box]

/-- A support inequality h(x) ≤ b becomes h(Q⁻¹y) ≤ b − h(c) under x = Q⁻¹y+c. -/
private def pullSide (A : Cube) (h : Halfspace) : Halfspace where
  normal := h.normal.comp A.frame.symm.toContinuousLinearMap
  nonzero := by
    intro hz
    apply h.nonzero
    apply ContinuousLinearMap.ext
    intro x
    have he := congrArg (fun L : Point →L[ℝ] ℝ => L (A.frame x)) hz
    simpa using he
  offset := h.offset - h.normal A.center

private theorem mem_pullSide (A : Cube) (h : Halfspace) (y : Point) :
    y ∈ (pullSide A h).closedSide ↔ world A y ∈ h.closedSide := by
  change h.normal (A.frame.symm y) ≤ h.offset - h.normal A.center ↔
    h.normal (A.frame.symm y + A.center) ≤ h.offset
  rw [map_add, le_sub_iff_add_le]

private def pullCube (A B : Cube) (i : Fin 6) : Halfspace :=
  pullSide A (B.toPolyhedron.constraints i)

private theorem preimage_obstacle (A B : Cube) :
    world A ⁻¹' B.carrier = solid (pullCube A B) := by
  rw [← B.toPolyhedron_carrier]
  ext y
  change (∀ i, world A y ∈ (B.toPolyhedron.constraints i).closedSide) ↔
    ∀ i, y ∈ (pullSide A (B.toPolyhedron.constraints i)).closedSide
  exact forall_congr' fun i => (mem_pullSide A _ y).symm

/-- At most sixteen components lie inside A and outside both other closed cubes.
Their centers, orthogonal frames and positive side lengths are independent. -/
theorem cube_single_count (A B C : Cube) :
    Cardinal.mk (ConnectedComponents ↥(interior A.carrier ∩ B.carrierᶜ ∩ C.carrierᶜ)) ≤ 16 := by
  let W := interior A.carrier ∩ B.carrierᶜ ∩ C.carrierᶜ
  let U := openBox A.halfSide ∩ (solid (pullCube A B))ᶜ ∩ (solid (pullCube A C))ᶜ
  have pre : world A ⁻¹' W = U := by
    change world A ⁻¹' (interior A.carrier ∩ B.carrierᶜ ∩ C.carrierᶜ) = _
    simp only [Set.preimage_inter, Set.preimage_compl, preimage_interior_cube, preimage_obstacle, U]
  let go (y : U) : W := ⟨world A y.val, by
    change y.val ∈ world A ⁻¹' W
    rw [pre]
    exact y.property⟩
  have hg : Continuous go := ((world A).continuous.comp continuous_subtypeVal).subtype_mk _
  have surj : Function.Surjective go := by
    intro x
    have hlocal : (world A).symm x.val ∈ U := by
      rw [← pre]
      change world A ((world A).symm x.val) ∈ W
      rw [(world A).apply_symm_apply]
      exact x.property
    exact ⟨⟨(world A).symm x.val, hlocal⟩, Subtype.ext ((world A).apply_symm_apply x.val)⟩
  have hs : Function.Surjective hg.connectedComponentsMap := by
    intro c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y,rfl⟩ := surj x
    exact ⟨ConnectedComponents.mk y, rfl⟩
  exact (Cardinal.mk_le_of_surjective hs).trans
    (open_box_single_count A.halfSide A.halfSide_pos (pullCube A B) (pullCube A C))

end
end CubeRegions.Elementary
