module

public import CubeRegions.Common.Polyhedron

/-! A single compact solid has exactly one bounded complementary region.
An exterior point violates a supporting halfspace. Its entire open violated
halfspace lies in the same component, and the normal maps it onto an unbounded
interval. This argument also works for redundant constraints. -/

@[expose] public section

namespace CubeRegions

open Set

noncomputable section

namespace Halfspace

private theorem normal_surjective (h : Halfspace) : Function.Surjective h.normal := by
  apply (LinearMap.surjective_iff_ne_zero (f := h.normal.toLinearMap)).mpr
  intro he
  apply h.nonzero
  ext x
  exact congrArg (fun f : Point →ₗ[ℝ] ℝ => f x) he

theorem outside_unbounded (h : Halfspace) :
    ¬ Bornology.IsBounded {x : Point | h.offset < h.normal x} := by
  intro hb
  have image_eq :
      h.normal '' {x : Point | h.offset < h.normal x} = Ioi h.offset := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ht
      obtain ⟨x, hx⟩ := h.normal_surjective t
      refine ⟨x, ?_, hx⟩
      change h.offset < h.normal x
      rwa [hx]
  have him := h.normal.lipschitzWith.isBounded_image hb
  rw [image_eq] at him
  exact (not_bddAbove_Ioi (a := h.offset)) him.bddAbove

end Halfspace

namespace Polyhedron

private theorem interior_in_complement (P : Polyhedron) :
    interior P.carrier ⊆ (frontier P.carrier)ᶜ := by
  intro x hx hf
  rw [P.isClosed_carrier.frontier_eq] at hf
  exact hf.2 hx

theorem component_of_interior (P : Polyhedron) {x : Point} (hx : x ∈ interior P.carrier) :
    connectedComponentIn (frontier P.carrier)ᶜ x = interior P.carrier := by
  have hdomain : (frontier P.carrier)ᶜ = interior P.carrier ∪ P.carrierᶜ := by
    rw [compl_frontier_eq_union_interior, P.isClosed_carrier.isOpen_compl.interior_eq]
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      P.isClosed_carrier.isOpen_compl
    · exact Set.disjoint_left.mpr fun _ hi he => he (interior_subset hi)
    · exact (connectedComponentIn_subset _ _).trans hdomain.le
    · exact ⟨x, mem_connectedComponentIn (P.interior_in_complement hx), hx⟩
  · exact P.convex_carrier.interior.isPreconnected.subset_connectedComponentIn
      hx P.interior_in_complement

theorem unbounded_component_of_exterior (P : Polyhedron) {x : Point} (hx : x ∉ P.carrier) :
    ¬ Bornology.IsBounded (connectedComponentIn (frontier P.carrier)ᶜ x) := by
  classical
  change ¬ ∀ i, x ∈ (P.constraints i).closedSide at hx
  obtain ⟨i, hi⟩ := not_forall.mp hx
  let h := P.constraints i
  let U : Set Point := {y | h.offset < h.normal y}
  have hxU : x ∈ U := by
    change h.offset < h.normal x
    exact lt_of_not_ge hi
  have hc : Convex ℝ U := convex_halfSpace_gt h.normal.toLinearMap.isLinear _
  have hf : U ⊆ (frontier P.carrier)ᶜ := by
    intro y hy hyf
    have hle : h.normal y ≤ h.offset := (P.isClosed_carrier.frontier_subset hyf) i
    exact (not_lt_of_ge hle) hy
  intro hb
  exact h.outside_unbounded (hb.subset (hc.isPreconnected.subset_connectedComponentIn hxU hf))

/-- The only bounded component of the complement of the boundary is the interior. -/
theorem boundedRegion_eq_interior (P : Polyhedron) (D : BoundedRegion (frontier P.carrier)) :
    D.val = interior P.carrier := by
  obtain ⟨⟨x, hx, he⟩, hb⟩ := D.property
  by_cases hin : x ∈ P.carrier
  · have hxi : x ∈ interior P.carrier := by
      by_contra hn
      apply hx
      rw [P.isClosed_carrier.frontier_eq]
      exact ⟨hin, hn⟩
    exact he.trans (P.component_of_interior hxi)
  · exact False.elim (P.unbounded_component_of_exterior hin (he ▸ hb))

theorem boundedRegion_frontier_card (P : Polyhedron) :
    Cardinal.mk (BoundedRegion (frontier P.carrier)) = 1 := by
  have : Subsingleton (BoundedRegion (frontier P.carrier)) :=
    ⟨fun D E => Subtype.ext ((P.boundedRegion_eq_interior D).trans
      (P.boundedRegion_eq_interior E).symm)⟩
  obtain ⟨x, hx⟩ := P.interior_nonempty
  have : Nonempty (BoundedRegion (frontier P.carrier)) :=
    ⟨⟨interior P.carrier, ⟨⟨x, P.interior_in_complement hx, (P.component_of_interior hx).symm⟩,
      P.compact_carrier.isBounded.subset interior_subset⟩⟩⟩
  exact Cardinal.mk_eq_one _

end Polyhedron
end
end CubeRegions
