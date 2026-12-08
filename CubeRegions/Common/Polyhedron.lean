module

public import CubeRegions.Defs
public import Mathlib

/-! Finite halfspace descriptions, closed solids, facets and their supporting planes. -/

@[expose] public section

namespace CubeRegions

noncomputable section

open Set

structure Halfspace where
  normal : Point →L[ℝ] ℝ
  nonzero : normal ≠ 0
  offset : ℝ

namespace Halfspace

def closedSide (h : Halfspace) : Set Point := {x | h.normal x ≤ h.offset}

def plane (h : Halfspace) : Set Point := {x | h.normal x = h.offset}

theorem isClosed_plane (h : Halfspace) : IsClosed h.plane :=
  isClosed_eq h.normal.continuous continuous_const

theorem convex_closedSide (h : Halfspace) : Convex ℝ h.closedSide :=
  convex_halfSpace_le h.normal.toLinearMap.isLinear h.offset

theorem convex_plane (h : Halfspace) : Convex ℝ h.plane :=
  convex_hyperplane h.normal.toLinearMap.isLinear h.offset

private theorem outside_interior (h : Halfspace) {x : Point} (hx : x ∈ h.plane) :
    x ∉ interior h.closedSide := by
  intro hi
  have hex : ∃ v, h.normal v ≠ 0 := by
    by_contra! hv
    apply h.nonzero
    apply ContinuousLinearMap.ext
    intro v
    simpa using hv v
  obtain ⟨v, hv⟩ := hex
  have hpos : ∃ w, 0 < h.normal w := by
    rcases lt_or_gt_of_ne hv with hn | hp
    · exact ⟨-v, by simpa using hn⟩
    · exact ⟨v, hp⟩
  obtain ⟨w, hw⟩ := hpos
  let f : ℝ → Point := fun t => x + t • w
  have hopen : IsOpen (f ⁻¹' interior h.closedSide) :=
    isOpen_interior.preimage (by dsimp [f]; fun_prop)
  have hzero : (0 : ℝ) ∈ f ⁻¹' interior h.closedSide := by simpa [f] using hi
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  have ht : 0 < ε / 2 := half_pos hε
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    linarith
  have hh : f (ε / 2) ∈ h.closedSide := interior_subset (hb hmem)
  change h.normal (x + (ε / 2) • w) ≤ h.offset at hh
  change h.normal x = h.offset at hx
  rw [map_add, map_smul] at hh
  change h.normal x + ε / 2 * h.normal w ≤ h.offset at hh
  linarith [mul_pos ht hw]

/-- Cutting a set by a supporting plane gives an extreme subset. -/
theorem extreme_plane_section (h : Halfspace) {K : Set Point} (hK : K ⊆ h.closedSide) :
    IsExtreme ℝ K (K ∩ h.plane) := by
  apply IsExposed.isExtreme
  rintro ⟨p, hpK, hp⟩
  refine ⟨h.normal, ?_⟩
  change h.normal p = h.offset at hp
  ext q
  constructor
  · rintro ⟨hq, heq⟩
    change h.normal q = h.offset at heq
    exact ⟨hq, fun y hy => (hK hy : h.normal y ≤ h.offset).trans_eq heq.symm⟩
  · rintro ⟨hq, hmax⟩
    exact ⟨hq, le_antisymm (hK hq) (hp ▸ hmax p hpK)⟩

end Halfspace

/-- Compact solid described by at most six genuine closed halfspaces in ℝ³.
Repeated inequalities allow fewer than six facets. -/
structure Polyhedron where
  constraints : Fin 6 → Halfspace
  compact_carrier : IsCompact {x : Point | ∀ i, x ∈ (constraints i).closedSide}
  interior_nonempty : (interior {x : Point | ∀ i, x ∈ (constraints i).closedSide}).Nonempty

namespace Polyhedron

def carrier (P : Polyhedron) : Set Point := {x | ∀ i, x ∈ (P.constraints i).closedSide}

/-- The supported boundary piece may be empty when a constraint is redundant. -/
def facet (P : Polyhedron) (i : Fin 6) : Set Point := P.carrier ∩ (P.constraints i).plane

theorem isClosed_carrier (P : Polyhedron) : IsClosed P.carrier :=
  P.compact_carrier.isClosed

theorem convex_carrier (P : Polyhedron) : Convex ℝ P.carrier := by
  have heq : P.carrier = ⋂ i, (P.constraints i).closedSide := by
    ext x
    simp [carrier]
  rw [heq]
  exact convex_iInter fun i => (P.constraints i).convex_closedSide

theorem convex_facet (P : Polyhedron) (i : Fin 6) : Convex ℝ (P.facet i) :=
  P.convex_carrier.inter (P.constraints i).convex_plane

theorem isClosed_facet (P : Polyhedron) (i : Fin 6) : IsClosed (P.facet i) :=
  P.isClosed_carrier.inter (P.constraints i).isClosed_plane

theorem frontier_eq_iUnion_facet (P : Polyhedron) :
    frontier P.carrier = ⋃ i, P.facet i := by
  rw [P.isClosed_carrier.frontier_eq]
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    by_contra hm
    have hstrict : ∀ i, (P.constraints i).normal x < (P.constraints i).offset := by
      intro i
      apply lt_of_le_of_ne (hx i)
      exact fun heq => hm (mem_iUnion.mpr ⟨i, hx, heq⟩)
    let U : Set Point := ⋂ i, {y | (P.constraints i).normal y < (P.constraints i).offset}
    have hopen : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_lt (P.constraints i).normal.continuous continuous_const
    have hsub : U ⊆ P.carrier := by
      intro y hy i
      have hlt : (P.constraints i).normal y < (P.constraints i).offset := mem_iInter.mp hy i
      exact hlt.le
    exact hxi (interior_maximal hsub hopen (mem_iInter.mpr hstrict))
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine ⟨hi.1, ?_⟩
    intro hxi
    exact (P.constraints i).outside_interior hi.2
      (interior_mono (show P.carrier ⊆ (P.constraints i).closedSide from fun y hy => hy i) hxi)

theorem facet_subset_frontier (P : Polyhedron) (i : Fin 6) :
    P.facet i ⊆ frontier P.carrier := by
  rw [P.frontier_eq_iUnion_facet]
  exact subset_iUnion _ i

end Polyhedron

end
end CubeRegions
