import ThreeCube.Regions
import Mathlib

/-! Supporting planes and vertices in the common boundary of three convex polyhedra.
The polyhedral incidence lemma below is an outstanding formalization obligation. -/

namespace ThreeCube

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

def tripleBoundary (A B C : Polyhedron) : Set Point :=
  frontier A.carrier ∩ frontier B.carrier ∩ frontier C.carrier

def commonSolid (A B C : Polyhedron) : Set Point :=
  A.carrier ∩ B.carrier ∩ C.carrier

/-- Geometric incidence obligation for a compact intersection of at most 18 halfspaces.
In dimensions zero through two the vertex count is at most 18, including an empty
intersection. In dimension three, record Euler's formula, the minimum vertex degree
and the fact that every facet is supported by one of the defining inequalities. -/
private theorem bounded_polyhedron_incidence {ι : Type} [Fintype ι]
    (planes : ι → Halfspace) (hn : Fintype.card ι ≤ 18)
    (K : Set Point) (hK : K = {x | ∀ i, x ∈ (planes i).closedSide}) (hc : IsCompact K) :
    Cardinal.mk (K.extremePoints ℝ) ≤ 18 ∨
      ∃ v e f : ℕ, Cardinal.mk (K.extremePoints ℝ) = (v : Cardinal) ∧
        v + f = e + 2 ∧ 3 * v ≤ 2 * e ∧ f ≤ 18 := by
  sorry

theorem commonSolid_vertex_bound (A B C : Polyhedron) :
    Cardinal.mk ((commonSolid A B C).extremePoints ℝ) ≤ 32 := by
  let planes : Fin 6 ⊕ (Fin 6 ⊕ Fin 6) → Halfspace :=
    Sum.elim A.constraints (Sum.elim B.constraints C.constraints)
  have heq : commonSolid A B C = {x | ∀ i, x ∈ (planes i).closedSide} := by
    ext x
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩ (i | (j | k))
      · exact ha i
      · exact hb j
      · exact hc k
    · exact fun h => ⟨⟨fun i => h (.inl i), fun j => h (.inr (.inl j))⟩,
        fun k => h (.inr (.inr k))⟩
  have hc : IsCompact (commonSolid A B C) :=
    (A.compact_carrier.inter_right B.isClosed_carrier).inter_right C.isClosed_carrier
  rcases bounded_polyhedron_incidence planes (by norm_num) _ heq hc with h | ⟨v,e,f,hv,he,hd,hf⟩
  · exact h.trans (by norm_num)
  · have hbound : v ≤ 32 := by omega
    rw [hv]
    exact_mod_cast hbound

/-- Every triple-boundary point is in the same component of that boundary as
some extreme point of the common solid. No transversality is needed. -/
theorem component_meets_vertex (A B C : Polyhedron) {x : Point} (hx : x ∈ tripleBoundary A B C) :
    ∃ v ∈ (commonSolid A B C).extremePoints ℝ, v ∈ connectedComponentIn (tripleBoundary A B C) x := by
  have ha := hx.1.1
  have hb := hx.1.2
  have hc := hx.2
  rw [A.frontier_eq_iUnion_facet] at ha
  rw [B.frontier_eq_iUnion_facet] at hb
  rw [C.frontier_eq_iUnion_facet] at hc
  obtain ⟨i, hi⟩ := mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := mem_iUnion.mp hb
  obtain ⟨k, hk⟩ := mem_iUnion.mp hc
  let K := commonSolid A B C
  let a := A.constraints i
  let b := B.constraints j
  let c := C.constraints k
  let F : Set Point := ((K ∩ a.plane) ∩ (K ∩ b.plane)) ∩ (K ∩ c.plane)
  have hxK : x ∈ K := ⟨⟨hi.1, hj.1⟩, hk.1⟩
  have hxF : x ∈ F := ⟨⟨⟨hxK, hi.2⟩, ⟨hxK, hj.2⟩⟩, ⟨hxK, hk.2⟩⟩
  have compactK : IsCompact K :=
    (A.compact_carrier.inter_right B.isClosed_carrier).inter_right C.isClosed_carrier
  have convexK : Convex ℝ K := (A.convex_carrier.inter B.convex_carrier).inter C.convex_carrier
  have closedK := compactK.isClosed
  have closedF : IsClosed F := ((closedK.inter a.isClosed_plane).inter
    (closedK.inter b.isClosed_plane)).inter (closedK.inter c.isClosed_plane)
  have compactF : IsCompact F := compactK.of_isClosed_subset closedF fun _ hz => hz.2.1
  have convexF : Convex ℝ F := ((convexK.inter a.convex_plane).inter
    (convexK.inter b.convex_plane)).inter (convexK.inter c.convex_plane)
  have extremeF : IsExtreme ℝ K F :=
    ((a.extreme_plane_section (fun y (hy : y ∈ K) => hy.1.1 i)).inter
      (b.extreme_plane_section (fun y (hy : y ∈ K) => hy.1.2 j))).inter
      (c.extreme_plane_section (fun y (hy : y ∈ K) => hy.2 k))
  have boundaryF : F ⊆ tripleBoundary A B C := by
    intro y hy
    have hyK : y ∈ K := hy.2.1
    exact ⟨⟨A.facet_subset_frontier i ⟨hyK.1.1, hy.1.1.2⟩,
      B.facet_subset_frontier j ⟨hyK.1.2, hy.1.2.2⟩⟩,
      C.facet_subset_frontier k ⟨hyK.2, hy.2.2⟩⟩
  obtain ⟨v, hv⟩ := compactF.extremePoints_nonempty ⟨x, hxF⟩
  exact ⟨v, extremeF.extremePoints_subset_extremePoints hv,
    convexF.isPreconnected.subset_connectedComponentIn hxF boundaryF (extremePoints_subset hv)⟩

theorem tripleBoundary_component_bound (A B C : Polyhedron) :
    Cardinal.mk (ConnectedComponents (tripleBoundary A B C)) ≤ 32 := by
  let T := tripleBoundary A B C
  let V := (commonSolid A B C).extremePoints ℝ
  let W : Set Point := V ∩ T
  let component : W → ConnectedComponents T := fun v => ConnectedComponents.mk ⟨v.1, v.2.2⟩
  have hsurj : Function.Surjective component := by
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    obtain ⟨v, hv, hvc⟩ := component_meets_vertex A B C x.property
    rw [connectedComponentIn_eq_image x.property] at hvc
    obtain ⟨y, hy, rfl⟩ := hvc
    refine ⟨⟨y.1, hv, y.2⟩, ?_⟩
    exact ConnectedComponents.coe_eq_coe'.mpr hy
  calc
    Cardinal.mk (ConnectedComponents T) ≤ Cardinal.mk W := Cardinal.mk_le_of_surjective hsurj
    _ ≤ Cardinal.mk V := Cardinal.mk_le_mk_of_subset inter_subset_left
    _ ≤ 32 := commonSolid_vertex_bound A B C

end
end ThreeCube
