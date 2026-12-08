module

public import CubeRegions.Common.Polyhedron

/-! A homology-free upper bound and finiteness proof for arbitrary triples of
six-halfspace solids. A point outside all solids admits a common escaping ray.
For a point in at least one interior, select an interior or one violated open
halfspace at each solid. There are 127 such choices; each describes a convex set. -/

@[expose] public section

namespace CubeRegions

noncomputable section

open Set

namespace ConvexCover

def walls (P : Fin 3 → Polyhedron) : Set Point := ⋃ i, frontier (P i).carrier

theorem violated {P : Polyhedron} {x : Point} (hx : x ∉ P.carrier) :
    ∃ j, (P.constraints j).offset < (P.constraints j).normal x := by
  classical
  change ¬ ∀ j, (P.constraints j).normal x ≤ (P.constraints j).offset at hx
  push Not at hx
  exact hx

/-- Three linear forms in three dimensions admit a common weak ascent direction.
An invertible matrix realizes the vector (1,1,1); a singular one has a nonzero
kernel vector. -/
private theorem recession_direction (h : Fin 3 → Halfspace) :
    ∃ v : Point, v ≠ 0 ∧ ∀ i, 0 ≤ (h i).normal v := by
  classical
  let L : Point →ₗ[ℝ] Point := LinearMap.pi fun i => (h i).normal.toLinearMap
  by_cases hinj : Function.Injective L
  · obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun _ => (1 : ℝ))
    have hn : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv
      have he := congrFun hv 0
      norm_num at he
    refine ⟨v, hn, fun i => ?_⟩
    have hi : (h i).normal v = 1 := congrFun hv i
    exact hi.symm ▸ zero_le_one
  · have hex : ∃ u w : Point, L u = L w ∧ u ≠ w := by
      by_contra! hker
      exact hinj fun {u w} he => hker u w he
    obtain ⟨u,w,he,hne⟩ := hex
    have hzero : L (u-w) = 0 := by rw [map_sub, he, sub_self]
    exact ⟨u-w, sub_ne_zero.mpr hne, fun i => (show (h i).normal (u-w) = 0 from congrFun hzero i).ge⟩

theorem exterior_unbounded (P : Fin 3 → Polyhedron) {x : Point}
    (out : ∀ i, x ∉ (P i).carrier) :
    ¬ Bornology.IsBounded (connectedComponentIn (walls P)ᶜ x) := by
  classical
  choose j hj using fun i => violated (out i)
  let h (i : Fin 3) := (P i).constraints (j i)
  obtain ⟨v,hv,hw⟩ := recession_direction h
  let ray : Set Point := (fun t : ℝ => x + t • v) '' Ici 0
  have hc : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hconn : IsPreconnected ray := isPreconnected_Ici.image _ hc.continuousOn
  have hx : x ∈ ray := ⟨0, le_rfl, by simp⟩
  have hfree : ray ⊆ (walls P)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hf
    obtain ⟨i, hi⟩ := mem_iUnion.mp hf
    have hle : (h i).normal (x+t • v) ≤ (h i).offset :=
      ((P i).isClosed_carrier.frontier_subset hi) (j i)
    have hstrict : (h i).offset < (h i).normal x := hj i
    have ht' : 0 ≤ t := ht
    rw [map_add, map_smul] at hle
    change (h i).normal x + t * (h i).normal v ≤ (h i).offset at hle
    linarith [mul_nonneg ht' (hw i)]
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hb.subset (hconn.subset_connectedComponentIn hx hfree))
  have hpos := norm_pos_iff.mpr hv
  let t := max 0 ((C + ‖x‖ + 1) / ‖v‖)
  have ht : 0 ≤ t := le_max_left _ _
  have hlarge : C + ‖x‖ + 1 ≤ t * ‖v‖ := (div_le_iff₀ hpos).mp (le_max_right _ _)
  have hsmall := hC (x + t • v) ⟨t, ht, rfl⟩
  have htri := norm_sub_le (x + t • v) x
  rw [show x + t • v - x = t • v by abel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at htri
  linarith

private abbrev Tag := {t : Fin 3 → Option (Fin 6) // ∃ i, t i = none}

private def piece (P : Polyhedron) : Option (Fin 6) → Set Point
  | none => interior P.carrier
  | some j => {x | (P.constraints j).offset < (P.constraints j).normal x}

private def patch (P : Fin 3 → Polyhedron) (t : Tag) : Set Point :=
  ⋂ i, piece (P i) (t.val i)

private theorem convex_patch (P : Fin 3 → Polyhedron) (t : Tag) : Convex ℝ (patch P t) := by
  apply convex_iInter
  intro i
  cases e : t.val i with
  | none => exact (P i).convex_carrier.interior
  | some j => exact convex_halfSpace_gt ((P i).constraints j).normal.toLinearMap.isLinear _

private theorem patch_free (P : Fin 3 → Polyhedron) (t : Tag) : patch P t ⊆ (walls P)ᶜ := by
  intro x hx hf
  obtain ⟨i,hi⟩ := mem_iUnion.mp hf
  have hp := mem_iInter.mp hx i
  cases e : t.val i with
  | none =>
    rw [e] at hp
    rw [(P i).isClosed_carrier.frontier_eq] at hi
    exact hi.2 hp
  | some j =>
    rw [e] at hp
    change ((P i).constraints j).offset < ((P i).constraints j).normal x at hp
    exact (not_lt_of_ge (((P i).isClosed_carrier.frontier_subset hi) j)) hp

private theorem label_exists (P : Fin 3 → Polyhedron) (D : BoundedRegion (walls P)) :
    ∃ t : Tag, ∃ x ∈ patch P t, D.val = connectedComponentIn (walls P)ᶜ x := by
  classical
  obtain ⟨⟨x,hx,he⟩,hb⟩ := D.property
  have hfree (i : Fin 3) : x ∉ frontier (P i).carrier := fun hf => hx (mem_iUnion.mpr ⟨i,hf⟩)
  have hout (i : Fin 3) (hn : x ∉ interior (P i).carrier) : x ∉ (P i).carrier := by
    intro hc
    apply hfree i
    rw [(P i).isClosed_carrier.frontier_eq]
    exact ⟨hc,hn⟩
  have inside : ∃ i, x ∈ interior (P i).carrier := by
    by_contra! hn
    exact exterior_unbounded P (fun i => hout i (hn i)) (he ▸ hb)
  let t : Fin 3 → Option (Fin 6) := fun i =>
    if hm : x ∈ interior (P i).carrier then none else some (violated (hout i hm)).choose
  obtain ⟨i,hi⟩ := inside
  let tag : Tag := ⟨t, ⟨i, by simp [t,hi]⟩⟩
  refine ⟨tag, x, mem_iInter.mpr ?_, he⟩
  intro k
  by_cases hm : x ∈ interior (P k).carrier
  · simp [tag, t, hm, piece]
  · simpa [tag,t,hm,piece] using (violated (hout k hm)).choose_spec

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem tag_count : Fintype.card Tag = 127 := by decide +kernel

private theorem indexed_bound (P : Fin 3 → Polyhedron) :
    Cardinal.mk (BoundedRegion (walls P)) ≤ 127 := by
  classical
  let key (D : BoundedRegion (walls P)) : Tag := (label_exists P D).choose
  have marked (D : BoundedRegion (walls P)) :
      ∃ x ∈ patch P (key D), D.val = connectedComponentIn (walls P)ᶜ x :=
    (label_exists P D).choose_spec
  have hinj : Function.Injective key := by
    intro D E hde
    obtain ⟨x,hx,hd⟩ := marked D
    obtain ⟨y,hy,he⟩ := marked E
    rw [← hde] at hy
    have hmem := (convex_patch P (key D)).isPreconnected.subset_connectedComponentIn
      hx (patch_free P (key D)) hy
    exact Subtype.ext (hd.trans ((connectedComponentIn_eq hmem).trans he.symm))
  calc
    _ ≤ Cardinal.mk Tag := Cardinal.mk_le_of_injective hinj
    _ = 127 := by simp [Cardinal.mk_fintype,tag_count]

/-- Unconditional upper bound for arbitrary positions and degeneracies. -/
theorem upper_bound_127 (A B C : Polyhedron) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier)) ≤ 127 := by
  let P : Fin 3 → Polyhedron := ![A,B,C]
  have h : walls P = surfaces A.carrier B.carrier C.carrier := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((ha | hb) | hc)
      · exact mem_iUnion.mpr ⟨0,ha⟩
      · exact mem_iUnion.mpr ⟨1,hb⟩
      · exact mem_iUnion.mpr ⟨2,hc⟩
  exact h ▸ indexed_bound P

theorem finite_boundedRegions (A B C : Polyhedron) :
    Finite (BoundedRegion (surfaces A.carrier B.carrier C.carrier)) :=
  Cardinal.mk_lt_aleph0_iff.mp <| (upper_bound_127 A B C).trans_lt (by norm_num)

end ConvexCover
end
end CubeRegions
