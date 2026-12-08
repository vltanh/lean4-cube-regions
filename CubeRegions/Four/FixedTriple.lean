module

public import CubeRegions.Four.BaseRanks
public import CubeRegions.Four.CertificateLabels
public import CubeRegions.Four.ComponentCount
public import CubeRegions.Four.RecordCover

/-! An explicit optimum when three of the four cubes are fixed. -/

@[expose] public section

namespace CubeRegions.Four.Record

noncomputable section

open Set
open CubeRegions.Four.Certificate

/-- The rational arrangement of four congruent concentric cubes encloses exactly 183 regions. -/
theorem record_region_count : Cardinal.mk (BoundedRegion walls) = 183 := by
  let assign (t : Tag) (i : Fin 183) := label t = i.val + 1
  have free (t : Tag) : K t ⊆ wallsᶜ := fun _ hx =>
    cover_point.mpr (Or.inr ⟨t.1, t.2, hx⟩)
  have bounded : Bornology.IsBounded (⋃ t : Tag, K t) := by
    apply patch_union_bounded.subset
    intro x hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨t.1, mem_iUnion.mpr ⟨t.2, ht⟩⟩
  have hn {t : Tag} {x : Point} (hx : x ∈ K t) : 0 < label t := by
    by_contra! he
    have hz : label t = 0 := by omega
    rw [empty_of_label_zero t hz] at hx
    exact hx
  have code : Cardinal.mk (BoundedRegion walls) = Cardinal.mk (Fin 183) := by
    apply card_of_rooted_cover walls outside K assign root
    · exact fun t => cell_open _
    · exact fun t => (cell_convex _).isPreconnected
    · exact bounded
    · exact free
    · exact outside_open
    · exact fun t => (outside_disjoint_patch t.1 t.2).symm
    · exact fun _ hx => outside_component_unbounded hx
    · intro x hx
      rcases cover_point.mp hx with hout | ⟨m,p,hp⟩
      · exact Or.inl hout
      · let t : Tag := ⟨m,p⟩
        have hit : x ∈ K t := hp
        have ht := hn hit
        refine Or.inr ⟨t, labelIndex t ht, ?_, hit⟩
        change label t = label t - 1 + 1
        omega
    · intro s t i j hsi htj hmeet
      obtain ⟨x, hxs, hxt⟩ := hmeet
      change label s = i.val + 1 at hsi
      change label t = j.val + 1 at htj
      have hm : s.1 = t.1 := by
        by_contra h
        exact disjoint_left.mp (patch_disjoint_of_mask_ne h s.2 t.2) hxs hxt
      apply Fin.ext
      by_contra h
      have hne : label s ≠ label t := by omega
      exact disjoint_left.mp (disjoint_of_ne_label hm (hn hxs) (hn hxt) hne) hxs hxt
    · exact root_label
    · intro i
      exact nonempty_of_label_pos _ (by rw [root_label]; omega)
    · intro t i ht
      change label t = i.val + 1 at ht
      have hp : 0 < label t := by omega
      have heq : labelIndex t hp = i := by
        apply Fin.ext
        change label t - 1 = i.val
        omega
      simpa only [heq] using inter_root_nonempty t hp
  simpa using code

/-- The fixed nonidentity triple attains its maximum at the identity cube.
The fourth cube in the upper bound can vary in all geometric parameters. -/
theorem fixed_triple_maximum (top : PolyhedralTopology) :
    IsGreatest {n : Cardinal.{0} | ∃ D : Cube, n = Cardinal.mk (BoundedRegion
      (surfaces (cube 1).carrier (cube 2).carrier (cube 3).carrier D.carrier))} 183 := by
  constructor
  · refine ⟨cube 0, ?_⟩
    have he : surfaces (cube 1).carrier (cube 2).carrier (cube 3).carrier (cube 0).carrier =
        walls := by
      ext x
      simp only [walls, surfaces, Set.mem_union]
      tauto
    rw [he]
    exact record_region_count.symm
  · rintro _ ⟨D, rfl⟩
    exact fixed_triple_fourth_cube_upper top D


/-- Four cubes with a common center may have independent positive side lengths. -/
def Concentric (A B C D : Cube) : Prop :=
  A.center = B.center ∧ A.center = C.center ∧ A.center = D.center

/-- Assembly of the sharp concentric theorem, using the attaining configuration
and the two geometric inputs proved in the companion paper. -/
theorem concentric_maximum_of_paper_inputs (top : PolyhedralTopology)
    (pairGap : ∀ A B : Cube, A.center = B.center →
      pairRank A.toPolyhedron B.toPolyhedron ≤ 7 ∨ pairRank A.toPolyhedron B.toPolyhedron = 11)
    (dense : ∀ A B C D : Cube, Concentric A B C D →
      4 ≤ (sixPairRanks A.toPolyhedron B.toPolyhedron C.toPolyhedron D.toPolyhedron).count 11 →
      Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier)) ≤ 183) :
    IsGreatest {n : Cardinal.{0} | ∃ A B C D : Cube, Concentric A B C D ∧
      n = Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier))} 183 := by
  constructor
  · exact ⟨cube 0, cube 1, cube 2, cube 3, by simp [Concentric], record_region_count.symm⟩
  · rintro _ ⟨A, B, C, D, hc, rfl⟩
    let ranks := sixPairRanks A.toPolyhedron B.toPolyhedron C.toPolyhedron D.toPolyhedron
    by_cases hd : 4 ≤ ranks.count 11
    · exact dense A B C D hc hd
    have gap : ∀ r ∈ ranks, r ≤ 7 ∨ r = 11 := by
      intro r hr
      simp only [ranks, sixPairRanks, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst r
      · exact pairGap A B hc.1
      · exact pairGap A C hc.2.1
      · exact pairGap B C (hc.1.symm.trans hc.2.1)
      · exact pairGap A D hc.2.2
      · exact pairGap B D (hc.1.symm.trans hc.2.2)
      · exact pairGap C D (hc.2.1.symm.trans hc.2.2)
    have h := polyhedra_upper_bound_of_rank_gap top A.toPolyhedron B.toPolyhedron
      C.toPolyhedron D.toPolyhedron 7 (by decide) gap
    simp only [Cube.toPolyhedron_carrier] at h
    apply h.trans
    exact_mod_cast (show 129 + 6 * 7 + (11 - 7) * ranks.count 11 ≤ 183 by omega)

end
end CubeRegions.Four.Record
