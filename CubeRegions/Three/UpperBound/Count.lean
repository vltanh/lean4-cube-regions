module

public import Mathlib

/-! Finite counts for pieces of a cube outside two convex obstacles. A label
denotes the ambient connected component of a point. The hypotheses below are
the geometric information needed about vertices, forest edges and middle gaps. -/

@[expose] public section

namespace CubeRegions.Elementary

variable {V E R : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq R]

omit [DecidableEq E] in
/-- In a forest whose edges preserve vertex labels, counting distinct labels
saves one vertex per edge. Each fibre has a least-height vertex, which cannot
be the child of a forest edge in that fibre. -/
theorem forest_label_count (vertices : Finset V) (edges : Finset E)
    (parent child : E → V) (height : V → ℕ) (label : V → R)
    (child_inj : Set.InjOn child (↑edges : Set E))
    (endpoints : ∀ e ∈ edges, parent e ∈ vertices ∧ child e ∈ vertices)
    (decreases : ∀ e ∈ edges, height (parent e) < height (child e))
    (preserves : ∀ e ∈ edges, label (parent e) = label (child e)) :
    (vertices.image label).card + edges.card ≤ vertices.card := by
  classical
  let children := edges.image child
  have hc : children ⊆ vertices := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact (endpoints e he).2
  have cover : vertices.image label ⊆ (vertices \ children).image label := by
    intro r hr
    obtain ⟨v,hv,hvr⟩ := Finset.mem_image.mp hr
    let fibre := vertices.filter fun u => label u = r
    have hvf : v ∈ fibre := Finset.mem_filter.mpr ⟨hv,hvr⟩
    obtain ⟨w,hw,hmin⟩ := fibre.exists_min_image height ⟨v,hvf⟩
    obtain ⟨hwv,hwr⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr ⟨hwv,?_⟩,hwr⟩
    intro hchild
    obtain ⟨e,he,hew⟩ := Finset.mem_image.mp hchild
    have hp : parent e ∈ fibre := Finset.mem_filter.mpr
      ⟨(endpoints e he).1,(preserves e he).trans ((congrArg label hew).trans hwr)⟩
    have hlt : height (parent e) < height w := hew ▸ decreases e he
    exact (not_lt_of_ge (hmin _ hp)) hlt
  have hlabels : (vertices.image label).card ≤ (vertices \ children).card :=
    (Finset.card_le_card cover).trans Finset.card_image_le
  have hcount : children.card = edges.card := Finset.card_image_of_injOn child_inj
  have hrest := Finset.card_sdiff_add_card_eq_card hc
  omega

variable [Fintype V] [Fintype E]

/-- Account for the contributions of free vertices and middle edge gaps on a
cube. The two single-obstacle forest bounds are additive to handle the empty
vertex set. The charge assigns a separate unusable edge to every vertex lying
in both obstacles. Only the common forest needs an orientation here. -/
theorem cube_component_count
    (VB VC : Finset V) (FB FC M : Finset E)
    (parent child : E → V) (height : V → ℕ) (charge : V → E)
    (vertexLabel : V → R) (middleLabel : E → R)
    (vertexCard : Fintype.card V = 8) (edgeCard : Fintype.card E = 12)
    (forestB : VB.card ≤ FB.card + 6) (forestC : VC.card ≤ FC.card + 6)
    (child_inj : Set.InjOn child (↑(FB ∩ FC) : Set E))
    (endpoints : ∀ e ∈ FB ∩ FC, parent e ∈ VB ∩ VC ∧ child e ∈ VB ∩ VC)
    (decreases : ∀ e ∈ FB ∩ FC, height (parent e) < height (child e))
    (preserves : ∀ e ∈ FB ∩ FC, vertexLabel (parent e) = vertexLabel (child e))
    (middle_free : Disjoint M (FB ∪ FC))
    (charge_inj : Set.InjOn charge (↑(Finset.univ \ (VB ∪ VC)) : Set V))
    (charge_free : ∀ v ∈ Finset.univ \ (VB ∪ VC), charge v ∉ (FB ∪ FC) ∪ M) :
    ((VB ∩ VC).image vertexLabel ∪ M.image middleLabel).card ≤ 16 := by
  classical
  let I := Finset.univ \ (VB ∪ VC)
  let J := I.image charge
  have hJ : J.card = I.card := Finset.card_image_of_injOn charge_inj
  have hdis : Disjoint ((FB ∪ FC) ∪ M) J := by
    apply Finset.disjoint_left.mpr
    intro e he hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    exact charge_free v hv he
  have ha : (((FB ∪ FC) ∪ M) ∪ J).card ≤ 12 := by
    simpa [edgeCard] using
      (Finset.card_le_card (Finset.subset_univ (((FB ∪ FC) ∪ M) ∪ J)))
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_union_of_disjoint middle_free.symm, hJ] at ha
  have hb : I.card + (VB ∪ VC).card = 8 := by
    simpa [I, vertexCard] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (VB ∪ VC))
  have he := Finset.card_union_add_card_inter FB FC
  have hv := Finset.card_union_add_card_inter VB VC
  have hvertices := forest_label_count (VB ∩ VC) (FB ∩ FC) parent child height
    vertexLabel child_inj endpoints decreases preserves
  have hm : (M.image middleLabel).card ≤ M.card := Finset.card_image_le
  have hu := Finset.card_union_le ((VB ∩ VC).image vertexLabel) (M.image middleLabel)
  omega

end CubeRegions.Elementary
