module

public import CubeRegions.Three.UpperBound.Count
public import CubeRegions.Three.UpperBound.EdgeGap
public import CubeRegions.Three.UpperBound.EdgeReach
public import CubeRegions.Three.UpperBound.Forest

/-! A closed cube minus two six-halfspace solids has at most sixteen
components. Each component contains a free vertex or the middle gap on an
edge. A pair of corner forests accounts for multiple vertices in one component
and for edges on which a middle gap is impossible. -/

@[expose] public section

namespace CubeRegions.Elementary

noncomputable section
open Set

private abbrev remainder (r : ℝ) (p q : Fin 6 → Halfspace) :=
  box r ∩ (solid p)ᶜ ∩ (solid q)ᶜ

private abbrev label (r : ℝ) (p q : Fin 6 → Halfspace) (x : Point) :=
  connectedComponentIn (remainder r p q) x

private abbrev cut (r : ℝ) (p : Fin 6 → Halfspace) (e : Edge) :=
  (edgePoint r e) ⁻¹' solid p

private abbrev gap (r : ℝ) (p q : Fin 6 → Halfspace) (e : Edge) :=
  Middle (cut r p e) (cut r q e) (-r) r

private def gaps (r : ℝ) (p q : Fin 6 → Halfspace) : Finset Edge := by
  classical
  exact Finset.univ.filter fun e => ∃ t, gap r p q e t

private theorem in_gaps {r p q e} : e ∈ gaps r p q ↔ ∃ t, gap r p q e t := by
  classical
  simp [gaps]

private def middleLabel (r : ℝ) (p q : Fin 6 → Halfspace) (e : Edge) : Set Point := by
  classical
  exact if h : ∃ t, gap r p q e t then label r p q (edgePoint r e h.choose) else ∅

private def vertexLabel (r : ℝ) (p q : Fin 6 → Halfspace) (v : Corner) :=
  label r p q (cornerPoint r v)

private def labels (r : ℝ) (p q : Fin 6 → Halfspace) : Finset (Set Point) := by
  classical
  exact ((obstacleVertices r p ∩ obstacleVertices r q).image (vertexLabel r p q)) ∪
    (gaps r p q).image (middleLabel r p q)

private def param (r : ℝ) (s : Bool) := if s then r else -r

private theorem end_param (r : ℝ) (e : Edge) (s : Bool) :
    edgePoint r e (param r s) = cornerPoint r (endCorner e s) := by
  cases s <;> simp [param]

private theorem param_mem {r : ℝ} (hr : 0 ≤ r) (s : Bool) : param r s ∈ Icc (-r) r := by
  cases s
  · exact ⟨le_rfl, neg_le_self hr⟩
  · exact ⟨neg_le_self hr, le_rfl⟩

private theorem edge_same {r : ℝ} (hr : 0 ≤ r) (p q : Fin 6 → Halfspace) (e : Edge)
    {a b : ℝ} (ha : a ∈ Icc (-r) r) (hb : b ∈ Icc (-r) r)
    (hc : ∀ z ∈ uIcc a b, z ∉ cut r p e ∪ cut r q e) :
    label r p q (edgePoint r e a) = label r p q (edgePoint r e b) := by
  let g := edgePoint r e
  have hpre : IsPreconnected (g '' uIcc a b) :=
    isPreconnected_uIcc.image _ (edge_continuous r e).continuousOn
  have sub : g '' uIcc a b ⊆ remainder r p q := by
    rintro _ ⟨t,ht,rfl⟩
    have hi := uIcc_subset_Icc ha hb ht
    exact ⟨⟨edge_in_box hr (abs_le.mpr hi) e, fun h => hc t ht (Or.inl h)⟩,
      fun h => hc t ht (Or.inr h)⟩
  exact connectedComponentIn_eq
    (hpre.subset_connectedComponentIn (mem_image_of_mem _ left_mem_uIcc) sub
      (mem_image_of_mem _ right_mem_uIcc))

private theorem edge_covered {r : ℝ} (hr : 0 ≤ r) (p q : Fin 6 → Halfspace) (e : Edge)
    {t : ℝ} (ht : t ∈ Icc (-r) r) (hf : t ∉ cut r p e ∪ cut r q e) :
    label r p q (edgePoint r e t) ∈ labels r p q := by
  classical
  have from_end (s : Bool) (clear : ∀ z ∈ uIcc (param r s) t, z ∉ cut r p e ∪ cut r q e) :
      label r p q (edgePoint r e t) ∈ labels r p q := by
    have hn := clear _ left_mem_uIcc
    change edgePoint r e (param r s) ∉ solid p ∪ solid q at hn
    rw [end_param] at hn
    have hv : endCorner e s ∈ obstacleVertices r p ∩ obstacleVertices r q :=
      Finset.mem_inter.mpr ⟨mem_obstacleVertices.mpr (outside_iff.mp (fun h => hn (Or.inl h))),
        mem_obstacleVertices.mpr (outside_iff.mp (fun h => hn (Or.inr h)))⟩
    have eq := edge_same hr p q e (param_mem hr s) ht clear
    rw [end_param] at eq
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hv,eq⟩)
  by_cases hl : ∃ z ∈ Icc (-r) t, z ∈ cut r p e ∪ cut r q e
  · by_cases hh : ∃ z ∈ Icc t r, z ∈ cut r p e ∪ cut r q e
    · have hgap : gap r p q e t := ⟨ht,hf,hl,hh⟩
      have h : ∃ z, gap r p q e z := ⟨t,hgap⟩
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨e,in_gaps.mpr h,?_⟩
      simp only [middleLabel, dite_eq_left h]
      exact edge_same hr p q e h.choose_spec.within ht
        (h.choose_spec.clear_between (edge_interval _ _ _) (edge_interval _ _ _) hgap)
    · apply from_end true
      intro z hz h
      exact hh ⟨z,by simpa [param, uIcc_of_ge ht.2] using hz,h⟩
  · apply from_end false
    intro z hz h
    exact hl ⟨z,by simpa [param, uIcc_of_le ht.1] using hz,h⟩

private theorem all_covered {r : ℝ} (hr : 0 < r) (p q : Fin 6 → Halfspace) {x : Point}
    (hx : x ∈ remainder r p q) : label r p q x ∈ labels r p q := by
  obtain ⟨i,hi⟩ := outside_iff.mp hx.1.2
  obtain ⟨j,hj⟩ := outside_iff.mp hx.2
  obtain ⟨e,t,ht,hp,hq⟩ := exists_edgePoint_inequalities hr x hx.1.1 (p i).normal (q j).normal
  let T := box r ∩ {y | (p i).offset < (p i).normal y} ∩ {y | (q j).offset < (q j).normal y}
  have cv : Convex ℝ T := ((convex_box r).inter
    (convex_halfSpace_gt (p i).normal.toLinearMap.isLinear _)).inter
    (convex_halfSpace_gt (q j).normal.toLinearMap.isLinear _)
  have sub : T ⊆ remainder r p q := fun y hy => ⟨⟨hy.1.1,outside_iff.mpr ⟨i,hy.1.2⟩⟩,
    outside_iff.mpr ⟨j,hy.2⟩⟩
  have ymem : edgePoint r e t ∈ T := ⟨⟨edge_in_box hr.le ht e,hi.trans_le hp⟩,hj.trans_le hq⟩
  have eq := connectedComponentIn_eq
    (cv.isPreconnected.subset_connectedComponentIn (show x ∈ T from ⟨⟨hx.1.1,hi⟩,hj⟩) sub ymem)
  have ff := sub ymem
  rw [show label r p q x = label r p q (edgePoint r e t) from eq]
  exact edge_covered hr.le p q e (abs_le.mp ht) (fun h => h.elim ff.1.2 ff.2)

-- Orient the two square faces with fixed third coordinate cyclically.
private def charge (v : Corner) : Edge :=
  if v 0 = v 1 then (0,v 1,v 2) else (1,v 2,v 0)

private theorem charge_unique : ∀ v w : Corner, charge v = charge w → v = w := by decide +kernel
private theorem charge_endpoint : ∀ v : Corner, ∃ b, endCorner (charge v) b = v := by decide +kernel

private theorem labels_bound {r : ℝ} (hr : 0 < r) (p q : Fin 6 → Halfspace) :
    (labels r p q).card ≤ 16 := by
  classical
  let F := obstacle_forest r hr.le p
  let G := obstacle_forest r hr.le q
  have endsFree {e : Edge} (he : e ∈ F.edges ∩ G.edges) (s : Bool) :
      endCorner e s ∈ obstacleVertices r p ∩ obstacleVertices r q := by
    obtain ⟨i,hi⟩ := F.guard _ (Finset.mem_inter.mp he).1
    obtain ⟨j,hj⟩ := G.guard _ (Finset.mem_inter.mp he).2
    exact Finset.mem_inter.mpr ⟨mem_obstacleVertices.mpr ⟨i,hi s⟩,mem_obstacleVertices.mpr ⟨j,hj s⟩⟩
  apply cube_component_count (obstacleVertices r p) (obstacleVertices r q)
    F.edges G.edges (gaps r p q) F.parent F.child F.height charge (vertexLabel r p q)
    (middleLabel r p q) (by norm_num [Corner, Fintype.card_fun])
    (by norm_num [Edge, Fintype.card_prod]) F.card_bound G.card_bound
  · intro e he f hf h
    exact F.child_injective (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp hf).1 h
  · intro e he
    obtain ⟨s,hc,hp⟩ := F.ends _ (Finset.mem_inter.mp he).1
    rw [hc,hp]
    exact ⟨endsFree he _,endsFree he _⟩
  · intro e he
    exact F.decreases e (Finset.mem_inter.mp he).1
  · intro e he
    obtain ⟨s,hc,hp⟩ := F.ends _ (Finset.mem_inter.mp he).1
    have eq := edge_same hr.le p q e (param_mem hr.le (!s)) (param_mem hr.le s)
      (fun t ht => by
        have hI := uIcc_subset_Icc (param_mem hr.le (!s)) (param_mem hr.le s) ht
        exact fun h => h.elim (F.edge_free _ (Finset.mem_inter.mp he).1 hI)
          (G.edge_free _ (Finset.mem_inter.mp he).2 hI))
    simpa only [vertexLabel, hc, hp, end_param] using eq
  · apply Finset.disjoint_left.mpr
    intro e hm he
    obtain ⟨t,ht⟩ := in_gaps.mp hm
    obtain ⟨⟨u,hu,huP⟩,v,hv,hvQ⟩ := ht.meets_each (edge_interval _ _ _) (edge_interval _ _ _)
    exact (Finset.mem_union.mp he).elim (fun h => F.edge_free e h hu huP)
      (fun h => G.edge_free e h hv hvQ)
  · intro v hv w hw h
    exact charge_unique _ _ h
  · intro v hv he
    have hn := (Finset.mem_sdiff.mp hv).2
    have hP : cornerPoint r v ∈ solid p := by
      by_contra h
      exact hn (Finset.mem_union_left _ (mem_obstacleVertices.mpr (outside_iff.mp h)))
    have hQ : cornerPoint r v ∈ solid q := by
      by_contra h
      exact hn (Finset.mem_union_right _ (mem_obstacleVertices.mpr (outside_iff.mp h)))
    obtain ⟨s,hs⟩ := charge_endpoint v
    have hboth : param r s ∈ cut r p (charge v) ∩ cut r q (charge v) := by
      change edgePoint r (charge v) (param r s) ∈ solid p ∩ solid q
      simpa only [end_param,hs] using (show cornerPoint r v ∈ solid p ∩ solid q from ⟨hP,hQ⟩)
    rcases Finset.mem_union.mp he with he | he
    · exact (Finset.mem_union.mp he).elim
        (fun h => F.edge_free _ h (param_mem hr.le s) hboth.1)
        (fun h => G.edge_free _ h (param_mem hr.le s) hboth.2)
    · obtain ⟨t,ht⟩ := in_gaps.mp he
      have hno := ht.no_common_endpoint (edge_interval _ _ _) (edge_interval _ _ _)
      cases s
      · exact hno.1 hboth
      · exact hno.2 hboth

theorem closed_box_single_count (r : ℝ) (hr : 0 < r) (p q : Fin 6 → Halfspace) :
    Cardinal.mk (ConnectedComponents ↥(box r ∩ (solid p)ᶜ ∩ (solid q)ᶜ)) ≤ 16 := by
  classical
  let U := remainder r p q
  let L := labels r p q
  let repr (z : ConnectedComponents U) : U := (ConnectedComponents.surjective_coe z).choose
  let code (z : ConnectedComponents U) : ↥L := ⟨label r p q (repr z).1, all_covered hr p q (repr z).2⟩
  have hinj : Function.Injective code := by
    intro a b h
    have he : label r p q (repr a).1 = label r p q (repr b).1 := congrArg Subtype.val h
    have hm : (repr a).1 ∈ connectedComponentIn U (repr b).1 := by
      change (repr a).1 ∈ label r p q (repr b).1
      rw [← he]
      exact mem_connectedComponentIn (repr a).2
    rw [connectedComponentIn_eq_image (repr b).2] at hm
    obtain ⟨z,hz,heq⟩ := hm
    have eq : z = repr a := Subtype.ext heq
    have hab : ConnectedComponents.mk (repr a) = ConnectedComponents.mk (repr b) :=
      ConnectedComponents.coe_eq_coe'.mpr (eq ▸ hz)
    exact (ConnectedComponents.surjective_coe a).choose_spec.symm.trans
      (hab.trans (ConnectedComponents.surjective_coe b).choose_spec)
  calc
    _ ≤ Cardinal.mk ↥L := Cardinal.mk_le_of_injective hinj
    _ = (L.card : Cardinal) := Cardinal.mk_coe_finset
    _ ≤ 16 := by exact_mod_cast labels_bound hr p q

end
end CubeRegions.Elementary
