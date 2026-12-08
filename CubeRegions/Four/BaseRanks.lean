module

public import CubeRegions.Four.RecordCubes
public import CubeRegions.Four.Upper

/-! Facet overlaps bounding the three pair ranks of the fixed rational triple. -/

@[expose] public section

namespace CubeRegions.Four.Record

noncomputable section

open Set

private def axisOf (f : Fin 6) : Fin 3 := ⟨f.val / 2, by omega⟩

private def coeff (i : Fin 4) (f : Fin 6) (k : Fin 3) : ℤ :=
  if f.val % 2 = 0 then axes i (axisOf f) k else -axes i (axisOf f) k

private def normal (i : Fin 4) (f : Fin 6) : Point →L[ℝ] ℝ :=
  (coeff i f 0 : ℝ) • (ContinuousLinearMap.proj (0 : Fin 3) : Point →L[ℝ] ℝ) +
    (coeff i f 1 : ℝ) • (ContinuousLinearMap.proj (1 : Fin 3) : Point →L[ℝ] ℝ) +
    (coeff i f 2 : ℝ) • (ContinuousLinearMap.proj (2 : Fin 3) : Point →L[ℝ] ℝ)

private theorem normal_apply (i : Fin 4) (f : Fin 6) (x : Point) :
    normal i f x = (coeff i f 0 : ℝ) * x 0 + (coeff i f 1 : ℝ) * x 1 +
      (coeff i f 2 : ℝ) * x 2 := by
  simp [normal, smul_eq_mul]

private theorem normal_ne_zero (i : Fin 4) (f : Fin 6) : normal i f ≠ 0 := by
  intro h
  have hv := congrArg (fun l : Point →L[ℝ] ℝ => l (fun k => (coeff i f k : ℝ))) h
  rw [normal_apply] at hv
  fin_cases i <;> fin_cases f <;> norm_num [coeff, axisOf, axes] at hv

/-- Interleaved positive and negative faces in the certificate order. -/
private def side (i : Fin 4) (f : Fin 6) : Halfspace :=
  ⟨normal i f, normal_ne_zero i f, (denominator i : ℝ)⟩

private theorem sides_carrier (i : Fin 4) :
    {x : Point | ∀ f, x ∈ (side i f).closedSide} = (cube i).carrier := by
  rw [cube_carrier]
  ext x
  change (∀ f : Fin 6, normal i f x ≤ (denominator i : ℝ)) ↔
    ∀ a : Fin 3, |numerator i a x| ≤ (denominator i : ℝ)
  let pos (a : Fin 3) : Fin 6 := ⟨2 * a.val, by omega⟩
  let neg (a : Fin 3) : Fin 6 := ⟨2 * a.val + 1, by omega⟩
  have ep (a : Fin 3) : normal i (pos a) x = numerator i a x := by
    fin_cases a <;> simp [normal_apply, coeff, axisOf, pos, numerator]
  have en (a : Fin 3) : normal i (neg a) x = -numerator i a x := by
    fin_cases a <;> simp [normal_apply, coeff, axisOf, neg, numerator] <;> ring
  constructor
  · intro h a
    have hp := h (pos a)
    have hn := h (neg a)
    rw [ep] at hp
    rw [en] at hn
    exact abs_le.mpr ⟨by linarith, hp⟩
  · intro h f
    obtain hf | hf : f = pos (axisOf f) ∨ f = neg (axisOf f) := by
      fin_cases f <;> decide
    · rw [hf, ep]
      exact (abs_le.mp (h _)).2
    · rw [hf, en]
      linarith [(abs_le.mp (h (axisOf f))).1]

private def poly (i : Fin 4) : Polyhedron where
  constraints := side i
  compact_carrier := (sides_carrier i).symm ▸ (cube i).compact_carrier
  interior_nonempty := (sides_carrier i).symm ▸ (cube i).interior_nonempty

private theorem poly_carrier (i : Fin 4) : (poly i).carrier = (cube i).carrier := sides_carrier i

/-- The six directed base pairs, in consecutive opposite directions. -/
private def owner : Fin 6 → Fin 4 := ![1, 2, 1, 3, 2, 3]
private def other : Fin 6 → Fin 4 := ![2, 1, 3, 1, 3, 2]

/-- In each row the first two facets merge, as do the next two. -/
private def order : Fin 6 → Fin 6 → Fin 6 :=
  ![![2,4,3,5,0,1], ![0,5,1,4,2,3], ![0,3,1,2,4,5],
    ![0,2,1,3,4,5], ![2,4,3,5,0,1], ![2,4,3,5,0,1]]

private theorem order_surjective (r : Fin 6) : Function.Surjective (order r) := by
  fin_cases r <;> decide +kernel

private def witnessNum : Fin 6 → Fin 3 → ℤ :=
  ![![119,-35,-55], ![119,35,55], ![-55,119,35],
    ![-55,-119,35], ![-35,-55,-119], ![-35,-55,119]]

private def witness (r : Fin 6) (opposite : Bool) : Point :=
  fun k => (if opposite then -(witnessNum r k : ℝ) else (witnessNum r k : ℝ)) / 95

private def firstSlot (opposite : Bool) : Fin 6 := if opposite then 2 else 0
private def secondSlot (opposite : Bool) : Fin 6 := if opposite then 3 else 1

set_option maxHeartbeats 1600000 in
private theorem witness_arithmetic (r : Fin 6) (opposite : Bool) (f : Fin 6) :
    normal (owner r) f (witness r opposite) ≤ (denominator (owner r) : ℝ) ∧
    normal (other r) f (witness r opposite) < (denominator (other r) : ℝ) ∧
    ((f = order r (firstSlot opposite) ∨ f = order r (secondSlot opposite)) →
      normal (owner r) f (witness r opposite) = (denominator (owner r) : ℝ)) := by
  fin_cases r <;> cases opposite <;> fin_cases f <;>
    norm_num [normal_apply, coeff, axisOf, owner, other, order, axes, denominator,
      witness, witnessNum, firstSlot, secondSlot]

private def patch (r : Fin 6) (t : Fin 6) : Set Point :=
  (poly (owner r)).facet (order r t) ∩ interior (poly (other r)).carrier

private theorem patch_connected (r t : Fin 6) : IsPreconnected (patch r t) :=
  (((poly (owner r)).convex_facet _).inter (poly (other r)).convex_carrier.interior).isPreconnected

private theorem patch_meet (r : Fin 6) (opposite : Bool) :
    (patch r (firstSlot opposite) ∩ patch r (secondSlot opposite)).Nonempty := by
  let x := witness r opposite
  have hown : x ∈ (poly (owner r)).carrier := fun f => (witness_arithmetic r opposite f).1
  let U : Set Point := ⋂ f : Fin 6, {z | normal (other r) f z < (denominator (other r) : ℝ)}
  have hopen : IsOpen U := isOpen_iInter_of_finite fun f =>
    isOpen_lt (normal (other r) f).continuous continuous_const
  have hsub : U ⊆ (poly (other r)).carrier := by
    intro z hz f
    exact (show normal (other r) f z < (denominator (other r) : ℝ) from (mem_iInter.mp hz) f).le
  have hinter : x ∈ interior (poly (other r)).carrier :=
    interior_maximal hsub hopen (mem_iInter.mpr fun f => (witness_arithmetic r opposite f).2.1)
  exact ⟨x, ⟨⟨hown, (witness_arithmetic r opposite _).2.2 (Or.inl rfl)⟩, hinter⟩,
    ⟨⟨hown, (witness_arithmetic r opposite _).2.2 (Or.inr rfl)⟩, hinter⟩⟩

private def group (r : Fin 6) : Fin 4 → Set Point :=
  ![patch r 0 ∪ patch r 1, patch r 2 ∪ patch r 3, patch r 4, patch r 5]

private theorem group_connected (r : Fin 6) (k : Fin 4) : IsPreconnected (group r k) := by
  fin_cases k
  · exact IsPreconnected.union' (patch_meet r false) (patch_connected _ _) (patch_connected _ _)
  · exact IsPreconnected.union' (patch_meet r true) (patch_connected _ _) (patch_connected _ _)
  · exact patch_connected _ _
  · exact patch_connected _ _

private theorem group_cover (r : Fin 6) :
    frontier (poly (owner r)).carrier ∩ interior (poly (other r)).carrier = ⋃ k, group r k := by
  have h : frontier (poly (owner r)).carrier ∩ interior (poly (other r)).carrier =
      ⋃ t, patch r t := by
    rw [(poly (owner r)).frontier_eq_iUnion_facet]
    ext x
    constructor
    · rintro ⟨hw, hi⟩
      obtain ⟨f, hf⟩ := mem_iUnion.mp hw
      obtain ⟨t, rfl⟩ := order_surjective r f
      exact mem_iUnion.mpr ⟨t, hf, hi⟩
    · intro hx
      obtain ⟨t, ht⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨order r t, ht.1⟩, ht.2⟩
  rw [h]
  ext x
  simp [Set.mem_iUnion, Fin.exists_fin_succ, group, Set.mem_union] <;> tauto

private theorem rank_seven (top : PolyhedralTopology) (r s : Fin 6)
    (hr : owner s = other r) (hs : other s = owner r) :
    pairRank (cube (owner r)).toPolyhedron (cube (other r)).toPolyhedron ≤ 7 := by
  let A := poly (owner r)
  let B := poly (other r)
  let G : Fin 4 ⊕ Fin 4 → Set Point := Sum.elim (group r) (group s)
  have cov : pairPatches A B = ⋃ i, G i := by
    change (frontier (poly (owner r)).carrier ∩ interior (poly (other r)).carrier) ∪
      (frontier (poly (other r)).carrier ∩ interior (poly (owner r)).carrier) = _
    have gs := group_cover s
    rw [hr, hs] at gs
    rw [group_cover r, gs]
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Sum.inl k, hk⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Sum.inr k, hk⟩
    · intro hx
      obtain ⟨k | k, hk⟩ := mem_iUnion.mp hx
      · exact Or.inl (mem_iUnion.mpr ⟨k,hk⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨k,hk⟩)
  have hc : Cardinal.mk (ConnectedComponents (pairPatches A B)) ≤ (8 : Cardinal) := by
    calc
      _ ≤ Cardinal.mk (Fin 4 ⊕ Fin 4) := by
        apply components_le_preconnected_cover _ G cov
        rintro (k | k)
        · exact group_connected r k
        · exact group_connected s k
      _ = 8 := by norm_num [Cardinal.mk_fintype]
  have hn := Cardinal.toNat_le_toNat hc (show (8 : Cardinal) < Cardinal.aleph0 from by simp)
  have hn' : Nat.card (ConnectedComponents (pairPatches A B)) ≤ 8 := by simpa [Nat.card] using hn
  have hb : pairRank A B ≤ 7 := by
    rw [pairRank, pair_alexander top]
    omega
  simpa only [pairRank, A, B, poly_carrier, Cube.toPolyhedron_carrier] using hb

/-- Every fourth Euclidean cube adjoined to the three nonidentity record cubes
gives at most 183 bounded regions, under the repository's polyhedral topology inputs. -/
theorem fixed_triple_fourth_cube_upper (top : PolyhedralTopology) (D : Cube) :
    Cardinal.mk (BoundedRegion (surfaces (cube 1).carrier (cube 2).carrier (cube 3).carrier D.carrier)) ≤
      183 := by
  have bc : pairRank (cube 1).toPolyhedron (cube 2).toPolyhedron ≤ 7 := rank_seven top 0 1 rfl rfl
  have bd : pairRank (cube 1).toPolyhedron (cube 3).toPolyhedron ≤ 7 := rank_seven top 2 3 rfl rfl
  have cd : pairRank (cube 2).toPolyhedron (cube 3).toPolyhedron ≤ 7 := rank_seven top 4 5 rfl rfl
  exact fourth_cube_upper_bound_of_pair_ranks top _ _ _ (by omega) D

end
end CubeRegions.Four.Record
