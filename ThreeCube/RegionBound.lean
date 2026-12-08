import ThreeCube.UpperGeometry

/-! Draft upper bound. The five named topology lemmas below still have `sorry`
proofs. The counting argument uses connected components of the actual sets,
including contacts of positive dimension. -/

namespace ThreeCube

noncomputable section

/-- Rational singular Betti number, used here only for finite polyhedra. -/
def betti (n : ℕ) (S : Set Point) : ℕ :=
  Module.finrank ℚ
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S)) : Type)

/-- Finite unions and intersections of the polyhedral surfaces in the problem.
Every such set admits a finite triangulation compatible with its constituents. -/
inductive SurfaceComplex : Set Point → Prop where
  | boundary (P : Polyhedron) : SurfaceComplex (frontier P.carrier)
  | union {S T} : SurfaceComplex S → SurfaceComplex T → SurfaceComplex (S ∪ T)
  | inter {S T} : SurfaceComplex S → SurfaceComplex T → SurfaceComplex (S ∩ T)

/-- The pieces of the boundary of the overlap on which exactly one body is
on its boundary. If the interiors meet, this is the complement of the common
boundary inside the boundary of the intersection body. -/
def pairPatches (A B : Polyhedron) : Set Point :=
  (frontier A.carrier ∩ interior B.carrier) ∪ (frontier B.carrier ∩ interior A.carrier)

/-- Radial projection from an interior point gives a homeomorphism to S². -/
theorem boundary_betti_two (P : Polyhedron) : betti 2 (frontier P.carrier) = 1 := by
  sorry

/-- Alexander duality in S³, the one-point compactification of the ambient
space. The component containing infinity accounts for the reduced H₀. -/
theorem bounded_region_alexander {S : Set Point} (hS : SurfaceComplex S) :
    Cardinal.mk (BoundedRegion S) = (betti 2 S : Cardinal) := by
  sorry

/-- For overlapping interiors use Alexander duality on the boundary sphere
of the intersection body. With disjoint interiors the intersection of the
bodies equals their common boundary and is convex or empty. In that case
both sides vanish. Natural subtraction also handles an empty complement. -/
theorem pair_alexander (A B : Polyhedron) :
    betti 1 (frontier A.carrier ∩ frontier B.carrier) =
      Nat.card (ConnectedComponents (pairPatches A B)) - 1 := by
  sorry

/-- Dimension inequality at H₂(S ∪ T) in the rational Mayer–Vietoris
sequence of a compatible finite triangulation. -/
theorem mayer_vietoris_two {S T : Set Point} (hS : SurfaceComplex S)
    (hT : SurfaceComplex T) :
    betti 2 (S ∪ T) ≤ betti 2 S + betti 2 T + betti 1 (S ∩ T) := by
  sorry

/-- The reduced sequence at H₁(S ∪ T) contributes at most the dimension of
reduced H₀(S ∩ T). For these polyhedra components are path components. -/
theorem mayer_vietoris_one {S T : Set Point} (hS : SurfaceComplex S)
    (hT : SurfaceComplex T) :
    betti 1 (S ∪ T) ≤ betti 1 S + betti 1 T +
      (Nat.card (ConnectedComponents (S ∩ T)) - 1) := by
  sorry

/-- Assign each component a covering set containing its chosen point.
Preconnectedness ensures that distinct components receive distinct labels. -/
private theorem components_le_preconnected_cover {ι : Type} (S : Set Point)
    (U : ι → Set Point) (cover : S = ⋃ i, U i) (hU : ∀ i, IsPreconnected (U i)) :
    Cardinal.mk (ConnectedComponents S) ≤ Cardinal.mk ι := by
  classical
  let repr (c : ConnectedComponents S) : S := (ConnectedComponents.surjective_coe c).choose
  have repr_mk (c : ConnectedComponents S) : ConnectedComponents.mk (repr c) = c :=
    (ConnectedComponents.surjective_coe c).choose_spec
  have hit (c : ConnectedComponents S) : ∃ i, (repr c).val ∈ U i := by
    exact Set.mem_iUnion.mp (cover.le (repr c).property)
  let label (c : ConnectedComponents S) : ι := (hit c).choose
  have covers (c : ConnectedComponents S) : (repr c).val ∈ U (label c) := (hit c).choose_spec
  have inside (i : ι) : U i ⊆ S := (Set.subset_iUnion U i).trans cover.ge
  apply Cardinal.mk_le_of_injective (f := label)
  intro c d hcd
  have hc : (repr c).val ∈ U (label d) := hcd ▸ covers c
  have hcomp : (repr c).val ∈ connectedComponentIn S (repr d).val :=
    (hU (label d)).subset_connectedComponentIn (covers d) (inside _) hc
  rw [connectedComponentIn_eq_image (repr d).property] at hcomp
  obtain ⟨z, hz, hzval⟩ := hcomp
  have heq : z = repr c := Subtype.ext hzval
  have hmem : repr c ∈ connectedComponent (repr d) := heq ▸ hz
  exact (repr_mk c).symm.trans ((ConnectedComponents.coe_eq_coe'.2 hmem).trans (repr_mk d))

private def patch (A B : Polyhedron) : Fin 6 ⊕ Fin 6 → Set Point
  | .inl i => A.facet i ∩ interior B.carrier
  | .inr i => B.facet i ∩ interior A.carrier

private theorem pair_patch_cover (A B : Polyhedron) : pairPatches A B = ⋃ i, patch A B i := by
  ext x
  constructor
  · rintro (⟨hA, hB⟩ | ⟨hB, hA⟩)
    · rw [A.frontier_eq_iUnion_facet] at hA
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hA
      exact Set.mem_iUnion.mpr ⟨.inl i, hi, hB⟩
    · rw [B.frontier_eq_iUnion_facet] at hB
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hB
      exact Set.mem_iUnion.mpr ⟨.inr i, hi, hA⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    cases i with
    | inl i =>
      exact Or.inl ⟨A.facet_subset_frontier i hi.1, hi.2⟩
    | inr i =>
      exact Or.inr ⟨B.facet_subset_frontier i hi.1, hi.2⟩

/-- Each of the twelve patches is convex, including any empty patches. -/
theorem pair_patch_component_bound (A B : Polyhedron) :
    Cardinal.mk (ConnectedComponents (pairPatches A B)) ≤ 12 := by
  calc
    _ ≤ Cardinal.mk (Fin 6 ⊕ Fin 6) := by
      apply components_le_preconnected_cover _ (patch A B) (pair_patch_cover A B)
      rintro (i | i)
      · exact ((A.convex_facet i).inter B.convex_carrier.interior).isPreconnected
      · exact ((B.convex_facet i).inter A.convex_carrier.interior).isPreconnected
    _ = 12 := by norm_num [Cardinal.mk_fintype]

private theorem nat_card_le_of_mk_le {α : Type} {n : ℕ} (h : Cardinal.mk α ≤ (n : Cardinal)) :
    Nat.card α ≤ n := by
  simpa [Nat.card] using Cardinal.toNat_le_toNat h Cardinal.natCast_lt_aleph0

theorem pair_betti_one_le (A B : Polyhedron) :
    betti 1 (frontier A.carrier ∩ frontier B.carrier) ≤ 11 := by
  rw [pair_alexander]
  have h := nat_card_le_of_mk_le (n := 12) (pair_patch_component_bound A B)
  omega

/-- At most 67 bounded complementary components for three full-dimensional
compact convex polyhedra presented by six halfspaces each. -/
theorem upper_bound (A B C : Polyhedron) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier)) ≤ 67 := by
  let S := frontier A.carrier
  let T := frontier B.carrier
  let U := frontier C.carrier
  have hS : SurfaceComplex S := .boundary A
  have hT : SurfaceComplex T := .boundary B
  have hU : SurfaceComplex U := .boundary C
  have hAC : SurfaceComplex (S ∩ U) := .inter hS hU
  have hBC : SurfaceComplex (T ∩ U) := .inter hT hU
  have triple_eq : (S ∩ U) ∩ (T ∩ U) = tripleBoundary A B C := by
    ext x
    simp only [S, T, U, tripleBoundary, Set.mem_inter_iff]
    tauto
  have split : (S ∪ T) ∩ U = (S ∩ U) ∪ (T ∩ U) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff]
    tauto
  have hTriple := nat_card_le_of_mk_le (n := 32) (tripleBoundary_component_bound A B C)
  have h1 := mayer_vietoris_one hAC hBC
  rw [triple_eq, ← split] at h1
  have hAB : betti 1 (S ∩ T) ≤ 11 := pair_betti_one_le A B
  have hAC1 : betti 1 (S ∩ U) ≤ 11 := pair_betti_one_le A C
  have hBC1 : betti 1 (T ∩ U) ≤ 11 := pair_betti_one_le B C
  have h2AB := mayer_vietoris_two hS hT
  have h2ABC := mayer_vietoris_two (SurfaceComplex.union hS hT) hU
  have ha : betti 2 S = 1 := boundary_betti_two A
  have hb : betti 2 T = 1 := boundary_betti_two B
  have hc : betti 2 U = 1 := boundary_betti_two C
  have hbound : betti 2 ((S ∪ T) ∪ U) ≤ 67 := by omega
  change Cardinal.mk (BoundedRegion ((S ∪ T) ∪ U)) ≤ 67
  rw [bounded_region_alexander (.union (.union hS hT) hU)]
  exact_mod_cast hbound

end

end ThreeCube
